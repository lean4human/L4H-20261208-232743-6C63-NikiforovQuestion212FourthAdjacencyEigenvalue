import Spectral
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix BigOperators
namespace NikiforovFourth

private def points : Fin 12 → Fin 3 → ℤ :=
  ![![0, 5, 8], ![0, 5, -8], ![0, -5, 8], ![0, -5, -8],
    ![5, 8, 0], ![5, -8, 0], ![-5, 8, 0], ![-5, -8, 0],
    ![8, 0, 5], ![-8, 0, 5], ![8, 0, -5], ![-8, 0, -5]]

private def weights : Matrix (Fin 12) (Fin 4) ℤ :=
  Matrix.of fun i k => Fin.cases 1 (points i) k

private def near (i j : Fin 12) : Prop := i ≠ j ∧ 30 < dotProduct (points i) (points j)

private instance (i j : Fin 12) : Decidable (near i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ 30 < dotProduct (points i) (points j)))

private theorem near_symm {i j : Fin 12} (h : near i j) : near j i :=
  ⟨h.1.symm, by rw [dotProduct_comm]; exact h.2⟩

private def shifted : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j => (if near i j then 5 else 0) - if i = j then 11 else 0

private def score (i : Fin 4) : ℤ := if i = 0 then 168 else 64

private theorem gram : weightsᵀ * shifted * weights = Matrix.diagonal score := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private abbrev index : Fin 60 ≃ Fin 12 × Fin 5 :=
  (@finProdFinEquiv 12 5).symm

def graph : SimpleGraph (Fin 60) where
  Adj x y := near (index x).1 (index y).1 ∨
    (index x).1 = (index y).1 ∧ (index x).2 ≠ (index y).2
  symm := ⟨fun {_x _y} h =>
    h.elim (fun h => Or.inl (near_symm h)) (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _x h => h.elim (fun h => h.1 rfl) (fun h => h.2 rfl)⟩

private theorem graph_adj (x y : Fin 60) :
    graph.Adj x y ↔ near (index x).1 (index y).1 ∨
      (index x).1 = (index y).1 ∧ (index x).2 ≠ (index y).2 := Iff.rfl

private noncomputable def W : Matrix (Fin 12) (Fin 4) ℝ :=
  weights.map (Int.castRingHom ℝ)

private noncomputable def S : Matrix (Fin 12) (Fin 12) ℝ :=
  shifted.map (Int.castRingHom ℝ)

noncomputable def lift : (Fin 4 → ℝ) →ₗ[ℝ] Fin 60 → ℝ :=
  LinearMap.pi fun i => (LinearMap.proj (index i).1).comp W.mulVecLin

private theorem sum_index (f : Fin 60 → ℝ) :
    (∑ i, f i) = ∑ i : Fin 12, ∑ j : Fin 5, f (index.symm (i, j)) := by
  exact (Equiv.sum_comp index.symm f).symm.trans (Fintype.sum_prod_type (f ∘ index.symm))

open Classical in
private theorem adj_sum (v : Fin 12 → ℝ) (i : Fin 60) :
    (graph.adjMatrix ℝ *ᵥ (fun j => v (index j).1)) i =
      (∑ j : Fin 12, (if near (index i).1 j then 5 else 0) * v j) +
        4 * v (index i).1 := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_index]
  simp only [SimpleGraph.adjMatrix_apply, graph_adj, index.apply_symm_apply]
  have hsingle : (∑ j : Fin 12, if (index i).1 = j then 4 * v (index i).1 else 0) = 4 * v (index i).1 := by simp
  rw [← hsingle, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : near (index i).1 j
  · have hne : j ≠ (index i).1 := h.1.symm
    simp [h, Ne.symm hne, nsmul_eq_mul]
  · by_cases hEq : j = (index i).1
    · subst j
      simp only [h, false_or, true_and, ite_true, ite_false, zero_mul, zero_add]
      simp_rw [ite_mul, one_mul, zero_mul, ite_not]
      have hz (j : Fin 5) :
          (if (index i).2 = j then 0 else v (index i).1) =
          v (index i).1 - if (index i).2 = j then v (index i).1 else 0 := by
        split <;> simp
      simp_rw [hz, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp
      ring
    · have hne : (index i).1 ≠ j := Ne.symm hEq
      simp [h, hne]

private theorem gram_real : Wᵀ * S * W = Matrix.diagonal fun k => (score k : ℝ) := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ => M.map (Int.castRingHom ℝ)) gram
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  rw [W, S, h]
  ext i j
  by_cases hEq : i = j <;> simp [hEq]

open Classical in
private theorem shifted_action (v : Fin 12 → ℝ) (i : Fin 60) :
    (graph.adjMatrix ℝ *ᵥ (fun j => v (index j).1)) i - 15 * v (index i).1 =
      (S *ᵥ v) (index i).1 := by
  classical
  rw [adj_sum]
  change _ = ∑ j, (↑(shifted (index i).1 j) : ℝ) * v j
  simp only [shifted, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero,
    sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp
  ring

open Classical in
private theorem reduced_quad (x : Fin 4 → ℝ) :
    dotProduct (lift x) (graph.adjMatrix ℝ *ᵥ lift x) - 15 * dotProduct (lift x) (lift x) =
      5 * dotProduct x (Matrix.diagonal (fun k => (score k : ℝ)) *ᵥ x) := by
  classical
  let v := W *ᵥ x
  have hlift (i : Fin 60) : lift x i = v (index i).1 := rfl
  have hquad : dotProduct (lift x) (graph.adjMatrix ℝ *ᵥ lift x) -
      15 * dotProduct (lift x) (lift x) = 5 * dotProduct v (S *ᵥ v) := by
    calc
      _ = ∑ i : Fin 60, v (index i).1 * ((S *ᵥ v) (index i).1) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [hlift]
        have hfun : lift x = fun j => v (index j).1 := funext hlift
        rw [hfun, ← shifted_action v i]
        ring
      _ = _ := by
        change _ = 5 * ∑ i : Fin 12, v i * (S *ᵥ v) i
        rw [sum_index, Finset.mul_sum]
        simp [nsmul_eq_mul]
  rw [hquad, ← gram_real]
  congr 1
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  rw [← mulVec_mulVec, dotProduct_comm]

open Classical in
theorem lift_quad_positive (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    15 * dotProduct (lift x) (lift x) < dotProduct (lift x) (graph.adjMatrix ℝ *ᵥ lift x) := by
  apply sub_pos.mp
  rw [reduced_quad]
  apply mul_pos (by norm_num)
  have hdiag (k : Fin 4) : (Matrix.diagonal (fun j => (score j : ℝ)) *ᵥ x) k =
      (score k : ℝ) * x k := by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]
  simp only [dotProduct, hdiag]
  have hscore (i : Fin 4) : 0 < (score i : ℝ) := by
    unfold score
    split <;> norm_num
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hnonneg (j : Fin 4) : 0 ≤ x j * ((score j : ℝ) * x j) := by
    rw [← mul_assoc, mul_comm (x j), mul_assoc]
    exact mul_nonneg (hscore j).le (mul_self_nonneg _)
  have hpos : 0 < x i * ((score i : ℝ) * x i) := by
    rw [← mul_assoc, mul_comm (x i), mul_assoc]
    exact mul_pos (hscore i) (mul_self_pos.mpr hi)
  exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ _, hpos⟩

end NikiforovFourth
