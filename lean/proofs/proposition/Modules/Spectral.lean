import Target
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Matrix
open scoped RealInnerProductSpace BigOperators

namespace NikiforovFourth

private theorem inner_mulVec (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫ =
      dotProduct x (A *ᵥ x) := by
  change ⟪WithLp.toLp 2 x, WithLp.toLp 2 (A *ᵥ x)⟫ = _
  simpa [dotProduct, mul_comm] using
    (EuclideanSpace.inner_toLp_toLp x (A *ᵥ x))

theorem fourth_gt_of_positive {n : ℕ} (hn : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (t : ℝ)
    (U : (Fin 4 → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hU : ∀ x, x ≠ 0 → t * dotProduct (U x) (U x) < dotProduct (U x) (A *ᵥ U x)) :
    t < hA.eigenvalues₀ ⟨3, by rw [Fintype.card_fin]; omega⟩ := by
  classical
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let e := hT.eigenvectorBasis finrank_euclideanSpace
  let asEuclidean := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  let coef := e.repr.toLinearMap.comp (asEuclidean.comp U)
  have hncard : 4 ≤ Fintype.card (Fin n) := by simpa using hn
  let cut : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj (i.castLE (by omega) : Fin (Fintype.card (Fin n)))).comp
      ((WithLp.linearEquiv 2 ℝ (Fin (Fintype.card (Fin n)) → ℝ)).toLinearMap.comp coef)
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by simp
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt hdim (f := cut))
  have hcut : cut x = 0 := hx
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (U x)
  have hy : ∀ i : Fin (Fintype.card (Fin n)), i.val < 3 → e.repr y i = 0 := by
    intro i hi
    simpa [cut, coef, asEuclidean, y] using congrFun hcut (⟨i.val, hi⟩ : Fin 3)
  let eig := hT.eigenvalues finrank_euclideanSpace
  change t < eig ⟨3, by omega⟩
  by_contra! hle
  have hsum : ⟪y, A.toEuclideanLin y⟫ ≤ t * ⟪y, y⟫ := by
    rw [← e.repr.inner_map_map y (A.toEuclideanLin y), ← e.repr.inner_map_map y y]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ((e.repr (A.toEuclideanLin y)) i) * (e.repr y i) ≤ t * ((e.repr y i) * (e.repr y i))
    rw [hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace]
    change (eig i * e.repr y i) * e.repr y i ≤ _
    rw [mul_assoc]
    by_cases hi : i.val < 3
    · simp [hy i hi]
    · exact mul_le_mul_of_nonneg_right
        ((hT.eigenvalues_antitone finrank_euclideanSpace (show (⟨3, by omega⟩ : Fin (Fintype.card (Fin n))) ≤ i from by exact Nat.le_of_not_gt hi)).trans hle)
        (mul_self_nonneg _)
  have hnorm : ⟪y, y⟫ = dotProduct (U x) (U x) := by
    change ⟪WithLp.toLp 2 (U x), WithLp.toLp 2 (U x)⟫ = _
    simpa [dotProduct] using (EuclideanSpace.inner_toLp_toLp (U x) (U x))
  change ⟪WithLp.toLp 2 (U x), A.toEuclideanLin (WithLp.toLp 2 (U x))⟫ ≤ _ at hsum
  rw [inner_mulVec, hnorm] at hsum
  exact (not_lt_of_ge hsum) (hU x hx0)

end NikiforovFourth
