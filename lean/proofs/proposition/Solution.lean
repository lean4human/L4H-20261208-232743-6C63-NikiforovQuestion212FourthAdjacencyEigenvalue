import Target
import Icosahedron

open Matrix NikiforovFourth

theorem NikiforovFourth.adj_eigenvalue_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i : Fin n) :
    let hA : (G.adjMatrix ℝ).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
    hA.eigenvalues i ≤ n := by
  classical
  dsimp only
  let hA : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  change hA.eigenvalues i ≤ _
  let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv : v ≠ 0 := by
    intro hz
    apply (hA.eigenvectorBasis.toBasis.ne_zero i)
    simpa [v] using hz
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    ⟨i, Finset.mem_univ _⟩
  have hjpos : 0 < |v j| := by
    by_contra! h
    apply hv
    ext k
    have hk := (hj k (Finset.mem_univ _)).trans h
    simpa using hk
  have hrow : (G.adjMatrix ℝ *ᵥ v) j = hA.eigenvalues i * v j := by
    exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have hb : |hA.eigenvalues i| * |v j| ≤ (n : ℝ) * |v j| := by
    rw [← abs_mul, ← hrow, Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ k, |G.adjMatrix ℝ j k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, |v j| := by
        apply Finset.sum_le_sum
        intro k _
        by_cases e : G.Adj j k
        · simpa [SimpleGraph.adjMatrix_apply, e] using hj k (Finset.mem_univ _)
        · simp [SimpleGraph.adjMatrix_apply, e]
      _ = _ := by simp [nsmul_eq_mul]
  exact (le_abs_self _).trans ((mul_le_mul_iff_of_pos_right hjpos).mp hb)

theorem NikiforovFourth.normalized_le_one (n : ℕ) (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) : nikiforovFourthEigenvalue hn G / (n : ℝ) ≤ 1 := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ hnpos).mpr
  rw [one_mul]
  let hA : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  let k : Fin (Fintype.card (Fin n)) := ⟨3, by rw [Fintype.card_fin]; omega⟩
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he := adj_eigenvalue_le G (e k)
  change hA.eigenvalues (e k) ≤ _ at he
  have hi : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
    change hA.eigenvalues₀ (e.symm (e k)) = hA.eigenvalues₀ k
    rw [e.symm_apply_apply]
  rw [hi] at he
  exact he

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  let hA : (graph.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (graph.isSymm_adjMatrix (α := ℝ))
  have hfour : (15 : ℝ) < nikiforovFourthEigenvalue (by decide) graph := by
    unfold nikiforovFourthEigenvalue
    exact fourth_gt_of_positive (n := 60) (by decide) (graph.adjMatrix ℝ) hA 15 lift lift_quad_positive
  have hfinite : (1 : ℝ) / 4 < nikiforovFourthEigenvalue (by decide) graph / (60 : ℝ) := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 60)).mpr
    norm_num
    exact hfour
  have hB : BddAbove {x : ℝ | ∃ (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n)),
      x = nikiforovFourthEigenvalue hn G / (n : ℝ)} := by
    refine ⟨1, ?_⟩
    rintro x ⟨n, hn, G, rfl⟩
    exact normalized_le_one n hn G
  have hsup : nikiforovFourthEigenvalue (by decide) graph / (60 : ℝ) ≤ nikiforovC4 :=
    le_csSup hB ⟨60, by decide, graph, by norm_num⟩
  exact (not_lt_of_ge h.le) (hfinite.trans_le hsup)
