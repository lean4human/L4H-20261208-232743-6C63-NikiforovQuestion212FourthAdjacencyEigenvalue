import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-- The fourth adjacency eigenvalue in decreasing algebraic order, with multiplicity. -/
noncomputable def nikiforovFourthEigenvalue {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  let hA : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))
  exact hA.eigenvalues₀ ⟨3, by rw [Fintype.card_fin]; exact Nat.lt_of_succ_le hn⟩

/-- Nikiforov's normalized supremum for the fourth largest adjacency eigenvalue. -/
noncomputable def nikiforovC4 : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n)),
    x = nikiforovFourthEigenvalue hn G / (n : ℝ)}

/-- Question 2.12 of Vladimir Nikiforov's “Extrema of graph eigenvalues”. -/
def wishpool_target_prop : Prop := nikiforovC4 = (1 : ℝ) / 4
