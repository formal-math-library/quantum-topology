/-
Chains between two cycles and homology classes.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Triangulation.ChainBetween
import Canon.Lemmas.Algebra.Homology.HomologyMultiples
import Canon.Lemmas.Manifold.TorusCubeCycle

/-!
# Chains between cycles

Two integral singular cycles of a space are joined by a chain, `AlgebraicTopology.ChainBetween`,
exactly if they have the same class in the singular homology of the space.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- **Two cycles are joined by a chain exactly if they are homologous**: `c` and `c'` are cycles of
the singular chain complex, read as finite combinations of simplices. -/
theorem nonempty_chainBetween_iff {d : ℕ} (c c' : (singularChainComplexB ℤ X).cycles d) :
    Nonempty (ChainBetween
        (singularChainLinearEquivFinsupp ℤ X d ((singularChainComplexB ℤ X).iCycles d c))
        (singularChainLinearEquivFinsupp ℤ X d ((singularChainComplexB ℤ X).iCycles d c'))) ↔
      (singularChainComplexB ℤ X).homologyπ d c = (singularChainComplexB ℤ X).homologyπ d c' := by
  have h1 (w) := congrArg (fun k => k w)
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) d)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [eq_comm, ← sub_eq_zero, ← map_sub, HomologicalComplex.homologyπ_apply_eq_zero_iff,
    ChainComplex.prev]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(singularChainLinearEquivFinsupp ℤ X (d + 1)).symm a,
      (singularChainLinearEquivFinsupp ℤ X d).injective ?_⟩
    rw [map_sub, map_sub, ← ha]
    exact (h1 _).symm.trans (by rw [LinearEquiv.apply_symm_apply])
  · rintro ⟨w, hw⟩
    refine ⟨singularChainLinearEquivFinsupp ℤ X (d + 1) w, (h1 w).trans ?_⟩
    rw [← map_sub, ← map_sub]
    exact congrArg _ hw

end AlgebraicTopology
