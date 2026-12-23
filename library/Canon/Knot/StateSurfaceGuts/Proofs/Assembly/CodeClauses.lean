/-
The clauses of the guts theorems on the lowest coefficient of the Jones polynomial.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.SkeinStructure.StateSurface.JonesCoefficient

/-!
# The lowest coefficient of the Jones polynomial

The lowest coefficient of the Jones polynomial of a connected adequate code is a unit, and the
polynomial does not depend on the diagram of the link.

## Main result

* `SkeinStructure.Guts.code_clauses`
-/

open scoped Manifold
open Metric

namespace SkeinStructure.Guts

/-- The lowest coefficient of the Jones polynomial of a connected adequate code is a unit, and
every diagram of the same link has the same polynomial. -/
theorem code_clauses {n : ℕ} (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {P : Diagram.PD} {o : P.Orientation} (hK : P.IsDiagramOfSphere o K) (hc : P.IsConnected)
    (hA : P.IsAAdequate) :
    (∃ k : ℤ, IsLeast {j | (LinkPoly.jones P o).coeff j ≠ 0} k ∧
      |(LinkPoly.jones P o).coeff k| = 1) ∧
    ∀ (P' : Diagram.PD) (o' : P'.Orientation), P'.IsDiagramOfSphere o' K →
      LinkPoly.jones P' o' = LinkPoly.jones P o := by
  obtain ⟨ε, k, hε, hk, h0, -⟩ := StateGraph.exists_jones_coefficients o hc hA
  refine ⟨⟨k, hk, ?_⟩, fun P' o' ⟨L', hL', hP'⟩ => ?_⟩
  · rcases hε with rfl | rfl <;> simp [h0]
  · obtain ⟨L, hL, hP⟩ := hK
    exact LinkPoly.jones_eq_of_isDiagramOf_of_isotopic
      (Knot.Link.isotopic_toSphere_iff.1 (hL'.symm.trans hL)) hP' hP

end SkeinStructure.Guts
