import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main
import Canon.Lemmas.Triangulation.FundamentalClassMap

/-!
# Isotopies of triangulations of class `C¹`

## Main definition

* `TriangulationB.IsC1Isotopy`: an isotopy of a manifold, constant near the boundary, that carries a
  triangulation through triangulations of class `C¹`.
-/

open Set AbstractSimplicialComplex Canon
open scoped Manifold

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The isotopy `P` of the manifold is constant near the boundary and carries the triangulation `T`
through triangulations of class `C¹`, uniformly in the time: on each simplex and in each chart the
differentials depend continuously on the time as well. -/
structure IsC1Isotopy (T : TriangulationB M) (P : unitInterval → M ≃ₜ M) : Prop where
  continuous : Continuous fun z : unitInterval × M => P z.1 z.2
  zero_apply : ∀ x, P 0 x = x
  exists_isOpen : ∃ U, IsOpen U ∧ I.boundary M ⊆ U ∧ ∀ t, ∀ x ∈ U, P t x = x
  isOfClass : ∀ t, (T.mapHomeomorph (P t)).IsOfClass I 1
  strict : ∀ s ∈ T.faces, ∀ h : (Fin T.numVertices → ℝ) → M,
    (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
      h y = T.toHomeomorph y) →
    ∀ q t, ∀ y ∈ closedFace s, P t (h y) ∈ (interiorExtChart I q).source →
      ∃ A : (Fin T.numVertices → ℝ) →L[ℝ] E,
        UniformStrictWithin (fun t z => extChartAt I q (P t (h z))) A (closedFace s) t y

end TriangulationB
