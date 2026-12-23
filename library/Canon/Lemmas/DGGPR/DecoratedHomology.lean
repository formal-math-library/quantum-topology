/-
Decorated surfaces with Lagrangian subspaces of their first real homology.
-/
import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.Bordism.RealLagrangianHomology
import Canon.Lemmas.Bordism.RealLagrangianSum

/-!
# Decorated surfaces and the first homology

The Lagrangian subspace of a decorated surface `DGGPR.DecoratedSurface` lies in its first real
cohomology.  By Poincaré duality it stands for a subspace of the first real homology that is
Lagrangian for the intersection form, and every such subspace occurs.

## Main results

* `DGGPR.DecoratedSurface.exists_bijOn_homology`
* `DGGPR.DecoratedSurface.map_lagrangian_sum`: a disjoint union carries the direct sum of the two
  subspaces.
-/

open AlgebraicTopology BordismB Checks Set

universe u

namespace DGGPR.DecoratedSurface

/-- **Decorated surfaces are the closed oriented surfaces with a Lagrangian subspace of the first
real homology**, for the intersection form, and a finite set of marked points at distinct positions.
The subspace of the homology is the image of that of the cohomology under Poincaré duality. -/
theorem exists_bijOn_homology (C : Type u) :
    ∃ F : DecoratedSurface C → Σ S : ClosedOrientedManifold 2,
        Submodule ℝ (HomologyOne S.carrier) × Set (MarkedPoint C S),
      (∀ X D, IsDuality X.surface D → F X = ⟨X.surface, X.lagrangian.map D.toLinearMap, X.marks⟩) ∧
        BijOn F univ {Y | (∃ Q, Y.1.IsRealIntersectionForm Q ∧ Q.IsLagrangianB Y.2.1) ∧
          Y.2.2.Finite ∧ Y.2.2.InjOn MarkedPoint.pt} := by
  choose D hD hD' using existsUnique_isDuality
  refine ⟨fun X => ⟨X.surface, X.lagrangian.map (D X.surface).toLinearMap, X.marks⟩,
    fun X D h => by rw [hD' _ _ h], fun X _ => ?_, ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := X.surface.existsUnique_isRealIntersectionForm
    exact ⟨⟨Q, hQ, (ClosedOrientedManifold.bijOn_isLagrangianB (hD _) hQ).mapsTo X.isLagrangian⟩,
      X.finite_marks, X.injOn_pt⟩
  · rintro ⟨⟨S, L, _⟩, P, _, _⟩ - ⟨⟨S', L', _⟩, P', _, _⟩ - h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨hL, rfl⟩ : L.map (D S).toLinearMap = L'.map (D S).toLinearMap ∧ P = P' :=
      Prod.ext_iff.1 (eq_of_heq h)
    obtain rfl := Submodule.map_injective_of_injective (D S).injective hL
    rfl
  · rintro ⟨S, V, P⟩ ⟨⟨Q, hQ, hV⟩, hP, hP'⟩
    obtain ⟨L, hL, rfl⟩ := (ClosedOrientedManifold.bijOn_isLagrangianB (hD S) hQ).surjOn hV
    exact ⟨⟨⟨S, L, hL⟩, P, hP, hP'⟩, trivial, rfl⟩

/-- **A disjoint union of decorated surfaces carries the direct sum of the Lagrangian subspaces** of
the first real homology. -/
theorem map_lagrangian_sum {C : Type u} {S S' : DecoratedSurface C}
    {D : singularCohomologyB ℝ S.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.surface.carrier}
    {D' : singularCohomologyB ℝ S'.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S'.surface.carrier}
    {E : singularCohomologyB ℝ (S.sum S').surface.carrier ℝ 1 ≃ₗ[ℝ]
      HomologyOne (S.sum S').surface.carrier}
    (hD : IsDuality S.surface D) (hD' : IsDuality S'.surface D')
    (hE : IsDuality (S.sum S').surface E) :
    (S.sum S').lagrangian.map E.toLinearMap =
      (S.lagrangian.map D.toLinearMap).map (HomologyOne.map ⟨Sum.inl, continuous_inl⟩) ⊔
        (S'.lagrangian.map D'.toLinearMap).map (HomologyOne.map ⟨Sum.inr, continuous_inr⟩) :=
  map_sumLagrangian_eq_sup hD hD' hE _ _

end DGGPR.DecoratedSurface
