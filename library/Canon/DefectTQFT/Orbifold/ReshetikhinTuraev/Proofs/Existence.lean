/-
The triangulations and dual foams that an orbifold theory is made of exist.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Removal.Exists

/-!
# The triangulations and dual foams of an orbifold theory

The state sum of an orbifold theory runs over the triangulations of a surface and over the foams
dual to the triangulations of a bordism, without their discs.  Both exist for every special orbifold
datum, so the space of a surface lies in that of the surface with the points dual to any
triangulation.

## Main results

* `DefectTQFT.OrbifoldRTTheory.exists_triangulation_and_dualGraph`: triangulations and
  dual foams exist for every special orbifold datum.
* `DefectTQFT.OrbifoldRTTheory.mono_incl`: the maps to the spaces of the surfaces with the points
  dual to a triangulation are injective.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory DGGPR

universe v u

namespace DefectTQFT

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **The triangulations and dual foams of an orbifold theory exist for every datum**: every surface
has an ordered triangulation, and triangulations of the ends of a bordism extend to a triangulation
of the bordism, whose dual foam has ribbonisations. -/
theorem OrbifoldRTTheory.exists_triangulation_and_dualGraph (D : SpecialOrbifoldDatum k θ) :
    (∀ S : BordismB.ExtendedSurface, Nonempty (OrderedTriangulation S.surface)) ∧
      ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
        (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
        ∃ (t : BordismTriangulation W τ τ')
          (G : @CobordismGraph C _ _ _ (surfaceWithDualPoints D S τ)
            (surfaceWithDualPoints D S' τ') W),
          D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) G := by
  refine ⟨fun S => nonempty_orderedTriangulation S.surface, fun W τ τ' => ?_⟩
  obtain ⟨t, -⟩ := exists_bordismTriangulation W τ τ'
  exact ⟨t, FurtherNotions.DualGraph.exists_isRibbonisation D t⟩

/-- The space of a surface lies in that of the surface with the points dual to any triangulation. -/
theorem OrbifoldRTTheory.mono_incl {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r}
    (O : OrbifoldRTTheory D Z) (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    Mono (O.incl S τ) := by
  refine ⟨fun {A} f g h => (O.existsUnique_lift S A (fun σ => g ≫ O.incl S σ)
    fun σ σ' => ⟨(O.incl_transition S σ σ').1, fun t G hG => (Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) ((O.incl_transition S σ σ').2 t G hG))⟩).unique (fun σ => ?_)
        fun σ => rfl⟩
  obtain ⟨⟨t, G, hG⟩, hσ⟩ := O.incl_transition S τ σ
  rw [← hσ t G hG, ← Category.assoc, h, Category.assoc]

end DefectTQFT
