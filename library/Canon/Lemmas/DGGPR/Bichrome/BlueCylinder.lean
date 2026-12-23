import Canon.DGGPR.StateSpace.BichromeFunctor
import Canon.Lemmas.DGGPR.Bichrome.Unions

/-!
# Mapping cylinders and disjoint unions of bichrome cobordisms

Mapping cylinders of decorated surfaces are mapping cylinders with blue colours. A bichrome
cobordism between disjoint unions of surfaces is one between those of the surfaces with blue marked
points.

## Main results

* `DGGPR.DecoratedCobordism.IsMappingCylinder.blue`
* `DGGPR.BichromeCobordism.cast_eq_relabel`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

noncomputable section

namespace DGGPR

/-- A cobordism between equal surfaces is one with its ends read through identities. -/
theorem DecoratedCobordism.cast_eq_relabel {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [RightRigidCategory K] {A A' B B' : DecoratedSurface K} (hA : A = A') (hB : B = B')
    {g : SurfaceIso A' A} (hg : ∀ x, HEq (g.toDiffeomorph x) x) {g' : SurfaceIso B B'}
    (hg' : ∀ x, HEq (g'.toDiffeomorph x) x) (h : DecoratedCobordism A B = DecoratedCobordism A' B')
    (X : DecoratedCobordism A B) : cast h X = (X.relabelIn g).relabelOut g' := by
  subst hA hB
  obtain rfl : g = .refl _ := SurfaceIso.ext_apply fun x => eq_of_heq (hg x)
  obtain rfl : g' = .refl _ := SurfaceIso.ext_apply fun x => eq_of_heq (hg' x)
  rfl

variable {C : Type u} [Category.{v} C]

/-- Vertical ribbons over blue marked points. -/
theorem verticalFigure_blue (S : DecoratedSurface C) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → S.surface.carrier → X) :
    verticalFigure S.blue j = BordismFigure.blue (verticalFigure S j) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _).symm
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, t, ht, a, ha, b, hb, c, rfl⟩

variable [MonoidalCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {S T S' T' : DecoratedSurface C}

/-- **Mapping cylinders** are mapping cylinders with blue colours. -/
theorem DecoratedCobordism.IsMappingCylinder.blue {M : DecoratedCobordism S T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (h : M.IsMappingCylinder f) :
    M.blue.IsMappingCylinder (S := S.blue) (S' := T.blue) f := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  exact ⟨ψ, hψ, (M.graph.figure_blue.trans (congrArg BordismFigure.blue hfig)).trans
    (verticalFigure_blue T _).symm, hw⟩

/-- **Bichrome cobordisms of disjoint unions**, with the blue marked points of the surfaces. -/
theorem BichromeCobordism.cast_eq_relabel (X : BichromeCobordism i (S.sum S') (T.sum T')) (h) :
    cast h X.toDecorated = (X.toDecorated.relabelIn
        (SurfaceIso.blueSum S S').symm).relabelOut (SurfaceIso.blueSum T T') :=
  DecoratedCobordism.cast_eq_relabel (DecoratedSurface.blue_sum S S')
    (DecoratedSurface.blue_sum T T') (fun _ => .rfl) (fun _ => .rfl) h _

end DGGPR

end
