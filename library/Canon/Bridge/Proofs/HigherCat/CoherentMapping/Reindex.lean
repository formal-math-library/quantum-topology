import Canon.Other.Proofs.HigherCategory.SimplicialSpace.InjectiveReplacement

/-!
# Cobar constructions along a functor of indices

A functor `Ψ : I ⥤ J` sends a family of prisms on the strings under `Ψ i` to the family on the
strings under `i` whose prism at a string is the prism at its image.

## Main definitions

* `Canon.InjectiveReplacement.reindex Ψ Y : Ψ ⋙ obj Y ⟶ obj (Ψ ⋙ Y)`, natural in `Y` and
  compatible with the units.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

variable {I J : Type} [SmallCategory I] [SmallCategory J]

namespace InjectiveReplacement

variable {Y Z : J ⥤ SSet.{u}} {C : SSet.{u}}

/-- The family on the strings under an index of `I` whose prism at a string is the prism of the
given family at its image in `J`. -/
def Family.reindex (Ψ : I ⥤ J) {i : I} (y : Family Y (Ψ.obj i) C) : Family (Ψ ⋙ Y) i C :=
  ⟨fun _ σ a ↦ y.app (σ ⋙ Ψ) (Ψ.map a), fun m N σ a θ ↦ by
    refine (y.app_restrict (σ ⋙ Ψ) (Ψ.map a) θ).trans ?_
    exact congrArg (fun t ↦ y.app (restrict (σ ⋙ Ψ) θ) t ≫ Y.map (lastMap (σ ⋙ Ψ) θ))
      (Ψ.map_comp a (firstMap σ θ)).symm⟩

/-- Restriction of families along a functor of indices, from the restricted cobar construction to
the cobar construction of the restricted diagram. -/
def reindex (Ψ : I ⥤ J) (Y : J ⥤ SSet.{u}) : Ψ ⋙ obj Y ⟶ obj (Ψ ⋙ Y) where
  app _ := { app := fun _ ↦ ↾fun y ↦ Family.reindex Ψ y, naturality := fun _ _ _ ↦ rfl }
  naturality i i' b := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ a ↦ ?_
    change Family.app y (σ ⋙ Ψ) (Ψ.map b ≫ Ψ.map a) = Family.app y (σ ⋙ Ψ) (Ψ.map (b ≫ a))
    rw [Ψ.map_comp]

/-- Restriction of families carries constant families to constant families. -/
theorem whiskerLeft_unit_reindex (Ψ : I ⥤ J) (Y : J ⥤ SSet.{u}) :
    Functor.whiskerLeft Ψ (unit Y) ≫ reindex Ψ Y = unit (Ψ ⋙ Y) := by
  refine NatTrans.ext (funext fun i ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Family.ext' fun m σ a ↦ ?_)
  change CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm y ≫
      Y.map (Ψ.map a ≫ Ψ.map (σ.map _)) =
    CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm y ≫ Y.map (Ψ.map (a ≫ σ.map _))
  rw [Ψ.map_comp]

/-- Restriction of families is natural in the diagram. -/
theorem whiskerLeft_map_reindex (Ψ : I ⥤ J) (F : Y ⟶ Z) :
    Functor.whiskerLeft Ψ (map F) ≫ reindex Ψ Z =
      reindex Ψ Y ≫ map (Functor.whiskerLeft Ψ F) :=
  rfl

end InjectiveReplacement

end Canon
