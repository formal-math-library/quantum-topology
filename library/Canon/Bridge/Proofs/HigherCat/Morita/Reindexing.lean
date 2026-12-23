import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Bridge.Proofs.InfinityCat.Rectification.Elements

/-!
# Relative nerves over the lifted category `Δⁿ`

A diagram on `Δⁿ` with lifted objects and its restriction along the lifting of the objects have
the same relative nerve over `N((Δⁿ)ᵒᵖ)`.

## Main definitions

* `HigherCat.Bridge.reindexIso`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat.Bridge

variable {n : ℕ} (G : (DeltaN.{u} n)ᵒᵖ ⥤ SSet.{u})

/-- The relative nerve of a diagram restricted along the lifting of the objects. -/
def reindexIso : Canon.relativeNerve ((DeltaN.lift.{u} n).op ⋙ G) ≅ Canon.relativeNerve G where
  hom :=
    { app := fun _ => ↾fun s =>
        { base := s.base ⋙ (DeltaN.lift.{u} n).op
          fibre := s.fibre
          compat := s.compat }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun s =>
        { base := s.base ⋙ (downFunctor.{u} n).op
          fibre := s.fibre
          compat := s.compat }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A map to the relative nerve over the base gives one to that of the restricted diagram, with
the same lifting properties. -/
theorem rlp_comp_reindexIso_inv {E : SSet.{u}} {ψ : E ⟶ Canon.relativeNerve G}
    (hψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (ψ ≫ (reindexIso G).inv) :=
  (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hψ

/-- The map to the restricted diagram lies over the same map to the base. -/
theorem comp_reindexIso_inv_diagramBase {E : SSet.{u}} (ψ : E ⟶ Canon.relativeNerve G) :
    (ψ ≫ (reindexIso G).inv) ≫ diagramBase ((DeltaN.lift.{u} n).op ⋙ G) =
      ψ ≫ Rectification.relativeNerveBase G :=
  rfl

end HigherCat.Bridge
