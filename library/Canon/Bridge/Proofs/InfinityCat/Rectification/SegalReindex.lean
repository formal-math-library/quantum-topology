/-
The relative nerves over the two forms of Segal's category.
-/
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.Rectification.Elements
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory

/-!
# Relative nerves over finite pointed sets

Segal's category and its lifted form have the same objects and morphisms, so a diagram on finite
pointed sets and its restriction to Segal's category have the same relative nerve.

## Main definitions

* `InfinityCat.Rectification.segalReindexIso`

## Main results

* `InfinityCat.Rectification.quasicategory_relativeNerve_finPtd`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

/-- Finite pointed sets as objects of Segal's category. -/
def FinPtd.toSegal : FinPtd.{u} ⥤ Canon.SegalGamma where
  obj X := Canon.SegalGamma.mk X.card
  map f := ⟨f⟩

namespace Rectification

variable (F : FinPtd.{u} ⥤ SSet.{u})

/-- The relative nerve of a diagram restricted to Segal's category. -/
def segalReindexIso :
    Canon.relativeNerve (FinPtd.ofSegal.{u} ⋙ F) ≅ Canon.relativeNerve F where
  hom :=
    { app := fun _ => ↾fun s =>
        { base := s.base ⋙ FinPtd.ofSegal
          fibre := s.fibre
          compat := s.compat }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun s =>
        { base := s.base ⋙ FinPtd.toSegal
          fibre := s.fibre
          compat := s.compat }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A diagram of quasicategories on finite pointed sets has a quasicategory as relative
nerve. -/
theorem quasicategory_relativeNerve_finPtd (hF : ∀ i, SSet.Quasicategory (F.obj i)) :
    SSet.Quasicategory (Canon.relativeNerve F) :=
  have := Canon.RelativeNerve.quasicategory_relativeNerve (FinPtd.ofSegal.{u} ⋙ F) fun _ => hF _
  SSet.quasicategory_of_rlp (p := (segalReindexIso F).inv) fun _ _ _ _ => inferInstance

end Rectification

end InfinityCat
