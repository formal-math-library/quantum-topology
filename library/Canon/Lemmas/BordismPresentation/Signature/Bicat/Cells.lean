/-
The cells of the bicategory of the cells with bounding manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Forget

/-!
# The cells of the bicategory with bounding manifolds

Forgetting the bounding manifolds is a strict homomorphism from the bicategory assembled from
operations to the oriented bordism bicategory, and the compositions glue the bounding manifolds.

## Main definitions

* `BordismPresentation.Signature.forget hO`: the bounding manifolds are forgotten.
* `BordismPresentation.Signature.bicategoryCells hO`: the cells with their bounding manifolds.
-/

open Set Function CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {O : Operations}

/-- The horizontal composite, as the composite of the two whiskerings, is the horizontal
composition of the operations. -/
theorem OperationLaws.vcomp_hcomp_idCell (hO : OperationLaws O) {A B C : Obj}
    {f f' : CSig.Hom A B} {g g' : CSig.Hom B C} (a : TwoClass f f') (b : TwoClass g g') :
    O.vcomp (O.hcomp a (O.idCell g)) (O.hcomp (O.idCell f') b) = O.hcomp a b := by
  rw [← hO.hcomp_vcomp, hO.vcomp_id, hO.id_vcomp]

/-- Forgetting the bounding manifolds, as a strict homomorphism to the oriented bordism
bicategory. -/
def forget (hO : OperationLaws O) : StrictPseudofunctor (SigCat hO) (Oriented.CobBicat 1) :=
  StrictPseudofunctor.mk'
    { obj := base
      map := baseHom
      map₂ := baseCell
      map₂_id := baseCell_id
      map₂_comp := baseCell_comp
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun f _ _ η => by simp
      map₂_whisker_right := fun η g => by simp
      map₂_left_unitor := fun f => by simp
      map₂_right_unitor := fun f => by simp
      map₂_associator := fun f g h => by simp }

/-- Forgetting the bounding manifolds, the bicategory of the operations has the cells of the
oriented bordism bicategory. -/
theorem cells (hO : OperationLaws O) :
    BordismB.BicategoryCells 1 (SigCat hO) base baseHom baseCell :=
  ⟨forget hO, rfl⟩

/-- The compositions of the bicategory of the operations glue the bounding manifolds. -/
def bicategoryCells (hO : OperationLaws O) :
    CSig.BicategoryCells (SigCat hO) (Equiv.refl SigBicat) (fun {_ _} => Equiv.refl _)
      (fun {_ _ _ _} => Equiv.refl _) (cells hO) where
  boundInl f g := O.boundInl f g
  boundInr f g := O.boundInr f g
  isGluing f g := O.isGluing_compData f g
  hom_id X := O.isProductOver_idData X.as
  hom₂_id f := O.hasZeroSignature_lift f f _
  isVComp η θ := O.isVComp η θ
  isHComp {a b c f f' g g'} η θ := by
    change TwoClass.IsHComp (h := (O.compData f g).toHom) (h' := (O.compData f' g').toHom)
      _ _ _ _ _ _ _ _ η θ ((η ▷ g) ≫ (f' ◁ θ))
    rw [show ((η ▷ g) ≫ (f' ◁ θ) : _ ⟶ _) = O.hcomp η θ from hO.vcomp_hcomp_idCell η θ]
    exact O.isHComp η θ
  associator f g h := O.hasZeroSignature_lift _ _ _
  leftUnitor f := O.hasZeroSignature_lift _ _ _
  rightUnitor f := O.hasZeroSignature_lift _ _ _

end BordismPresentation.Signature

end
