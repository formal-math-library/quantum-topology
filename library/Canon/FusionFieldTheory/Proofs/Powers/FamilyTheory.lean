/-
Families of coherent transformations as transformations out of a product.
-/
import Canon.FusionFieldTheory.Proofs.Components.StrictHom
import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Families of theories

A family over `K` of homotopy coherent transformations `F ⟶ G` is one transformation out of the
product `F ⋙ tensorRight K`. This is natural in `G` and in `K`, and constant families are those
pulled back along the projection.

## Main definitions

* `FusionFieldTheory.familyTheory`: the transformation of a family.

## Main results

* `FusionFieldTheory.strictHom_familyTheory_comp`: restriction along a map of parameters.
* `FusionFieldTheory.strictHom_familyTheory_const`: constant families.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {F G G' : J ⥤ SSet.{0}} {K L : SSet.{0}}

/-- The transformation out of the product of a family of transformations. -/
def familyTheory (φ : K ⟶ coherentNat F G) : coherentNat (F ⋙ tensorRight K) G _⦋0⦌ :=
  (Bridge.coherentNatIso (F ⋙ tensorRight K) G).inv.app (op ⦋0⦌)
    (Canon.mapSpace.ofHom (Canon.mapSpace.homEquiv (φ ≫ (Bridge.coherentNatIso F G).hom)))

/-- Its natural map is the transpose of the family of natural maps. -/
theorem strictHom_familyTheory (φ : K ⟶ coherentNat F G) :
    strictHom (familyTheory φ) =
      Canon.mapSpace.homEquiv (φ ≫ (Bridge.coherentNatIso F G).hom) :=
  Canon.mapSpace.ofHom_injective ((ofHom_strictHom _).trans
    (Iso.inv_hom_id_app_apply (Bridge.coherentNatIso (F ⋙ tensorRight K) G) _ _))

/-- Restriction of parameters is restriction along the map of products. -/
theorem strictHom_familyTheory_comp (l : L ⟶ K) (φ : K ⟶ coherentNat F G) :
    strictHom (familyTheory (l ≫ φ)) =
      Functor.whiskerLeft F ((tensoringRight SSet.{0}).map l) ≫ strictHom (familyTheory φ) := by
  rw [strictHom_familyTheory, strictHom_familyTheory, Category.assoc,
    Canon.mapSpace.homEquiv_comp]

/-- The transformation of a family composed with a map of targets. -/
theorem strictHom_familyTheory_postcomp (β : G ⟶ G') (φ : K ⟶ coherentNat F G) :
    strictHom (familyTheory (φ ≫ coherentNat.postcomp F β)) =
      strictHom (familyTheory φ) ≫ Canon.InjectiveReplacement.map β := by
  rw [strictHom_familyTheory, strictHom_familyTheory, Category.assoc,
    Bridge.postcomp_coherentNatIso, ← Category.assoc]
  rfl

/-- A constant family is pulled back along the projection. -/
theorem strictHom_familyTheory_const (x : coherentNat F G _⦋0⦌) :
    strictHom (familyTheory (SSet.const x : K ⟶ _)) =
      Canon.mapSpace.proj F K ≫ strictHom x := by
  rw [strictHom_familyTheory, SSet.const_comp, ← ofHom_strictHom]
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  rfl

end FusionFieldTheory
