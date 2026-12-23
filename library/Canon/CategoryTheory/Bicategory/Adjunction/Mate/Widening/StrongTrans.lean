import Canon.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.Data.Fintype.Perm

namespace MateWidening.StrongTrans

open CategoryTheory Bicategory

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The swap of `Bool`. -/
def swapPerm : Equiv.Perm Bool := Equiv.swap false true

/-- Conjugating by the swap in `Perm Bool` changes nothing. -/
theorem swap_conj (η : Equiv.Perm Bool) : swapPerm * η * swapPerm = η := by
  revert η; decide

/-- The objects of `SwapPair`: two points, named by `Bool`. -/
structure SwapPair : Type where
  /-- The point. -/
  b : Bool

/-- The swap, as an invertible endomorphism of the one object of `SingleObj (Perm Bool)`. -/
def swapIso (x y : SingleObj (Equiv.Perm Bool)) : x ≅ y where
  hom := swapPerm
  inv := swapPerm
  hom_inv_id := by show swapPerm * swapPerm = 1; decide
  inv_hom_id := by show swapPerm * swapPerm = 1; decide

/-- One 1-morphism between any two objects, 2-morphisms `Perm Bool`, identity associators and the
swap as both unitors. -/
instance bicategory : Bicategory.{0, 0} SwapPair where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := swapIso _ _
  rightUnitor _ := swapIso _ _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact (swap_conj _).symm
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact (swap_conj _).symm
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- Fact one: the identity strong transformation of the identity pseudofunctor of `SwapPair`, a
`Pseudofunctor.StrongTrans` between pseudofunctors of a non-strict bicategory.
Catalogue: qt-def-quasinatural-transformation. -/
def idTrans : Pseudofunctor.StrongTrans (Pseudofunctor.id SwapPair) (Pseudofunctor.id SwapPair) :=
  Pseudofunctor.StrongTrans.id _

/-- The naturality 2-isomorphism of `idTrans` at the 1-morphism `false ⟶ true` exists, as the
declaration asks of every 1-morphism.
Catalogue: qt-def-quasinatural-transformation. -/
theorem idTrans_naturality_nonempty :
    Nonempty ((Pseudofunctor.id SwapPair).map (SingleObj.star _ : (⟨false⟩ : SwapPair) ⟶ ⟨true⟩)
      ≫ idTrans.app ⟨true⟩ ≅ idTrans.app ⟨false⟩ ≫
        (Pseudofunctor.id SwapPair).map (SingleObj.star _ : (⟨false⟩ : SwapPair) ⟶ ⟨true⟩)) :=
  ⟨idTrans.naturality _⟩

/-- Fact two: `SwapPair`, the source and target bicategory of `idTrans`, is not a strict
bicategory, since its left unitor is the swap and not the identity.
Catalogue: qt-def-quasinatural-transformation. -/
theorem not_strict : ¬ Bicategory.Strict SwapPair := by
  intro h
  have e := congrArg Iso.hom
    (h.leftUnitor_eqToIso (a := (⟨false⟩ : SwapPair)) (b := ⟨true⟩) (SingleObj.star _))
  have e' : swapPerm = 1 := e
  exact absurd e' (by decide)

end MateWidening.StrongTrans
