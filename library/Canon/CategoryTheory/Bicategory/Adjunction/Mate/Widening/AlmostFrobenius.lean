import Canon.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Data.Fintype.Perm

namespace MateWidening.AlmostFrobenius

open CategoryTheory Bicategory

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The swap of `Bool`. -/
def swapPerm : Equiv.Perm Bool := Equiv.swap false true

/-- Conjugating by the swap in `Perm Bool` changes nothing. -/
theorem swap_conj (η : Equiv.Perm Bool) : swapPerm * η * swapPerm = η := by
  revert η; decide

/-- Conjugating by the swap in `Perm Bool` changes nothing (bracketed on the right). -/
theorem swap_conj' (η : Equiv.Perm Bool) : swapPerm * (η * swapPerm) = η := by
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

/-- The 1-morphism `false ⟶ true`. -/
def f : (⟨false⟩ : SwapPair) ⟶ ⟨true⟩ := SingleObj.star _

/-- The 1-morphism `true ⟶ false`. -/
def g : (⟨true⟩ : SwapPair) ⟶ ⟨false⟩ := SingleObj.star _

/-- `f ⊣ g`, with unit and counit `1`. -/
def adjFG : f ⊣ g where
  unit := (1 : Equiv.Perm Bool)
  counit := (1 : Equiv.Perm Bool)
  left_triangle := by show @Eq (Equiv.Perm Bool) _ _; decide
  right_triangle := by show @Eq (Equiv.Perm Bool) _ _; decide

/-- `g ⊣ f`, with unit and counit `1`. -/
def adjGF : g ⊣ f where
  unit := (1 : Equiv.Perm Bool)
  counit := (1 : Equiv.Perm Bool)
  left_triangle := by show @Eq (Equiv.Perm Bool) _ _; decide
  right_triangle := by show @Eq (Equiv.Perm Bool) _ _; decide

/-- Fact one: the 1-morphism `f : false ⟶ true` of `SwapPair` is almost Frobenius, with left and
right adjoint `g` and the identity of `false` as twist (an equivalence, by the unitors).
Catalogue: qt-def-almost-frobenius-functor. -/
theorem isAlmostFrobenius_f : IsAlmostFrobenius f :=
  ⟨g, g, adjGF, adjFG, Or.inl ⟨𝟙 _, ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩, ⟨(ρ_ g).symm⟩⟩⟩

/-- Fact two: `SwapPair` is not a strict bicategory, since its left unitor is the swap and not the
identity; the source's bicategory `Cat` is strict (`cat_strict`), so `SwapPair` is not `Cat`.
Catalogue: qt-def-almost-frobenius-functor. -/
theorem not_strict : ¬ Bicategory.Strict SwapPair := by
  intro h
  have e := congrArg Iso.hom (h.leftUnitor_eqToIso f)
  have e' : swapPerm = 1 := e
  exact absurd e' (by decide)

/-- The source's bicategory of functors, `Cat`, is strict.
Catalogue: qt-def-almost-frobenius-functor. -/
theorem cat_strict : Bicategory.Strict Cat.{0, 0} := inferInstance

/-- The two objects of `SwapPair` joined by `f` are distinct: `f` is no endomorphism.
Catalogue: qt-def-almost-frobenius-functor. -/
theorem source_ne_target : (⟨false⟩ : SwapPair) ≠ ⟨true⟩ := by
  intro h; cases h

end MateWidening.AlmostFrobenius
