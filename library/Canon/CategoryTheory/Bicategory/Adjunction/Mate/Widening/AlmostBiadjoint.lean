import Canon.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

namespace MateWidening.AlmostBiadjoint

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

/-- The trivial shift by `ℕ` on the hom-category `true ⟶ false`: every shift functor the
identity. -/
abbrev natShift : HasShift ((⟨true⟩ : SwapPair) ⟶ ⟨false⟩) ℕ :=
  hasShiftMk _ ℕ { F := fun _ => 𝟭 _, zero := Iso.refl _, add := fun _ _ => Iso.refl _ }

/-- The trivial shift by `ℤ` on the hom-category `true ⟶ false`. -/
abbrev intShift : HasShift ((⟨true⟩ : SwapPair) ⟶ ⟨false⟩) ℤ :=
  hasShiftMk _ ℤ { F := fun _ => 𝟭 _, zero := Iso.refl _, add := fun _ _ => Iso.refl _ }

/-- Fact one: for the shift `natShift` by the monoid `ℕ`, the 1-morphism `f : false ⟶ true` is
almost biadjoint; the proof takes `g` as left and right adjoint and the shift amount `1`.
Catalogue: qt-def-almost-biadjoint-1-morphisms. -/
theorem isAlmostBiadjoint_f_nat : @IsAlmostBiadjoint SwapPair _ ⟨false⟩ ⟨true⟩ ℕ _ natShift f :=
  ⟨g, g, adjGF, adjFG, 1, ⟨Iso.refl _⟩⟩

/-- Fact two: the grading monoid `ℕ` of `isAlmostBiadjoint_f_nat` is not a group, so it is not the
source's `ℤ`: the shift amount `1` has no negative.
Catalogue: qt-def-almost-biadjoint-1-morphisms. -/
theorem nat_not_group : ¬ ∃ m : ℕ, 1 + m = 0 := by
  rintro ⟨m, h⟩
  omega

/-- Fact two: at `natShift` every shifted 1-morphism `x⟨n⟩` is the
composite `x ≫ 𝟙` of `x` with the identity 1-morphism, up to a 2-isomorphism, whereas the source's
`x{t}` on `U*` is not a composite with a 1-morphism.
Catalogue: qt-def-almost-biadjoint-1-morphisms. -/
theorem shift_eq_comp_id (n : ℕ) (x : (⟨true⟩ : SwapPair) ⟶ ⟨false⟩) :
    Nonempty ((@shiftFunctor _ ℕ _ _ natShift n).obj x ≅ x ≫ 𝟙 _) :=
  ⟨(ρ_ x).symm⟩

/-- A comparison at `ℤ`, not the source's case: with the trivial shift `intShift` by `ℤ` on
`SwapPair`, `f` is almost
biadjoint; the proof takes the shift amount `0`.
Catalogue: qt-def-almost-biadjoint-1-morphisms. -/
theorem isAlmostBiadjoint_f_int : @IsAlmostBiadjoint SwapPair _ ⟨false⟩ ⟨true⟩ ℤ _ intShift f :=
  ⟨g, g, adjGF, adjFG, 0, ⟨Iso.refl _⟩⟩

end MateWidening.AlmostBiadjoint
