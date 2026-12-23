import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Semistrict monoidal 2-categories with one object are braided monoidal categories

A strict monoidal category `C` is a strict 2-category with one object, whose 1-morphisms are the
objects of `C` and whose composition is the tensor product.  On such a 2-category every tensor
product with the object is the identity 2-functor, so a semistrict monoidal structure consists of
its interchange 2-isomorphisms `g ⊗ f ≅ f ⊗ g` alone, and its axioms say that they are a braiding.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.exists_equiv_braidedCategory`: the semistrict
  monoidal structures on the 2-category with one object of `C` are the braidings of `C`.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe v u

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Strict (MonoidalSingleObj C)]

/-- In a strict monoidal category the braiding of an object with the unit object, on either side,
is an identity. -/
theorem exists_braiding_unit_eq [BraidedCategory C] (f : C) :
    (∃ h, (β_ (𝟙_ C) f).hom = eqToHom h) ∧ ∃ h, (β_ f (𝟙_ C)).hom = eqToHom h := by
  let s := MonoidalSingleObj.star C
  obtain ⟨h, hl⟩ : ∃ h, (λ_ f).hom = eqToHom h :=
    ⟨Strict.id_comp (a := s) (b := s) f, congrArg Iso.hom
      (Strict.leftUnitor_eqToIso (a := s) (b := s) f)⟩
  obtain ⟨h', hr⟩ : ∃ h, (ρ_ f).hom = eqToHom h :=
    ⟨Strict.comp_id (a := s) (b := s) f, congrArg Iso.hom
      (Strict.rightUnitor_eqToIso (a := s) (b := s) f)⟩
  constructor
  · exact ⟨h.trans h'.symm, by rw [← cancel_mono (ρ_ f).hom, braiding_rightUnitor, hl, hr,
      eqToHom_trans]⟩
  · exact ⟨h'.trans h.symm, by rw [← cancel_mono (λ_ f).hom, braiding_leftUnitor, hl, hr,
      eqToHom_trans]⟩

variable (C) in
/-- The semistrict monoidal structure on the 2-category with one object of a strict braided
monoidal category: the interchange is the braiding. -/
def ofBraided [BraidedCategory C] : SemistrictMonoidal (MonoidalSingleObj C) where
  tensorObj _ _ := .star C
  tensorUnit := .star C
  tensorLeft _ := 𝟭 C
  tensorRight _ := 𝟭 C
  tensorLeft_id _ _ := rfl
  tensorLeft_comp _ _ _ _ _ _ := rfl
  tensorLeft_whiskerLeft _ _ _ _ _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorLeft_whiskerRight _ _ _ _ _ _ _ _ :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorRight_id _ _ := rfl
  tensorRight_comp _ _ _ _ _ _ := rfl
  tensorRight_whiskerLeft _ _ _ _ _ _ _ _ :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorRight_whiskerRight _ _ _ _ _ _ _ _ :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  tensorObj_assoc _ _ _ := rfl
  tensorLeft_unit _ _ := HEq.rfl
  tensorRight_unit _ _ := HEq.rfl
  tensorLeft_tensorLeft _ _ _ _ := HEq.rfl
  tensorRight_tensorRight _ _ _ _ := HEq.rfl
  tensorLeft_tensorRight _ _ _ _ := HEq.rfl
  interchange f g := BraidedCategory.braiding (C := C) g f
  interchange_id_left _ _ _ g := (exists_braiding_unit_eq (C := C) g).2.choose_spec
  interchange_id_right f _ := (exists_braiding_unit_eq (C := C) f).1.choose_spec
  interchange_comp_left f f' g := (BraidedCategory.braiding_tensor_right_hom (C := C) g f f').trans
    ((congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) (Category.comp_id _).symm).trans (Category.id_comp _).symm)
  interchange_comp_right f g g' := (BraidedCategory.braiding_tensor_left_hom (C := C) g g' f).trans
    ((congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) (Category.comp_id _).symm).trans (Category.id_comp _).symm)
  interchange_naturality_left α g := BraidedCategory.braiding_naturality_right (C := C) g α
  interchange_naturality_right f _ _ α := BraidedCategory.braiding_naturality_left (C := C) α f
  interchange_tensorLeft _ _ _ _ _ _ _ := HEq.rfl
  interchange_tensorRight_tensorLeft _ _ _ _ _ _ _ := HEq.rfl
  interchange_tensorRight _ _ _ _ _ _ _ := HEq.rfl

/-- Every semistrict monoidal structure on the 2-category with one object of a strict monoidal
category is that of a braiding. -/
theorem exists_ofBraided_eq (M : SemistrictMonoidal (MonoidalSingleObj C)) :
    ∃ _ : BraidedCategory C, ofBraided C = M := by
  have hL : ∀ A X Y : MonoidalSingleObj C, M.tensorLeft A (X := X) (Y := Y) = 𝟭 C :=
    fun _ X Y => eq_of_heq (M.tensorLeft_unit X Y)
  have hR : ∀ A X Y : MonoidalSingleObj C, M.tensorRight A (X := X) (Y := Y) = 𝟭 C :=
    fun _ X Y => eq_of_heq (M.tensorRight_unit X Y)
  obtain ⟨_, _, L, R, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, φ, _, _, hl, hr, nl, nr⟩ := M
  obtain rfl : L = fun _ {_ _} => 𝟭 C := funext fun A => funext fun X => funext (hL A X)
  obtain rfl : R = fun _ {_ _} => 𝟭 C := funext fun A => funext fun X => funext (hR A X)
  let s := MonoidalSingleObj.star C
  let β (g f : C) : g ⊗ f ≅ f ⊗ g := φ (A := s) (A' := s) (X := s) (X' := s) f g
  have h₁ (g f f' : C) : (β g (f ⊗ f')).hom = (α_ g f f').inv ≫ (β g f).hom ▷ f' ≫
      (α_ f g f').hom ≫ f ◁ (β g f').hom ≫ (α_ f f' g).inv :=
    (hl (A := s) (A' := s) (A'' := s) (X := s) (X' := s) f f' g).trans
      ((Category.id_comp _).trans (congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) (Category.comp_id _)))
  have h₂ (g g' f : C) : (β (g ⊗ g') f).hom = (α_ g g' f).hom ≫ g ◁ (β g' f).hom ≫
      (α_ g f g').inv ≫ (β g f).hom ▷ g' ≫ (α_ f g g').hom :=
    (hr (A := s) (A' := s) (X := s) (X' := s) (X'' := s) f g g').trans
      ((Category.id_comp _).trans (congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) (Category.comp_id _)))
  exact ⟨{
    braiding := β
    braiding_naturality_right := fun g _ _ α => nl (A := s) (A' := s) (X := s) (X' := s) α g
    braiding_naturality_left := fun α f => nr (A := s) (A' := s) (X := s) (X' := s) f α
    hexagon_forward := fun f g h => by rw [h₁]; simp
    hexagon_reverse := fun f g h => by rw [h₂]; simp }, rfl⟩

/-- The semistrict monoidal structure determines the braiding. -/
theorem ofBraided_injective :
    Function.Injective fun b : BraidedCategory C => @ofBraided C _ _ _ b := by
  intro b b' h
  have hβ (M M' : SemistrictMonoidal (MonoidalSingleObj C)) (h : M = M')
      {A A' X X' : MonoidalSingleObj C} (f : A ⟶ A') (g : X ⟶ X') :
      HEq (M.interchange f g) (M'.interchange f g) := h ▸ HEq.rfl
  let s := MonoidalSingleObj.star C
  have hb : b.braiding = b'.braiding := funext fun g => funext fun f =>
    eq_of_heq (hβ _ _ h (A := s) (A' := s) (X := s) (X' := s) f g)
  obtain ⟨β⟩ := b
  obtain ⟨β'⟩ := b'
  obtain rfl : β = β' := hb
  rfl

variable (C) in
/-- **Semistrict monoidal 2-categories with one object are braided monoidal categories**: a
semistrict monoidal structure on the 2-category with one object of a strict monoidal category `C`
is the same as a braiding of `C`, and the interchange 2-isomorphism of `f` and `g` is the braiding
of `g` and `f`. -/
theorem exists_equiv_braidedCategory :
    ∃ e : SemistrictMonoidal (MonoidalSingleObj C) ≃ BraidedCategory C,
      ∀ (M : SemistrictMonoidal (MonoidalSingleObj C)) {A A' X X' : MonoidalSingleObj C}
        (f : A ⟶ A') (g : X ⟶ X'), HEq (M.interchange f g) ((e M).braiding g f) := by
  let e := Equiv.ofBijective _ ⟨ofBraided_injective (C := C), exists_ofBraided_eq⟩
  refine ⟨e.symm, fun M _ _ _ _ f g => ?_⟩
  obtain ⟨b, rfl⟩ := e.surjective M
  rw [e.symm_apply_apply]
  exact HEq.rfl

end CategoryTheory.Bicategory.SemistrictMonoidal
