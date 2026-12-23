/-
Tests for unit objects of a tensor product with an associativity constraint.
-/
import Canon.CategoryTheory.Monoidal.UnitObject
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Logic.Equiv.Nat

/-!
# Tests for unit objects

* The unit of a monoidal category of Mathlib, with its unit constraint at the unit, is a unit
  object; for types with the product its object is a one-point type.
* A unit object is a left and a right unit up to isomorphism, and its object is determined up to
  isomorphism; the isomorphism `ι` may be replaced by any other one.
* Non-examples: among types, `Bool` (no isomorphism from the square) and `ℕ` (tensoring is not an
  equivalence); the two projections as tensor products (only one of the two functors is an
  equivalence); an associativity constraint that fails the pentagon axiom.
-/

namespace CategoryTheory.UnitObject

open MonoidalCategory
open scoped CategoryTheory.Prod

universe v u

section General

variable {C : Type u} [Category.{v} C] {tensor : C × C ⥤ C}
  {a : tensor.prod (𝟭 C) ⋙ tensor ≅ prod.associator C C C ⋙ (𝟭 C).prod tensor ⋙ tensor}

/-- Any isomorphism from `1 ⊗ 1` to `1` may serve as `ι`: replacing `ι` by another isomorphism
gives a unit object again. -/
def withIso (U : UnitObject tensor a) (ι' : tensor.obj (U.obj, U.obj) ≅ U.obj) :
    UnitObject tensor a :=
  { U with ι := ι' }

/-- Replacing `ι` keeps the object and installs the new isomorphism. -/
theorem withIso_obj_and_ι (U : UnitObject tensor a) (ι' : tensor.obj (U.obj, U.obj) ≅ U.obj) :
    (U.withIso ι').obj = U.obj ∧ (U.withIso ι').ι = ι' :=
  ⟨rfl, rfl⟩

/-- The unit object is a left unit up to isomorphism: `1 ⊗ X ≅ X` for every object `X`. -/
theorem nonempty_tensorLeft_iso (U : UnitObject tensor a) (X : C) :
    Nonempty (tensor.obj (U.obj, X) ≅ X) := by
  have := U.isEquivalence_tensorLeft
  let F := Prod.sectR U.obj C ⋙ tensor
  have e : F.obj (tensor.obj (U.obj, X)) ≅ F.obj X :=
    (a.app ((U.obj, U.obj), X)).symm ≪≫ tensor.mapIso (U.ι.prod (Iso.refl X))
  exact ⟨F.preimageIso e⟩

/-- The unit object is a right unit up to isomorphism: `X ⊗ 1 ≅ X` for every object `X`. -/
theorem nonempty_tensorRight_iso (U : UnitObject tensor a) (X : C) :
    Nonempty (tensor.obj (X, U.obj) ≅ X) := by
  have := U.isEquivalence_tensorRight
  let F := Prod.sectL C U.obj ⋙ tensor
  have e : F.obj (tensor.obj (X, U.obj)) ≅ F.obj X :=
    a.app ((X, U.obj), U.obj) ≪≫ tensor.mapIso ((Iso.refl X).prod U.ι)
  exact ⟨F.preimageIso e⟩

/-- Two unit objects for the same tensor product and associativity constraint have isomorphic
objects. -/
theorem nonempty_obj_iso (U V : UnitObject tensor a) : Nonempty (U.obj ≅ V.obj) := by
  obtain ⟨e₁⟩ := V.nonempty_tensorRight_iso U.obj
  obtain ⟨e₂⟩ := U.nonempty_tensorLeft_iso V.obj
  exact ⟨e₁.symm ≪≫ e₂⟩

end General

section Monoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The associativity constraint of a monoidal category of Mathlib, as a natural isomorphism of
functors on triples. -/
def assocIso : (MonoidalCategory.tensor C).prod (𝟭 C) ⋙ MonoidalCategory.tensor C ≅
    prod.associator C C C ⋙ (𝟭 C).prod (MonoidalCategory.tensor C) ⋙ MonoidalCategory.tensor C :=
  NatIso.ofComponents (fun X => α_ X.1.1 X.1.2 X.2) (by
    rintro ⟨⟨X₁, X₂⟩, X₃⟩ ⟨⟨Y₁, Y₂⟩, Y₃⟩ ⟨⟨f₁, f₂⟩, f₃⟩
    exact associator_naturality f₁ f₂ f₃)

/-- The unit of a monoidal category of Mathlib, with the unit constraint `1 ⊗ 1 ≅ 1`, is a unit
object for its tensor product and its associativity constraint. -/
def ofMonoidal : UnitObject (MonoidalCategory.tensor C) (assocIso C) where
  obj := 𝟙_ C
  ι := λ_ (𝟙_ C)
  pentagon W X Y Z := by
    have h := MonoidalCategory.pentagon W X Y Z
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  isEquivalence_tensorLeft :=
    Functor.isEquivalence_of_iso (NatIso.ofComponents (fun X => (λ_ X).symm) (by
      intro X Y f
      have h := leftUnitor_inv_naturality f
      rw [← id_tensorHom] at h
      exact h) : 𝟭 C ≅ Prod.sectR (𝟙_ C) C ⋙ MonoidalCategory.tensor C)
  isEquivalence_tensorRight :=
    Functor.isEquivalence_of_iso (NatIso.ofComponents (fun X => (ρ_ X).symm) (by
      intro X Y f
      have h := rightUnitor_inv_naturality f
      rw [← tensorHom_id] at h
      exact h) : 𝟭 C ≅ Prod.sectL C (𝟙_ C) ⋙ MonoidalCategory.tensor C)

/-- The unit object of a monoidal category of Mathlib consists of its unit and of the left unit
constraint at the unit, which is also the right unit constraint there. -/
theorem ofMonoidal_obj_and_ι :
    (ofMonoidal C).obj = 𝟙_ C ∧ (ofMonoidal C).ι = λ_ (𝟙_ C) ∧ (ofMonoidal C).ι = ρ_ (𝟙_ C) :=
  ⟨rfl, rfl, Iso.ext unitors_equal⟩

variable {C}

/-- In a monoidal category of Mathlib the object of every unit object is isomorphic to the
unit. -/
theorem nonempty_obj_iso_tensorUnit (U : UnitObject (MonoidalCategory.tensor C) (assocIso C)) :
    Nonempty (U.obj ≅ 𝟙_ C) :=
  nonempty_obj_iso U (ofMonoidal C)

end Monoidal

section Types

/-- For types with the product, the object of the unit object is a one-point type. -/
theorem ofMonoidal_types_obj : (ofMonoidal (Type u)).obj = PUnit :=
  rfl

/-- The type `Bool` is not the object of a unit object of types with the product: there is not
even a bijection from `Bool × Bool` to `Bool`. -/
theorem isEmpty_iso_bool (U : UnitObject (MonoidalCategory.tensor Type) (assocIso Type)) :
    IsEmpty (U.obj ≅ Bool) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := nonempty_obj_iso_tensorUnit U
  exact absurd ((e.symm ≪≫ e').toEquiv.injective (Subsingleton.elim (α := PUnit) _ _ :
    (e.symm ≪≫ e').toEquiv true = (e.symm ≪≫ e').toEquiv false)) (by decide)

/-- The type `ℕ` has an isomorphism from `ℕ ⊗ ℕ` to `ℕ`, but it is not the object of a unit
object of types with the product: the unit axiom fails for it. -/
theorem nat_iso_and_isEmpty_iso_nat :
    Nonempty ((MonoidalCategory.tensor Type).obj (ℕ, ℕ) ≅ ℕ) ∧
      ∀ U : UnitObject (MonoidalCategory.tensor Type) (assocIso Type), IsEmpty (U.obj ≅ ℕ) := by
  refine ⟨⟨Nat.pairEquiv.toIso⟩, fun U => ⟨fun e => ?_⟩⟩
  obtain ⟨e'⟩ := nonempty_obj_iso_tensorUnit U
  exact absurd ((e.symm ≪≫ e').toEquiv.injective (Subsingleton.elim (α := PUnit) _ _ :
    (e.symm ≪≫ e').toEquiv 0 = (e.symm ≪≫ e').toEquiv 1)) (by decide)

end Types

section Projection

variable (C : Type u) [Category.{v} C]

/-- For the bifunctor `(X, Y) ↦ Y`, both triple products are `((X, Y), Z) ↦ Z`. -/
def sndAssoc : (Prod.snd C C).prod (𝟭 C) ⋙ Prod.snd C C ≅
    prod.associator C C C ⋙ (𝟭 C).prod (Prod.snd C C) ⋙ Prod.snd C C :=
  Iso.refl _

/-- For the bifunctor `(X, Y) ↦ X`, both triple products are `((X, Y), Z) ↦ X`. -/
def fstAssoc : (Prod.fst C C).prod (𝟭 C) ⋙ Prod.fst C C ≅
    prod.associator C C C ⋙ (𝟭 C).prod (Prod.fst C C) ⋙ Prod.fst C C :=
  Iso.refl _

variable {C}

/-- For the bifunctor `(X, Y) ↦ Y`, tensoring on the right with an object is a constant functor,
so a unit object can only exist when any two parallel morphisms of `C` are equal. -/
theorem eq_of_unitObject_snd (U : UnitObject (Prod.snd C C) (sndAssoc C)) {X Y : C}
    (f g : X ⟶ Y) : f = g := by
  have := U.isEquivalence_tensorRight
  exact (Prod.sectL C U.obj ⋙ Prod.snd C C).map_injective rfl

/-- For the bifunctor `(X, Y) ↦ X`, tensoring on the left with an object is a constant functor,
so a unit object can only exist when any two parallel morphisms of `C` are equal. -/
theorem eq_of_unitObject_fst (U : UnitObject (Prod.fst C C) (fstAssoc C)) {X Y : C}
    (f g : X ⟶ Y) : f = g := by
  have := U.isEquivalence_tensorLeft
  exact (Prod.sectR U.obj C ⋙ Prod.fst C C).map_injective rfl

/-- The projection `(X, Y) ↦ Y` on the category of types has no unit object, although every
object `X` has an isomorphism from `X ⊗ X` to `X`, the pentagon axiom holds and tensoring on the
left with any object is the identity functor. -/
theorem isEmpty_unitObject_snd : IsEmpty (UnitObject (Prod.snd Type Type) (sndAssoc Type)) :=
  ⟨fun U => absurd (show true = false from congrArg (fun k : Bool ⟶ Bool => k true)
    (eq_of_unitObject_snd U (TypeCat.ofHom id) (TypeCat.ofHom not))) (by decide)⟩

/-- The projection `(X, Y) ↦ X` on the category of types has no unit object either: here it is
tensoring on the left that fails to be an equivalence. -/
theorem isEmpty_unitObject_fst : IsEmpty (UnitObject (Prod.fst Type Type) (fstAssoc Type)) :=
  ⟨fun U => absurd (show true = false from congrArg (fun k : Bool ⟶ Bool => k true)
    (eq_of_unitObject_fst U (TypeCat.ofHom id) (TypeCat.ofHom not))) (by decide)⟩

end Projection

section Scalar

variable (A : Type u) [CommGroup A]

/-- The multiplication of a commutative group `A`, as a bifunctor on the category with one object
whose morphisms are the elements of `A`. -/
def mulTensor : SingleObj A × SingleObj A ⥤ SingleObj A where
  obj _ := SingleObj.star A
  map f := ((show A from f.1) * (show A from f.2) : A)
  map_id _ := mul_one (1 : A)
  map_comp f g :=
    mul_mul_mul_comm (show A from g.1) (show A from f.1) (show A from g.2) (show A from f.2)

/-- The natural isomorphism between the two triple products whose only component is the element
`ε` of `A`. -/
def scalarAssoc (ε : A) : (mulTensor A).prod (𝟭 (SingleObj A)) ⋙ mulTensor A ≅
    prod.associator _ _ _ ⋙ (𝟭 (SingleObj A)).prod (mulTensor A) ⋙ mulTensor A :=
  NatIso.ofComponents
    (fun _ => ⟨(ε : A), (ε⁻¹ : A), inv_mul_cancel ε, mul_inv_cancel ε⟩)
    (by
      intro X Y f
      show ε * ((show A from f.1.1) * (show A from f.1.2) * (show A from f.2)) =
        (show A from f.1.1) * ((show A from f.1.2) * (show A from f.2)) * ε
      rw [mul_assoc, mul_comm])

/-- For the multiplication of a commutative group, with the associativity constraint given by an
element `ε`, the pentagon axiom says `ε ^ 3 = ε ^ 2`: there is a unit object exactly when
`ε = 1`. -/
theorem nonempty_scalarAssoc_iff (ε : A) :
    Nonempty (UnitObject (mulTensor A) (scalarAssoc A ε)) ↔ ε = 1 := by
  constructor
  · rintro ⟨U⟩
    have h : (((1 : A) * ε) * ε) * (ε * 1) = ε * ε := U.pentagon U.obj U.obj U.obj U.obj
    rw [mul_one, one_mul] at h
    exact mul_left_cancel (a := ε * ε) (by rw [mul_one]; exact h)
  · rintro rfl
    refine ⟨{ obj := SingleObj.star A
              ι := Iso.refl _
              pentagon := fun _ _ _ _ => ?_
              isEquivalence_tensorLeft := ?_
              isEquivalence_tensorRight := ?_ }⟩
    · show ((((1 : A) * 1) * 1) * (1 * 1) : A) = 1 * 1
      simp
    · exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun X => Iso.refl _) (by
        intro X Y f
        show (1 : A) * f = (1 * f) * 1
        simp) : 𝟭 (SingleObj A) ≅ Prod.sectR (SingleObj.star A) (SingleObj A) ⋙ mulTensor A)
    · exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun X => Iso.refl _) (by
        intro X Y f
        show (1 : A) * f = (f * 1) * 1
        simp) : 𝟭 (SingleObj A) ≅ Prod.sectL (SingleObj A) (SingleObj.star A) ⋙ mulTensor A)

/-- With the sign `-1` as associativity constraint on the units of the integers there is no unit
object: the pentagon axiom fails. -/
theorem isEmpty_unitObject_neg_one :
    IsEmpty (UnitObject (mulTensor ℤˣ) (scalarAssoc ℤˣ (-1))) :=
  not_nonempty_iff.1 fun h => absurd ((nonempty_scalarAssoc_iff ℤˣ (-1)).1 h) (by decide)

end Scalar

end CategoryTheory.UnitObject
