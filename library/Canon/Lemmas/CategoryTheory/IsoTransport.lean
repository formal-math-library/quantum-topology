/-
Structures carried along an isomorphism of categories: the monoidal structure, the braiding,
the right duals and a twist, with their values on the images of objects and morphisms.
-/
import Canon.Lemmas.CategoryTheory.EquivalenceOfChoice
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Structures carried along an isomorphism of categories

An equivalence `e : C ≌ D` is *strict* when its unit and its counit are identities of equal
objects; such an equivalence is an isomorphism of categories. A full and faithful functor that
is bijective on objects gives one (`CategoryTheory.Functor.isoEquivalence`).

Along a strict equivalence a monoidal structure of `C`, a braiding, right duals and an
automorphism of the identity functor are carried over to `D`, by the constructions of Mathlib
for equivalences. The carried structures are the images of the given ones: the tensor product
of the images of two objects is the image of their tensor product, and the tensor product of
morphisms, the associator, the unitors, the braiding, the coevaluation, the evaluation and
the twist of images are, as arrows, the images of those of `C`. Two morphisms between objects
that are equal but not by definition are compared as arrows.

## Main definitions

* `CategoryTheory.Equivalence.IsStrict`: the unit and the counit are identities of equal
  objects.
* `CategoryTheory.Functor.isoEquivalence`: the strict equivalence of a full and faithful functor
  that is bijective on objects.
* `CategoryTheory.Equivalence.transportInverseMonoidal`, `transportBraided`,
  `transportRightRigid`, `transportTwist`: the inverse is monoidal for Mathlib's
  `Monoidal.transport`; the braiding, the right duals and the twist carried over.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Conjugating a morphism by identities of equal objects does not change it as an arrow. -/
theorem Arrow.mk_eqToHom_comp_comp_eqToHom {X Y X' Y' : C} (f : X ⟶ Y) (h : X' = X)
    (h' : Y = Y') : Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h
  subst h'
  simp

/-- The image under a functor of a conjugate of a morphism by identities of equal objects is
the image of the morphism, as an arrow. -/
theorem Arrow.mk_map_eqToHom_comp_comp_eqToHom (F : C ⥤ D) {A B A' B' : C} (f : A ⟶ B)
    (h : A' = A) (h' : B = B') :
    Arrow.mk (F.map (eqToHom h ≫ f ≫ eqToHom h')) = Arrow.mk (F.map f) := by
  subst h
  subst h'
  simp

/-- The image under a functor of a morphism preceded by an identity of equal objects, followed
by an identity of equal objects, is the image of the morphism, as an arrow. -/
theorem Arrow.mk_map_eqToHom_comp_eqToHom (F : C ⥤ D) {A B A' : C} {Y : D} (f : A ⟶ B)
    (h : A' = A) (h' : F.obj B = Y) :
    Arrow.mk (F.map (eqToHom h ≫ f) ≫ eqToHom h') = Arrow.mk (F.map f) := by
  subst h
  subst h'
  simp

namespace Equivalence

/-- The equivalence `e` is strict: its unit and its counit are identities of equal objects, so
that its two functors are inverse to each other on objects and on morphisms. -/
structure IsStrict (e : C ≌ D) : Prop where
  inverse_obj_obj (A : C) : e.inverse.obj (e.functor.obj A) = A
  obj_inverse_obj (Y : D) : e.functor.obj (e.inverse.obj Y) = Y
  unit_app (A : C) : e.unit.app A = eqToHom (inverse_obj_obj A).symm
  counit_app (Y : D) : e.counit.app Y = eqToHom (obj_inverse_obj Y)

variable {e : C ≌ D} (he : e.IsStrict)

include he

namespace IsStrict

/-- The inverse of the unit of a strict equivalence is an identity of equal objects. -/
theorem unitInv_app (A : C) : e.unitInv.app A = eqToHom (he.inverse_obj_obj A) := by
  have h : e.unit.app A ≫ e.unitInv.app A = 𝟙 A := e.unitIso.hom_inv_id_app A
  have h2 : e.unit.app A ≫ eqToHom (he.inverse_obj_obj A) = 𝟙 A := by
    rw [he.unit_app]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  exact (cancel_epi (e.unit.app A)).1 (h.trans h2.symm)

/-- The inverse of the counit of the adjunction of a strict equivalence is an identity of equal
objects. -/
theorem inv_unitInv_app (A : C) :
    CategoryTheory.inv (e.unitInv.app A) = eqToHom (he.inverse_obj_obj A).symm := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [he.unitInv_app]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- The inverse functor of a strict equivalence, on the image of a morphism. -/
theorem inverse_map_map {A B : C} (f : A ⟶ B) :
    e.inverse.map (e.functor.map f) =
      eqToHom (he.inverse_obj_obj A) ≫ f ≫ eqToHom (he.inverse_obj_obj B).symm := by
  have h : f ≫ eqToHom (he.inverse_obj_obj B).symm =
      eqToHom (he.inverse_obj_obj A).symm ≫ e.inverse.map (e.functor.map f) :=
    (congrArg (f ≫ ·) (he.unit_app B).symm).trans
      ((e.unit.naturality f).trans (congrArg (· ≫ e.inverse.map (e.functor.map f))
        (he.unit_app A)))
  rw [h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The functor of a strict equivalence, on the image of a morphism under the inverse. -/
theorem map_inverse_map {X Y : D} (g : X ⟶ Y) :
    e.functor.map (e.inverse.map g) =
      eqToHom (he.obj_inverse_obj X) ≫ g ≫ eqToHom (he.obj_inverse_obj Y).symm := by
  have h : e.functor.map (e.inverse.map g) ≫ eqToHom (he.obj_inverse_obj Y) =
      eqToHom (he.obj_inverse_obj X) ≫ g :=
    (congrArg (e.functor.map (e.inverse.map g) ≫ ·) (he.counit_app Y).symm).trans
      ((e.counit.naturality g).trans (congrArg (· ≫ g) (he.counit_app X)))
  rw [← Category.assoc, ← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A morphism of the target of a strict equivalence is, as an arrow, the image of its image
under the inverse. -/
theorem arrow_map_inverse_map {X Y : D} (g : X ⟶ Y) :
    Arrow.mk (e.functor.map (e.inverse.map g)) = Arrow.mk g := by
  rw [he.map_inverse_map]
  exact Arrow.mk_eqToHom_comp_comp_eqToHom _ _ _

/-- The inverse of a strict equivalence sends the image of a morphism to that morphism, as an
arrow. -/
theorem arrow_inverse_map_map {A B : C} (f : A ⟶ B) :
    Arrow.mk (e.inverse.map (e.functor.map f)) = Arrow.mk f := by
  rw [he.inverse_map_map]
  exact Arrow.mk_eqToHom_comp_comp_eqToHom _ _ _

end IsStrict

/-! ### The monoidal structure -/

section Monoidal

variable [MonoidalCategory C]

omit he in
/-- The tensor product of two objects, for the monoidal structure carried over along an
equivalence. -/
theorem transport_tensorObj (e : C ≌ D) (X Y : D) :
    letI := Monoidal.transport e
    X ⊗ Y = e.functor.obj (e.inverse.obj X ⊗ e.inverse.obj Y) :=
  rfl

omit he in
/-- The unit object of the monoidal structure carried over along an equivalence. -/
theorem transport_tensorUnit (e : C ≌ D) :
    letI := Monoidal.transport e
    𝟙_ D = e.functor.obj (𝟙_ C) :=
  rfl

omit he in
/-- The tensor product of two morphisms, for the monoidal structure carried over along an
equivalence. -/
theorem transport_tensorHom (e : C ≌ D) {X Y X' Y' : D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    letI := Monoidal.transport e
    f ⊗ₘ g = e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map g) :=
  rfl

omit he in
/-- The images of the tensor products of two pairs of equal arrows are equal arrows. -/
theorem arrow_map_tensorHom_congr (F : C ⥤ D) {A B A' B' A₁ B₁ A₁' B₁' : C} {f : A ⟶ B}
    {g : A' ⟶ B'} {f₁ : A₁ ⟶ B₁} {g₁ : A₁' ⟶ B₁'} (hf : Arrow.mk f = Arrow.mk f₁)
    (hg : Arrow.mk g = Arrow.mk g₁) :
    Arrow.mk (F.map (f ⊗ₘ g)) = Arrow.mk (F.map (f₁ ⊗ₘ g₁)) := by
  obtain rfl : A = A₁ := congrArg Comma.left hf
  obtain rfl : B = B₁ := congrArg Comma.right hf
  obtain rfl : A' = A₁' := congrArg Comma.left hg
  obtain rfl : B' = B₁' := congrArg Comma.right hg
  rw [(Arrow.mk_inj _ _).1 hf, (Arrow.mk_inj _ _).1 hg]

namespace IsStrict

/-- For the monoidal structure carried over along a strict equivalence, the tensor product of
the images of two objects is the image of their tensor product. -/
theorem transport_tensorObj_obj (A B : C) :
    letI := Monoidal.transport e
    e.functor.obj A ⊗ e.functor.obj B = e.functor.obj (A ⊗ B) := by
  show e.functor.obj (e.inverse.obj (e.functor.obj A) ⊗ e.inverse.obj (e.functor.obj B)) = _
  rw [he.inverse_obj_obj, he.inverse_obj_obj]

/-- For the monoidal structure carried over along a strict equivalence, the tensor product of
the images of two morphisms is the image of their tensor product, as an arrow. -/
theorem arrow_transport_tensorHom_map {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') :
    letI := Monoidal.transport e
    Arrow.mk (e.functor.map f ⊗ₘ e.functor.map g) = Arrow.mk (e.functor.map (f ⊗ₘ g)) :=
  arrow_map_tensorHom_congr e.functor (he.arrow_inverse_map_map f) (he.arrow_inverse_map_map g)

/-- The associator of the monoidal structure carried over along a strict equivalence is the
image of the associator of the images of the three objects under the inverse, as an arrow. -/
theorem arrow_transport_associator (X Y Z : D) :
    letI := Monoidal.transport e
    Arrow.mk (α_ X Y Z).hom =
      Arrow.mk (e.functor.map (α_ (e.inverse.obj X) (e.inverse.obj Y) (e.inverse.obj Z)).hom) := by
  let _ := Monoidal.transport e
  have h : (α_ X Y Z).hom = e.functor.map (eqToHom (he.inverse_obj_obj _) ▷ _ ≫
      (α_ (e.inverse.obj X) (e.inverse.obj Y) (e.inverse.obj Z)).hom ≫
      _ ◁ eqToHom (he.inverse_obj_obj _).symm) := by
    show e.functor.map (e.unitInv.app _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ e.unit.app _) = _
    rw [he.unitInv_app, he.unit_app]
  rw [h, eqToHom_whiskerRight, whiskerLeft_eqToHom]
  exact Arrow.mk_map_eqToHom_comp_comp_eqToHom _ _ _ _

/-- The associator of the images of three objects, for the monoidal structure carried over
along a strict equivalence, is the image of their associator, as an arrow. -/
theorem arrow_transport_associator_obj (A B E : C) :
    letI := Monoidal.transport e
    Arrow.mk (α_ (e.functor.obj A) (e.functor.obj B) (e.functor.obj E)).hom =
      Arrow.mk (e.functor.map (α_ A B E).hom) := by
  have key : ∀ A' B' E' : C, A' = A → B' = B → E' = E →
      Arrow.mk (e.functor.map (α_ A' B' E').hom) = Arrow.mk (e.functor.map (α_ A B E).hom) := by
    rintro _ _ _ rfl rfl rfl
    rfl
  exact (he.arrow_transport_associator _ _ _).trans
    (key _ _ _ (he.inverse_obj_obj A) (he.inverse_obj_obj B) (he.inverse_obj_obj E))

/-- The left unitor of the monoidal structure carried over along a strict equivalence is the
image of the left unitor of the image of the object under the inverse, as an arrow. -/
theorem arrow_transport_leftUnitor (X : D) :
    letI := Monoidal.transport e
    Arrow.mk (λ_ X).hom = Arrow.mk (e.functor.map (λ_ (e.inverse.obj X)).hom) := by
  let _ := Monoidal.transport e
  have h : (λ_ X).hom = e.functor.map (eqToHom (he.inverse_obj_obj _) ▷ _ ≫
      (λ_ (e.inverse.obj X)).hom) ≫ eqToHom (he.obj_inverse_obj X) := by
    show e.functor.map (e.unitInv.app _ ▷ _ ≫ (λ_ _).hom) ≫ e.counit.app X = _
    rw [he.unitInv_app, he.counit_app]
  rw [h, eqToHom_whiskerRight]
  exact Arrow.mk_map_eqToHom_comp_eqToHom _ _ _ _

/-- The left unitor of the image of an object, for the monoidal structure carried over along a
strict equivalence, is the image of its left unitor, as an arrow. -/
theorem arrow_transport_leftUnitor_obj (A : C) :
    letI := Monoidal.transport e
    Arrow.mk (λ_ (e.functor.obj A)).hom = Arrow.mk (e.functor.map (λ_ A).hom) := by
  have key : ∀ A' : C, A' = A →
      Arrow.mk (e.functor.map (λ_ A').hom) = Arrow.mk (e.functor.map (λ_ A).hom) := by
    rintro _ rfl
    rfl
  exact (he.arrow_transport_leftUnitor _).trans (key _ (he.inverse_obj_obj A))

/-- The right unitor of the monoidal structure carried over along a strict equivalence is the
image of the right unitor of the image of the object under the inverse, as an arrow. -/
theorem arrow_transport_rightUnitor (X : D) :
    letI := Monoidal.transport e
    Arrow.mk (ρ_ X).hom = Arrow.mk (e.functor.map (ρ_ (e.inverse.obj X)).hom) := by
  let _ := Monoidal.transport e
  have h : (ρ_ X).hom = e.functor.map (_ ◁ eqToHom (he.inverse_obj_obj _) ≫
      (ρ_ (e.inverse.obj X)).hom) ≫ eqToHom (he.obj_inverse_obj X) := by
    show e.functor.map (_ ◁ e.unitInv.app _ ≫ (ρ_ _).hom) ≫ e.counit.app X = _
    rw [he.unitInv_app, he.counit_app]
  rw [h, whiskerLeft_eqToHom]
  exact Arrow.mk_map_eqToHom_comp_eqToHom _ _ _ _

/-- The right unitor of the image of an object, for the monoidal structure carried over along
a strict equivalence, is the image of its right unitor, as an arrow. -/
theorem arrow_transport_rightUnitor_obj (A : C) :
    letI := Monoidal.transport e
    Arrow.mk (ρ_ (e.functor.obj A)).hom = Arrow.mk (e.functor.map (ρ_ A).hom) := by
  have key : ∀ A' : C, A' = A →
      Arrow.mk (e.functor.map (ρ_ A').hom) = Arrow.mk (e.functor.map (ρ_ A).hom) := by
    rintro _ rfl
    rfl
  exact (he.arrow_transport_rightUnitor _).trans (key _ (he.inverse_obj_obj A))

end IsStrict

omit he in
/-- The inverse of an equivalence is a monoidal functor for the monoidal structure carried over
along the equivalence. -/
@[reducible] noncomputable def transportInverseMonoidal (e : C ≌ D) :
    letI := Monoidal.transport e
    e.inverse.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported e).inverse.Monoidal

namespace IsStrict

/-- The tensorator of the inverse of a strict equivalence is an identity of equal objects. -/
theorem transportInverseMonoidal_μ (X Y : D) :
    letI := Monoidal.transport e
    letI := transportInverseMonoidal e
    Functor.LaxMonoidal.μ e.inverse X Y = eqToHom (he.inverse_obj_obj _).symm := by
  let _ := Monoidal.transport e
  let _ := transportInverseMonoidal e
  show e.unit.app _ = _
  rw [he.unit_app]

/-- The inverse of the tensorator of the inverse of a strict equivalence is an identity of
equal objects. -/
theorem transportInverseMonoidal_δ (X Y : D) :
    letI := Monoidal.transport e
    letI := transportInverseMonoidal e
    Functor.OplaxMonoidal.δ e.inverse X Y = eqToHom (he.inverse_obj_obj _) := by
  let _ := Monoidal.transport e
  let _ := transportInverseMonoidal e
  show e.unitInv.app _ = _
  rw [he.unitInv_app]

/-- The unit morphism of the inverse of a strict equivalence is an identity of equal
objects. -/
theorem transportInverseMonoidal_ε :
    letI := Monoidal.transport e
    letI := transportInverseMonoidal e
    Functor.LaxMonoidal.ε e.inverse = eqToHom (he.inverse_obj_obj _).symm := by
  let _ := Monoidal.transport e
  let _ := transportInverseMonoidal e
  show e.unit.app _ = _
  rw [he.unit_app]

/-- The inverse of the unit morphism of the inverse of a strict equivalence is an identity of
equal objects. -/
theorem transportInverseMonoidal_η :
    letI := Monoidal.transport e
    letI := transportInverseMonoidal e
    Functor.OplaxMonoidal.η e.inverse = eqToHom (he.inverse_obj_obj _) := by
  let _ := Monoidal.transport e
  let _ := transportInverseMonoidal e
  show e.unitInv.app _ = _
  rw [he.unitInv_app]

end IsStrict

end Monoidal

/-! ### The braiding -/

section Braided

variable [MonoidalCategory C] [BraidedCategory C]

omit he in
/-- The braiding carried over along an equivalence, for the monoidal structure carried over. -/
@[reducible] noncomputable def transportBraided (e : C ≌ D) :
    @BraidedCategory D _ (Monoidal.transport e) :=
  letI := Monoidal.transport e
  letI := transportInverseMonoidal e
  BraidedCategory.ofFullyFaithful e.inverse

omit he in
/-- The inverse of an equivalence sends the braiding carried over to the braiding, between the
structure morphisms of the inverse. -/
theorem inverse_map_transport_braiding (e : C ≌ D) (X Y : D) :
    letI := Monoidal.transport e
    letI := transportInverseMonoidal e
    letI := transportBraided e
    e.inverse.map (β_ X Y).hom = Functor.OplaxMonoidal.δ e.inverse X Y ≫
      (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫ Functor.LaxMonoidal.μ e.inverse Y X := by
  let _ := Monoidal.transport e
  let _ := transportInverseMonoidal e
  let _ := transportBraided e
  show e.inverse.map (e.inverse.preimage _) = _
  rw [Functor.map_preimage]
  rfl

omit he in
/-- The inverse of an equivalence is a braided functor for the structures carried over. -/
@[reducible] noncomputable def transportInverseBraided (e : C ≌ D) :
    letI := Monoidal.transport e
    letI := transportBraided e
    e.inverse.Braided :=
  letI := Monoidal.transport e
  letI := transportBraided e
  { transportInverseMonoidal e with
    braided := fun X Y => by
      rw [inverse_map_transport_braiding]
      exact Functor.Monoidal.μ_δ_assoc _ _ _ _ }

namespace IsStrict

/-- The braiding carried over along a strict equivalence is the image of the braiding of the
images of the two objects under the inverse, as an arrow. -/
theorem arrow_transport_braiding (X Y : D) :
    letI := Monoidal.transport e
    letI := transportBraided e
    Arrow.mk (β_ X Y).hom =
      Arrow.mk (e.functor.map (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom) := by
  let _ := Monoidal.transport e
  let _ := transportInverseMonoidal e
  let _ := transportBraided e
  have h : e.inverse.map (β_ X Y).hom = eqToHom (he.inverse_obj_obj _) ≫
      (β_ (e.inverse.obj X) (e.inverse.obj Y)).hom ≫ eqToHom (he.inverse_obj_obj _).symm := by
    rw [inverse_map_transport_braiding, he.transportInverseMonoidal_μ,
      he.transportInverseMonoidal_δ]
  rw [← he.arrow_map_inverse_map (β_ X Y).hom, h]
  exact Arrow.mk_map_eqToHom_comp_comp_eqToHom _ _ _ _

/-- The braiding of the images of two objects, carried over along a strict equivalence, is the
image of their braiding, as an arrow. -/
theorem arrow_transport_braiding_obj (A B : C) :
    letI := Monoidal.transport e
    letI := transportBraided e
    Arrow.mk (β_ (e.functor.obj A) (e.functor.obj B)).hom =
      Arrow.mk (e.functor.map (β_ A B).hom) := by
  have key : ∀ A' B' : C, A' = A → B' = B →
      Arrow.mk (e.functor.map (β_ A' B').hom) = Arrow.mk (e.functor.map (β_ A B).hom) := by
    rintro _ _ rfl rfl
    rfl
  exact (he.arrow_transport_braiding _ _).trans
    (key _ _ (he.inverse_obj_obj A) (he.inverse_obj_obj B))

end IsStrict

end Braided

/-! ### Right duals -/

section Rigid

variable [MonoidalCategory C] [RightRigidCategory C]

omit he in
/-- The right duals carried over along an equivalence, for the monoidal structure carried
over. -/
@[reducible] noncomputable def transportRightRigid (e : C ≌ D) :
    @RightRigidCategory D _ (Monoidal.transport e) :=
  letI := Monoidal.transport e
  letI := transportInverseMonoidal e
  rightRigidCategoryOfEquivalence (F := e.inverse) e.symm.toAdjunction

omit he in
/-- The right dual of an object, for the duals carried over along an equivalence. -/
theorem transport_rightDual (e : C ≌ D) (X : D) :
    letI := Monoidal.transport e
    letI := transportRightRigid e
    Xᘁ = e.functor.obj (e.inverse.obj X)ᘁ :=
  rfl

namespace IsStrict

/-- The right dual of the image of an object, carried over along a strict equivalence, is the
image of its right dual. -/
theorem transport_rightDual_obj (A : C) :
    letI := Monoidal.transport e
    letI := transportRightRigid e
    (e.functor.obj A)ᘁ = e.functor.obj Aᘁ := by
  show e.functor.obj (e.inverse.obj (e.functor.obj A))ᘁ = e.functor.obj Aᘁ
  rw [he.inverse_obj_obj]

/-- The coevaluation carried over along a strict equivalence is the image of the coevaluation
of the image of the object under the inverse, as an arrow. -/
theorem arrow_transport_coevaluation (X : D) :
    letI := Monoidal.transport e
    letI := transportRightRigid e
    Arrow.mk (η_ X Xᘁ) = Arrow.mk (e.functor.map (η_ (e.inverse.obj X) (e.inverse.obj X)ᘁ)) := by
  let _ := Monoidal.transport e
  let _ := transportInverseMonoidal e
  let _ := transportRightRigid e
  have h : e.inverse.map (η_ X Xᘁ) = Functor.OplaxMonoidal.η e.inverse ≫
      (η_ (e.inverse.obj X) (e.inverse.obj X)ᘁ ≫
        _ ◁ CategoryTheory.inv (e.unitInv.app _)) ≫ Functor.LaxMonoidal.μ e.inverse X Xᘁ := by
    show e.inverse.map (e.inverse.preimage _) = _
    rw [Functor.map_preimage]
    rfl
  have h2 : e.inverse.map (η_ X Xᘁ) = eqToHom (he.inverse_obj_obj _) ≫
      η_ (e.inverse.obj X) (e.inverse.obj X)ᘁ ≫
      eqToHom (by rw [transport_tensorObj, transport_rightDual, he.inverse_obj_obj,
        he.inverse_obj_obj]) := by
    rw [h, he.transportInverseMonoidal_μ, he.transportInverseMonoidal_η, he.inv_unitInv_app,
      whiskerLeft_eqToHom]
    simp only [Category.assoc, eqToHom_trans]
  rw [← he.arrow_map_inverse_map (η_ X Xᘁ), h2]
  exact Arrow.mk_map_eqToHom_comp_comp_eqToHom _ _ _ _

/-- The coevaluation of the image of an object, carried over along a strict equivalence, is the
image of its coevaluation, as an arrow. -/
theorem arrow_transport_coevaluation_obj (A : C) :
    letI := Monoidal.transport e
    letI := transportRightRigid e
    Arrow.mk (η_ (e.functor.obj A) (e.functor.obj A)ᘁ) = Arrow.mk (e.functor.map (η_ A Aᘁ)) := by
  have key : ∀ A' : C, A' = A →
      Arrow.mk (e.functor.map (η_ A' A'ᘁ)) = Arrow.mk (e.functor.map (η_ A Aᘁ)) := by
    rintro _ rfl
    rfl
  exact (he.arrow_transport_coevaluation _).trans (key _ (he.inverse_obj_obj A))

/-- The evaluation carried over along a strict equivalence is the image of the evaluation of
the image of the object under the inverse, as an arrow. -/
theorem arrow_transport_evaluation (X : D) :
    letI := Monoidal.transport e
    letI := transportRightRigid e
    Arrow.mk (ε_ X Xᘁ) = Arrow.mk (e.functor.map (ε_ (e.inverse.obj X) (e.inverse.obj X)ᘁ)) := by
  let _ := Monoidal.transport e
  let _ := transportInverseMonoidal e
  let _ := transportRightRigid e
  have h : e.inverse.map (ε_ X Xᘁ) = Functor.OplaxMonoidal.δ e.inverse Xᘁ X ≫
      (e.unitInv.app _ ▷ _ ≫ ε_ (e.inverse.obj X) (e.inverse.obj X)ᘁ) ≫
        Functor.LaxMonoidal.ε e.inverse := by
    show e.inverse.map (e.inverse.preimage _) = _
    rw [Functor.map_preimage]
    rfl
  have h2 : e.inverse.map (ε_ X Xᘁ) = eqToHom (by rw [transport_tensorObj, transport_rightDual,
      he.inverse_obj_obj, he.inverse_obj_obj]) ≫ ε_ (e.inverse.obj X) (e.inverse.obj X)ᘁ ≫
      eqToHom (he.inverse_obj_obj _).symm := by
    rw [h, he.transportInverseMonoidal_δ, he.transportInverseMonoidal_ε, he.unitInv_app,
      eqToHom_whiskerRight]
    simp only [Category.assoc, eqToHom_trans_assoc]
  rw [← he.arrow_map_inverse_map (ε_ X Xᘁ), h2]
  exact Arrow.mk_map_eqToHom_comp_comp_eqToHom _ _ _ _

/-- The evaluation of the image of an object, carried over along a strict equivalence, is the
image of its evaluation, as an arrow. -/
theorem arrow_transport_evaluation_obj (A : C) :
    letI := Monoidal.transport e
    letI := transportRightRigid e
    Arrow.mk (ε_ (e.functor.obj A) (e.functor.obj A)ᘁ) = Arrow.mk (e.functor.map (ε_ A Aᘁ)) := by
  have key : ∀ A' : C, A' = A →
      Arrow.mk (e.functor.map (ε_ A' A'ᘁ)) = Arrow.mk (e.functor.map (ε_ A Aᘁ)) := by
    rintro _ rfl
    rfl
  exact (he.arrow_transport_evaluation _).trans (key _ (he.inverse_obj_obj A))

end IsStrict

end Rigid

/-! ### Automorphisms of the identity functor -/

section Twist

omit he in
/-- The automorphism of the identity functor of `D` carried over along an equivalence from an
automorphism `θ` of the identity functor of `C`: its component at `Y` is the image of the
component of `θ` at the image of `Y` under the inverse, between the counit and its inverse. -/
noncomputable def transportTwist (e : C ≌ D) (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 D ≅ 𝟭 D :=
  e.counitIso.symm ≪≫ Functor.isoWhiskerLeft e.inverse (Functor.isoWhiskerRight θ e.functor) ≪≫
    e.counitIso

omit he in
/-- The component of the automorphism carried over along an equivalence. -/
theorem transportTwist_hom_app (e : C ≌ D) (θ : 𝟭 C ≅ 𝟭 C) (Y : D) :
    (transportTwist e θ).hom.app Y =
      e.counitInv.app Y ≫ e.functor.map (θ.hom.app (e.inverse.obj Y)) ≫ e.counit.app Y :=
  rfl

namespace IsStrict

/-- The automorphism carried over along a strict equivalence is, at every object, the image of
the given one at the image of the object under the inverse, as an arrow. -/
theorem arrow_transportTwist (θ : 𝟭 C ≅ 𝟭 C) (Y : D) :
    Arrow.mk ((transportTwist e θ).hom.app Y) =
      Arrow.mk (e.functor.map (θ.hom.app (e.inverse.obj Y))) := by
  have h : e.counitInv.app Y = eqToHom (he.obj_inverse_obj Y).symm := by
    have h1 : e.counitInv.app Y ≫ e.counit.app Y = 𝟙 Y := e.counitIso.inv_hom_id_app Y
    have h2 : eqToHom (he.obj_inverse_obj Y).symm ≫ e.counit.app Y = 𝟙 Y := by
      rw [he.counit_app]
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    exact (cancel_mono (e.counit.app Y)).1 (h1.trans h2.symm)
  rw [transportTwist_hom_app, h, he.counit_app]
  exact Arrow.mk_eqToHom_comp_comp_eqToHom _ _ _

/-- The automorphism carried over along a strict equivalence is, at the image of an object,
the image of the given one at that object, as an arrow. -/
theorem arrow_transportTwist_obj (θ : 𝟭 C ≅ 𝟭 C) (A : C) :
    Arrow.mk ((transportTwist e θ).hom.app (e.functor.obj A)) =
      Arrow.mk (e.functor.map (θ.hom.app A)) := by
  have key : ∀ A' : C, A' = A →
      Arrow.mk (e.functor.map (θ.hom.app A')) = Arrow.mk (e.functor.map (θ.hom.app A)) := by
    rintro _ rfl
    rfl
  exact (he.arrow_transportTwist θ _).trans (key _ (he.inverse_obj_obj A))

/-- The inverse of a strict equivalence sends the automorphism carried over to the given
one. -/
theorem inverse_map_transportTwist (θ : 𝟭 C ≅ 𝟭 C) (Y : D) :
    e.inverse.map ((transportTwist e θ).hom.app Y) = θ.hom.app (e.inverse.obj Y) := by
  have h := he.arrow_inverse_map_map (θ.hom.app (e.inverse.obj Y))
  have h2 := congrArg e.inverse.mapArrow.obj (he.arrow_transportTwist θ Y)
  exact (Arrow.mk_inj _ _).1 (h2.trans h)

end IsStrict

end Twist

/-! ### Bilinearity of the tensor product -/

section Linear

omit he

variable [MonoidalCategory C] [Preadditive C] [Preadditive D] (e : C ≌ D) [e.functor.Additive]

/-- If the tensor product of morphisms of `C` is additive in its first argument, so is the
tensor product carried over along an additive equivalence. -/
theorem transport_add_tensorHom
    (h : ∀ {A B A' B' : C} (f f' : A ⟶ B) (g : A' ⟶ B'), (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g)
    {X Y X' Y' : D} (f f' : X ⟶ Y) (g : X' ⟶ Y') :
    letI := Monoidal.transport e
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g := by
  show e.functor.map (e.inverse.map (f + f') ⊗ₘ e.inverse.map g) =
    e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map g) +
      e.functor.map (e.inverse.map f' ⊗ₘ e.inverse.map g)
  rw [Functor.map_add, h, Functor.map_add]

/-- If the tensor product of morphisms of `C` is additive in its second argument, so is the
tensor product carried over along an additive equivalence. -/
theorem transport_tensorHom_add
    (h : ∀ {A B A' B' : C} (f : A ⟶ B) (g g' : A' ⟶ B'), f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g')
    {X Y X' Y' : D} (f : X ⟶ Y) (g g' : X' ⟶ Y') :
    letI := Monoidal.transport e
    f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g' := by
  show e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map (g + g')) =
    e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map g) +
      e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map g')
  rw [Functor.map_add, h, Functor.map_add]

variable {k : Type*} [Semiring k] [Linear k C] [Linear k D] [e.functor.Linear k]

omit [e.functor.Additive] in
/-- If the tensor product of morphisms of `C` is homogeneous in its first argument, so is the
tensor product carried over along a linear equivalence. -/
theorem transport_smul_tensorHom
    (h : ∀ {A B A' B' : C} (r : k) (f : A ⟶ B) (g : A' ⟶ B'), (r • f) ⊗ₘ g = r • (f ⊗ₘ g))
    {X Y X' Y' : D} (r : k) (f : X ⟶ Y) (g : X' ⟶ Y') :
    letI := Monoidal.transport e
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  show e.functor.map (e.inverse.map (r • f) ⊗ₘ e.inverse.map g) =
    r • e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map g)
  rw [Functor.map_smul, h, Functor.map_smul]

omit [e.functor.Additive] in
/-- If the tensor product of morphisms of `C` is homogeneous in its second argument, so is the
tensor product carried over along a linear equivalence. -/
theorem transport_tensorHom_smul
    (h : ∀ {A B A' B' : C} (r : k) (f : A ⟶ B) (g : A' ⟶ B'), f ⊗ₘ (r • g) = r • (f ⊗ₘ g))
    {X Y X' Y' : D} (r : k) (f : X ⟶ Y) (g : X' ⟶ Y') :
    letI := Monoidal.transport e
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  show e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map (r • g)) =
    r • e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map g)
  rw [Functor.map_smul, h, Functor.map_smul]

end Linear

end Equivalence

/-! ### Functors that are bijective on objects -/

namespace Functor

variable (F : C ⥤ D) [F.Full] [F.Faithful] (hF : Function.Bijective F.obj)

/-- The equivalence given by a full and faithful functor that is bijective on objects, with the
inverse of the functor on objects as the inverse on objects. It is strict. -/
noncomputable def isoEquivalence : C ≌ D :=
  F.equivalenceOfChoice (Function.surjInv hF.2) fun Y => eqToIso (Function.surjInv_eq hF.2 Y)

/-- The functor of the equivalence of a functor that is bijective on objects is that
functor. -/
theorem isoEquivalence_functor : (F.isoEquivalence hF).functor = F :=
  rfl

/-- The equivalence of a full and faithful functor that is bijective on objects is strict. -/
theorem isStrict_isoEquivalence : (F.isoEquivalence hF).IsStrict := by
  have h1 : ∀ A : C, (F.isoEquivalence hF).inverse.obj (F.obj A) = A :=
    Function.leftInverse_surjInv hF
  have h2 : ∀ Y : D, F.obj ((F.isoEquivalence hF).inverse.obj Y) = Y := Function.surjInv_eq hF.2
  refine ⟨h1, h2, fun A => ?_, fun Y => rfl⟩
  apply F.map_injective
  have h : F.map ((F.isoEquivalence hF).unit.app A) ≫ eqToHom (h2 (F.obj A)) = 𝟙 (F.obj A) :=
    (F.isoEquivalence hF).functor_unit_comp A
  have h' : F.map (eqToHom (h1 A).symm) ≫ eqToHom (h2 (F.obj A)) = 𝟙 (F.obj A) := by
    rw [eqToHom_map, eqToHom_trans, eqToHom_refl]
  exact (cancel_mono (eqToHom (h2 (F.obj A)))).1 (h.trans h'.symm)

end Functor

end CategoryTheory
