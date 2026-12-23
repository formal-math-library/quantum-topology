/-
Isomorphisms between complexes with one or two non-zero chain objects.
-/
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Single

/-!
# Isomorphisms between one-term and two-term complexes

An isomorphism of complexes is an isomorphism in every degree, so it matches the degrees in
which the chain objects are not zero.  For the complexes `HomologicalComplex.single`, with one
chain object, and `HomologicalComplex.double`, with two chain objects and one differential:

* `BarNatan.eq_of_single_iso_single`, `BarNatan.nonempty_iso_of_single_iso_single`: two
  one-term complexes on non-zero objects are isomorphic only when they sit in the same degree,
  and then the objects are isomorphic;
* `BarNatan.not_nonempty_single_iso_double`: a one-term complex is not isomorphic to a two-term
  complex on non-zero objects;
* `BarNatan.eq_or_eq_of_double_iso_double`: an isomorphism of two-term complexes on non-zero
  objects matches their degrees;
* `BarNatan.double_iso_double`: two-term complexes in the same degrees that are isomorphic have
  isomorphic chain objects, and the differential of one is zero exactly when that of the other
  is;
* `BarNatan.exists_iso_comm_of_double_iso_double`: such an isomorphism gives isomorphisms of the
  chain objects that commute with the two differentials.
-/

open CategoryTheory Limits HomologicalComplex

namespace BarNatan

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C] {ι : Type*}
  {c : ComplexShape ι}

/-- An isomorphism of complexes is an isomorphism in every degree. -/
noncomputable def isoX {K L : HomologicalComplex C c} (e : K ≅ L) (i : ι) : K.X i ≅ L.X i :=
  (HomologicalComplex.eval C c i).mapIso e

section Single

variable [DecidableEq ι]

/-- Two one-term complexes on non-zero objects are isomorphic only when they sit in the same
degree. -/
theorem eq_of_single_iso_single {A B : C} (hA : ¬ IsZero A) {j j' : ι}
    (e : (single C c j).obj A ≅ (single C c j').obj B) : j = j' := by
  by_contra h
  exact hA (((isZero_single_obj_X c j' B j h).of_iso (isoX e j)).of_iso
    (singleObjXSelf c j A).symm)

/-- Isomorphic one-term complexes in the same degree have isomorphic objects. -/
theorem nonempty_iso_of_single_iso_single {A B : C} {j : ι}
    (e : (single C c j).obj A ≅ (single C c j).obj B) : Nonempty (A ≅ B) :=
  ⟨(singleObjXSelf c j A).symm ≪≫ isoX e j ≪≫ singleObjXSelf c j B⟩

/-- A one-term complex is not isomorphic to a two-term complex on non-zero objects. -/
theorem not_nonempty_single_iso_double {A X₀ X₁ : C} (h₀ : ¬ IsZero X₀) (h₁ : ¬ IsZero X₁)
    (f : X₀ ⟶ X₁) {j i₀ i₁ : ι} (hrel : c.Rel i₀ i₁) (hne : i₀ ≠ i₁) :
    ¬ Nonempty ((single C c j).obj A ≅ double f hrel) := by
  rintro ⟨e⟩
  have hj₀ : i₀ = j := by
    by_contra h
    exact h₀ (((isZero_single_obj_X c j A i₀ h).of_iso (isoX e.symm i₀)).of_iso
      (doubleXIso₀ f hrel).symm)
  have hj₁ : i₁ = j := by
    by_contra h
    exact h₁ (((isZero_single_obj_X c j A i₁ h).of_iso (isoX e.symm i₁)).of_iso
      (doubleXIso₁ f hrel hne).symm)
  exact hne (hj₀.trans hj₁.symm)

end Single

/-- An isomorphism between two-term complexes on non-zero objects matches their degrees: each
of the two degrees of the first complex is one of the two degrees of the second. -/
theorem eq_or_eq_of_double_iso_double {X₀ X₁ Y₀ Y₁ : C} (h₀ : ¬ IsZero X₀) (h₁ : ¬ IsZero X₁)
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) {i₀ i₁ j₀ j₁ : ι} (hi : c.Rel i₀ i₁) (hj : c.Rel j₀ j₁)
    (hne : i₀ ≠ i₁) (e : double f hi ≅ double g hj) :
    (i₀ = j₀ ∨ i₀ = j₁) ∧ (i₁ = j₀ ∨ i₁ = j₁) := by
  constructor
  · by_contra h
    rw [not_or] at h
    exact h₀ (((isZero_double_X g hj i₀ h.1 h.2).of_iso (isoX e i₀)).of_iso
      (doubleXIso₀ f hi).symm)
  · by_contra h
    rw [not_or] at h
    exact h₁ (((isZero_double_X g hj i₁ h.1 h.2).of_iso (isoX e i₁)).of_iso
      (doubleXIso₁ f hi hne).symm)

/-- If a two-term complex with the differential `f` is isomorphic to a two-term complex in the
same degrees with the differential `g`, and `f` is zero, then `g` is zero. -/
theorem eq_zero_of_double_iso_double {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}
    {i₀ i₁ : ι} (hi : c.Rel i₀ i₁) (hne : i₀ ≠ i₁) (e : double f hi ≅ double g hi)
    (hf : f = 0) : g = 0 := by
  subst hf
  have hc := e.hom.comm i₀ i₁
  rw [double_d 0 hi hne, double_d g hi hne, zero_comp, comp_zero, zero_comp] at hc
  have h2 : (isoX e i₀).hom ≫ (doubleXIso₀ g hi).hom ≫ g ≫ (doubleXIso₁ g hi hne).inv = 0 := hc
  have h1 : (doubleXIso₀ g hi).hom ≫ g ≫ (doubleXIso₁ g hi hne).inv = 0 := by
    rw [← (isoX e i₀).inv_hom_id_assoc ((doubleXIso₀ g hi).hom ≫ g ≫ (doubleXIso₁ g hi hne).inv),
      h2, comp_zero]
  have h3 : g ≫ (doubleXIso₁ g hi hne).inv = 0 := by
    rw [← (doubleXIso₀ g hi).inv_hom_id_assoc (g ≫ (doubleXIso₁ g hi hne).inv), h1, comp_zero]
  rw [← Category.comp_id g, ← (doubleXIso₁ g hi hne).inv_hom_id, ← Category.assoc, h3, zero_comp]

/-- Isomorphic two-term complexes in the same degrees have isomorphic chain objects, and the
differential of one is zero exactly when that of the other is. -/
theorem double_iso_double {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁} {i₀ i₁ : ι}
    (hi : c.Rel i₀ i₁) (hne : i₀ ≠ i₁) (e : double f hi ≅ double g hi) :
    Nonempty (X₀ ≅ Y₀) ∧ Nonempty (X₁ ≅ Y₁) ∧ (f = 0 ↔ g = 0) :=
  ⟨⟨(doubleXIso₀ f hi).symm ≪≫ isoX e i₀ ≪≫ doubleXIso₀ g hi⟩,
    ⟨(doubleXIso₁ f hi hne).symm ≪≫ isoX e i₁ ≪≫ doubleXIso₁ g hi hne⟩,
    eq_zero_of_double_iso_double hi hne e, eq_zero_of_double_iso_double hi hne e.symm⟩

/-- An isomorphism of two-term complexes in the same degrees gives isomorphisms of their chain
objects that commute with their differentials. -/
theorem exists_iso_comm_of_double_iso_double {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}
    {i₀ i₁ : ι} (hi : c.Rel i₀ i₁) (hne : i₀ ≠ i₁) (e : double f hi ≅ double g hi) :
    ∃ (a : X₀ ≅ Y₀) (b : X₁ ≅ Y₁), f ≫ b.hom = a.hom ≫ g := by
  refine ⟨(doubleXIso₀ f hi).symm ≪≫ isoX e i₀ ≪≫ doubleXIso₀ g hi,
    (doubleXIso₁ f hi hne).symm ≪≫ isoX e i₁ ≪≫ doubleXIso₁ g hi hne, ?_⟩
  have hc : (isoX e i₀).hom ≫ (double g hi).d i₀ i₁ = (double f hi).d i₀ i₁ ≫ (isoX e i₁).hom :=
    e.hom.comm i₀ i₁
  rw [double_d f hi hne, double_d g hi hne] at hc
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi (doubleXIso₀ f hi).hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [← cancel_mono (doubleXIso₁ g hi hne).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simpa only [Category.assoc] using hc.symm

end BarNatan
