/-
Tests for graded additive categories with translation.
-/
import Canon.CategoryTheory.Preadditive.Graded.Sanity
import Canon.CategoryTheory.Preadditive.GradedAdditive
import Canon.CategoryTheory.Preadditive.GradedAdditiveFunctor
import Canon.CategoryTheory.Preadditive.GradedTranslation
import Canon.Lemmas.GradedCategory.LabelWindow
import Canon.Lemmas.GradedCategory.Translation

/-!
# Tests for `CategoryTheory.IsGradedAdditiveWithTranslation`

The free abelian groups of finite rank with a degree label, and the graded free abelian groups of
the source, are graded additive categories with translation; in the first the translate by `m`
raises the label by `m`. Three categories are not: the groups of nonzero rank (no zero object),
the groups placed in degree `0` only (graded additive, no translation at all) and the groups
placed in degrees `≥ 0` (graded additive, translates by natural numbers only). The condition is
the conjunction of the two listed conditions `GradedPreadditive.HasHomogeneousBiproducts` and
`GradedPreadditive.HasTranslation`;
translates are unique up to an isomorphism of degree `0`, they add up, a morphism of degree `s` is
a morphism of degree `0` out of the translate by `s`, and graded additive functors preserve
translates.
-/

namespace CategoryTheory.GradedTranslationSanity

universe v v' u u'

open CategoryTheory Limits GradedPreadditive

/-- Example: the free abelian groups of finite rank with a degree label, every morphism having
degree the difference of the labels, form a graded additive category with translation. -/
theorem shiftedLattice_isGradedAdditiveWithTranslation :
    IsGradedAdditiveWithTranslation (ShiftedLattice False) where
  hasHomogeneousBiproducts := by
    refine ⟨ShiftedLattice.hasZeroObject, fun X Y => ?_⟩
    obtain ⟨b, hb, -⟩ := ShiftedLattice.exists_bicone X Y 0
    exact ⟨b, hb, ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩,
      ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩⟩
  exists_translate := ShiftedLattice.exists_translate

/-- Example (the source's): the graded free abelian groups of finite rank, with all integer
matrices as morphisms, form a graded additive category with translation; the translate by `m`
shifts every generator by `m`, and the identity matrix has degree `m`. -/
theorem gradedFree_isGradedAdditiveWithTranslation :
    @IsGradedAdditiveWithTranslation PreadditiveGradedSanity.GrFreeModel.GrFree _ _
      PreadditiveGradedSanity.GrFreeModel.gradedFree_gradedPreadditive_prepWitness := by
  let _ := PreadditiveGradedSanity.GrFreeModel.gradedFree_gradedPreadditive_prepWitness
  refine ⟨⟨PreadditiveGradedSanity.GrFreeModel.gradedFree_gradedAdditive_prepWitness.hasZeroObject,
    fun M N => ?_⟩, PreadditiveGradedSanity.GrFreeModel.gradedFree_hasTranslation⟩
  exact
    PreadditiveGradedSanity.GrFreeModel.gradedFree_gradedAdditive_prepWitness.exists_bicone M N

/-- Non-example (the zero object is a real condition): among the free abelian groups of nonzero
finite rank with a degree label, any two objects have a direct sum with homogeneous injections
and projections and every object has a translate by every integer; the category is not a graded
additive category with translation, having no zero object. -/
theorem shiftedLattice_nonzero_not_isGradedAdditiveWithTranslation :
    (∀ X Y : ShiftedLattice True, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧
      (∃ s, b.fst ∈ homDeg b.pt X s) ∧ (∃ s, b.snd ∈ homDeg b.pt Y s) ∧
        (∃ s, b.inl ∈ homDeg X b.pt s) ∧ ∃ s, b.inr ∈ homDeg Y b.pt s) ∧
      (∀ (X : ShiftedLattice True) (m : ℤ), ∃ (Y : ShiftedLattice True) (e : X ≅ Y),
        e.hom ∈ homDeg X Y m) ∧
        ¬ IsGradedAdditiveWithTranslation (ShiftedLattice True) := by
  refine ⟨fun X Y => ?_, ShiftedLattice.exists_translate,
    fun h => ShiftedLattice.not_hasZeroObject h.hasHomogeneousBiproducts.1⟩
  obtain ⟨b, hb, -⟩ := ShiftedLattice.exists_bicone X Y 0
  exact ⟨b, hb, ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩,
    ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩⟩

/-- Non-example (translation is a real condition): the free abelian groups of finite rank placed
in degree `0` form a graded additive category, with a zero object and direct sums whose
injections and projections are homogeneous; it is not a graded additive category with
translation, the group of rank one having no translate by `1`. -/
theorem labelWindow_zero_not_isGradedAdditiveWithTranslation :
    HasHomogeneousBiproducts (LabelWindow {0}) ∧
      ¬ IsGradedAdditiveWithTranslation (LabelWindow {0}) := by
  have h0 : (0 : ℤ) ∈ ({0} : Set ℤ) := rfl
  refine ⟨⟨LabelWindow.hasZeroObject h0, fun X Y => ?_⟩, fun h => ?_⟩
  · obtain ⟨b, hb, -⟩ := LabelWindow.exists_bicone X Y h0
    exact ⟨b, hb, ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩,
      ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩⟩
  · exact LabelWindow.not_exists_translate (LabelWindow.line h0) PUnit.unit (m := 1)
      (by simp [LabelWindow.line, ShiftedLattice.line]) (h.exists_translate _ 1)

/-- Non-example (translates by negative integers are needed): the free abelian groups of finite
rank placed in degrees `≥ 0` form a graded additive category in which every object has a
translate by every natural number; it is not a graded additive category with translation, the
group of rank one in degree `0` having no translate by `-1`. -/
theorem labelWindow_nonneg_not_isGradedAdditiveWithTranslation :
    HasHomogeneousBiproducts (LabelWindow {n : ℤ | 0 ≤ n}) ∧
      (∀ (X : LabelWindow {n : ℤ | 0 ≤ n}) (m : ℕ), ∃ (Y : LabelWindow {n : ℤ | 0 ≤ n})
        (e : X ≅ Y), e.hom ∈ homDeg X Y m) ∧
        ¬ IsGradedAdditiveWithTranslation (LabelWindow {n : ℤ | 0 ≤ n}) := by
  have h0 : (0 : ℤ) ∈ {n : ℤ | 0 ≤ n} := le_refl (0 : ℤ)
  refine ⟨⟨LabelWindow.hasZeroObject h0, fun X Y => ?_⟩, fun X m => ?_, fun h => ?_⟩
  · obtain ⟨b, hb, -⟩ := LabelWindow.exists_bicone X Y h0
    exact ⟨b, hb, ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩,
      ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩⟩
  · exact LabelWindow.exists_translate X (add_nonneg X.mem (Int.natCast_nonneg m))
  · exact LabelWindow.not_exists_translate (LabelWindow.line h0) PUnit.unit (m := -1)
      (by simp [LabelWindow.line, ShiftedLattice.line]) (h.exists_translate _ (-1))

/-- Degrees other than `0` are needed in the direct sums: in the graded additive category with
translation of the free abelian groups with a degree label, the groups of rank one with labels
`0` and `1` have no direct sum whose injections both have degree `0`. -/
theorem shiftedLattice_no_degree_zero_bicone :
    IsGradedAdditiveWithTranslation (ShiftedLattice False) ∧
      ¬ ∃ b : BinaryBicone (ShiftedLattice.line False 0) (ShiftedLattice.line False 1),
        b.inl ∈ homDeg (ShiftedLattice.line False 0) b.pt 0 ∧
          b.inr ∈ homDeg (ShiftedLattice.line False 1) b.pt 0 :=
  ⟨shiftedLattice_isGradedAdditiveWithTranslation, ShiftedLattice.not_exists_bicone_deg_zero⟩

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [GradedPreadditive C]

/-- Link: a graded preadditive category is a graded additive category with translation exactly
when it has homogeneous biproducts and translation, in the sense of the two listed conditions
`GradedPreadditive.HasHomogeneousBiproducts` and `GradedPreadditive.HasTranslation`. -/
theorem isGradedAdditiveWithTranslation_iff :
    IsGradedAdditiveWithTranslation C ↔ HasHomogeneousBiproducts C ∧ HasTranslation C :=
  ⟨fun h => ⟨h.hasHomogeneousBiproducts, h.exists_translate⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Link: a graded preadditive category is a graded additive category with translation exactly
when it is graded additive, in the sense of `IsGradedAdditive`, and has translation. -/
theorem isGradedAdditiveWithTranslation_iff_isGradedAdditive :
    IsGradedAdditiveWithTranslation C ↔ IsGradedAdditive C ∧ HasTranslation C :=
  ⟨fun h => ⟨⟨h.hasHomogeneousBiproducts.1, h.hasHomogeneousBiproducts.2⟩, h.exists_translate⟩,
    fun h => ⟨⟨h.1.hasZeroObject, h.1.exists_bicone⟩, h.2⟩⟩

variable [IsGradedAdditiveWithTranslation C]

/-- A translate `X{m}` of the object `X` by the integer `m`, chosen among those that
exist. -/
noncomputable def translate (X : C) (m : ℤ) : C :=
  (IsGradedAdditiveWithTranslation.exists_translate X m).choose

/-- The isomorphism from `X` to its chosen translate `X{m}`. -/
noncomputable def translateIso (X : C) (m : ℤ) : X ≅ translate X m :=
  (IsGradedAdditiveWithTranslation.exists_translate X m).choose_spec.choose

/-- The isomorphism from `X` to `X{m}` has degree `m`, and its inverse has degree `-m`. -/
theorem translateIso_mem (X : C) (m : ℤ) :
    (translateIso X m).hom ∈ homDeg X (translate X m) m ∧
      (translateIso X m).inv ∈ homDeg (translate X m) X (-m) :=
  have h := (IsGradedAdditiveWithTranslation.exists_translate X m).choose_spec.choose_spec
  ⟨h, inv_mem_homDeg _ h⟩

/-- The choice of the translate is harmless: any object `Y` with an isomorphism from `X` of
degree `m` is isomorphic to the chosen translate `X{m}` by an isomorphism of degree `0`. -/
theorem translate_unique {X Y : C} {m : ℤ} (e : X ≅ Y) (he : e.hom ∈ homDeg X Y m) :
    (e.symm ≪≫ translateIso X m).hom ∈ homDeg Y (translate X m) 0 := by
  have h := comp_mem (inv_mem_homDeg e he) (translateIso_mem X m).1
  rwa [neg_add_cancel] at h

/-- Translates add up: the translate by `n` of the translate by `m` is the translate by `m + n`,
up to an isomorphism of degree `0`. -/
theorem translate_translate (X : C) (m n : ℤ) :
    ((translateIso (translate X m) n).symm ≪≫ (translateIso X m).symm ≪≫
      translateIso X (m + n)).hom ∈
        homDeg (translate (translate X m) n) (translate X (m + n)) 0 := by
  have h := comp_mem (translateIso_mem (translate X m) n).2
    (comp_mem (translateIso_mem X m).2 (translateIso_mem X (m + n)).1)
  have e : -n + (-m + (m + n)) = 0 := by ring
  rwa [e] at h

/-- What translation is for: a morphism out of `X` has degree `s` exactly when the induced
morphism out of the translate `X{s}` has degree `0`. -/
theorem mem_homDeg_iff_translate {X Y : C} (f : X ⟶ Y) (s : ℤ) :
    f ∈ homDeg X Y s ↔ (translateIso X s).inv ≫ f ∈ homDeg (translate X s) Y 0 := by
  constructor
  · intro hf
    have h := comp_mem (translateIso_mem X s).2 hf
    rwa [neg_add_cancel] at h
  · intro hf
    have h := comp_mem (translateIso_mem X s).1 hf
    rwa [Iso.hom_inv_id_assoc, add_zero] at h

/-- The source's remark: a graded additive functor `F` between graded additive categories with
translation preserves translates. The image under `F` of the inverse of `X ⟶ X{s}`, followed by
`F X ⟶ (F X){s}`, is an isomorphism from `F (X{s})` to `(F X){s}` of degree `-s + s = 0`. -/
theorem map_translate {D : Type u'} [Category.{v'} D] [Preadditive D] [GradedPreadditive D]
    [IsGradedAdditiveWithTranslation D] (F : GradedAdditiveFunctor C D) (X : C) (s : ℤ) :
    ((F.toFunctor.mapIso (translateIso X s)).symm ≪≫ translateIso (F.obj X) s).hom ∈
      homDeg (F.obj (translate X s)) (translate (F.obj X) s) 0 := by
  have h := comp_mem (F.map_mem (translateIso_mem X s).2) (translateIso_mem (F.obj X) s).1
  rwa [neg_add_cancel] at h

end General

attribute [local instance] shiftedLattice_isGradedAdditiveWithTranslation in
/-- Value: in the category of the free abelian groups with a degree label, the translate by `m`
of a group of nonzero rank with label `n` has label `n + m`: translation by `m` raises the degree
by `m`. -/
theorem shiftedLattice_translate_label (X : ShiftedLattice False) (i : X.ι) (m : ℤ) :
    (translate X m).n = X.n + m :=
  ShiftedLattice.label_eq_of_iso i (translateIso X m) (translateIso_mem X m).1

end CategoryTheory.GradedTranslationSanity
