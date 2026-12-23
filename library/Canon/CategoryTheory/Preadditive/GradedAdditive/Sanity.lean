/-
Tests for graded additive categories.
-/
import Canon.CategoryTheory.Preadditive.GradedAdditive
import Canon.Lemmas.GradedCategory.Gradings
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Tests for `CategoryTheory.IsGradedAdditive`

The free abelian groups of finite rank with a degree label form a graded additive category, in
which some direct sums need injections of nonzero degree. Two categories are not graded additive:
one has a zero object and all direct sums, but not with homogeneous injections; the other has
homogeneous direct sums and no zero object. The condition is spelled out with the five equations
of a direct sum, it gives finite biproducts, it is the condition
`CategoryTheory.GradedPreadditive.HasHomogeneousBiproducts`, and for a grading with everything in
degree `0` it says that the category is additive.
-/

namespace CategoryTheory.GradedAdditiveSanity

universe v u

open CategoryTheory Limits GradedPreadditive

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [GradedPreadditive C]

/-- Link: a category is graded additive exactly when it has homogeneous biproducts in the sense
of `GradedPreadditive.HasHomogeneousBiproducts`. -/
theorem isGradedAdditive_iff_hasHomogeneousBiproducts :
    IsGradedAdditive C ↔ HasHomogeneousBiproducts C :=
  ⟨fun h => ⟨h.hasZeroObject, h.exists_bicone⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Link: a category with a graded additive structure in the sense of `GradedAdditive` is graded
additive, and conversely a graded additive grading underlies such a structure. -/
theorem isGradedAdditive_iff_exists_gradedAdditive {D : Type u} [Category.{v} D] [Preadditive D]
    [G : GradedPreadditive D] :
    IsGradedAdditive D ↔ ∃ A : GradedAdditive D, A.toGradedPreadditive = G :=
  ⟨fun h =>
    ⟨{ toGradedPreadditive := G
       hasZeroObject := h.hasZeroObject
       exists_bicone := h.exists_bicone }, rfl⟩,
    fun ⟨A, hA⟩ => by subst hA; exact ⟨A.hasZeroObject, A.exists_bicone⟩⟩

/-- Characterisation with the equations written out: there is an object whose identity is zero,
and any two objects `X`, `Y` have an object `Z` with injections `iX`, `iY` and projections `pX`,
`pY`, each homogeneous, such that `pX ∘ iX = 1`, `pY ∘ iY = 1`, `pY ∘ iX = 0`, `pX ∘ iY = 0` and
`iX ∘ pX + iY ∘ pY = 1`. -/
theorem isGradedAdditive_iff_exists :
    IsGradedAdditive C ↔ (∃ Z : C, 𝟙 Z = 0) ∧ ∀ X Y : C, ∃ (Z : C) (iX : X ⟶ Z) (iY : Y ⟶ Z)
      (pX : Z ⟶ X) (pY : Z ⟶ Y), iX ≫ pX = 𝟙 X ∧ iY ≫ pY = 𝟙 Y ∧ iX ≫ pY = 0 ∧ iY ≫ pX = 0 ∧
        pX ≫ iX + pY ≫ iY = 𝟙 Z ∧ (∃ s, iX ∈ homDeg X Z s) ∧ (∃ s, iY ∈ homDeg Y Z s) ∧
          (∃ s, pX ∈ homDeg Z X s) ∧ ∃ s, pY ∈ homDeg Z Y s := by
  constructor
  · intro h
    refine ⟨?_, fun X Y => ?_⟩
    · obtain ⟨Z, hZ⟩ := h.hasZeroObject.zero
      exact ⟨Z, (IsZero.iff_id_eq_zero Z).1 hZ⟩
    · obtain ⟨b, ⟨hb⟩, h1, h2, h3, h4⟩ := h.exists_bicone X Y
      exact ⟨b.pt, b.inl, b.inr, b.fst, b.snd, b.inl_fst, b.inr_snd, b.inl_snd, b.inr_fst,
        IsBilimit.binary_total hb, h3, h4, h1, h2⟩
  · rintro ⟨⟨Z, hZ⟩, h⟩
    refine ⟨⟨⟨Z, (IsZero.iff_id_eq_zero Z).2 hZ⟩⟩, fun X Y => ?_⟩
    obtain ⟨W, iX, iY, pX, pY, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h X Y
    let b : BinaryBicone X Y :=
      { pt := W, fst := pX, snd := pY, inl := iX, inr := iY, inl_fst := h1, inl_snd := h3
        inr_fst := h4, inr_snd := h2 }
    exact ⟨b, ⟨isBinaryBilimitOfTotal b h5⟩, h8, h9, h6, h7⟩

/-- Property: a graded additive category is additive, that is, it has all finite biproducts. -/
theorem hasFiniteBiproducts_of_isGradedAdditive [IsGradedAdditive C] : HasFiniteBiproducts C := by
  have : HasZeroObject C := IsGradedAdditive.hasZeroObject
  have : HasBinaryBiproducts C := ⟨fun X Y => by
    obtain ⟨b, ⟨hb⟩, -⟩ := IsGradedAdditive.exists_bicone X Y
    exact HasBinaryBiproduct.mk ⟨b, hb⟩⟩
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- Characterisation for a trivial grading: if every morphism has degree `0`, the category is
graded additive exactly when it has a zero object and binary biproducts. -/
theorem isGradedAdditive_iff_of_homDeg_zero_eq_top (h0 : ∀ X Y : C, homDeg X Y 0 = ⊤) :
    IsGradedAdditive C ↔ HasZeroObject C ∧ HasBinaryBiproducts C := by
  constructor
  · intro h
    refine ⟨h.hasZeroObject, ⟨fun X Y => ?_⟩⟩
    obtain ⟨b, ⟨hb⟩, -⟩ := h.exists_bicone X Y
    exact HasBinaryBiproduct.mk ⟨b, hb⟩
  · rintro ⟨hz, hb⟩
    have hmem : ∀ {X Y : C} (f : X ⟶ Y), ∃ s, f ∈ homDeg X Y s := fun f =>
      ⟨0, by rw [h0]; exact AddSubgroup.mem_top f⟩
    exact ⟨hz, fun X Y => ⟨BinaryBiproduct.bicone X Y, ⟨BinaryBiproduct.isBilimit X Y⟩,
      hmem _, hmem _, hmem _, hmem _⟩⟩

end General

/-- Example: the free abelian groups of finite rank with a degree label, every morphism having
degree the difference of the labels, form a graded additive category. -/
theorem shiftedLattice_isGradedAdditive : IsGradedAdditive (ShiftedLattice False) where
  hasZeroObject := ShiftedLattice.hasZeroObject
  exists_bicone X Y := by
    obtain ⟨b, hb, -⟩ := ShiftedLattice.exists_bicone X Y 0
    exact ⟨b, hb, ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩,
      ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩⟩

/-- Example (degrees other than `0` are needed): there are a graded additive category and two
objects of it with no direct sum whose injections and projections all have degree `0`, namely
the groups of rank one with labels `0` and `1`. -/
theorem exists_isGradedAdditive_no_degree_zero_bicone :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : GradedPreadditive C),
      IsGradedAdditive C ∧ ∃ X Y : C, ¬ ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧
        b.fst ∈ homDeg b.pt X 0 ∧ b.snd ∈ homDeg b.pt Y 0 ∧ b.inl ∈ homDeg X b.pt 0 ∧
          b.inr ∈ homDeg Y b.pt 0 :=
  ⟨ShiftedLattice False, inferInstance, inferInstance, inferInstance,
    shiftedLattice_isGradedAdditive, ShiftedLattice.line False 0, ShiftedLattice.line False 1,
    fun ⟨b, _, _, _, h3, h4⟩ => ShiftedLattice.not_exists_bicone_deg_zero ⟨b, h3, h4⟩⟩

/-- Non-example (homogeneity is a real condition): the category `TwoColour` of pairs of integer
matrices has a zero object and a direct sum of any two objects, and it is not graded additive:
the one-point object has no direct sum with itself with homogeneous injections. -/
theorem twoColour_not_isGradedAdditive :
    HasZeroObject TwoColour ∧ (∀ X Y : TwoColour, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit) ∧
      ¬ IsGradedAdditive TwoColour :=
  ⟨TwoColour.hasZeroObject, TwoColour.exists_bicone, fun h =>
    TwoColour.not_exists_homogeneous_bicone (h.exists_bicone TwoColour.point TwoColour.point)⟩

/-- Non-example, without naming the model: a zero object and direct sums of all pairs of objects
do not make a graded preadditive category graded additive. -/
theorem exists_bicones_not_isGradedAdditive :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : GradedPreadditive C),
      HasZeroObject C ∧ (∀ X Y : C, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit) ∧
        ¬ IsGradedAdditive C :=
  ⟨TwoColour, inferInstance, inferInstance, inferInstance, twoColour_not_isGradedAdditive⟩

/-- Non-example (the zero object is a real condition): among the free abelian groups of nonzero
finite rank with a degree label, any two objects have a direct sum with homogeneous injections
and projections, and the category is not graded additive, having no zero object. -/
theorem shiftedLattice_nonzero_not_isGradedAdditive :
    (∀ X Y : ShiftedLattice True, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧
      (∃ s, b.fst ∈ homDeg b.pt X s) ∧ (∃ s, b.snd ∈ homDeg b.pt Y s) ∧
        (∃ s, b.inl ∈ homDeg X b.pt s) ∧ ∃ s, b.inr ∈ homDeg Y b.pt s) ∧
      ¬ IsGradedAdditive (ShiftedLattice True) := by
  refine ⟨fun X Y => ?_, fun h => ShiftedLattice.not_hasZeroObject h.hasZeroObject⟩
  obtain ⟨b, hb, -⟩ := ShiftedLattice.exists_bicone X Y 0
  exact ⟨b, hb, ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩,
    ⟨_, ShiftedLattice.mem_deg _⟩, ⟨_, ShiftedLattice.mem_deg _⟩⟩

/-- Non-example, without naming the model: homogeneous direct sums of all pairs of objects do not
make a graded preadditive category graded additive. -/
theorem exists_homogeneous_bicones_not_isGradedAdditive :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : GradedPreadditive C),
      (∀ X Y : C, ∃ b : BinaryBicone X Y, Nonempty b.IsBilimit ∧
        (∃ s, b.fst ∈ homDeg b.pt X s) ∧ (∃ s, b.snd ∈ homDeg b.pt Y s) ∧
          (∃ s, b.inl ∈ homDeg X b.pt s) ∧ ∃ s, b.inr ∈ homDeg Y b.pt s) ∧
        ¬ IsGradedAdditive C :=
  ⟨ShiftedLattice True, inferInstance, inferInstance, inferInstance,
    shiftedLattice_nonzero_not_isGradedAdditive⟩

end CategoryTheory.GradedAdditiveSanity
