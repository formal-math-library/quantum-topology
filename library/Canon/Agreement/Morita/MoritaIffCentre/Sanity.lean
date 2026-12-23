/-
Tests for being a dual category and for having braided equivalent centres.
-/
import Canon.Agreement.Morita.MoritaIffCentre
import Canon.TensorCat.Morita.Sanity
import Canon.Lemmas.Agreement.Morita.ModuleModel
import Canon.Lemmas.Agreement.Morita.Reverse
import Canon.Lemmas.DrinfeldCenter.BraidedEquivalentFPdim
import Canon.Lemmas.DrinfeldCenter.InheritedEquivalent
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.BoundaryStrip.Excitations
import Canon.Lemmas.TensorCat.FullCentre.Existence
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.MoritaCentre.Converse
import Canon.Lemmas.TensorCat.MoritaCentre.InverseEquivalence
import Canon.Lemmas.TensorCat.MoritaEquivalence
import Canon.Lemmas.TensorCat.MoritaFPdimCat
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.VecG.CarryNotSelfDual
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.MoritaPairFour
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.Pointed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for dual categories and braided equivalent centres

* For fusion categories being dual by a module category is the library's Morita equivalence,
  whatever the universe of the module category.
* For bilinear tensor products the inherited structures of the centres are their own.
* The theorem relating the two: dual fusion categories have braided equivalent centres, and
  fusion categories with braided equivalent centres are dual.
* Examples: a fusion category is dual to itself and shares its centre; the representations of
  the symmetric group on three letters and the vector spaces graded by it, dual and not tensor
  equivalent; two pointed categories of rank four with one centre, not tensor equivalent.
* Non-examples: graded vector spaces of groups of orders two and three, whose dimensions differ;
  the carry category and its opposite, whose centres are tensor equivalent but not braided
  equivalent; a category in which the identity of the unit object is zero, dual to nothing.
-/

namespace RefAgreement.Morita.MoritaIffCentreTests

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe u₃ w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

omit [IsAlgClosed k] [CharZero k] in
/-- Link. For fusion categories, a dual by a module category with objects in any universe is
Morita equivalence. -/
theorem isDualViaModuleCategory_iff :
    IsDualViaModuleCategory.{u₃} k C D ↔ TensorCat.IsMoritaEquivalent k C D :=
  ⟨fun ⟨_, _, _, _, _, _, _, _, _, h⟩ =>
      isMoritaEquivalent_of_isTensorEquivalent_oppositeDualCat h,
    exists_of_isMoritaEquivalent_universe⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Example. A fusion category is dual to itself. -/
theorem isDualViaModuleCategory_self : IsDualViaModuleCategory.{u₃} k C C :=
  (isDualViaModuleCategory_iff k C C).2 (IsMoritaEquivalent.refl k C)

omit [CharZero k] in
/-- Being dual by a module category keeps the Frobenius–Perron dimension. -/
theorem FPdimCat_eq_of_isDual (h : IsDualViaModuleCategory.{u₃} k C D) :
    FPdimCat k C = FPdimCat k D :=
  FPdimCat_eq_of_isMoritaEquivalent k ((isDualViaModuleCategory_iff k C D).1 h)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D]

omit [IsAlgClosed k] [CharZero k] [IsFusion k C] [IsFusion k D] in
/-- Link. With bilinear tensor products the centres are compared with their own structures. -/
theorem haveBraidedEquivalentCentres_iff :
    HaveBraidedEquivalentCentres k C D ↔
      IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D) :=
  DrinfeldCenter.exists_isInherited_isBraidedEquivalent_iff k C D

omit [IsAlgClosed k] [CharZero k] [IsFusion k C] in
/-- Example. A fusion category has the centre of itself. -/
theorem haveBraidedEquivalentCentres_self : HaveBraidedEquivalentCentres k C C :=
  (haveBraidedEquivalentCentres_iff k C C).2 (IsBraidedEquivalent.refl k _)

/-- Having braided equivalent centres keeps the Frobenius–Perron dimension. -/
theorem FPdimCat_eq_of_centres (h : HaveBraidedEquivalentCentres k C D) :
    FPdimCat k C = FPdimCat k D :=
  DrinfeldCenter.FPdimCat_eq_of_isBraidedEquivalent k
    ((haveBraidedEquivalentCentres_iff k C D).1 h)

omit [CharZero k] [IsFusion k D] in
/-- Dual fusion categories have braided equivalent centres. -/
theorem haveBraidedEquivalentCentres_of_isDual (h : IsDualViaModuleCategory.{u₃} k C D) :
    HaveBraidedEquivalentCentres k C D := by
  obtain ⟨M, _, _, _, _, _, _, _, hM, hD⟩ := h
  obtain ⟨m, hm⟩ := not_forall.1 hM.1
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C M
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k C M
  exact (haveBraidedEquivalentCentres_iff k C D).2
    ((BoundaryStrip.isBraidedEquivalent_center_oppositeDualCat m hm).trans
      (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
        (DrinfeldCenter.isInherited k D) (DrinfeldCenter.isInherited k _) hD).symm)

/-- Fusion categories with braided equivalent centres are dual to one another, by a module
category with objects in any universe. -/
theorem isDualViaModuleCategory_of_centres (h : HaveBraidedEquivalentCentres k C D) :
    IsDualViaModuleCategory.{u₃} k C D := by
  obtain ⟨P, _, _, _, _⟩ :=
    MoritaCentre.exists_inverse_braided ((haveBraidedEquivalentCentres_iff k C D).1 h)
  exact (isDualViaModuleCategory_iff k C D).2 (MoritaCentre.isMoritaEquivalent_of_essSurj P)

omit [IsFusion k D] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- Whatever is dual to a fusion category is a fusion category. -/
theorem isFusion_of_isDual (h : IsDualViaModuleCategory.{u₃} k C D) :
    IsFusion k D := by
  obtain ⟨M, _, _, _, _, _, _, _, hM, hD⟩ := h
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C M
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k C M
  have : IsFusion k (oppositeDualCat k C M).carrier :=
    FullCentre.isFusion_moduleEnd_mop k C M hM
  exact hD.symm.isFusion

/-- The complex vector spaces graded by the group of order `n`. -/
abbrev vecZMod (n : ℕ) : Type 1 :=
  VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod n)) ℂˣ)

/-- Non-example. The graded vector spaces of the groups of orders two and three are not dual to
one another. -/
theorem not_isDualViaModuleCategory_two_three :
    ¬ IsDualViaModuleCategory.{1} ℂ (vecZMod 2) (vecZMod 3) := fun h => by
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
  have h1 := FPdimCat_eq_of_isDual _ _ _ h
  rw [VecG.FPdimCat_eq, VecG.FPdimCat_eq] at h1
  simp [Nat.card_eq_fintype_card] at h1

/-- Non-example. Nor are their centres braided equivalent. -/
theorem not_haveBraidedEquivalentCentres_two_three :
    ¬ HaveBraidedEquivalentCentres ℂ (vecZMod 2) (vecZMod 3) := fun h => by
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
  have h1 := FPdimCat_eq_of_centres _ _ _ h
  rw [VecG.FPdimCat_eq, VecG.FPdimCat_eq] at h1
  simp [Nat.card_eq_fintype_card] at h1

/-- Example. The complex representations of the symmetric group on three letters have the vector
spaces graded by this group as a dual, and the two are not tensor equivalent. -/
theorem isDualViaModuleCategory_fdRep_dihedralThree :
    IsDualViaModuleCategory.{1} ℂ (FDRep ℂ (DihedralGroup 3))
        (VecG ℂ (1 : mulCocycles₃ (DihedralGroup 3) ℂˣ)) ∧
      ¬ IsTensorEquivalent ℂ (VecG ℂ (1 : mulCocycles₃ (DihedralGroup 3) ℂˣ))
        (FDRep ℂ (DihedralGroup 3)) := by
  have := fdRep_isFusion (k := ℂ) (G := DihedralGroup 3)
  have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ (DihedralGroup 3) ℂˣ))
  obtain ⟨h1, -, h3⟩ :=
    isMoritaEquivalent_not_isTensorEquivalent_fdRep_dihedralThree
  exact ⟨(isDualViaModuleCategory_iff ℂ _ _).2 h1, h3⟩

/-- Example. The vector spaces graded by `ℤ/4` and a twisted form of those graded by the Klein
four group have braided equivalent centres, and are not tensor equivalent. -/
theorem haveBraidedEquivalentCentres_four :
    HaveBraidedEquivalentCentres ℂ (vecZMod 4) (VecG ℂ VecG.MoritaPairFour.cocycle) ∧
      ¬ IsTensorEquivalent ℂ (vecZMod 4) (VecG ℂ VecG.MoritaPairFour.cocycle) :=
  ⟨(haveBraidedEquivalentCentres_iff ℂ _ _).2
      VecG.MoritaPairFour.isBraidedEquivalent_drinfeldCenter,
    VecG.MoritaPairFour.not_isTensorEquivalent⟩

/-- The complex vector spaces graded by the group of order three, with the carry cocycle. -/
abbrev vecCarry : Type 1 :=
  VecG ℂ (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)

/-- Example. The carry category is dual to itself, although it is not tensor equivalent to any
of its dual categories with the composition not reversed. -/
theorem isDualViaModuleCategory_carry : IsDualViaModuleCategory.{1} ℂ vecCarry vecCarry := by
  have := VecG.isFusion (k := ℂ)
    (ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
  exact isDualViaModuleCategory_self ℂ vecCarry

/-- The carry cocycle with its arguments in the opposite order, inverted. -/
noncomputable abbrev carryReverse : mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  ⟨fun x y z => ((mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle).1 z y x)⁻¹,
    (mem_mulCocycles₃.1
      (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle).2).inv_reverse⟩

/-- Non-example. The carry category is not dual to the category with the opposite tensor
product, although the two have one dimension. -/
theorem not_isDualViaModuleCategory_carry_reverse :
    ¬ IsDualViaModuleCategory.{1} ℂ vecCarry (VecG ℂ carryReverse) := fun h => by
  have := VecG.isFusion (k := ℂ)
    (ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
  have := VecG.isFusion (k := ℂ) (ω := carryReverse)
  exact not_isMoritaEquivalent_carry_reverse (ω' := carryReverse) (fun _ _ _ => rfl)
    ((isDualViaModuleCategory_iff ℂ _ _).1 h)

/-- Non-example. Their centres are not braided equivalent. -/
theorem not_haveBraidedEquivalentCentres_carry_reverse :
    ¬ HaveBraidedEquivalentCentres ℂ vecCarry (VecG ℂ carryReverse) := fun h => by
  have := VecG.isFusion (k := ℂ)
    (ω := mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)
  exact not_isBraidedEquivalent_drinfeldCenter_carry_reverse (ω' := carryReverse)
    (fun _ _ _ => rfl) ((haveBraidedEquivalentCentres_iff ℂ _ _).1 h)

/-- Those centres are tensor equivalent, so the braiding matters. -/
theorem isTensorEquivalent_centres_carry_reverse :
    IsTensorEquivalent ℂ (DrinfeldCenter vecCarry) (DrinfeldCenter (VecG ℂ carryReverse)) :=
  isTensorEquivalent_drinfeldCenter_of_reverse fun _ _ _ => rfl

section Zero

variable {k' : Type w} [Field k']
  {C' : Type u₁} [Category.{v₁} C'] [Preadditive C'] [Linear k' C'] [MonoidalCategory C']
  {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [Linear k' D'] [MonoidalCategory D']

/-- Non-example. A category in which the identity of the unit object is zero is dual to nothing,
since an indecomposable module category has an object that is not zero. -/
theorem not_isDualViaModuleCategory_zero (hD : 𝟙 (𝟙_ D') = 0) :
    ¬ IsDualViaModuleCategory.{u₃} k' C' D' := fun ⟨_, _, _, _, _, _, _, _, hM, h⟩ =>
  hM.1 (isZero_of_isTensorEquivalent_oppositeDualCat hD h)

end Zero

end RefAgreement.Morita.MoritaIffCentreTests
