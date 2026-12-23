import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Bridge.Proofs.TensorCat.Unitary
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Mext.Charge
import Canon.Lemmas.ModularExtension.Mext.ProductSide
import Canon.Lemmas.ModularExtension.Unitarise
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.Modular.TwistCriterion
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical

/-!
# Super-modular categories and modular extensions in the two parts of the library

A super-modular category in the sense of `TensorCat.IsSuperModular` is one in the sense of
`Canon.IsSuperModular`, for the ribbon structure of its twist, and a unitary minimal modular
extensions in the sense of `Canon.MinimalModularExtension` correspond, up to equivalence, to
the modular extensions of `TensorCat.ModularExtension`.

## Main results

* `TensorCat.IsSuperModular.toOtherSuperModular`: the comparison of super-modular categories.
* `TensorCat.natCard_mext_eq_natCard_unitaryMext`: the two sets of classes of extensions are
  equinumerous.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section SuperModularAbelian

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B]
  [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- A super-modular category in the sense of `TensorCat.IsSuperModular` is one in the sense of
`Canon.IsSuperModular`, for the ribbon category of its ribbon structure. -/
theorem IsSuperModular.toOtherSuperModular (h : IsSuperModular B θ) :
    letI := toOtherRibbonCategory θ h.isRibbon
    Canon.IsSuperModular B := by
  let _ := toOtherRibbonCategory θ h.isRibbon
  refine ⟨IsFusion.toOtherFusionCategory ℂ B, isUnitary_other B, fun X hX => ?_, ?_⟩
  · obtain ⟨r, hr, hd⟩ := h.2.1 X hX
    refine ⟨r, hr, ?_⟩
    rw [catDim_toOtherRibbonCategory θ h.isRibbon X, ← hd]
    exact (endScalar_smul_id_eq IsFusion.unit_end (ribbonDim θ X)).symm
  · obtain ⟨δ, hδ, hβ, ⟨e⟩, hall⟩ := h.exists_simple_fermion
    have : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
    exact ⟨δ, ⟨simple_of_tensorIso_unit e e, ⟨e⟩, hβ⟩, hδ, hall⟩

end SuperModularAbelian

section Extension

/-- A unitary minimal modular extension in the sense of `Canon.MinimalModularExtension` is
equivalent, as an extension, to a `TensorCat.ModularExtension`. -/
theorem ModularExtension.exists_of_otherExtension {B : Type u} [Category.{v} B] [Abelian B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    (M : Canon.MinimalModularExtension B) (hM : M.IsUnitaryExtension) :
    ∃ E : ModularExtension B, IsEquivalentExtension E.ι M.incl := by
  let _ := M.ribbon
  have := M.isModular
  have : IsFusion ℂ M.carrier := IsFusion.of_otherFusionCategory ℂ M.carrier
  obtain ⟨⟨U⟩, -⟩ := hM
  obtain ⟨_, _⟩ := exists_isUnitaryModular_of_other U
  exact ⟨{ carrier := M.carrier
           ι := M.incl
           isMinimalExtension :=
            { isFusion := inferInstance
              hasTrivialMugerCenter := IsUnitaryModular.hasTrivialMugerCenter
              additive := inferInstance
              linear := inferInstance
              full := inferInstance
              faithful := inferInstance
              centralizer_map_mugerCenter := M.centralizer_eq } },
    IsEquivalentExtension.refl M.incl⟩

/-- A braided full embedding into a unitary modular category with a positive ribbon structure,
with minimal centralizer, gives a unitary minimal modular extension in the sense of
`Canon.MinimalModularExtension`, equivalent to it as an extension. -/
theorem exists_otherExtension_of_isMinimalExtension {B : Type u} [Category.{v} B] [Abelian B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryModular C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (ι : B ⥤ C) [ι.Braided]
    (hι : IsMinimalExtension ι) :
    ∃ M : Canon.MinimalModularExtension B,
      M.IsUnitaryExtension ∧ IsEquivalentExtension ι M.incl := by
  obtain ⟨hpre, hpos⟩ := (isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ).1 hθ
  let _ := toOtherRibbonCategory θ hpre.2
  have : Canon.IsFusionCategory ℂ C := IsFusion.toOtherFusionCategory ℂ C
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hC : Canon.HasTrivialMuegerCentre C := IsUnitaryModular.hasTrivialMugerCenter
  have hmod : Canon.IsModularCategory ℂ C :=
    Canon.isModularCategory_of_not_muegerCentre ℂ fun X hX hne hm =>
      hne (Canon.hasTrivialMuegerCentre_iff_simple.1 hC X hX hm)
  have := hι.additive
  have := hι.linear
  have := hι.full
  have := hι.faithful
  refine ⟨{ carrier := C, incl := ι, centralizer_eq := hι.centralizer_map_mugerCenter },
    ⟨isUnitary_other C, fun X hX => ?_⟩, IsEquivalentExtension.refl ι⟩
  obtain ⟨r, hr, hd⟩ := hpos X hX
  refine ⟨r, hr, ?_⟩
  rw [catDim_toOtherRibbonCategory θ hpre.2 X, ← hd]
  exact (endScalar_smul_id_eq IsFusion.unit_end (ribbonDim θ X)).symm

/-- A `TensorCat.ModularExtension` is equivalent, as an extension, to a unitary minimal modular
extension in the sense of `Canon.MinimalModularExtension`. -/
theorem ModularExtension.exists_otherExtension {B : Type u} [Category.{v} B] [Abelian B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] (E : ModularExtension B) :
    ∃ M : Canon.MinimalModularExtension B,
      M.IsUnitaryExtension ∧ IsEquivalentExtension E.ι M.incl := by
  obtain ⟨C, ι, hι⟩ := E
  rename_i cC pC lC mC bC fC dC uC brC
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  obtain ⟨R⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  let E : ModularExtension B := { carrier := C, ι := ι, isMinimalExtension := hι }
  obtain ⟨θ, hθ⟩ := @ModularExtension.exists_isPositiveTwist B _ _ _ _ _ E R.toRightRigidCategory
  exact exists_otherExtension_of_isMinimalExtension hθ ι hι

/-- The classes of `TensorCat.ModularExtension`s and the classes of unitary minimal modular
extensions of `Canon.MinimalModularExtension` are equinumerous. -/
theorem natCard_mext_eq_natCard_unitaryMext (B : Type u) [Category.{v} B] [Abelian B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] :
    Nat.card (Mext B) = Nat.card (Canon.UnitaryMext B) := by
  choose M hM hrel using fun E : ModularExtension B => E.exists_otherExtension
  have key : ∀ {P Q : Canon.MinimalModularExtension B},
      P.IsEquivalent Q ↔ IsEquivalentExtension P.incl Q.incl := fun {P Q} =>
    ⟨fun ⟨F, b, ha, hl, he, i, hi⟩ => ⟨F, b, he, ha, hl, i, hi⟩,
      fun ⟨F, b, he, ha, hl, i, hi⟩ => ⟨F, b, ha, hl, he, i, hi⟩⟩
  let f : Mext B → Canon.UnitaryMext B :=
    Quot.lift (fun E => Quotient.mk _ ⟨M E, hM E⟩) fun E E' h =>
      Quotient.sound (key.2 (((hrel E).symm.trans h.isEquivalentExtension).trans (hrel E')))
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · rintro ⟨E⟩ ⟨E'⟩ h
    exact ModularExtension.mk_eq_mk_of_isEquivalentExtension E E'
      (((hrel E).trans (key.1 (Quotient.exact h))).trans (hrel E').symm)
  · intro q
    induction q using Quotient.inductionOn with
    | h N =>
      obtain ⟨E, hE⟩ := ModularExtension.exists_of_otherExtension N.1 N.2
      exact ⟨Mext.mk E, Quotient.sound (key.2 ((hrel E).symm.trans hE))⟩

end Extension

end TensorCat
