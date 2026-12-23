/-
The unitary structure of the quotient of the tilting modules at a level.
-/
import Canon.Bridge.Proofs.QuantumGroup.LevelRoot
import Canon.Bridge.Proofs.QuantumGroup.RibbonTransfer
import Canon.Bridge.Proofs.QuantumGroup.TiltingEquivalence
import Canon.Lemmas.Tilting.Ribbon.Trace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelCategory.Dimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.LevelPair

/-!
# The unitary model of a level

For the Cartan datum of a simple Lie algebra and a level the other part of the library constructs a unitary
modular category which is the quotient of all its tilting modules, with the braiding and the twist
of the R-matrix, by the negligible morphisms.  These are the tilting modules of this library, with
the same braiding and twist, so the quotient of this library has a unitary modular model with
positive dimensions.

## Main statements

* `Tilting.exists_ribbonEquivalence_levelCategory`, `Tilting.exists_equivalence_levelCategory`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Tilting

open QuantumGroup

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

section Level

open Canon (LusztigSpecialisation)
open Canon.LusztigSpecialisation (tiltingModules)

attribute [local instance] Canon.DualClosed.rightRigidCategory

variable {s : ℂˣ} [Fact C.IsFiniteType] [(isTilting C (s ^ C.index)).IsMonoidal]
  [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
  [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
  {θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
    𝟭 (isTilting C (s ^ C.index)).FullSubcategory}

/-- A category that the other part of the library presents as the quotient of all its tilting modules, with
the braiding and the twist of the R-matrix, is equivalent to the quotient of this library. -/
theorem exists_equivalence_of_rMatrix (hrib : IsRibbonStructure C s (fun X Y => β_ X Y) θ)
    (hd : ∃ i, C.d i = 1)
    {ζ r : ℂˣ} (hζ : ζ = s ^ C.index) (hr : r = s ^ (C.index / C.toOther.weightDenominator))
    [(tiltingModules C.toOther ζ).IsMonoidal]
    [Canon.IsClosedUnderRightDuals (tiltingModules C.toOther ζ)]
    [BraidedCategory (tiltingModules C.toOther ζ).FullSubcategory]
    [Canon.RibbonCategory (tiltingModules C.toOther ζ).FullSubcategory]
    (hβ : ∀ w : List I, C.toOther.IsLongestWord w →
      ∀ X Y : (tiltingModules C.toOther ζ).FullSubcategory,
        Canon.LusztigSpecialisation.IsRMatrixCommutor C.toOther ζ r w X.obj Y.obj
          (β_ X Y).hom.hom.hom.hom.hom)
    (hθ : ∀ w : List I, C.toOther.IsLongestWord w →
      ∀ X : (tiltingModules C.toOther ζ).FullSubcategory,
        Canon.LusztigSpecialisation.IsInverseRibbonAction C.toOther ζ r w X.obj
          (Canon.RibbonCategory.twist X).hom.hom.hom.hom.hom)
    {P : ObjectProperty (tiltingModules C.toOther ζ).FullSubcategory} (hP : ∀ X, P X)
    {U : Type 1} [Category.{0} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
    [BraidedCategory U] [RightRigidCategory U] [Canon.RibbonCategory U]
    (hQ : Canon.IsQuotientSubcategory ℂ P U) :
    ∃ (F : U ⥤ (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient)
      (_ : F.Braided), F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
      ∀ X, F.map (Canon.RibbonCategory.twist X).hom =
        (TensorIdeal.Quotient.natIsoId
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ).hom.app
            (F.obj X) := by
  subst hζ hr
  obtain ⟨w, hw⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C
    (Fact.out : C.IsFiniteType)
  have hw' := C.isLongestWord_toOther hw
  let Φ := TensorCat.restrictSubcategory (RestrictedUq.otherFunctor C (s ^ C.index))
    (isTilting_iff_otherFunctor C (s ^ C.index))
  exact exists_equivalence_quotient_negligible hrib.isRibbon
    (fun f => hrib.ribbonTrace_eq_leftTrace f)
    (fun X Y => (RestrictedUq.eq_braiding_of_isRMatrixCommutor hd hw
      (hβ w hw' (Φ.obj X) (Φ.obj Y))).trans (hrib.braiding_hom_val hw X Y).symm)
    (fun X => (RestrictedUq.eq_twist_of_isInverseRibbonAction hd hw
      (hθ w hw' (Φ.obj X))).trans (hrib.twist_hom_val hw X).symm)
    hP hQ

/-- With the braiding and the twist of the R-matrix, the quotient of the tilting modules at a
level by the negligible morphisms is braided linear equivalent to a modular category of the other
part of the library that is unitary with positive dimensions, by an equivalence
which preserves the twist. -/
theorem exists_ribbonEquivalence_levelCategory (hC : C.IsSimple) (k : ℕ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)))
    (hrib : IsRibbonStructure C s (fun X Y => β_ X Y) θ) :
    ∃ (U : Type 1) (_ : Category.{0} U) (_ : Abelian U) (_ : Linear ℂ U) (_ : MonoidalCategory U)
      (_ : MonoidalPreadditive U) (_ : MonoidalLinear ℂ U) (_ : RigidCategory U)
      (_ : BraidedCategory U) (_ : Canon.RibbonCategory U) (_ : Canon.IsModularCategory ℂ U)
      (F : U ⥤ (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient)
      (_ : F.Braided),
      Canon.IsUnitary U ∧ Canon.HasPositiveDimensions U ∧
        F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
        ∀ X, F.map (Canon.RibbonCategory.twist X).hom =
          (TensorIdeal.Quotient.natIsoId
            (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ).hom.app
              (F.obj X) := by
  have hD := C.isNormalisedSimple_toOther hC
  obtain ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, -, hU, hunit⟩ :=
    Canon.LusztigSpecialisation.exists_levelCategory_isUnitary hD
      (κ := k + C.toOther.dualCoxeterNumber) (Nat.le_add_left _ _) rfl
  have hpos : Canon.HasPositiveDimensions U :=
    Canon.LusztigSpecialisation.hasPositiveDimensions_of_isLevelCategory hD (dvd_mul_right _ _)
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hU
  obtain ⟨-, -, -, -, _, _, _, _, hβ, hθ, hQ⟩ := hU
  obtain ⟨G, hb, hG, hG', hG'', hθG⟩ := exists_equivalence_of_rMatrix hrib hC.2.2
    (CartanDatum.levelRoot_toOther_pow_weightDenominator hC k hs)
    (CartanDatum.levelRoot_toOther_eq_zpow hC k hs) hβ hθ (fun X μ _ => Set.mem_univ μ) hQ
  exact ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, G, hb, hunit, hpos, hG, hG', hG'', hθG⟩

/-- With the braiding and the twist of the R-matrix, the quotient of the tilting modules at a
level by the negligible morphisms is braided linear equivalent to a modular category of the other
part of the library that is unitary with positive dimensions. -/
theorem exists_equivalence_levelCategory (hC : C.IsSimple) (k : ℕ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)))
    (hrib : IsRibbonStructure C s (fun X Y => β_ X Y) θ) :
    ∃ (U : Type 1) (_ : Category.{0} U) (_ : Abelian U) (_ : Linear ℂ U) (_ : MonoidalCategory U)
      (_ : MonoidalPreadditive U) (_ : MonoidalLinear ℂ U) (_ : RigidCategory U)
      (_ : BraidedCategory U) (_ : Canon.RibbonCategory U) (_ : Canon.IsModularCategory ℂ U)
      (F : U ⥤ (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient)
      (_ : F.Braided),
      Canon.IsUnitary U ∧ Canon.HasPositiveDimensions U ∧
        F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ := by
  obtain ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, G, hb, hunit, hpos, hG, hG', hG'', -⟩ :=
    exists_ribbonEquivalence_levelCategory hC k hs hrib
  exact ⟨U, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, G, hb, hunit, hpos, hG, hG', hG''⟩

end Level

end Tilting

end
