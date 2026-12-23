/-
Rescaling a boundary field by a series in the Planck constant.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.DeRhamOperator
import Canon.Lemmas.FieldTheoryResults.BVBFV.LetterOperators
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.LaplacianCommutes

/-!
# Rescaling a boundary field

The value of a state on a list of variables may be multiplied by `1 + t ħ` for each field of one
letter.  This commutes with the de Rham differential and with the Laplacian of the residual fields,
and its derivative in `t` counts the fields.

## Main definitions

* `FieldTheoryResults.BVBFV.rescaleOperator`: the operator.

## Main results

* `FieldTheoryResults.BVBFV.hasDerivWithinAt_scalingPower`: the derivative of a power of `1 + t ħ`.
* `FieldTheoryResults.BVBFV.commute_deRhamOperator_factorOperator`,
  `FieldTheoryResults.BVBFV.commute_stateLaplacian_factorOperator`: factors commute with both operators.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- The powers of `1 + t ħ` have no negative powers of `ħ`. -/
theorem coeff_scalingPower_eq_zero (t : ℝ) (m : ℕ) :
    ∀ e < 0, ((1 + HahnSeries.single 1 (t : ℂ) : LaurentSeries ℂ) ^ m).coeff e = 0 := by
  induction m with
  | zero => exact fun e he => by rw [pow_zero, HahnSeries.coeff_one, if_neg he.ne]
  | succ m ih =>
    refine fun e he => coeff_mul_eq_zero (k := 0) (m := 0) ih (fun i hi => ?_) (by omega)
    rw [HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg hi.ne, HahnSeries.coeff_single_of_ne
      (by omega), add_zero]

/-- Their derivative in `t`, coefficient by coefficient. -/
theorem hasDerivWithinAt_scalingPower (m : ℕ) (x : LaurentSeries ℂ) (e : ℤ) (t : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun r : ℝ => ((1 + HahnSeries.single 1 (r : ℂ)) ^ m * x).coeff e)
      ((HahnSeries.single 1 1 * (1 + HahnSeries.single 1 (t : ℂ))⁻¹ *
        ((m : LaurentSeries ℂ) * ((1 + HahnSeries.single 1 (t : ℂ)) ^ m * x)) :
          LaurentSeries ℂ).coeff e) s t := by
  have hz := (scalingSeries t).1
  induction m generalizing e with
  | zero => simpa using hasDerivWithinAt_const t s (x.coeff e)
  | succ m ih =>
    have h1 : ∀ r : ℝ, ((1 + HahnSeries.single 1 (r : ℂ)) ^ (m + 1) * x).coeff e =
        ((1 + HahnSeries.single 1 (r : ℂ)) ^ m * x).coeff e +
          (r : ℂ) * ((1 + HahnSeries.single 1 (r : ℂ)) ^ m * x).coeff (e - 1) := fun r => by
      rw [pow_succ', mul_assoc, add_mul, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul]
    have h2 := (ih e).add
      ((Complex.ofRealCLM.hasDerivWithinAt (x := t) (s := s)).mul (ih (e - 1)))
    refine (h2.congr_deriv ?_).congr (fun r _ => h1 r) (h1 t)
    set z : LaurentSeries ℂ := 1 + HahnSeries.single 1 (t : ℂ) with hz'
    set y := z ^ m * x
    set w := HahnSeries.single 1 1 * z⁻¹ * ((m : LaurentSeries ℂ) * y) with hw
    have h3 : HahnSeries.single 1 1 * z⁻¹ * (((m + 1 : ℕ) : LaurentSeries ℂ) * (z ^ (m + 1) * x)) =
        w + (HahnSeries.single 1 1 * y + HahnSeries.single 1 (t : ℂ) * w) := by
      have h4 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      have h5 : HahnSeries.single 1 (t : ℂ) = z - 1 := by rw [hz', add_sub_cancel_left]
      rw [h5, hw, pow_succ', mul_assoc z]
      push_cast
      linear_combination (HahnSeries.single 1 1 * y) * h4
    rw [h3, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single_mul,
      HahnSeries.coeff_single_mul]
    rfl

section Operators

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}
  (z : Multiset (Bool × Multiset ι) → LaurentSeries ℂ) (hz : ∀ s, ∀ e < 0, (z s).coeff e = 0)

/-- Factors that depend on the letters commute with `Ω₀`. -/
theorem commute_deRhamOperator_factorOperator :
    Commute (deRhamOperator P ι deg) (factorOperator P.boundaryOrientation z hz) := by
  refine LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)
  show HahnSeries.single 1 _ * fieldDerivation (fun l => z (compositeLetters l) * F.1 l) l =
    z (compositeLetters l) * (HahnSeries.single 1 _ * fieldDerivation F.1 l)
  rw [QuantisationTheory.BVBFV.fieldDerivation_eq_derivation_fieldMap P.isClopen_aPart,
    QuantisationTheory.BVBFV.fieldDerivation_eq_derivation_fieldMap P.isClopen_aPart,
    QuantisationTheory.BVBFV.derivation_fieldMap_congr P.isClopen_aPart l
      (g := z (compositeLetters l) • F.1) fun m hm => ?_, derivation_smul]
  · exact mul_left_comm _ _ _
  · refine congrArg (fun s => z s * F.1 m) ?_
    have h : ∀ l : List (compositeSpace n P.N ι ρ P.aPart deg).Point, compositeLetters l =
        ((l.map fun x => CompositeIndex.block? x.1).filterMap
          (Option.map fun b => (b.1, (b.2 : Multiset ι))) : Multiset (Bool × Multiset ι)) :=
      fun l => by rw [List.filterMap_map]; rfl
    rw [h, h, hm]

variable [Fintype ι] (W : ResidualSpace P)

/-- They commute with the Laplacian. -/
theorem commute_stateLaplacian_factorOperator :
    Commute (QuantisationTheory.BVBFV.stateLaplacian ι W)
      (factorOperator P.boundaryOrientation z hz) := by
  refine LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)
  show QuantisationTheory.BVBFV.NormalisedMaster.laplacian W (fun l => z (compositeLetters l) * F.1 l)
    l = z (compositeLetters l) * QuantisationTheory.BVBFV.NormalisedMaster.laplacian W F.1 l
  simp only [QuantisationTheory.BVBFV.NormalisedMaster.laplacian, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _

end Operators

/-- **Rescaling a boundary field**: the factor `1 + t ħ` for each field of one letter. -/
def rescaleOperator {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ} (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
    (i : ι) (t : ℝ) : Module.End (LaurentSeries ℂ) (boundedOrderStates ι ρ aPart deg oN) :=
  factorOperator oN (fun s => (1 + HahnSeries.single 1 (t : ℂ)) ^ s.count (inA, {i}))
    fun _ => coeff_scalingPower_eq_zero t _

end FieldTheoryResults.BVBFV
