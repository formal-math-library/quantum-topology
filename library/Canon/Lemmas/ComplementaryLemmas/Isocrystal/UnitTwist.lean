import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.WittVector.FrobeniusFractionField
import Mathlib.RingTheory.WittVector.Isocrystal

/-!
# A one-dimensional isocrystal of slope zero without a fixed vector

Let `K₀` be the field of fractions of the Witt vectors of a perfect field `k` of characteristic `p`,
with its Frobenius `σ`. The isocrystal `K₀` with `φ = (1 + p) σ` has slope `0`. Over an
algebraically closed field it has a vector with `φ b = b`; over the field with `p` elements `σ` is
the identity, and `φ b = b` only for `b = 0`.

## Main definitions

* `ComplementaryLemmas.Isocrystal.UnitTwist`: the isocrystal.

## Main results

* `ComplementaryLemmas.Isocrystal.valuation_frobenius`: `σ` preserves the valuation.
* `ComplementaryLemmas.Isocrystal.exists_frobenius_unitTwist_eq`: the fixed vector over an algebraically
  closed field.
* `ComplementaryLemmas.Isocrystal.eq_zero_of_frobenius_unitTwist_eq`: there is none over `𝔽_p`.
-/

set_option backward.isDefEq.respectTransparency.types false

open IsDedekindDomain WittVector
open scoped Isocrystal

noncomputable section

namespace ComplementaryLemmas.Isocrystal

variable (p : ℕ) [Fact p.Prime]

section General

variable (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

theorem valuation_p_zpow (n : ℤ) : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation
    K(p, k) ((p : K(p, k)) ^ n) = WithZero.exp (-n) := by
  have h : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
      (p : K(p, k)) = WithZero.exp (-1 : ℤ) := by
    rw [show (p : K(p, k)) = algebraMap (WittVector p k) K(p, k) (p : WittVector p k) from
      (map_natCast _ _).symm, HeightOneSpectrum.valuation_of_algebraMap]
    exact (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).intValuation_singleton
      (WittVector.irreducible p).ne_zero
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible p))
  rw [map_zpow₀, h, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one]

/-- The Frobenius of `K₀` preserves the valuation. -/
theorem valuation_frobenius (x : K(p, k)) :
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k) (φ(p, k) x) =
      (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k) x := by
  have h : ∀ a : WittVector p k, (IsDiscreteValuationRing.maximalIdeal
      (WittVector p k)).intValuation (WittVector.frobeniusEquiv p k a) =
      (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).intValuation a := fun a => by
    by_cases ha : a = 0
    · simp only [ha, map_zero]
    obtain ⟨n, u, rfl⟩ := exists_eq_pow_p_mul' a ha
    simp only [map_mul, map_pow, map_natCast]
    congr 1
    rw [HeightOneSpectrum.intValuation_eq_one_iff.2, HeightOneSpectrum.intValuation_eq_one_iff.2]
    · exact (IsLocalRing.notMem_maximalIdeal).2 u.isUnit
    · exact (IsLocalRing.notMem_maximalIdeal).2 (u.isUnit.map _)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) x
  change (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
    (FractionRing.frobenius p k _) = _
  simp only [FractionRing.frobenius, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, h]

theorem valuation_p_add_one : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation
    K(p, k) ((p + 1 : ℕ) : K(p, k)) = 1 := by
  rw [show ((p + 1 : ℕ) : K(p, k)) = algebraMap (WittVector p k) K(p, k) ((p + 1 : ℕ) : _) from
    (map_natCast _ _).symm, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro h
  have hp : (p : WittVector p k) ∈ IsLocalRing.maximalIdeal (WittVector p k) :=
    (IsLocalRing.mem_maximalIdeal _).2 (WittVector.irreducible p).not_isUnit
  refine (IsLocalRing.maximalIdeal.isMaximal (WittVector p k)).ne_top
    ((Ideal.eq_top_iff_one _).2 ?_)
  have h1 := Ideal.sub_mem _ h hp
  rwa [Nat.cast_succ, add_sub_cancel_left] at h1

theorem p_add_one_ne_zero : ((p + 1 : ℕ) : K(p, k)) ≠ 0 := fun h => by
  have := valuation_p_add_one p k
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- `K₀` with the Frobenius `φ = (1 + p) σ`. -/
def UnitTwist : Type _ := K(p, k)
deriving AddCommGroup, Module K(p, k)

instance : Isocrystal p k (UnitTwist p k) where
  frob := (FractionRing.frobenius p k).toSemilinearEquiv.trans
    (LinearEquiv.smulOfNeZero _ _ _ (p_add_one_ne_zero p k))

/-- Over an algebraically closed field `K₀` with `φ = (1 + p) σ` has a vector with `φ b = b`. -/
theorem exists_frobenius_unitTwist_eq [IsAlgClosed k] :
    ∃ b : K(p, k), b ≠ 0 ∧ φ(p, k) b * ((p + 1 : ℕ) : K(p, k)) = b := by
  obtain ⟨b, hb, m, hbm⟩ := exists_frobenius_solution_fractionRing p (p_add_one_ne_zero p k)
  replace hbm : φ(p, k) b * ((p + 1 : ℕ) : K(p, k)) = (p : K(p, k)) ^ m * b := hbm
  refine ⟨b, hb, ?_⟩
  have h := congrArg
    ((IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)) hbm
  rw [map_mul, map_mul, valuation_frobenius, valuation_p_add_one, mul_one, valuation_p_zpow] at h
  have h1 : WithZero.exp (-m) = WithZero.exp 0 := by
    rw [WithZero.exp_zero]
    exact mul_right_cancel₀ ((Valuation.ne_zero_iff _).2 hb) (h.symm.trans (one_mul _).symm)
  rw [hbm, neg_eq_zero.1 (WithZero.exp_injective h1), zpow_zero, one_mul]

end General

/-- The Frobenius of the field of fractions of the Witt vectors of `𝔽_p` is the identity. -/
theorem frobenius_zmod (x : K(p, ZMod p)) : φ(p, ZMod p) x = x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p (ZMod p)) x
  change FractionRing.frobenius p (ZMod p) _ = _
  simp only [FractionRing.frobenius, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    WittVector.frobeniusEquiv_apply, frobenius_zmodp]

/-- Over `𝔽_p` the isocrystal `K₀` with `φ = (1 + p) σ` has no vector with `φ b = b` but zero. -/
theorem eq_zero_of_frobenius_unitTwist_eq (d : UnitTwist p (ZMod p))
    (hd : Isocrystal.frobenius p (ZMod p) d = d) : d = 0 := by
  replace hd : ((p + 1 : ℕ) : K(p, ZMod p)) * φ(p, ZMod p) d = d := hd
  rw [frobenius_zmod, Nat.cast_succ, add_mul, one_mul, add_eq_right] at hd
  exact (mul_eq_zero.1 hd).resolve_left (FractionRing.p_nonzero p (ZMod p))

end ComplementaryLemmas.Isocrystal
