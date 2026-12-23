import Canon.FieldTheoryResults.BVBFV.TorsionFactor
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalBases
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BasisChange

/-!
# Tests for the torsion factor

* `torsionOrder` is the power of `ħ` in the phase: `phase d ħ β = phase d 1 β · ħ ^ order`;
* the factor is unique, never zero, one for no components and multiplicative in them;
* for one component its value at `ħ` is `T_M = ξ τ`, and it changes with the bases by the inverse
  Berezinian for every component;
* on the interval without an `A`-end it is `(phase · |c|⁻¹) ^ N` in the coordinates of the
  constant `c`.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.TorsionFactorSanity

open scoped Manifold ContDiff
open Module _root_.BVBFV

set_option maxSynthPendingDepth 3

/-! ### The order of the phase -/

/-- One class in each degree of a curve, and one of degree two in dimension three. -/
theorem torsionOrder_values :
    torsionOrder 1 (Pi.single 0 1) = 0 ∧ torsionOrder 1 (Pi.single 1 1) = 1 ∧
      torsionOrder 3 (Pi.single 2 1) = -2 ∧ torsionOrder 3 (Pi.single 3 2) = 6 := by
  simp [torsionOrder, Finset.sum_range_succ]

/-- Classes above the dimension are not counted. -/
theorem torsionOrder_of_lt : torsionOrder 1 (Pi.single 2 1) = 0 := by
  simp [torsionOrder, Finset.sum_range_succ]

/-- The order is additive in the Betti numbers. -/
theorem torsionOrder_add (d : ℕ) (β β' : ℕ → ℕ) :
    torsionOrder d (β + β') = torsionOrder d β + torsionOrder d β' := by
  simp [torsionOrder, mul_add, Finset.sum_add_distrib]

/-- **The phase is a monomial in `ħ` of this order.** -/
theorem phase_eq_mul_zpow (d : ℕ) {ħ : ℝ} (hħ : 0 < ħ) (β : ℕ → ℕ) :
    phase d ħ β = phase d 1 β * (ħ : ℂ) ^ torsionOrder d β := by
  have h1 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h2 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  have key : phaseExponent d β (-(1 / 4)) + phaseExponent d β (1 / 4) =
      (torsionOrder d β : ℂ) := by
    simp only [phaseExponent, torsionOrder, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h3 : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have split : ∀ e : ℂ, ((ħ : ℂ) * -Complex.I) ^ e = (ħ : ℂ) ^ e * (-Complex.I) ^ e := fun e => by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h2 h3), Complex.cpow_def_of_ne_zero h2,
      Complex.cpow_def_of_ne_zero h3, Complex.log_ofReal_mul hħ h3, Complex.ofReal_log hħ.le,
      add_mul, Complex.exp_add]
  simp only [phase, mul_one, Complex.ofReal_one]
  rw [show ((2 * Real.pi * ħ : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * (ħ : ℂ) by push_cast; ring,
    Complex.mul_cpow_ofReal_nonneg (by positivity) hħ.le,
    show -Complex.I * (ħ : ℂ) = (ħ : ℂ) * -Complex.I by ring,
    split,
    ← Complex.cpow_intCast, ← key, Complex.cpow_add _ _ h2]
  ring

/-! ### Values and properties -/

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} {c : ResidualBases gf}

/-- The factor is determined. -/
theorem isTorsionFactor_unique {N : ℕ} {κ κ' : LaurentSeries ℂ}
    (h : IsTorsionFactor c N κ) (h' : IsTorsionFactor c N κ') : κ = κ' := by
  obtain ⟨k, b, t, hb, ht, rfl⟩ := h
  obtain ⟨k', b', t', hb', ht', rfl⟩ := h'
  obtain rfl : k = k' := by
    funext p
    by_cases hp : p < n + 2
    · obtain ⟨e, -⟩ := hb ⟨p, hp⟩
      obtain ⟨e', -⟩ := hb' ⟨p, hp⟩
      exact e.trans e'.symm
    · have hsub : Subsingleton (P.cohomologyA p) :=
        ⟨fun x y => (P.cohomologyA_eq_zero (by omega) x).trans
          (P.cohomologyA_eq_zero (by omega) y).symm⟩
      have z : ∀ m : ℕ, Basis (Fin m) ℝ (P.cohomologyA p) → m = 0 := fun m v => by
        by_contra hm
        exact v.ne_zero ⟨0, Nat.pos_of_ne_zero hm⟩ (Subsingleton.elim _ _)
      rw [z _ (b p), z _ (b' p)]
  obtain rfl : b = b' := by
    funext p
    refine Basis.eq_of_apply_eq fun j => ?_
    by_cases hp : p < n + 2
    · obtain ⟨e, he⟩ := hb ⟨p, hp⟩
      obtain ⟨e', he'⟩ := hb' ⟨p, hp⟩
      exact (he j).trans (he' j).symm
    · exact (P.cohomologyA_eq_zero (by omega) _).trans (P.cohomologyA_eq_zero (by omega) _).symm
  rw [ht.unique ht']

/-- The phase does not vanish. -/
theorem phase_one_ne_zero (d : ℕ) (β : ℕ → ℕ) : phase d 1 β ≠ 0 :=
  mul_ne_zero ((Complex.cpow_ne_zero_iff).2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity))))
    ((Complex.cpow_ne_zero_iff).2 (Or.inl (by simp)))

/-- The factor does not vanish. -/
theorem isTorsionFactor_ne_zero {N : ℕ} {κ : LaurentSeries ℂ} (h : IsTorsionFactor c N κ) :
    κ ≠ 0 := by
  obtain ⟨k, b, t, -, ht, rfl⟩ := h
  refine HahnSeries.single_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ ?_))
  · exact phase_one_ne_zero _ _
  · exact Complex.ofReal_ne_zero.2 ht.pos.ne'

/-- Without components it is one. -/
theorem isTorsionFactor_zero {N : ℕ} {κ : LaurentSeries ℂ} (h : IsTorsionFactor c N κ) :
    IsTorsionFactor c 0 1 := by
  obtain ⟨k, b, t, hb, ht, -⟩ := h
  exact ⟨k, b, t, hb, ht, by simp [← HahnSeries.single_zero_one]⟩

/-- The factor for `N` components is the `N`th power of that for one. -/
theorem isTorsionFactor_pow {κ : LaurentSeries ℂ} (h : IsTorsionFactor c 1 κ) (N : ℕ) :
    IsTorsionFactor c N (κ ^ N) := by
  obtain ⟨k, b, t, hb, ht, rfl⟩ := h
  exact ⟨k, b, t, hb, ht, by simp [HahnSeries.single_pow]⟩

/-- **For one component it is `T_M = ξ τ`:** a monomial whose value at `ħ > 0` is the phase at `ħ`
times the torsion in bases of classes of `c`. -/
theorem isTorsionFactor_one_value {κ : LaurentSeries ℂ} (h : IsTorsionFactor c 1 κ) :
    ∃ (k : ℕ → ℕ) (b : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)) (t : ℝ) (o : ℤ),
      (∀ p : Fin (n + 2), ∀ j, ∃ i, b p j = c.basisA p i) ∧
        IsRelativeTorsion P b t ∧ κ = HahnSeries.single o (κ.coeff o) ∧
          ∀ ħ : ℝ, 0 < ħ → κ.coeff o * (ħ : ℂ) ^ o = phase (n + 1) ħ k * t := by
  obtain ⟨k, b, t, hb, ht, rfl⟩ := h
  refine ⟨k, b, t, torsionOrder (n + 1) k, fun p j => ?_, ht, by simp, fun ħ hħ => ?_⟩
  · obtain ⟨e, he⟩ := hb p
    exact ⟨Fin.cast e j, he j⟩
  rw [phase_eq_mul_zpow _ hħ, Nat.cast_one, one_mul, HahnSeries.coeff_single_same, pow_one]
  ring

open QuantisationTheory.BVBFV in
/-- **Berezinian law:** a change of the classes by `θ` multiplies the factor by
`∏ p, |det θ p| ^ ((-1) ^ (p + 1))` for each of the `N` components, whatever the gauge fixings. -/
theorem isTorsionFactor_change {gf' : GaugeFixing P} {c' : ResidualBases gf'} {N : ℕ}
    {κ κ' : LaurentSeries ℂ} (h : IsTorsionFactor c N κ) (h' : IsTorsionFactor c' N κ') :
    κ' = HahnSeries.single 0 ((basisFactor c c' ^ N : ℝ) : ℂ) * κ :=
  torsionFactor_change c c' h h'

/-! ### The interval -/

open IntervalModel IntervalEdge IntervalWitness

/-- **The factor of the interval, in the coordinates of the constant `a`, is
`(phase · |a|⁻¹) ^ N`.** -/
theorem isTorsionFactor_interval (a : ℝˣ) (N : ℕ) :
    IsTorsionFactor (bases a) N
      (HahnSeries.single (0 : ℤ) ((phase 1 1 bettiNone * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)) ^ N)) :=
  ⟨bettiNone, basesNone a.ne_zero, |(a : ℝ)|⁻¹, bases_match a, isRelativeTorsion a.ne_zero,
    by simp [torsionOrder, Finset.sum_range_succ, bettiNone]⟩

/-- **With two `A`-ends the factor has `ħ` to the number of components.** -/
theorem isTorsionFactor_two_ends (N : ℕ) :
    IsTorsionFactor basesTwo N (HahnSeries.single (N : ℤ) (phase 1 1 bettiBoth ^ N)) :=
  ⟨bettiBoth, basesBoth one_ne_zero, 1, basesTwo_match, isRelativeTorsion_two,
    by simp [torsionOrder, Finset.sum_range_succ, bettiBoth]⟩

/-- With two `A`-ends the factor is not free of `ħ`. -/
theorem not_isTorsionFactor_two_ends_order :
    ¬ IsTorsionFactor basesTwo 1 (HahnSeries.single (0 : ℤ) (phase 1 1 bettiBoth)) := fun h => by
  have e := isTorsionFactor_unique h (isTorsionFactor_two_ends 1)
  have e' := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) e
  simp only [HahnSeries.coeff_single_same, Nat.cast_one,
    HahnSeries.coeff_single_of_ne (zero_ne_one (α := ℤ))] at e'
  exact phase_one_ne_zero 1 bettiBoth e'

/-- Doubling the constant halves the factor of one component: it is no half-density of weight
zero. -/
theorem not_isTorsionFactor_scaled :
    ¬ IsTorsionFactor (bases (Units.mk0 2 two_ne_zero)) 1
      (HahnSeries.single (0 : ℤ) (phase 1 1 bettiNone)) := fun h => by
  have e := isTorsionFactor_unique h (isTorsionFactor_interval _ 1)
  have e' := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) e
  simp only [HahnSeries.coeff_single_same, pow_one, Units.val_mk0] at e'
  have hne := phase_one_ne_zero 1 bettiNone
  norm_num at e'
  exact hne (by linear_combination 2 * e')

/-- For no components the factor does not remember the torsion. -/
theorem not_isTorsionFactor_no_components :
    ¬ IsTorsionFactor (bases (Units.mk0 2 two_ne_zero)) 0
      (HahnSeries.single (0 : ℤ) ((2⁻¹ : ℝ) : ℂ)) := fun h => by
  have e := isTorsionFactor_unique h (isTorsionFactor_interval _ 0)
  have e' := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) e
  simp only [HahnSeries.coeff_single_same, pow_zero] at e'
  norm_num at e'

end FieldTheoryResults.BVBFV.TorsionFactorSanity

end
