/-
Tests for the torsion half-density with a formal Planck constant.
-/
import Canon.FieldTheoryResults.BVBFV.TorsionMonomial
import Canon.FieldTheoryResults.BVBFV.TorsionFactor
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalBases
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsionExistence
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.TorsionBases
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BasisChange

/-!
# Tests for the torsion half-density with a formal `ħ`

In all bases of `H(M, ∂₁M)` there is exactly one monomial, and it is not zero. Its value at `ħ` is
that of the half-density `BVBFV.IsTorsionHalfDensity` in a basis made of the given one and its dual.
Other bases multiply it by the inverse Berezinian. On the interval relative to no end it is free of
`ħ` and inverse to the length of the constant, relative to both ends it has one power of `ħ`. Its
powers are the torsion factors of theories with several components.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.TorsionMonomialSanity

open scoped Manifold ContDiff
open Module _root_.BVBFV

set_option maxSynthPendingDepth 3

/-- Two monomials with the same values at all `ħ > 0` are equal, unless they vanish. -/
theorem single_eq_of_values {m m' : ℤ} {z z' : ℂ} (hz : z ≠ 0)
    (h : ∀ ħ : ℝ, 0 < ħ → z * (ħ : ℂ) ^ m = z' * (ħ : ℂ) ^ m') :
    HahnSeries.single m z = HahnSeries.single m' z' := by
  obtain rfl : z = z' := by simpa using h 1 one_pos
  have h2 := mul_left_cancel₀ hz (h 2 two_pos)
  obtain rfl : m = m' := zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)
    (by exact_mod_cast h2)
  rfl

/-! ### Existence, uniqueness, change of bases -/

variable {n : ℕ} {P : PolarisedManifold n} {r : Fin (n + 2) → ℕ}
  {b : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p)}

/-- The monomial by its order and its coefficient. -/
theorem isTorsionMonomial_iff {T : LaurentSeries ℂ} : IsTorsionMonomial b T ↔
    ∃ (β : ℕ → ℕ) (h : ∀ p, Basis (Fin (β p)) ℝ (P.cohomologyA p)) (t : ℝ),
      (∀ p : Fin (n + 2), ∃ e : β p = r p, ∀ j, h p j = b p (Fin.cast e j)) ∧
      IsRelativeTorsion P h t ∧
      T = HahnSeries.single (∑ j ∈ Finset.range (n + 1 + 1), (j : ℤ) * (-1) ^ (j + 1) * (β j : ℤ))
        (phase (n + 1) 1 β * (t : ℂ)) := by
  constructor
  · rintro ⟨β, h, t, m, z, hb, ht, rfl, hv⟩
    refine ⟨β, h, t, hb, ht, (single_eq_of_values ?_ fun ħ hħ => ?_).symm⟩
    · exact mul_ne_zero (phase_ne_zero _ one_pos _) (Complex.ofReal_ne_zero.2 ht.pos.ne')
    · rw [hv ħ hħ, phase_eq_mul_zpow _ hħ.ne']
      ring
  · rintro ⟨β, h, t, hb, ht, rfl⟩
    refine ⟨β, h, t, _, _, hb, ht, rfl, fun ħ hħ => ?_⟩
    rw [phase_eq_mul_zpow _ hħ.ne']
    ring

open Gauge.IsReidemeisterTorsion in
/-- **It exists in all bases** when `M` has a triangulation of class `C¹` with `∂₁M` a union of
simplices. -/
theorem exists_isTorsionMonomial {K : TriangulationB P.M} (hK : K.IsOfClass (𝓡∂ (n + 1)) 1)
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces K, x ∈ K.simplex s ∧ K.simplex s ⊆ P.incl '' P.aPart)
    (b : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p)) :
    ∃ T, IsTorsionMonomial b T := by
  let β : ℕ → ℕ := fun p => if hp : p < n + 2 then r ⟨p, hp⟩ else 0
  have hβ : ∀ p : Fin (n + 2), β p = r p := fun p => dif_pos p.2
  let h : ∀ p, Basis (Fin (β p)) ℝ (P.cohomologyA p) := fun p =>
    if hp : p < n + 2 then (b ⟨p, hp⟩).reindex (finCongr (hβ ⟨p, hp⟩).symm)
    else
      haveI : Subsingleton (P.cohomologyA p) := ⟨fun x y =>
        (P.cohomologyA_eq_zero (by omega) x).trans (P.cohomologyA_eq_zero (by omega) y).symm⟩
      haveI : IsEmpty (Fin (β p)) := by simp only [β, dif_neg hp]; exact Fin.isEmpty
      Basis.empty _
  obtain ⟨t, ht⟩ := exists_isRelativeTorsion hK hcov (periodsAgree hK) h
  refine ⟨_, isTorsionMonomial_iff.2 ⟨β, h, t, fun p => ⟨hβ p, fun j => ?_⟩, ht, rfl⟩⟩
  simp only [h, dif_pos p.2, Basis.reindex_apply]
  rfl

/-- **It is determined by the bases.** -/
theorem isTorsionMonomial_unique {T T' : LaurentSeries ℂ} (h : IsTorsionMonomial b T)
    (h' : IsTorsionMonomial b T') : T = T' := by
  obtain ⟨β, a, t, ha, ht, rfl⟩ := isTorsionMonomial_iff.1 h
  obtain ⟨β', a', t', ha', ht', rfl⟩ := isTorsionMonomial_iff.1 h'
  obtain rfl : β = β' := funext fun p => by
    rw [← Fintype.card_fin (β p), ← Fintype.card_fin (β' p), ← finrank_eq_card_basis (a p),
      ← finrank_eq_card_basis (a' p)]
  obtain rfl : a = a' := by
    funext p
    refine Basis.eq_of_apply_eq fun j => ?_
    by_cases hp : p < n + 2
    · obtain ⟨e, he⟩ := ha ⟨p, hp⟩
      obtain ⟨e', he'⟩ := ha' ⟨p, hp⟩
      exact (he j).trans (he' j).symm
    · exact (P.cohomologyA_eq_zero (by omega) _).trans (P.cohomologyA_eq_zero (by omega) _).symm
  rw [ht.unique ht']

/-- It is not zero. -/
theorem isTorsionMonomial_ne_zero {T : LaurentSeries ℂ} (h : IsTorsionMonomial b T) : T ≠ 0 := by
  obtain ⟨β, a, t, -, ht, rfl⟩ := isTorsionMonomial_iff.1 h
  exact HahnSeries.single_ne_zero (mul_ne_zero (phase_ne_zero _ one_pos _)
    (Complex.ofReal_ne_zero.2 ht.pos.ne'))

/-- **Its powers are the torsion factors** of theories with several components. -/
theorem isTorsionFactor_iff {gf : GaugeFixing P} {c : ResidualBases gf} {N : ℕ}
    {κ : LaurentSeries ℂ} :
    IsTorsionFactor c N κ ↔ ∃ T, IsTorsionMonomial c.basisA T ∧ κ = T ^ N := by
  constructor
  · rintro ⟨k, h, t, hk, ht, rfl⟩
    exact ⟨_, isTorsionMonomial_iff.2 ⟨k, h, t, hk, ht, rfl⟩,
      by rw [HahnSeries.single_pow, nsmul_eq_mul, torsionOrder]⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨k, h, t, hk, ht, rfl⟩ := isTorsionMonomial_iff.1 hT
    exact ⟨k, h, t, hk, ht, by rw [HahnSeries.single_pow, nsmul_eq_mul, torsionOrder]⟩

/-- **It is the half-density `T_M`:** up to signs the coordinates make a basis `a` of the residual
fields, and the value of the monomial at `ħ > 0` is that of the half-density at `a`. -/
theorem isTorsionMonomial_halfDensity {gf : GaugeFixing P} {c : ResidualBases gf}
    {T : LaurentSeries ℂ} (h : IsTorsionMonomial c.basisA T) :
    ∃ (a : GradedBasis (ResidualFields P)) (m : ℤ) (z : ℂ),
      (∀ g j, ∃ y e, |e| = (1 : ℝ) ∧ c.coordinateVector y = ⟨g, e • a g j⟩) ∧
        T = HahnSeries.single m z ∧
          ∀ ħ : ℝ, 0 < ħ → ∀ D, IsTorsionHalfDensity P ħ D → D a = z * (ħ : ℂ) ^ m := by
  obtain ⟨k, b, t, m, z, hb, ht, rfl, hv⟩ := h
  obtain ⟨a, -, ha, hT⟩ := QuantisationTheory.BVBFV.GluedState.exists_torsionBasis c hb ht
  refine ⟨a, m, z, ha, rfl, fun ħ hħ D h => ?_⟩
  obtain ⟨D', hD', hval⟩ := hT ħ
  rw [h.eq hD', hval, hv ħ hħ]

open QuantisationTheory.BVBFV in
/-- **Berezinian law:** a change of the classes by `θ` multiplies the monomial by
`∏ p, |det θ p| ^ ((-1) ^ (p + 1))`. -/
theorem isTorsionMonomial_change {gf gf' : GaugeFixing P} {c : ResidualBases gf}
    {c' : ResidualBases gf'} {T T' : LaurentSeries ℂ} (h : IsTorsionMonomial c.basisA T)
    (h' : IsTorsionMonomial c'.basisA T') :
    T' = HahnSeries.single 0 ((basisFactor c c' : ℝ) : ℂ) * T := by
  simpa using torsionFactor_change c c' (N := 1) (isTorsionFactor_iff.2 ⟨T, h, (pow_one T).symm⟩)
    (isTorsionFactor_iff.2 ⟨T', h', (pow_one T').symm⟩)

/-! ### The interval -/

open IntervalModel IntervalEdge IntervalWitness

/-- **On the interval, in the basis of the constant `a`, it is `phase · |a|⁻¹`.** -/
theorem isTorsionMonomial_interval (a : ℝˣ) :
    IsTorsionMonomial (bases a).basisA
      (HahnSeries.single (0 : ℤ) (phase 1 1 bettiNone * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ))) :=
  isTorsionMonomial_iff.2 ⟨bettiNone, basesNone a.ne_zero, |(a : ℝ)|⁻¹, bases_match a,
    isRelativeTorsion a.ne_zero, by simp [Finset.sum_range_succ, bettiNone]⟩

/-- The phase of the interval is `(2π) ^ (-1/4) · (-i) ^ (1/4)`, the one of the shift `k = 1`. -/
theorem phase_interval : phase 1 1 bettiNone =
    ((2 * Real.pi : ℝ) : ℂ) ^ (-(1 / 4) : ℂ) * (-Complex.I) ^ (1 / 4 : ℂ) := by
  simp [phase, phaseExponent, Finset.sum_range_succ, bettiNone]

/-- **Relative to both ends it has one power of `ħ`.** -/
theorem isTorsionMonomial_two_ends :
    IsTorsionMonomial basesTwo.basisA (HahnSeries.single (1 : ℤ) (phase 1 1 bettiBoth)) :=
  isTorsionMonomial_iff.2 ⟨bettiBoth, basesBoth one_ne_zero, 1, basesTwo_match,
    isRelativeTorsion_two, by simp [Finset.sum_range_succ, bettiBoth]⟩

/-- Relative to both ends it is not free of `ħ`. -/
theorem not_isTorsionMonomial_two_ends_order :
    ¬ IsTorsionMonomial basesTwo.basisA (HahnSeries.single (0 : ℤ) (phase 1 1 bettiBoth)) :=
  fun h => by
    have e := congrArg (fun s : LaurentSeries ℂ => s.coeff 0)
      (isTorsionMonomial_unique h isTorsionMonomial_two_ends)
    simp only [HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne (zero_ne_one (α := ℤ))] at e
    exact phase_ne_zero 1 one_pos bettiBoth e

/-- Doubling the constant halves it, so it is no number independent of the basis. -/
theorem not_isTorsionMonomial_scaled :
    ¬ IsTorsionMonomial (bases (Units.mk0 2 two_ne_zero)).basisA
      (HahnSeries.single (0 : ℤ) (phase 1 1 bettiNone)) := fun h => by
  have e := congrArg (fun s : LaurentSeries ℂ => s.coeff 0)
    (isTorsionMonomial_unique h (isTorsionMonomial_interval _))
  simp only [HahnSeries.coeff_single_same, Units.val_mk0] at e
  have hne := phase_ne_zero 1 one_pos bettiNone
  norm_num at e
  exact hne (by linear_combination 2 * e)

end FieldTheoryResults.BVBFV.TorsionMonomialSanity

end
