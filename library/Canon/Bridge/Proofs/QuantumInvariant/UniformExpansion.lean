/-
Expansions of level sequences under a change of normalisation.
-/
import Canon.Other.Proofs.Lemmas.Analysis.PhaseExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ModelSum
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Expansions of level sequences under a change of normalisation

The inverse of the scale of a level of `SU(n)` is a power of the square root of the level times a
function analytic in the inverse of the level.  So a uniform expansion in the normalisation of the
other part of the library gives one in the normalisation of this library, which differs by a power of that
scale, written with real phases and with a leading coefficient taken out of each series.

## Main results

* `Canon.HasUniformExpansion.exists_hasPhaseExpansion`: a uniform expansion with half-integral
  exponents as an expansion with one leading exponent.
* `Canon.CartanDatum.exists_eventually_levelScale_inv_pow_eq`: the scale.
* `Canon.HasUniformExpansion.exists_isBigO_levelScale_inv_pow_mul`: the change of normalisation.
-/

noncomputable section

open Filter Asymptotics Finset
open scoped Topology

namespace Canon

variable {N : ℕ} {q : Fin (N + 1) → UnitAddCircle} {Z : ℕ → ℂ}

/-- A uniform expansion with half-integral exponents has a common leading exponent. -/
theorem HasUniformExpansion.exists_hasPhaseExpansion {d : Fin (N + 1) → ℝ}
    {b : Fin (N + 1) → ℕ → ℂ} (hd : ∀ j, ∃ i : ℤ, d j = (i : ℝ) / 2)
    (h : HasUniformExpansion Z q d b) :
    ∃ (D : ℤ) (A : Fin (N + 1) → ℕ → ℂ), HasPhaseExpansion Z q D A := by
  choose i hi using hd
  set D : ℤ := univ.sup' univ_nonempty i with hD
  have hiD : ∀ j, i j ≤ D := fun j => le_sup' i (mem_univ j)
  have hs : ∀ j, ∃ s : ℕ, i j + s = D := fun j => ⟨(D - i j).toNat, by
    rw [Int.toNat_of_nonneg (sub_nonneg.2 (hiD j))]
    ring⟩
  choose s hs using hs
  refine ⟨D, fun j l => if l < s j then 0 else b j (l - s j), fun M => ?_⟩
  have h1 : (fun k => Z k - expansionPartialSum q d b M k) =O[atTop] halfPower (D - M) := by
    refine (h M).trans (.of_bound' ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [halfPower, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hk') _)]
    refine Real.rpow_le_rpow_of_exponent_le hk' ?_
    have : univ.sup' univ_nonempty d ≤ (D : ℝ) / 2 := sup'_le _ _ fun j _ => by
      rw [hi j]
      gcongr
      exact_mod_cast hiD j
    push_cast
    linarith
  have h2 : (fun k => expansionPartialSum q d b M k -
      phasePartialSum q D (fun j l => if l < s j then 0 else b j (l - s j)) M k)
      =O[atTop] halfPower (D - M) := by
    have e : ∀ᶠ k in atTop, expansionPartialSum q d b M k -
        phasePartialSum q D (fun j l => if l < s j then 0 else b j (l - s j)) M k =
        ∑ j, (AddCircle.toCircle (k • q j) : ℂ) *
          ∑ l ∈ (range (M + 1)).filter (fun l => ¬ l + s j < M),
            b j l * halfPower (i j - l) k := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp only [expansionPartialSum, phasePartialSum]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hpow : ∀ l : ℕ, (((k : ℝ) ^ d j : ℝ) : ℂ) *
          (b j l * (((k : ℝ) ^ (-(l : ℝ) / 2) : ℝ) : ℂ)) = b j l * halfPower (i j - l) k := by
        intro l
        rw [mul_left_comm, halfPower, ← Complex.ofReal_mul,
          ← Real.rpow_add (by exact_mod_cast hk), hi j]
        congr 3
        push_cast
        ring
      rw [mul_assoc, ← mul_sub, mul_sum]
      simp only [hpow]
      congr 1
      rw [sub_eq_iff_eq_add', ← sum_filter_add_sum_filter_not (range (M + 1))
        (fun l => l + s j < M)]
      congr 1
      simp only [ite_mul, zero_mul]
      rw [sum_ite, sum_const_zero, zero_add]
      refine sum_nbij' (fun l => l + s j) (fun l => l - s j) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        simp only [mem_filter, mem_range] at hl ⊢
        omega
      · intro l hl
        simp only [mem_filter, mem_range] at hl ⊢
        omega
      · intro l _
        omega
      · intro l hl
        simp only [mem_filter, mem_range] at hl
        omega
      · intro l _
        rw [Nat.add_sub_cancel]
        congr 2
        have := hs j
        push_cast
        omega
    refine IsBigO.congr' ?_ (EventuallyEq.symm e) EventuallyEq.rfl
    exact IsBigO.fun_sum fun j _ => (isBigO_phase_mul _ _).trans <| IsBigO.fun_sum fun l hl =>
      (isBigO_halfPower (by
        simp only [mem_filter, mem_range] at hl
        have := hs j
        omega)).const_mul_left _
  exact (h1.add h2).congr_left fun k => by ring

/-- Real representatives of phases the first of which is zero. -/
theorem exists_real_representatives (hq : q 0 = 0) :
    ∃ r : Fin (N + 1) → ℝ, r 0 = 0 ∧ ∀ j, ((r j : ℝ) : UnitAddCircle) = q j := by
  choose r hr using fun j => QuotientAddGroup.mk_surjective (q j)
  refine ⟨Function.update r 0 0, Function.update_self .., fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rw [Function.update_self, hq, AddCircle.coe_zero]
  · rw [Function.update_of_ne hj]
    exact hr j

/-- A uniform expansion, with real phases and the leading coefficients taken out. -/
theorem HasUniformExpansion.isBigO_sub_sum {r : Fin (N + 1) → ℝ}
    (hr : ∀ j, ((r j : ℝ) : UnitAddCircle) = q j) {i : Fin (N + 1) → ℤ} {b : Fin (N + 1) → ℂ}
    {a : Fin (N + 1) → ℕ → ℂ}
    (h : HasUniformExpansion Z q (fun j => (i j : ℝ) / 2)
      fun j l ↦ if l = 0 then b j else b j * a j l) (L : ℕ) :
    (fun k : ℕ => Z k - ∑ j, Complex.exp (2 * Real.pi * Complex.I * k * r j) *
        (((k : ℝ) ^ ((i j : ℝ) / 2) : ℝ) : ℂ) * b j *
        (1 + ∑ l ∈ Icc 1 L, a j l * (((k : ℝ) ^ (-(l : ℝ) / 2) : ℝ) : ℂ)))
      =O[atTop] fun k : ℕ => (k : ℝ) ^ ((⨆ j, (i j : ℝ) / 2) - (L + 1) / 2) := by
  rw [← sup'_univ_eq_ciSup]
  refine (h L).congr_left fun k => congrArg (Z k - ·) (sum_congr rfl fun j _ => ?_)
  have hexp : (AddCircle.toCircle (k • q j) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * k * r j) := by
    rw [← hr j, ← AddCircle.coe_nsmul, AddCircle.toCircle_apply_mk, Circle.coe_exp, nsmul_eq_mul]
    push_cast
    ring_nf
  rw [hexp, show range (L + 1) = insert 0 (Icc 1 L) by ext; simp; omega, sum_insert (by simp),
    mul_add, mul_add, mul_one, mul_assoc (Complex.exp _) _ (b j), mul_sum, mul_sum]
  congr 1
  · simp [mul_assoc]
  · refine sum_congr rfl fun l hl => ?_
    simp only [if_neg (show l ≠ 0 by simp only [mem_Icc] at hl; omega)]
    ring

namespace CartanDatum

/-- A power of the inverse of the scale of the level `k` of `SU(m + 1)` is a power of
`√(k + m + 1)` times the value at `1 / (k + m + 1)` of a function analytic at zero. -/
theorem exists_eventually_levelScale_inv_pow_eq (m : ℕ) [NeZero m] (e : ℕ) :
    ∃ (F : ℂ → ℂ) (x : ℤ), AnalyticAt ℂ F 0 ∧ ∀ᶠ k in atTop,
      (((levelScale (m + 1) k : ℝ) : ℂ))⁻¹ ^ e =
        halfPower x (k + (m + 1)) * F (((k + (m + 1) : ℕ) : ℂ))⁻¹ := by
  set P := univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2) with hP
  let c : Fin (m + 1) × Fin (m + 1) → ℂ := fun p =>
    Real.pi * (((p.2 : ℕ) : ℂ) - (p.1 : ℕ))
  let H : Fin (m + 1) × Fin (m + 1) → ℂ → ℂ := fun p =>
    dslope (fun t : ℂ => 2 * Complex.sin (c p * t)) 0
  have hHan : ∀ p, AnalyticAt ℂ (H p) 0 := fun p => by
    obtain ⟨s, hs⟩ : AnalyticAt ℂ (fun t : ℂ => 2 * Complex.sin (c p * t)) 0 :=
      analyticAt_const.mul (Complex.analyticAt_sin.fun_comp (analyticAt_const.mul analyticAt_id))
    exact hs.has_fpower_series_dslope_fslope.analyticAt
  have hH0 : ∀ p ∈ P, H p 0 ≠ 0 := fun p hp => by
    have hd : HasDerivAt (fun t : ℂ => 2 * Complex.sin (c p * t)) (2 * c p) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (c p)).csin).const_mul (2 : ℂ)
    simp only [H, dslope_same, hd.deriv]
    refine mul_ne_zero two_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) ?_)
    have h := Fin.lt_def.1 (mem_filter.1 hp).2
    exact sub_ne_zero.2 (by exact_mod_cast h.ne')
  refine ⟨fun t => (((Real.sqrt (m + 1 : ℕ) : ℝ) : ℂ) / ∏ p ∈ P, H p t) ^ e,
    (e : ℤ) * (m + 2 * P.card), ?_, Eventually.of_forall fun k => ?_⟩
  · exact (analyticAt_const.div (P.analyticAt_fun_prod fun p _ => hHan p)
      (prod_ne_zero_iff.2 hH0)).pow e
  set r := k + (m + 1) with hr
  set t : ℂ := ((r : ℂ))⁻¹ with ht
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnorm : ((‖levelPairing r (staircaseWeight (m + 1)) (staircaseWeight (m + 1))‖ : ℝ) : ℂ) =
      t ^ P.card * ∏ p ∈ P, H p t := by
    rw [levelPairing_staircase_eq_weylSine, weylSine, ← hP, norm_mul, norm_pow, norm_neg,
      Complex.norm_I, one_pow, one_mul, norm_prod, Complex.ofReal_prod, ← prod_const,
      ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h := Fin.lt_def.1 (mem_filter.1 hp).2
    have h2 := p.2.isLt
    have hd : (staircaseWeight (m + 1) p.1 : ℝ) - staircaseWeight (m + 1) p.2 =
        (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) := by
      simp only [staircaseWeight]
      push_cast
      ring
    have hslope : t * H p t = 2 * Complex.sin (c p * t) := by
      simpa using sub_smul_dslope (fun t : ℂ => 2 * Complex.sin (c p * t)) 0 t
    have hle : ((r : ℝ))⁻¹ * (((p.2 : ℕ) : ℝ) - (p.1 : ℕ)) ≤ 1 := by
      rw [inv_mul_le_one₀ hr0]
      have : ((p.2 : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega : (p.2 : ℕ) ≤ r)
      linarith [(Nat.cast_nonneg (p.1 : ℕ) : (0 : ℝ) ≤ _)]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, hd, Complex.norm_real]
    rw [hslope, Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (mul_nonneg (inv_nonneg.2 hr0.le)
        (sub_nonneg.2 (by exact_mod_cast h.le))))
      (mul_le_of_le_one_right Real.pi_pos.le hle)))]
    simp only [c, ht]
    push_cast
    ring_nf
  have hpos : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hw : halfPower ((e : ℤ) * (m + 2 * P.card)) r =
      (((Real.sqrt r : ℝ) : ℂ) ^ m * (r : ℂ) ^ P.card) ^ e := by
    rw [halfPower, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m,
      ← Real.rpow_mul hr0.le, ← Real.rpow_natCast _ P.card, ← Real.rpow_add hr0,
      ← Real.rpow_natCast _ e, ← Real.rpow_mul hr0.le]
    congr 2
    push_cast
    ring
  rw [levelScale_eq, hw, ← mul_pow]
  congr 1
  rw [Complex.ofReal_div, hnorm, inv_div, Complex.ofReal_mul, Complex.ofReal_pow, ht, inv_pow]
  field_simp
  simp [r]

end CartanDatum

/-- A sequence which eventually is a constant times a power of the inverse of the scale times one
with a uniform expansion with half-integral exponents has an expansion in powers of the inverse
square root of the level. -/
theorem HasUniformExpansion.exists_isBigO_levelScale_inv_pow_mul {n : ℕ} (hn : 2 ≤ n)
    {r : Fin (N + 1) → ℝ} (hr : ∀ j, ((r j : ℝ) : UnitAddCircle) = q j) {Z' : ℕ → ℂ}
    {d : Fin (N + 1) → ℝ} {b : Fin (N + 1) → ℕ → ℂ} (hd : ∀ j, ∃ i : ℤ, d j = (i : ℝ) / 2)
    (h : HasUniformExpansion Z' q d b) (K : ℂ) (e : ℕ)
    (hZ : ∀ᶠ k in atTop, Z k = K * (((CartanDatum.levelScale n k : ℝ) : ℂ))⁻¹ ^ e * Z' k) :
    ∃ (i : Fin (N + 1) → ℤ) (b : Fin (N + 1) → ℂ) (a : Fin (N + 1) → ℕ → ℂ), ∀ L : ℕ,
      (fun k : ℕ => Z k - ∑ j, Complex.exp (2 * Real.pi * Complex.I * k * r j) *
          (((k : ℝ) ^ ((i j : ℝ) / 2) : ℝ) : ℂ) * b j *
          (1 + ∑ l ∈ Icc 1 L, a j l * (((k : ℝ) ^ (-(l : ℝ) / 2) : ℝ) : ℂ)))
        =O[atTop] fun k : ℕ => (k : ℝ) ^ ((⨆ j, (i j : ℝ) / 2) - (L + 1) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨D, A, hA⟩ := h.exists_hasPhaseExpansion hd
  obtain ⟨F, x, hF, hFx⟩ := CartanDatum.exists_eventually_levelScale_inv_pow_eq m e
  have h1 : AnalyticAt ℂ (fun t : ℂ => 1 + ((m + 1 : ℕ) : ℂ) * t) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  obtain ⟨G, hG⟩ := exists_hasHalfPowerSeries (F := fun t : ℂ =>
      K * F (t / (1 + ((m + 1 : ℕ) : ℂ) * t)) * (1 + ((m + 1 : ℕ) : ℂ) * t) ^ ((x : ℂ) / 2)) <| by
    refine AnalyticAt.mul (analyticAt_const.mul (AnalyticAt.fun_comp ?_
      (analyticAt_id.div h1 (by simp))))
      (h1.cpow analyticAt_const (by simp [Complex.one_mem_slitPlane]))
    simpa using hF
  have hexp : HasPhaseExpansion Z q (x + D) (fun i l => ∑ p ∈ antidiagonal l, G p.1 * A i p.2) := by
    refine ((hA.mul_series hG).mul_halfPower x).congr ?_
    filter_upwards [hZ, hFx, eventually_gt_atTop 0] with k hk hk' hk0
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
    have hpow : halfPower x (k + (m + 1)) = halfPower x k *
        (1 + ((m + 1 : ℕ) : ℂ) * (k : ℂ)⁻¹) ^ ((x : ℂ) / 2) := by
      have e1 : ((k + (m + 1) : ℕ) : ℝ) = k * (1 + (m + 1 : ℕ) / k) := by push_cast; field_simp
      rw [halfPower, halfPower, e1, Real.mul_rpow hkR.le (by positivity), Complex.ofReal_mul,
        Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 + ((m + 1 : ℕ) : ℝ) / k)]
      push_cast
      rw [div_eq_mul_inv ((m : ℂ) + 1)]
    have harg : (k : ℂ)⁻¹ / (1 + ((m + 1 : ℕ) : ℂ) * (k : ℂ)⁻¹) =
        (((k + (m + 1) : ℕ) : ℂ))⁻¹ := by
      have h2 : ((k + (m + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast at h2 ⊢
      field_simp
    rw [hk, hk', harg, hpow]
    ring
  obtain ⟨d', b', a, hd', hu⟩ := hexp.exists_hasUniformExpansion
  choose i hi using hd'
  obtain rfl : d' = fun j => (i j : ℝ) / 2 := funext hi
  exact ⟨i, b', a, fun L => hu.isBigO_sub_sum hr L⟩

end Canon

end
