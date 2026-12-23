/-
A smooth map of the plane that turns a half-plane round.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Turning a half-plane round

There is a locally diffeomorphic map of the plane that is the identity on the right half-plane, and
along which every line to the left comes back to the right inside a narrow strip.

## Main definition and result

* `HigherBord.IsPlaneTurn`: the maps.
* `HigherBord.exists_isPlaneTurn`: they exist.
-/

open Set Function MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

/-- A smooth map `Φ` of the plane **turns the left half-plane round**.  It is a local diffeomorphism
and the identity for `h > -δ`.  To the left of that the lines `w = const` first move into the strip
`|w| ≤ 1`, at heights `h < ε`, and there they turn and go to the right. -/
structure IsPlaneTurn (ε : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  bijective : ∀ z, Bijective (fderiv ℝ Φ z)
  eq_self : ∃ δ > 0, ∀ z : ℝ × ℝ, -δ < z.1 → Φ z = z
  moves : ∀ z, (fderiv ℝ Φ z (1, 0)).2 ≠ 0 ∧ (Φ z).1 < ε ∨
    (fderiv ℝ Φ z (1, 0)).2 = 0 ∧ ((Φ z).2 = z.2 ∨ |(Φ z).2| ≤ 1)
  between : ∀ z, min z.2 (-1 / 2) ≤ (Φ z).2 ∧ (Φ z).2 ≤ max z.2 (1 / 2)
  proper : ∀ C, ∃ R, ∀ z, (Φ z).1 ≤ C → R ≤ z.1

/-- A primitive of a smooth function is smooth. -/
theorem contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∀ x, HasDerivAt (fun h => ∫ x in (0 : ℝ)..h, f x) (f x) x) ∧
      ContDiff ℝ ∞ fun h => ∫ x in (0 : ℝ)..h, f x := by
  have h (x : ℝ) : HasDerivAt (fun h => ∫ x in (0 : ℝ)..h, f x) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  refine ⟨h, contDiff_infty_iff_deriv.2 ⟨fun x => (h x).differentiableAt, ?_⟩⟩
  rwa [show deriv (fun h => ∫ x in (0 : ℝ)..h, f x) = f from funext fun x => (h x).deriv]

/-- A smooth function that is constant outside an interval of negative numbers, zero to the right of
it, and not critical inside. -/
theorem exists_step {p q : ℝ} (hpq : p < q) (hq : q ≤ 0) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ h, q ≤ h → k h = 0) ∧ (∀ h ≤ p, k h = 1) ∧
      (∀ h, 0 ≤ k h ∧ k h ≤ 1) ∧ (∀ h ∈ Ioo p q, deriv k h ≠ 0) ∧ ∀ h ∉ Ioo p q, deriv k h = 0 := by
  obtain ⟨f, hf, hfs, hf01⟩ := isOpen_Ioo (a := p) (b := q).exists_contDiff_support_eq (n := ⊤)
  have hf0 (h : ℝ) : 0 ≤ f h := (hf01 ⟨h, rfl⟩).1
  have hfz (h : ℝ) (hh : h ∉ Ioo p q) : f h = 0 := by rwa [← hf, notMem_support] at hh
  obtain ⟨hd, hs⟩ := contDiff_primitive hfs
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hfs.continuous.intervalIntegrable a b
  -- the integral over a part without the interval vanishes
  have h0 (a b : ℝ) (h : ∀ x ∈ uIcc a b, x ∉ Ioo p q) : ∫ x in a..b, f x = 0 := by
    rw [intervalIntegral.integral_congr fun x hx => hfz x (h x hx), intervalIntegral.integral_zero]
  have hc : 0 < ∫ x in p..0, f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi p q) (hi q 0),
      h0 q 0 fun x hx hx' => (uIcc_of_le hq ▸ hx).1.not_gt hx'.2, add_zero]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hi p q)
      (fun x hx => (hf0 x).lt_of_ne' (mem_support.1 (hf ▸ hx))) hpq
  set c := ∫ x in p..0, f x
  have hk0 (h : ℝ) (hh : q ≤ h) : ∫ x in h..0, f x = 0 := h0 _ _ fun x hx hx' =>
    ((le_min hh hq).trans hx.1).not_gt hx'.2
  have hk1 (h : ℝ) (hh : h ≤ p) : ∫ x in h..0, f x = c := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi h p) (hi p 0),
      h0 h p fun x hx hx' => (uIcc_of_le hh ▸ hx).2.not_gt hx'.1, zero_add]
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, ∀ h, k h = (∫ x in h..0, f x) / c := ⟨_, fun _ => rfl⟩
  have hk' : k = fun h => -(∫ x in (0 : ℝ)..h, f x) / c := funext fun h => by
    rw [hk, intervalIntegral.integral_symm]
  have hd' (h : ℝ) : deriv k h = -f h / c := hk' ▸ ((hd h).neg.div_const c).deriv
  refine ⟨k, hk' ▸ hs.neg.div_const c, fun h hh => by rw [hk, hk0 h hh, zero_div],
    fun h hh => by rw [hk, hk1 h hh, div_self hc.ne'], fun h => ?_, fun h hh => ?_,
    fun h hh => by rw [hd', hfz h hh, neg_zero, zero_div]⟩
  · rw [hk]
    rcases le_total q h with hh | hh
    · simp [hk0 h hh]
    rcases le_total h p with hh' | hh'
    · simp [hk1 h hh', hc.ne']
    refine ⟨div_nonneg (intervalIntegral.integral_nonneg (hh.trans hq) fun x _ => hf0 x) hc.le,
      (div_le_one hc).2 ?_⟩
    rw [show c = (∫ x in p..h, f x) + ∫ x in h..0, f x from
      (intervalIntegral.integral_add_adjacent_intervals (hi p h) (hi h 0)).symm]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hh' fun x _ => hf0 x)
  · rw [hd']
    exact div_ne_zero (neg_ne_zero.2 (mem_support.1 (hf ▸ hh))) hc.ne'

/-- A linear map of the plane is bijective if its determinant does not vanish. -/
theorem bijective_of_det_ne_zero {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 ≠ 0) : Bijective L := by
  have hi : Injective L := (injective_iff_map_eq_zero L).2 fun z hz => by
    have h1 : z.1 • L (1, 0) + z.2 • L (0, 1) = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, ← hz]
      congr 1
      ext <;> simp
    have h2 : z.1 * (L (1, 0)).1 + z.2 * (L (0, 1)).1 = 0 := congrArg Prod.fst h1
    have h3 : z.1 * (L (1, 0)).2 + z.2 * (L (0, 1)).2 = 0 := congrArg Prod.snd h1
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right h) ((mul_eq_zero.1 ?_).resolve_right h)
    · linear_combination (L (0, 1)).2 * h2 - (L (0, 1)).1 * h3
    · linear_combination (L (1, 0)).1 * h3 - (L (1, 0)).2 * h2
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- The arc tangent of a number lies between zero and the number. -/
theorem arctan_between (w : ℝ) :
    (0 < w → 0 < Real.arctan w ∧ Real.arctan w < w) ∧
      (w < 0 → w < Real.arctan w ∧ Real.arctan w < 0) := by
  have h (w : ℝ) (hw : 0 < w) : 0 < Real.arctan w ∧ Real.arctan w < w := by
    have h0 := Real.arctan_pos.2 hw
    exact ⟨h0, (Real.lt_tan h0 (Real.arctan_lt_pi_div_two w)).trans_eq (Real.tan_arctan w)⟩
  refine ⟨h w, fun hw => ?_⟩
  have h1 := h (-w) (neg_pos.2 hw)
  rw [Real.arctan_neg] at h1
  constructor <;> linarith

/-- **The turn of the half-plane.** -/
theorem exists_isPlaneTurn {ε : ℝ} (hε : 0 < ε) : ∃ Φ, IsPlaneTurn ε Φ := by
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ > 0, δ ≤ 1 / 4 ∧ 4 * δ ≤ ε :=
    ⟨min (1 / 4) (ε / 4), lt_min (by norm_num) (by linarith), min_le_left _ _,
      by linarith [min_le_right (1 / 4) (ε / 4)]⟩
  -- `k` moves the lines into the strip, and `t` turns them
  obtain ⟨k, hk, hk0, hk1, hk01, hk', hk'0⟩ :=
    exists_step (p := -2 * δ) (q := -δ) (by linarith) (by linarith)
  obtain ⟨t, ht, ht0, ht1, ht01, ht', ht'0⟩ :=
    exists_step (p := -3 * δ) (q := -2 * δ) (by linarith) (by linarith)
  obtain ⟨hg, hgs⟩ := contDiff_primitive (f := fun h => 1 - 2 * t h)
    (contDiff_const.sub (contDiff_const.mul ht))
  set g : ℝ → ℝ := fun h => ∫ x in (0 : ℝ)..h, (1 - 2 * t x)
  have hts : ContDiff ℝ ∞ (deriv t) := (contDiff_infty_iff_deriv.1 ht).2
  have htss : ContDiff ℝ ∞ (deriv (deriv t)) := (contDiff_infty_iff_deriv.1 hts).2
  have hout (h : ℝ) (hh : h < -3 * δ ∨ -2 * δ < h) :
      deriv t h = 0 ∧ deriv (deriv t) h = 0 ∧ (1 - 2 * t h) ^ 2 = 1 := by
    have h0 : ∀ᶠ x in 𝓝 h, x < -3 * δ ∨ -2 * δ < x := hh.elim
      (fun h => (eventually_lt_nhds h).mono fun _ => Or.inl)
      fun h => (eventually_gt_nhds h).mono fun _ => Or.inr
    have h1 : deriv t =ᶠ[𝓝 h] fun _ => 0 := h0.mono fun x hx => ht'0 x fun hx' =>
      hx.elim (fun h => hx'.1.not_gt h) fun h => hx'.2.not_gt h
    refine ⟨h1.self_of_nhds, h1.deriv_eq.trans (deriv_const _ _), ?_⟩
    rcases hh with h | h
    · rw [ht1 _ h.le]
      norm_num
    · rw [ht0 _ h.le]
      norm_num
  have hcompact (h : ℝ) (hh : h ∉ Icc (-3 * δ) (-2 * δ)) : h < -3 * δ ∨ -2 * δ < h := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hh
    exact hh
  -- the speed of the turning lines is bounded below, and their curvature above
  obtain ⟨m, hm, hm1, hmD⟩ : ∃ m > 0, m ≤ 1 ∧
      ∀ h, m ≤ (1 - 2 * t h) ^ 2 + (δ * deriv t h) ^ 2 := by
    have hc : Continuous fun h => (1 - 2 * t h) ^ 2 + (δ * deriv t h) ^ 2 :=
      ((continuous_const.sub (continuous_const.mul ht.continuous)).pow 2).add
        ((continuous_const.mul hts.continuous).pow 2)
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -3 * δ) (b := -2 * δ)).exists_isMinOn
      (nonempty_Icc.2 (by linarith)) hc.continuousOn
    refine ⟨min 1 ((1 - 2 * t x) ^ 2 + (δ * deriv t x) ^ 2), lt_min one_pos ?_, min_le_left _ _,
      fun h => ?_⟩
    · by_cases h : x ∈ Ioo (-3 * δ) (-2 * δ)
      · have := ht' x h
        positivity
      · have h1 : t x = 0 ∨ t x = 1 := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
          exact h.symm.imp (ht0 x) (ht1 x)
        rcases h1 with h1 | h1 <;> rw [h1] <;> nlinarith [sq_nonneg (δ * deriv t x)]
    · by_cases h1 : h ∈ Icc (-3 * δ) (-2 * δ)
      · exact (min_le_right _ _).trans (hx h1)
      · rw [(hout h (hcompact h h1)).2.2]
        nlinarith [sq_nonneg (δ * deriv t h),
          min_le_left 1 ((1 - 2 * t x) ^ 2 + (δ * deriv t x) ^ 2)]
  obtain ⟨C, hC, hCN⟩ : ∃ C ≥ 0, ∀ h, |δ * deriv t h| ≤ C ∧
      |δ * deriv t h * (-2 * deriv t h) - δ * deriv (deriv t) h * (1 - 2 * t h)| ≤ C := by
    have hc := continuous_const.mul hts.continuous (f := fun _ => δ)
    obtain ⟨C₁, h1⟩ := (isCompact_Icc (a := -3 * δ) (b := -2 * δ)).exists_bound_of_continuousOn
      hc.continuousOn
    obtain ⟨C₂, h2⟩ := (isCompact_Icc (a := -3 * δ) (b := -2 * δ)).exists_bound_of_continuousOn
      ((hc.mul (continuous_const.mul hts.continuous (f := fun _ => -2))).sub
        ((continuous_const.mul htss.continuous (f := fun _ => δ)).mul (continuous_const.sub
          (continuous_const.mul ht.continuous) (f := fun _ => 1)))).continuousOn
    refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun h => ?_⟩
    by_cases hh : h ∈ Icc (-3 * δ) (-2 * δ)
    · exact ⟨(h1 h hh).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (h2 h hh).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · obtain ⟨h3, h4, -⟩ := hout h (hcompact h hh)
      simp [h3, h4]
  obtain ⟨η, hη, hη1, hηC⟩ : ∃ η > 0, 2 * η < δ ∧ 2 * η * C < min m δ := by
    refine ⟨min m δ / (4 * (C + 1)), by positivity, ?_, ?_⟩
    · have h1 : 2 * (min m δ / (4 * (C + 1))) = min m δ / (2 * (C + 1)) := by
        field_simp
        ring
      rw [h1, div_lt_iff₀ (by positivity)]
      nlinarith [min_le_right m δ]
    · have h1 : 2 * (min m δ / (4 * (C + 1))) * C = min m δ * (C / (2 * (C + 1))) := by
        field_simp
        ring
      rw [h1]
      refine mul_lt_of_lt_one_right (lt_min hm hδ) ?_
      rw [div_lt_one (by positivity)]
      linarith
  have hηC1 := hηC.trans_le (min_le_left _ _)
  have hηC2 := hηC.trans_le (min_le_right _ _)
  -- the coordinate in the strip
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ → ℝ, ∀ z, v z = (1 - k z.1) * z.2 + k z.1 * (η * Real.arctan z.2) :=
    ⟨_, fun _ => rfl⟩
  have hv0 (z : ℝ × ℝ) (hz : -δ ≤ z.1) : v z = z.2 := by rw [hv, hk0 _ hz]; ring
  have hv1 (z : ℝ × ℝ) (hz : z.1 ≤ -2 * δ) : |v z| < 2 * η := by
    rw [hv, hk1 _ hz, sub_self, zero_mul, zero_add, one_mul, abs_mul, abs_of_pos hη, mul_comm]
    refine mul_lt_mul_of_pos_right (abs_lt.2 ⟨?_, ?_⟩) hη
    · linarith [Real.neg_pi_div_two_lt_arctan z.2, Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two z.2, Real.pi_le_four]
  have hvb (z : ℝ × ℝ) : min z.2 0 ≤ v z ∧ v z ≤ max z.2 0 := by
    obtain ⟨h0, h1⟩ := hk01 z.1
    have h2 : η < 1 := by linarith
    rw [hv]
    rcases lt_trichotomy z.2 0 with hz | hz | hz
    · obtain ⟨h3, h4⟩ := (arctan_between z.2).2 hz
      rw [min_eq_left hz.le, max_eq_right hz.le]
      constructor <;> nlinarith [mul_nonneg h0 hη.le, mul_nonneg h0 (sub_nonneg.2 h2.le)]
    · simp [hz]
    · obtain ⟨h3, h4⟩ := (arctan_between z.2).1 hz
      rw [min_eq_right hz.le, max_eq_left hz.le]
      constructor <;> nlinarith [mul_nonneg h0 hη.le, mul_nonneg h0 (sub_nonneg.2 h2.le)]
  have hvs : ContDiff ℝ ∞ v := by
    rw [show v = fun z => (1 - k z.1) * z.2 + k z.1 * (η * Real.arctan z.2) from funext hv]
    exact ((contDiff_const.sub (hk.comp contDiff_fst)).mul contDiff_snd).add
      ((hk.comp contDiff_fst).mul (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd)))
  have hvh (z : ℝ × ℝ) : HasDerivAt (fun x => v (x, z.2))
      (deriv k z.1 * (η * Real.arctan z.2 - z.2)) z.1 := by
    have h := (hk.differentiable (by simp) z.1).hasDerivAt
    simp only [hv]
    exact (((h.const_sub 1).mul_const z.2).add (h.mul_const (η * Real.arctan z.2))).congr_deriv
      (by ring)
  have hvw (z : ℝ × ℝ) : ∃ a > 0, HasDerivAt (fun x => v (z.1, x)) a z.2 := by
    refine ⟨(1 - k z.1) * 1 + k z.1 * (η * (1 / (1 + z.2 ^ 2))), ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := hk01 z.1
      have h2 : 0 < η * (1 / (1 + z.2 ^ 2)) := by positivity
      rcases h1.eq_or_lt with h3 | h3
      · rw [h3]
        linarith
      · nlinarith [mul_nonneg h0 h2.le]
    · simp only [hv]
      exact ((hasDerivAt_id z.2).const_mul _).add
        (((Real.hasDerivAt_arctan z.2).const_mul η).const_mul _)
  -- the map and its derivative
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → ℝ × ℝ, ∀ z, Φ z =
      (g z.1 - v z * (δ * deriv t z.1), δ * t z.1 + v z * (1 - 2 * t z.1)) := ⟨_, fun _ => rfl⟩
  have hΦs : ContDiff ℝ ∞ Φ := by
    rw [show Φ = _ from funext hΦ]
    exact ((hgs.comp contDiff_fst).sub (hvs.mul (contDiff_const.mul
      (hts.comp contDiff_fst)))).prodMk ((contDiff_const.mul (ht.comp contDiff_fst)).add
        (hvs.mul (contDiff_const.sub (contDiff_const.mul (ht.comp contDiff_fst)))))
  have h10 (z : ℝ × ℝ) : fderiv ℝ Φ z (1, 0) =
      ((1 - 2 * t z.1) - (deriv k z.1 * (η * Real.arctan z.2 - z.2) * (δ * deriv t z.1) +
        v z * (δ * deriv (deriv t) z.1)),
      δ * deriv t z.1 + (deriv k z.1 * (η * Real.arctan z.2 - z.2) * (1 - 2 * t z.1) +
        v z * (-(2 * deriv t z.1)))) := by
    have h : HasDerivAt (fun x => Φ (x, z.2)) (fderiv ℝ Φ z (1, 0)) z.1 :=
      (hΦs.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt (f := fun x => (x, z.2)) z.1
        (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))
    refine h.unique ?_
    have h1 := (ht.differentiable (by simp) z.1).hasDerivAt
    have h2 := (hts.differentiable (by simp) z.1).hasDerivAt
    simp only [hΦ]
    exact HasDerivAt.prodMk ((hg z.1).sub ((hvh z).mul (h2.const_mul δ)))
      ((h1.const_mul δ).add ((hvh z).mul ((h1.const_mul 2).const_sub 1)))
  have h01 (z : ℝ × ℝ) : ∃ a > 0, fderiv ℝ Φ z (0, 1) =
      (-(a * (δ * deriv t z.1)), a * (1 - 2 * t z.1)) := by
    obtain ⟨a, ha, h2⟩ := hvw z
    have h : HasDerivAt (fun x => Φ (z.1, x)) (fderiv ℝ Φ z (0, 1)) z.2 :=
      (hΦs.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt (f := fun x => (z.1, x)) z.2
        (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2))
    refine ⟨a, ha, h.unique ?_⟩
    simp only [hΦ]
    exact HasDerivAt.prodMk ((h2.mul_const _).const_sub _) ((h2.mul_const _).const_add _)
  -- the heights of the turning lines
  have hgi (a b : ℝ) : IntervalIntegrable (fun h => 1 - 2 * t h) volume a b :=
    (continuous_const.sub (continuous_const.mul ht.continuous)).intervalIntegrable a b
  have hgr (h : ℝ) (hh : -2 * δ ≤ h) : g h = h := by
    have h1 : g h = ∫ _ in (0 : ℝ)..h, (1 : ℝ) := intervalIntegral.integral_congr fun x hx => by
      rw [ht0 x ((le_min (by linarith) hh).trans hx.1)]
      norm_num
    rw [h1, intervalIntegral.integral_const]
    simp
  have hgm (h : ℝ) (hh : h ≤ 0) : h ≤ g h := by
    have h1 : ∫ x in h..0, (1 - 2 * t x) ≤ ∫ _ in h..0, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hh (hgi _ _) intervalIntegrable_const fun x _ => by
        linarith [(ht01 x).1]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_symm] at h1
    simp only [smul_eq_mul, mul_one, zero_sub] at h1
    exact neg_le_neg_iff.1 h1
  have hgu (h : ℝ) (hh : h ≤ 0) : g h ≤ -h := by
    have h1 : ∫ _ in h..0, (-1 : ℝ) ≤ ∫ x in h..0, (1 - 2 * t x) :=
      intervalIntegral.integral_mono_on hh intervalIntegrable_const (hgi _ _) fun x _ => by
        linarith [(ht01 x).2]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_symm] at h1
    simp only [smul_eq_mul, mul_neg, mul_one, zero_sub, neg_neg] at h1
    exact le_neg_of_le_neg h1
  have hgl (h : ℝ) (hh : h ≤ -3 * δ) : -h - 6 * δ ≤ g h := by
    have h1 : ∫ x in (-3 * δ)..h, (1 - 2 * t x) = ∫ _ in (-3 * δ)..h, (-1 : ℝ) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [ht1 x (hx.2.trans (max_le le_rfl hh))]
        norm_num
    have h2 : g h = g (-3 * δ) + ∫ x in (-3 * δ)..h, (1 - 2 * t x) :=
      (intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _)).symm
    rw [intervalIntegral.integral_const] at h1
    rw [h2, h1, smul_eq_mul]
    linarith [hgm (-3 * δ) (by linarith)]
  have ht1' (h : ℝ) : |1 - 2 * t h| ≤ 1 :=
    abs_le.2 ⟨by linarith [(ht01 h).2], by linarith [(ht01 h).1]⟩
  have hsmall (z : ℝ × ℝ) (hz : z.1 ≤ -2 * δ) :
      |v z * (δ * deriv t z.1)| < δ ∧ |δ * t z.1 + v z * (1 - 2 * t z.1)| ≤ 1 / 2 := by
    have h1 := hv1 z hz
    refine ⟨?_, ?_⟩
    · rw [abs_mul]
      exact (mul_le_mul h1.le (hCN _).1 (abs_nonneg _) (by linarith)).trans_lt hηC2
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hδ, abs_of_nonneg (ht01 z.1).1]
      nlinarith [(ht01 z.1).2, ht1' z.1, abs_nonneg (v z), abs_nonneg (1 - 2 * t z.1)]
  have hright (z : ℝ × ℝ) (hz : -2 * δ ≤ z.1) : Φ z = (z.1, v z) := by
    rw [hΦ, hgr _ hz, ht0 _ hz, ht'0 _ fun h => hz.not_gt h.2]
    simp
  refine ⟨Φ, hΦs, fun z => bijective_of_det_ne_zero ?_, ⟨δ, hδ, fun z hz => ?_⟩, fun z => ?_,
    fun z => ?_, fun C' => ⟨min (-3 * δ) (-C' - 6 * δ), fun z hz => ?_⟩⟩
  · obtain ⟨a, ha, h1⟩ := h01 z
    rw [h10, h1]
    set N := δ * deriv t z.1 * (-2 * deriv t z.1) - δ * deriv (deriv t) z.1 * (1 - 2 * t z.1)
      with hN
    have h2 : 0 < (1 - 2 * t z.1) ^ 2 + (δ * deriv t z.1) ^ 2 + v z * N := by
      rcases le_or_gt z.1 (-2 * δ) with hz | hz
      · have h3 : |v z * N| ≤ 2 * η * C := by
          rw [abs_mul]
          exact mul_le_mul (hv1 z hz).le (hCN _).2 (abs_nonneg _) (by linarith)
        linarith [hmD z.1, neg_abs_le (v z * N)]
      · obtain ⟨h3, h4, -⟩ := hout z.1 (Or.inr hz)
        rw [hN, h3, h4]
        linarith [hmD z.1, h3 ▸ hmD z.1]
    refine ne_of_gt ((mul_pos ha h2).trans_eq ?_)
    rw [hN]
    ring
  · rw [hright z (by linarith), hv0 z hz.le]
  · rw [h10]
    rcases le_or_gt (-δ) z.1 with hz | hz
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · simp [hk'0 z.1 fun h => hz.not_gt h.2, ht'0 z.1 fun h => by linarith [h.2]]
      · rw [hright z (by linarith), hv0 z hz]
    rcases lt_or_ge (-2 * δ) z.1 with hz' | hz'
    · have h1 : deriv t z.1 = 0 := ht'0 z.1 fun h => hz'.not_gt h.2
      rcases eq_or_ne z.2 0 with hw | hw
      · refine Or.inr ⟨by simp [h1, hw], Or.inl ?_⟩
        rw [hright z hz'.le, hv, hw]
        simp
      · refine Or.inl ⟨?_, ?_⟩
        · simp only [h1, ht0 z.1 hz'.le, mul_zero, sub_zero, mul_one, neg_zero, add_zero, zero_add]
          refine mul_ne_zero (hk' _ ⟨hz', hz⟩) (sub_ne_zero.2 ?_)
          rcases hw.lt_or_gt with hw | hw
          · have := (arctan_between z.2).2 hw
            exact ne_of_gt (by nlinarith)
          · have := (arctan_between z.2).1 hw
            exact ne_of_lt (by nlinarith)
        · rw [hright z hz'.le]
          linarith
    · have h1 : deriv k z.1 = 0 := hk'0 z.1 fun h => hz'.not_gt h.1
      by_cases h2 : z.1 ∈ Ioo (-3 * δ) (-2 * δ)
      · have h3 : (Φ z).1 < ε := by
          rw [hΦ]
          linarith [hgu z.1 (by linarith), h2.1, (abs_lt.1 (hsmall z hz').1).1]
        have h4 : |(Φ z).2| ≤ 1 := by
          rw [hΦ]
          exact (hsmall z hz').2.trans (by norm_num)
        exact (em _).elim (fun h => Or.inr ⟨h, Or.inr h4⟩) fun h => Or.inl ⟨h, h3⟩
      · refine Or.inr ⟨by simp [h1, ht'0 _ h2], Or.inr ?_⟩
        rw [hΦ]
        exact (hsmall z hz').2.trans (by norm_num)
  · rcases le_total (-2 * δ) z.1 with hz | hz
    · rw [hright z hz]
      exact ⟨(min_le_min_left _ (by norm_num)).trans (hvb z).1,
        (hvb z).2.trans (max_le_max_left _ (by norm_num))⟩
    · have h1 := abs_le.1 (hsmall z hz).2
      rw [hΦ]
      exact ⟨(min_le_right _ _).trans (by linarith [h1.1]), h1.2.trans (le_max_right _ _)⟩
  · rcases le_total (-3 * δ) z.1 with hz' | hz'
    · exact (min_le_left _ _).trans hz'
    · rw [hΦ, ht'0 _ fun h => hz'.not_gt h.1, mul_zero, mul_zero, sub_zero] at hz
      exact (min_le_right _ _).trans (by linarith [hgl z.1 hz'])

end HigherBord
