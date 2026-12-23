/-
Slab charts: from a band to the strip.
-/
import Canon.Lemmas.Bordism.SlabChartPieces

/-!
# Slab charts: from a band to the strip

A band chart, whose height is constant on the two half planes `u ≤ 0` and `1 ≤ u`, becomes a
slab chart of the same part of the bordism: the parameter `u` is stretched and the height is
joined to the height `u` of the strip near the two edges.

## Main results

* `BordismB.exists_ramp_height`: the height function of the strip obtained from the height of a
  band.
* `BordismB.IsBandChart.exists_isSlabChartOn`: a band chart gives a slab chart of the same part
  with two free bands.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- A convex combination of two numbers of an open interval lies in the interval. -/
theorem convexComb_mem_Ioo {s x y lo hi : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : x ∈ Ioo lo hi)
    (hy : y ∈ Ioo lo hi) : (1 - s) * x + s * y ∈ Ioo lo hi := by
  have h1 : 0 ≤ 1 - s := sub_nonneg.2 hs1
  rcases hs0.eq_or_lt with rfl | hs
  · simpa using hx
  · constructor
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 hx.1.le), mul_pos hs (sub_pos.2 hy.1)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.2 hx.2.le), mul_pos hs (sub_pos.2 hy.2)]

/-- For `u₀ < u₁` there is a smooth function on the line with values between `0` and `1` which
vanishes for `u ≤ u₀` and equals `1` for `u₁ ≤ u`. -/
theorem exists_smooth_step {u₀ u₁ : ℝ} (h : u₀ < u₁) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ u, u ≤ u₀ → s u = 0) ∧ (∀ u, u₁ ≤ u → s u = 1) ∧
      ∀ u, s u ∈ Icc (0 : ℝ) 1 := by
  have hpos : 0 < u₁ - u₀ := sub_pos.2 h
  refine ⟨fun u => Real.smoothTransition ((u - u₀) / (u₁ - u₀)), ?_, fun u hu => ?_,
    fun u hu => ?_, fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) hpos.le)
  · exact Real.smoothTransition.one_of_one_le ((one_le_div hpos).2 (by linarith))

/-- **The ramp.**  Let `g` be a smooth periodic function on the plane of the parameters
`(t, u)` with values strictly between `0` and `1`, equal to the constant `c₀ ≤ a` for `u ≤ 0`
and to the constant `c₁ ≥ b` for `1 ≤ u`.  Then there is a height function `g'` on the periodic
strip which is `g (t, 3 u - 1)` on the band `1 / 6 ≤ u ≤ 5 / 6` and at every point where its
value lies strictly between `a` and `b`. -/
theorem exists_ramp_height {g : ℝ × ℝ → ℝ} {a b c₀ c₁ : ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + Knot.deck k) = g p)
    (hle : ∀ p : ℝ × ℝ, p.2 ≤ 0 → g p = c₀) (hge : ∀ p : ℝ × ℝ, 1 ≤ p.2 → g p = c₁)
    (hmem : ∀ p, g p ∈ Ioo (0 : ℝ) 1) (h₀ : c₀ ≤ a) (h₁ : b ≤ c₁) :
    ∃ g' : ℝ × ℝ → ℝ, Knot.IsAnnulusHeight g' ∧
      (∀ p : ℝ × ℝ, g' p ∈ Ioo a b → g' p = g (p.1, 3 * p.2 - 1)) ∧
      ∀ p : ℝ × ℝ, p.2 ∈ Icc (1 / 6 : ℝ) (5 / 6) → g' p = g (p.1, 3 * p.2 - 1) := by
  have hc₀ : c₀ ∈ Ioo (0 : ℝ) 1 := by
    have h := hmem (0, 0)
    rwa [hle (0, 0) le_rfl] at h
  have hc₁ : c₁ ∈ Ioo (0 : ℝ) 1 := by
    have h := hmem (0, 1)
    rwa [hge (0, 1) le_rfl] at h
  have ha : 0 < a := hc₀.1.trans_le h₀
  have hb : b < 1 := h₁.trans_lt hc₁.2
  obtain ⟨ε, hε, hεa, hεb, hε6⟩ :
      ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ a ∧ b ≤ 1 - 2 * ε ∧ ε ≤ 1 / 12 := by
    refine ⟨min (a / 2) (min ((1 - b) / 2) (1 / 12)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
    · have := min_le_left (a / 2) (min ((1 - b) / 2) (1 / 12))
      linarith
    · have := (min_le_right (a / 2) (min ((1 - b) / 2) (1 / 12))).trans (min_le_left _ _)
      linarith
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s₀, hs₀, hs₀0, hs₀1, hs₀m⟩ := exists_smooth_step (show ε < 2 * ε by linarith)
  obtain ⟨s₁, hs₁, hs₁0, hs₁1, hs₁m⟩ := exists_smooth_step (show 1 - 2 * ε < 1 - ε by linarith)
  have hmid : ∀ p : ℝ × ℝ, 2 * ε ≤ p.2 → p.2 ≤ 1 - 2 * ε →
      (1 - s₀ p.2) * p.2 + s₀ p.2 * ((1 - s₁ p.2) * g (p.1, 3 * p.2 - 1) + s₁ p.2 * p.2) =
        g (p.1, 3 * p.2 - 1) := by
    intro p hp hp'
    rw [hs₀1 p.2 hp, hs₁0 p.2 hp']
    ring
  refine ⟨fun p => (1 - s₀ p.2) * p.2 +
    s₀ p.2 * ((1 - s₁ p.2) * g (p.1, 3 * p.2 - 1) + s₁ p.2 * p.2), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hs₀' : ContDiff ℝ ∞ fun p : ℝ × ℝ => s₀ p.2 := hs₀.comp contDiff_snd
    have hs₁' : ContDiff ℝ ∞ fun p : ℝ × ℝ => s₁ p.2 := hs₁.comp contDiff_snd
    have hgτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => g (p.1, 3 * p.2 - 1) :=
      hg.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const))
    exact ((contDiff_const.sub hs₀').mul contDiff_snd).add
      (hs₀'.mul (((contDiff_const.sub hs₁').mul hgτ).add (hs₁'.mul contDiff_snd)))
  · intro t u
    have h := hper (t, 3 * u - 1) 1
    have e : ((t, 3 * u - 1) : ℝ × ℝ) + Knot.deck 1 = (t + 2 * Real.pi, 3 * u - 1) := by
      ext <;> simp [Knot.deck]
    rw [e] at h
    simp only [h]
  · refine ⟨ε, hε, fun t u hu => ?_⟩
    simp only [hs₀0 u hu.le]
    ring
  · refine ⟨ε, hε, fun t u hu => ?_⟩
    simp only [hs₀1 u (by linarith), hs₁1 u hu.le]
    ring
  · intro t u hu0 hu1
    exact convexComb_mem_Ioo (hs₀m u).1 (hs₀m u).2 ⟨hu0, hu1⟩
      (convexComb_mem_Ioo (hs₁m u).1 (hs₁m u).2 (hmem _) ⟨hu0, hu1⟩)
  · intro p hp
    rcases lt_or_ge p.2 (2 * ε) with hlt | hge2
    · exfalso
      have e1 : s₁ p.2 = 0 := hs₁0 p.2 (by linarith)
      have e2 : g (p.1, 3 * p.2 - 1) = c₀ := hle _ (by simp only; linarith)
      have h3 : (1 - s₀ p.2) * p.2 + s₀ p.2 * ((1 - s₁ p.2) * g (p.1, 3 * p.2 - 1) +
          s₁ p.2 * p.2) ≤ a := by
        rw [e1, e2]
        nlinarith [mul_nonneg (sub_nonneg.2 (hs₀m p.2).2) (sub_nonneg.2 (hlt.le.trans hεa)),
          mul_nonneg (hs₀m p.2).1 (sub_nonneg.2 h₀)]
      exact absurd hp.1 (not_lt.2 h3)
    · rcases le_or_gt p.2 (1 - 2 * ε) with hle2 | hgt
      · exact hmid p hge2 hle2
      · exfalso
        have e1 : s₀ p.2 = 1 := hs₀1 p.2 (by linarith)
        have e2 : g (p.1, 3 * p.2 - 1) = c₁ := hge _ (by simp only; linarith)
        have h3 : b ≤ (1 - s₀ p.2) * p.2 + s₀ p.2 * ((1 - s₁ p.2) * g (p.1, 3 * p.2 - 1) +
            s₁ p.2 * p.2) := by
          rw [e1, e2]
          nlinarith [mul_nonneg (sub_nonneg.2 (hs₁m p.2).2) (sub_nonneg.2 h₁),
            mul_nonneg (hs₁m p.2).1 (sub_nonneg.2 (hεb.trans hgt.le))]
        exact absurd hp.2 (not_lt.2 h3)
  · intro p hp
    exact hmid p (by linarith [hp.1]) (by linarith [hp.2])

/-- The differential of the change of parameters `(t, u) ↦ (t, 3 u - 1)` of the plane has
determinant `3`. -/
theorem det_fderiv_ramp (p : ℝ × ℝ) :
    (fderiv ℝ (fun q : ℝ × ℝ => (q.1, 3 * q.2 - 1)) p).det = 3 := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1, 3 * q.2 - 1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul 3).sub_const 1)
  have e : (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) :
      ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      LinearMap.prodMap LinearMap.id ((3 : ℝ) • LinearMap.id) := by
    ext <;> simp
  rw [hd.fderiv, ContinuousLinearMap.det, e, LinearMap.det_prodMap, LinearMap.det_id,
    LinearMap.det_smul, LinearMap.det_id]
  simp

/-- **From a band to the strip.**  A band chart with `0 < c₀ ≤ a` and `b ≤ c₁ < 1`
gives a slab chart of the same part whose height is the constant `c₀` on the band
`1 / 6 < u < 1 / 3` and the constant `c₁` on the band `2 / 3 < u < 5 / 6`. -/
theorem IsBandChart.exists_isSlabChartOn {W : BordismB M N} {f : W.carrier → ℝ}
    {a b c₀ c₁ : ℝ} {Q : Set W.carrier} {g : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → W.carrier}
    (h : IsBandChart W f a b c₀ c₁ Q g ψ) (h₀ : c₀ ≤ a) (h₁ : b ≤ c₁) :
    ∃ (g' : ℝ × ℝ → ℝ) (ψ' : ℝ × ℝ → W.carrier), IsSlabChartOn W f a b Q g' ψ' ∧
      (∀ p : ℝ × ℝ, p.2 ∈ Ioo (1 / 6 : ℝ) (1 / 3) → g' p = c₀) ∧
      ∀ p : ℝ × ℝ, p.2 ∈ Ioo (2 / 3 : ℝ) (5 / 6) → g' p = c₁ := by
  obtain ⟨g', hg', hwin, hmid⟩ :=
    exists_ramp_height h.contDiff h.add_deck h.eq_of_le h.eq_of_ge h.mem_Ioo h₀ h₁
  have hτdeck : ∀ (p : ℝ × ℝ) (k : ℤ),
      ((p + Knot.deck k).1, 3 * (p + Knot.deck k).2 - 1) =
        ((p.1, 3 * p.2 - 1) : ℝ × ℝ) + Knot.deck k := by
    intro p k
    ext <;> simp [Knot.deck]
  have hwin' : ∀ p : ℝ × ℝ, g' p ∈ Ioo a b → g (p.1, 3 * p.2 - 1) ∈ Ioo a b := fun p hp => by
    rw [← hwin p hp]
    exact hp
  refine ⟨g', ψ ∘ fun p : ℝ × ℝ => (p.1, 3 * p.2 - 1), ⟨hg', fun p k => ?_, fun p hp => ?_,
    fun p p' hp hp' he => ?_, ?_, fun p hp => ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [Function.comp_apply, hτdeck, h.apply_add_deck]
  · rw [hwin p hp]
    exact h.apply_eq _ (hwin' p hp)
  · obtain ⟨k, hk⟩ := h.exists_eq_add_deck _ _ (hwin' p hp) (hwin' p' hp') he
    refine ⟨k, ?_⟩
    have h1 : p.1 = p'.1 + (Knot.deck k).1 := congrArg Prod.fst hk
    have h2 : 3 * p.2 - 1 = 3 * p'.2 - 1 + (Knot.deck k).2 := congrArg Prod.snd hk
    rw [Knot.deck_snd] at h2
    ext
    · exact h1
    · rw [Prod.snd_add, Knot.deck_snd]
      linarith
  · rw [← h.image_eq]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, 3 * p.2 - 1), hwin' p hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq0 : 0 < q.2 := by
        by_contra hcon
        have hq' : g q ∈ Ioo a b := hq
        rw [h.eq_of_le q (not_lt.1 hcon)] at hq'
        exact absurd hq'.1 (not_lt.2 h₀)
      have hq1 : q.2 < 1 := by
        by_contra hcon
        have hq' : g q ∈ Ioo a b := hq
        rw [h.eq_of_ge q (not_lt.1 hcon)] at hq'
        exact absurd hq'.2 (not_lt.2 h₁)
      have e : (((q.1, (q.2 + 1) / 3) : ℝ × ℝ).1,
          3 * ((q.1, (q.2 + 1) / 3) : ℝ × ℝ).2 - 1) = q := by
        ext
        · rfl
        · simp only
          ring
      have hm := hmid (q.1, (q.2 + 1) / 3)
        ⟨by simp only; linarith, by simp only; linarith⟩
      rw [e] at hm
      refine ⟨(q.1, (q.2 + 1) / 3), ?_, ?_⟩
      · show g' _ ∈ Ioo a b
        rw [hm]
        exact hq
      · simp only [Function.comp_apply]
        rw [e]
  · refine IsStripDiffeoAt.comp (h.isStripDiffeoAt _ (hwin' p hp)) ?_ ?_
    · exact Filter.Eventually.of_forall fun y => (contDiff_fst.prodMk
        ((contDiff_const.mul contDiff_snd).sub contDiff_const)).contDiffAt
    · rw [det_fderiv_ramp]
      norm_num
  · rw [hmid p ⟨hp.1.le, by linarith [hp.2]⟩]
    exact h.eq_of_le _ (by simp only; linarith [hp.2])
  · rw [hmid p ⟨by linarith [hp.1], hp.2.le⟩]
    exact h.eq_of_ge _ (by simp only; linarith [hp.1])

end BordismB
