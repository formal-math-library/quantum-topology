/-
The length of the neck near a broken pair.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.BrokenNhds
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndAt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lengths of necks

A clock of a map is a continuous function of maps of the strip that vanishes at it and that a
translation moves at a non-zero rate.  Then every map near it has exactly one small translate on
which the clock vanishes, depending continuously on it.  With clocks for the two maps of a broken
pair, an orbit near the pair has two such times; their difference is the length of its neck, and
the orbits near the pair are an end if for each large length exactly one orbit near the pair has
it.

## Main definitions

* `FloerAnalysis.Orbits.arcForm`, `FloerAnalysis.Orbits.shiftForm`: maps on the strip, moved.
* `FloerAnalysis.Orbits.IsClock`: clocks.
* `FloerAnalysis.Orbits.IsNearPair`: maps near a pair moved to two centres.

## Main results

* `FloerAnalysis.Orbits.IsClock.exists_normalising`: the small translate.
* `FloerAnalysis.Orbits.exists_isEnd_of_clocks`: **the end**.
-/

open Metric Set Filter
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis.Orbits

open StripPath (stripPoint topPoint bottomPoint)

section Forms

variable {X : Type*} [TopologicalSpace X]

/-- A map of the disc on the strip. -/
def arcForm (u : C(closedBall (0 : ℂ) 1, X)) : C(ℝ × I, X) := u.comp stripPoint

/-- The shift of the time by `a`. -/
def timeAdd (a : ℝ) : C(ℝ × I, ℝ × I) := ⟨fun p => (p.1 + a, p.2), by fun_prop⟩

/-- A map of the strip moved by `a`. -/
def shiftForm (a : ℝ) (f : C(ℝ × I, X)) : C(ℝ × I, X) := f.comp (timeAdd a)

theorem shiftForm_apply (a : ℝ) (f : C(ℝ × I, X)) (p : ℝ × I) :
    shiftForm a f p = f (p.1 + a, p.2) := rfl

theorem shiftForm_shiftForm (a b : ℝ) (f : C(ℝ × I, X)) :
    shiftForm a (shiftForm b f) = shiftForm (a + b) f := by
  ext p
  simp [shiftForm_apply, add_assoc]

theorem shiftForm_zero (f : C(ℝ × I, X)) : shiftForm 0 f = f := by
  ext p
  simp [shiftForm_apply]

/-- Translation of the disc is the shift of the time. -/
theorem arcForm_translate (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    arcForm (translate τ u) = shiftForm τ (arcForm u) := by
  ext p
  exact GLUB.translate_stripPointIn τ u p.2 p.1

theorem continuous_arcForm :
    Continuous (arcForm : C(closedBall (0 : ℂ) 1, X) → C(ℝ × I, X)) :=
  ContinuousMap.continuous_precomp _

/-- Shifts are continuous in the amount and the map. -/
theorem continuous_shiftForm : Continuous fun q : ℝ × C(ℝ × I, X) => shiftForm q.1 q.2 := by
  have h : Continuous (timeAdd : ℝ → C(ℝ × I, ℝ × I)) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (show Continuous fun q : ℝ × ℝ × I => ((q.2.1 + q.1, q.2.2) : ℝ × I) by fun_prop)
  exact ContinuousMap.continuous_comp'.comp ((h.comp continuous_fst).prodMk continuous_snd)

/-- A clock of `v` with rate `G'`: it vanishes at `v` and translation moves it at the rate `G'`,
which is continuous and not zero at `v`. -/
structure IsClock (v : C(closedBall (0 : ℂ) 1, X)) (G G' : C(ℝ × I, X) → ℝ) : Prop where
  /-- The clock is continuous. -/
  continuous : Continuous G
  /-- So is the rate. -/
  continuous_rate : Continuous G'
  /-- Translation moves the clock at the rate. -/
  hasDerivAt : ∀ f a, HasDerivAt (fun a => G (shiftForm a f)) (G' (shiftForm a f)) a
  /-- It vanishes at the map. -/
  eq_zero : G (arcForm v) = 0
  /-- The rate does not. -/
  rate_ne_zero : G' (arcForm v) ≠ 0

/-- **The small translate on which a clock vanishes.** -/
theorem IsClock.exists_normalising {v : C(closedBall (0 : ℂ) 1, X)} {G G' : C(ℝ × I, X) → ℝ}
    (h : IsClock v G G') :
    ∃ δ > 0, ∃ O ∈ 𝓝 (arcForm v), ∃ T : C(ℝ × I, X) → ℝ, ContinuousOn T O ∧
      T (arcForm v) = 0 ∧ ∀ f ∈ O, |T f| < δ ∧ G (shiftForm (T f) f) = 0 ∧
        ∀ a, |a| ≤ δ → G (shiftForm a f) = 0 → a = T f := by
  wlog hpos : 0 < G' (arcForm v) generalizing G G'
  · obtain ⟨δ, hδ, O, hO, T, hT, hT0, hspec⟩ := this (G := fun f => -G f) (G' := fun f => -G' f)
      ⟨h.continuous.neg, h.continuous_rate.neg, fun f a => (h.hasDerivAt f a).neg,
        by simp [h.eq_zero], by simpa using h.rate_ne_zero⟩
      (neg_pos.2 ((lt_or_gt_of_ne h.rate_ne_zero).resolve_right hpos))
    refine ⟨δ, hδ, O, hO, T, hT, hT0, fun f hf => ?_⟩
    simpa using hspec f hf
  set F : ℝ × C(ℝ × I, X) → ℝ := fun q => G (shiftForm q.1 q.2) with hF
  have hFc : Continuous F := h.continuous.comp continuous_shiftForm
  have hrate : ∀ᶠ q : ℝ × C(ℝ × I, X) in 𝓝 0 ×ˢ 𝓝 (arcForm v), 0 < G' (shiftForm q.1 q.2) := by
    rw [← nhds_prod_eq]
    exact (h.continuous_rate.comp continuous_shiftForm).continuousAt.eventually
      (Ioi_mem_nhds (by simpa [shiftForm_zero] using hpos))
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 hrate
  obtain ⟨ρ, hρ, hρA⟩ := Metric.eventually_nhds_iff.1 hA
  set δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  have hmem : ∀ a ∈ Icc (-δ) δ, A a := fun a ha => hρA (by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.2 ha).trans_lt (half_lt_self hρ))
  have hmono : ∀ f, B f → StrictMonoOn (fun a => F (a, f)) (Icc (-δ) δ) := fun f hf =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun a _ => (h.hasDerivAt f a).continuousAt.continuousWithinAt) fun a ha => by
        rw [interior_Icc] at ha
        simp only [hF]
        rw [(h.hasDerivAt f a).deriv]
        exact hAB (hmem a (Ioo_subset_Icc_self ha)) hf
  have hv : B (arcForm v) := hB.self_of_nhds
  have hFv : F (0, arcForm v) = 0 := by simp [hF, shiftForm_zero, h.eq_zero]
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hO₁ : {f | B f ∧ F (-δ, f) < 0 ∧ 0 < F (δ, f)} ∈ 𝓝 (arcForm v) :=
    hB.and (((hFc.comp (Continuous.prodMk_right _)).continuousAt.eventually
      (Iio_mem_nhds (hFv ▸ hmono _ hv ⟨le_rfl, by linarith⟩ h0 (neg_lt_zero.2 hδ)))).and
        ((hFc.comp (Continuous.prodMk_right _)).continuousAt.eventually
          (Ioi_mem_nhds (hFv ▸ hmono _ hv h0 ⟨by linarith, le_rfl⟩ hδ))))
  obtain ⟨O, hOsub, hOo, hOv⟩ := mem_nhds_iff.1 hO₁
  have hroot : ∀ f ∈ O, ∃ a ∈ Ioo (-δ) δ, F (a, f) = 0 := fun f hf =>
    intermediate_value_Ioo (by linarith)
      (hFc.comp (Continuous.prodMk_left f)).continuousOn ⟨(hOsub hf).2.1, (hOsub hf).2.2⟩
  choose! T hT hTF using hroot
  have huniq : ∀ f ∈ O, ∀ a ∈ Icc (-δ) δ, F (a, f) = 0 → a = T f := fun f hf a ha he =>
    (hmono f (hOsub hf).1).injOn ha (Ioo_subset_Icc_self (hT f hf)) (he.trans (hTF f hf).symm)
  refine ⟨δ, hδ, O, hOo.mem_nhds hOv, T, fun f hf => ?_, (huniq _ hOv 0 h0 hFv).symm,
    fun f hf => ⟨abs_lt.2 (hT f hf), hTF f hf, fun a ha he => huniq f hf a (abs_le.1 ha) he⟩⟩
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
  obtain ⟨r, hr, hrε, hr₁, hr₂⟩ : ∃ r > 0, r < ε ∧ -δ ≤ T f - r ∧ T f + r ≤ δ := by
    refine ⟨min (ε / 2) (min (T f + δ) (δ - T f)), lt_min (half_pos hε)
      (lt_min (by linarith [(hT f hf).1]) (by linarith [(hT f hf).2])), ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (ε / 2) (min (T f + δ) (δ - T f)),
        (min_le_right (ε / 2) (min (T f + δ) (δ - T f))).trans (min_le_left _ _),
        (min_le_right (ε / 2) (min (T f + δ) (δ - T f))).trans (min_le_right _ _)]
  have hlo : F (T f - r, f) < 0 := hTF f hf ▸ hmono f (hOsub hf).1
    ⟨hr₁, by linarith [(hT f hf).2]⟩ (Ioo_subset_Icc_self (hT f hf)) (by linarith)
  have hhi : 0 < F (T f + r, f) := hTF f hf ▸ hmono f (hOsub hf).1
    (Ioo_subset_Icc_self (hT f hf)) ⟨by linarith [(hT f hf).1], hr₂⟩ (by linarith)
  filter_upwards [hOo.mem_nhds hf,
    (hFc.comp (Continuous.prodMk_right _)).continuousAt.eventually (Iio_mem_nhds hlo),
    (hFc.comp (Continuous.prodMk_right _)).continuousAt.eventually (Ioi_mem_nhds hhi)]
    with g hg h1 h2
  obtain ⟨a, ha, hag⟩ := intermediate_value_Ioo (by linarith)
    (hFc.comp (Continuous.prodMk_left g)).continuousOn ⟨h1, h2⟩
  rw [← huniq g hg a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hag, Real.dist_eq, abs_lt]
  constructor <;> linarith [ha.1, ha.2]

end Forms

variable {X : Type*} [MetricSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}

/-- The map `u` is within `ε` of the pair, moved to the centres `c₁` and `c₂`. -/
def IsNearPair (v₁ v₂ : C(closedBall (0 : ℂ) 1, X)) (c₁ c₂ ε : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ (s : I) (t : ℝ),
    (t ≤ (c₁ + c₂) / 2 → dist (u (stripPoint (t, s))) (v₁ (stripPoint (t - c₁, s))) ≤ ε) ∧
    ((c₁ + c₂) / 2 ≤ t → dist (u (stripPoint (t, s))) (v₂ (stripPoint (t - c₂, s))) ≤ ε)

variable {v₁ v₂ : C(closedBall (0 : ℂ) 1, X)}

theorem IsNearPair.mono {c₁ c₂ ε ε' : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}
    (h : IsNearPair v₁ v₂ c₁ c₂ ε u) (hε : ε ≤ ε') : IsNearPair v₁ v₂ c₁ c₂ ε' u := fun s t =>
  ⟨fun ht => ((h s t).1 ht).trans hε, fun ht => ((h s t).2 ht).trans hε⟩

/-- Moving a map moves the centres. -/
theorem IsNearPair.translate {c₁ c₂ ε : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}
    (h : IsNearPair v₁ v₂ c₁ c₂ ε u) (τ : ℝ) :
    IsNearPair v₁ v₂ (c₁ - τ) (c₂ - τ) ε (FloerAnalysis.translate τ u) := fun s t => by
  rw [show FloerAnalysis.translate τ u (stripPoint (t, s)) = u (stripPoint (t + τ, s)) from
    GLUB.translate_stripPointIn τ u s t, show t - (c₁ - τ) = t + τ - c₁ by ring,
    show t - (c₂ - τ) = t + τ - c₂ by ring]
  exact ⟨fun ht => (h s _).1 (by linarith), fun ht => (h s _).2 (by linarith)⟩

/-- The orbits near a pair are those of maps near it. -/
theorem mk_mem_brokenNhd {w : M} {ε : ℝ} :
    mk M w ∈ brokenNhd M v₁ v₂ ε ↔
      ∃ c₁ c₂ ε', ε' < ε ∧ ε⁻¹ < c₂ - c₁ ∧ IsNearPair v₁ v₂ c₁ c₂ ε' w.1 := by
  refine ⟨?_, fun ⟨c₁, c₂, e, he, hc, h⟩ => ⟨w, ⟨c₁, c₂, e, he, hc, h⟩, rfl⟩⟩
  rintro ⟨w', ⟨c₁, c₂, e, he, hc, h⟩, hw'⟩
  obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 hw'
  exact ⟨c₁ - τ, c₂ - τ, e, he, by linarith, hτ ▸ IsNearPair.translate h τ⟩

/-- Maps very near the pair, moved to a centre, are near the map of the centre on compact parts of
the strip. -/
theorem exists_forall_shift_mem {O₁ O₂ : Set C(ℝ × I, X)} (hO₁ : O₁ ∈ 𝓝 (arcForm v₁))
    (hO₂ : O₂ ∈ 𝓝 (arcForm v₂)) :
    ∃ ε > 0, ∀ (u : C(closedBall (0 : ℂ) 1, X)) (c₁ c₂ : ℝ), ε⁻¹ < c₂ - c₁ →
      IsNearPair v₁ v₂ c₁ c₂ ε u →
        shiftForm c₁ (arcForm u) ∈ O₁ ∧ shiftForm c₂ (arcForm u) ∈ O₂ := by
  by_contra! hcon
  have hstep : ∀ j : ℕ, ∃ (u : C(closedBall (0 : ℂ) 1, X)) (c₁ c₂ : ℝ),
      (j : ℝ) + 1 < c₂ - c₁ ∧ IsNearPair v₁ v₂ c₁ c₂ ((j : ℝ) + 1)⁻¹ u ∧
        (shiftForm c₁ (arcForm u) ∈ O₁ → shiftForm c₂ (arcForm u) ∉ O₂) := fun j => by
    obtain ⟨u, c₁, c₂, hc, h, hO⟩ := hcon ((j : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨u, c₁, c₂, by rwa [inv_inv] at hc, h, hO⟩
  choose u c₁ c₂ hc h hO using hstep
  have hj : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hgap : Tendsto (fun j => c₂ j - c₁ j) atTop atTop :=
    tendsto_atTop_mono (fun j => (hc j).le) hj
  have hlim : ∀ (c : ℕ → ℝ) (v : C(closedBall (0 : ℂ) 1, X)),
      (∀ T, ∀ᶠ j in atTop, ∀ (s : I) (t : ℝ), |t| ≤ T →
        dist (u j (stripPoint (t + c j, s))) (v (stripPoint (t, s))) ≤ ((j : ℝ) + 1)⁻¹) →
      Tendsto (fun j => shiftForm (c j) (arcForm (u j))) atTop (𝓝 (arcForm v)) := by
    intro c v hd
    refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K hK => ?_
    obtain ⟨T, hT⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hd T, hj.inv_tendsto_atTop.eventually (Iio_mem_nhds hε)] with j hj' hjε p hp
    rw [dist_comm]
    exact (hj' p.2 p.1 (hT _ ⟨p, hp, rfl⟩)).trans_lt hjε
  have h₁ := hlim c₁ v₁ fun T => by
    filter_upwards [hgap.eventually_ge_atTop (2 * T)] with j hj' s t ht
    simpa using (h j s (t + c₁ j)).1 (by linarith [abs_le.1 ht])
  have h₂ := hlim c₂ v₂ fun T => by
    filter_upwards [hgap.eventually_ge_atTop (2 * T)] with j hj' s t ht
    simpa using (h j s (t + c₂ j)).2 (by linarith [abs_le.1 ht])
  obtain ⟨j, hj₁, hj₂⟩ := ((h₁.eventually_mem hO₁).and (h₂.eventually_mem hO₂)).exists
  exact hO j hj₁ hj₂

/-- Two descriptions of a map very near a pair have nearly the same centres. -/
theorem exists_forall_centres_close (h₁ : ∃ z z', v₁ z ≠ v₁ z') (h₂ : ∃ z z', v₂ z ≠ v₂ z')
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (u : C(closedBall (0 : ℂ) 1, X)) (c₁ c₂ d₁ d₂ : ℝ), ε⁻¹ < c₂ - c₁ →
      ε⁻¹ < d₂ - d₁ → IsNearPair v₁ v₂ c₁ c₂ ε u → IsNearPair v₁ v₂ d₁ d₂ ε u →
        |c₁ - d₁| < δ ∧ |c₂ - d₂| < δ := by
  by_contra! hcon
  have hstep : ∀ j : ℕ, ∃ (u : C(closedBall (0 : ℂ) 1, X)) (c₁ c₂ d₁ d₂ : ℝ),
      (j : ℝ) + 1 < c₂ - c₁ ∧ (j : ℝ) + 1 < d₂ - d₁ ∧
        IsNearPair v₁ v₂ c₁ c₂ ((j : ℝ) + 1)⁻¹ u ∧ IsNearPair v₁ v₂ d₁ d₂ ((j : ℝ) + 1)⁻¹ u ∧
          (|c₁ - d₁| < δ → δ ≤ |c₂ - d₂|) := fun j => by
    obtain ⟨u, c₁, c₂, d₁, d₂, hc, hd, h, h', hO⟩ := hcon ((j : ℝ) + 1)⁻¹ (by positivity)
    rw [inv_inv] at hc hd
    exact ⟨u, c₁, c₂, d₁, d₂, hc, hd, h, h', hO⟩
  choose u c₁ c₂ d₁ d₂ hc hd h h' hO using hstep
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hj : Tendsto (fun j : ℕ => (j : ℝ) + 1) l atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left hl
  have hε : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) l (𝓝 0) := hj.inv_tendsto_atTop
  have hc' := tendsto_atTop_mono (fun j => (hc j).le) hj
  have hd' := tendsto_atTop_mono (fun j => (hd j).le) hj
  have hu₁ : ∀ (s : I) (t : ℝ), Tendsto (fun j => u j (stripPoint (t + c₁ j, s))) l
      (𝓝 (v₁ (stripPoint (t, s)))) := fun s t => by
    refine (tendsto_const_nhds (x := v₁ (stripPoint (t, s)))).congr_dist
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)
    filter_upwards [hc'.eventually_ge_atTop (2 * t)] with j hj'
    simpa [dist_comm] using (h j s _).1 (show t + c₁ j ≤ (c₁ j + c₂ j) / 2 by linarith)
  have hu₂ : ∀ (s : I) (t : ℝ), Tendsto (fun j => u j (stripPoint (t + c₂ j, s))) l
      (𝓝 (v₂ (stripPoint (t, s)))) := fun s t => by
    refine (tendsto_const_nhds (x := v₂ (stripPoint (t, s)))).congr_dist
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)
    filter_upwards [hc'.eventually_ge_atTop (-2 * t)] with j hj'
    simpa [dist_comm] using (h j s _).2 (show (c₁ j + c₂ j) / 2 ≤ t + c₂ j by linarith)
  have hnear : ∀ᶠ j in (l : Filter ℕ), _ := Eventually.of_forall h'
  rcases eq_translate_or l hu₁ hε hd' hnear h₁ with ⟨a, ha, ha'⟩ | ⟨a, ha, -⟩ <;>
    rcases eq_translate_or l hu₂ hε hd' hnear h₂ with ⟨b, hb, -⟩ | ⟨b, hb, hb'⟩
  · exact not_tendsto_nhds_of_tendsto_atTop hc' (b - a) ((hb.sub ha).congr fun j => by ring)
  · obtain rfl := eq_zero_of_comp_diskShift_eq h₁
      ((translate_eq_comp_diskShift a v₁).symm.trans ha')
    obtain rfl := eq_zero_of_comp_diskShift_eq h₂
      ((translate_eq_comp_diskShift b v₂).symm.trans hb')
    obtain ⟨j, hj₁, hj₂⟩ := ((ha.abs.eventually (Iio_mem_nhds (by rwa [abs_zero]))).and
      (hb.abs.eventually (Iio_mem_nhds (by rwa [abs_zero])))).exists
    exact (hO j hj₁).not_gt hj₂
  · exact not_tendsto_nhds_of_tendsto_atTop (hc'.atTop_add_atTop hd') (b - a)
      ((hb.sub ha).congr fun j => by ring)
  · exact not_tendsto_nhds_of_tendsto_atTop hc' (b - a) ((hb.sub ha).congr fun j => by ring)

/-- Centres moved a little keep a map near the pair. -/
theorem exists_forall_recentre (hjoin : v₁ topPoint = v₂ bottomPoint) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ε ≤ η ∧ ∃ r > 0, ∀ (u : C(closedBall (0 : ℂ) 1, X)) (c₁ c₂ a₁ a₂ : ℝ),
      ε⁻¹ < c₂ - c₁ → |a₁| ≤ r → |a₂| ≤ r → IsNearPair v₁ v₂ c₁ c₂ ε u →
        IsNearPair v₁ v₂ (c₁ + a₁) (c₂ + a₂) η u := by
  have hmove : ∀ v : C(closedBall (0 : ℂ) 1, X), ∀ᶠ a in 𝓝 (0 : ℝ), ∀ (s : I) (t : ℝ),
      dist (v (stripPoint (t, s))) (v (stripPoint (t + a, s))) ≤ η / 4 := fun v => by
    have hc : ContinuousAt (fun a => dist (v.comp (diskShift a)) v) 0 :=
      ((continuous_comp_diskShift.comp (continuous_id.prodMk continuous_const)).dist
        continuous_const).continuousAt
    filter_upwards [hc.eventually (Iio_mem_nhds (show dist (v.comp (diskShift 0)) v < η / 4 by
      rw [diskShift_zero, ContinuousMap.comp_id, dist_self]; linarith))] with a ha s t
    rw [dist_comm, show v (stripPoint (t + a, s)) = translate a v (stripPoint (t, s)) from
      (GLUB.translate_stripPointIn a v s t).symm, translate_eq_comp_diskShift]
    exact (ContinuousMap.dist_apply_le_dist _).trans ha.le
  obtain ⟨r, hr, hmv⟩ := Metric.eventually_nhds_iff.1 ((hmove v₁).and (hmove v₂))
  obtain ⟨R₁, hR₁⟩ := StripPath.exists_forall_mem_top
    (v₁.continuous.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (v₁ topPoint) (show 0 < η / 8 by linarith)))
  obtain ⟨R₂, hR₂⟩ := StripPath.exists_forall_mem_bottom
    (v₂.continuous.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (v₂ bottomPoint) (show 0 < η / 8 by linarith)))
  refine ⟨min (η / 4) (1 / (2 * (|R₁| + |R₂| + r) + 1)), lt_min (by linarith) (by positivity),
    (min_le_left _ _).trans (by linarith), r / 2, half_pos hr,
    fun u c₁ c₂ a₁ a₂ hc ha₁ ha₂ h => ?_⟩
  set ε := min (η / 4) (1 / (2 * (|R₁| + |R₂| + r) + 1)) with hεdef
  have hεη : ε ≤ η / 4 := min_le_left _ _
  have hgap : 2 * (|R₁| + |R₂| + r) + 1 < c₂ - c₁ := lt_of_le_of_lt (by
    have h1 := inv_anti₀ (lt_min (show (0 : ℝ) < η / 4 by linarith) (by positivity))
      (min_le_right (η / 4) (1 / (2 * (|R₁| + |R₂| + r) + 1)))
    simpa only [one_div, inv_inv, hεdef] using h1) hc
  have hm₁ : ∀ {a : ℝ}, |a| ≤ r / 2 → ∀ s t,
      dist (v₁ (stripPoint (t, s))) (v₁ (stripPoint (t + a, s))) ≤ η / 4 ∧
      dist (v₂ (stripPoint (t, s))) (v₂ (stripPoint (t + a, s))) ≤ η / 4 := fun {a} ha s t => by
    have := hmv (y := a) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    exact ⟨this.1 s t, this.2 s t⟩
  obtain ⟨b₁, b₁'⟩ := abs_le.1 ha₁
  obtain ⟨b₂, b₂'⟩ := abs_le.1 ha₂
  have hjoin' : ∀ (s : I) (t : ℝ), |R₁| ≤ t - c₁ → t - c₂ ≤ -|R₂| →
      dist (v₁ (stripPoint (t - c₁, s))) (v₂ (stripPoint (t - c₂, s))) ≤ η / 4 :=
        fun s t h1 h2 => by
    have e1 := hR₁ (t - c₁, s) ((le_abs_self _).trans h1)
    have e2 := hR₂ (t - c₂, s) (h2.trans (neg_abs_le _))
    rw [mem_preimage, mem_closedBall] at e1 e2
    rw [← hjoin, dist_comm (v₂ _)] at e2
    linarith [dist_triangle (v₁ (stripPoint (t - c₁, s))) (v₁ topPoint)
      (v₂ (stripPoint (t - c₂, s)))]
  intro s t
  constructor <;> intro ht
  · have hstep : dist (u (stripPoint (t, s))) (v₁ (stripPoint (t - c₁, s))) ≤ η / 2 := by
      rcases le_total t ((c₁ + c₂) / 2) with ht' | ht'
      · linarith [(h s t).1 ht']
      · have h1 := (h s t).2 ht'
        have h2 := hjoin' s t (by linarith [abs_nonneg R₂]) (by linarith [abs_nonneg R₁])
        rw [dist_comm] at h2
        linarith [dist_triangle (u (stripPoint (t, s))) (v₂ (stripPoint (t - c₂, s)))
          (v₁ (stripPoint (t - c₁, s)))]
    have h3 := (hm₁ (show |-a₁| ≤ r / 2 by rwa [abs_neg]) s (t - c₁)).1
    rw [show t - c₁ + -a₁ = t - (c₁ + a₁) by ring] at h3
    linarith [dist_triangle (u (stripPoint (t, s))) (v₁ (stripPoint (t - c₁, s)))
      (v₁ (stripPoint (t - (c₁ + a₁), s)))]
  · have hstep : dist (u (stripPoint (t, s))) (v₂ (stripPoint (t - c₂, s))) ≤ η / 2 := by
      rcases le_total ((c₁ + c₂) / 2) t with ht' | ht'
      · linarith [(h s t).2 ht']
      · have h1 := (h s t).1 ht'
        have h2 := hjoin' s t (by linarith [abs_nonneg R₂]) (by linarith [abs_nonneg R₁])
        linarith [dist_triangle (u (stripPoint (t, s))) (v₁ (stripPoint (t - c₁, s)))
          (v₂ (stripPoint (t - c₂, s)))]
    have h3 := (hm₁ (show |-a₂| ≤ r / 2 by rwa [abs_neg]) s (t - c₂)).2
    rw [show t - c₂ + -a₂ = t - (c₂ + a₂) by ring] at h3
    linarith [dist_triangle (u (stripPoint (t, s))) (v₂ (stripPoint (t - c₂, s)))
      (v₂ (stripPoint (t - (c₂ + a₂), s)))]

/-- **An end from clocks.**  If near a pair with clocks there is, for every large half length, a
map normalised at the two opposite centres, and only one, the orbits near the pair are an end. -/
theorem exists_isEnd_of_clocks (hinv : ∀ τ, ∀ u ∈ M, FloerAnalysis.translate τ u ∈ M)
    (h₁ : ∃ z z', v₁ z ≠ v₁ z') (h₂ : ∃ z z', v₂ z ≠ v₂ z')
    (hjoin : v₁ topPoint = v₂ bottomPoint) {G₁ G₁' G₂ G₂' : C(ℝ × I, X) → ℝ}
    (hG₁ : IsClock v₁ G₁ G₁') (hG₂ : IsClock v₂ G₂ G₂')
    (hfamily : ∀ ε > 0, ∀ᶠ s in atTop, ∃ w : M, IsNearPair v₁ v₂ (-s) s ε w.1 ∧
      G₁ (shiftForm (-s) (arcForm w.1)) = 0 ∧ G₂ (shiftForm s (arcForm w.1)) = 0)
    (hunique : ∃ ε > 0, ∀ᶠ s in atTop, ∀ w w' : M,
      IsNearPair v₁ v₂ (-s) s ε w.1 → IsNearPair v₁ v₂ (-s) s ε w'.1 →
      G₁ (shiftForm (-s) (arcForm w.1)) = 0 → G₂ (shiftForm s (arcForm w.1)) = 0 →
      G₁ (shiftForm (-s) (arcForm w'.1)) = 0 → G₂ (shiftForm s (arcForm w'.1)) = 0 → w = w') :
    ∃ L, IsEnd (brokenNhd M v₁ v₂) L := by
  classical
  obtain ⟨δ₁, hδ₁, O₁, hO₁, T₁, hT₁, hT₁0, hspec₁⟩ := hG₁.exists_normalising
  obtain ⟨δ₂, hδ₂, O₂, hO₂, T₂, hT₂, hT₂0, hspec₂⟩ := hG₂.exists_normalising
  obtain ⟨εu, hεu, huniq⟩ := hunique
  obtain ⟨εr, hεr, -, r, hr, hrec⟩ := exists_forall_recentre hjoin hεu
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- the times are small near the maps
  have hsmall : ∀ {T : C(ℝ × I, X) → ℝ} {O : Set C(ℝ × I, X)} {v : C(closedBall (0 : ℂ) 1, X)},
      O ∈ 𝓝 (arcForm v) → ContinuousOn T O → T (arcForm v) = 0 → ∀ {e : ℝ}, 0 < e →
        {f ∈ O | |T f| < e} ∈ 𝓝 (arcForm v) := fun {T O v} hO hT hT0 {e} he =>
    inter_mem hO ((hT.continuousAt hO).abs.eventually (Iio_mem_nhds (by simp [hT0, he])))
  obtain ⟨ε₁, hε₁, hmem⟩ := exists_forall_shift_mem
    (interior_mem_nhds.2 (hsmall hO₁ hT₁ hT₁0 (lt_min (half_pos hδ) (lt_min hr one_pos))))
    (interior_mem_nhds.2 (hsmall hO₂ hT₂ hT₂0 (lt_min (half_pos hδ) (lt_min hr one_pos))))
  obtain ⟨ε₂, hε₂, hclose⟩ := exists_forall_centres_close h₁ h₂ (half_pos hδ)
  set ε₀ := min ε₁ (min ε₂ εr)
  have hε₀ : 0 < ε₀ := lt_min hε₁ (lt_min hε₂ hεr)
  have hle₁ : ε₀ ≤ ε₁ := min_le_left _ _
  have hle₂ : ε₀ ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hler : ε₀ ≤ εr := (min_le_right _ _).trans (min_le_right _ _)
  -- the times of a description
  set τ₁ := fun (w : C(closedBall (0 : ℂ) 1, X)) (c : ℝ) => c + T₁ (shiftForm c (arcForm w))
  set τ₂ := fun (w : C(closedBall (0 : ℂ) 1, X)) (c : ℝ) => c + T₂ (shiftForm c (arcForm w))
  have hgood : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {c₁ c₂ : ℝ}, ε₀⁻¹ < c₂ - c₁ →
      IsNearPair v₁ v₂ c₁ c₂ ε₀ w →
      (|τ₁ w c₁ - c₁| < min (δ / 2) (min r 1) ∧ G₁ (shiftForm (τ₁ w c₁) (arcForm w)) = 0) ∧
      (|τ₂ w c₂ - c₂| < min (δ / 2) (min r 1) ∧ G₂ (shiftForm (τ₂ w c₂) (arcForm w)) = 0) ∧
      shiftForm c₁ (arcForm w) ∈ interior O₁ ∧ shiftForm c₂ (arcForm w) ∈ interior O₂ := by
    intro w c₁ c₂ hc h
    obtain ⟨hm₁, hm₂⟩ := hmem w c₁ c₂ ((inv_anti₀ hε₀ hle₁).trans_lt hc) (h.mono hle₁)
    obtain ⟨ha₁, hb₁⟩ : shiftForm c₁ (arcForm w) ∈ O₁ ∧
        |T₁ (shiftForm c₁ (arcForm w))| < min (δ / 2) (min r 1) :=
      (interior_subset hm₁ : shiftForm c₁ (arcForm w) ∈
        {f | f ∈ O₁ ∧ |T₁ f| < min (δ / 2) (min r 1)})
    obtain ⟨ha₂, hb₂⟩ : shiftForm c₂ (arcForm w) ∈ O₂ ∧
        |T₂ (shiftForm c₂ (arcForm w))| < min (δ / 2) (min r 1) :=
      (interior_subset hm₂ : shiftForm c₂ (arcForm w) ∈
        {f | f ∈ O₂ ∧ |T₂ f| < min (δ / 2) (min r 1)})
    refine ⟨⟨by simpa [τ₁] using hb₁, ?_⟩, ⟨by simpa [τ₂] using hb₂, ?_⟩,
      interior_mono (fun f hf => hf.1) hm₁, interior_mono (fun f hf => hf.1) hm₂⟩
    · have := (hspec₁ _ ha₁).2.1
      rwa [shiftForm_shiftForm, add_comm] at this
    · have := (hspec₂ _ ha₂).2.1
      rwa [shiftForm_shiftForm, add_comm] at this
  have heq : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {c₁ c₂ d₁ d₂ : ℝ}, ε₀⁻¹ < c₂ - c₁ →
      ε₀⁻¹ < d₂ - d₁ → IsNearPair v₁ v₂ c₁ c₂ ε₀ w → IsNearPair v₁ v₂ d₁ d₂ ε₀ w →
      τ₁ w c₁ = τ₁ w d₁ ∧ τ₂ w c₂ = τ₂ w d₂ := by
    intro w c₁ c₂ d₁ d₂ hc hd h h'
    obtain ⟨e₁, e₂⟩ := hclose w c₁ c₂ d₁ d₂ ((inv_anti₀ hε₀ hle₂).trans_lt hc)
      ((inv_anti₀ hε₀ hle₂).trans_lt hd) (h.mono hle₂) (h'.mono hle₂)
    obtain ⟨⟨k₁, -⟩, ⟨k₂, -⟩, hm₁, hm₂⟩ := hgood hc h
    obtain ⟨⟨l₁, z₁⟩, ⟨l₂, z₂⟩, -, -⟩ := hgood hd h'
    have l₁' := l₁.trans_le (min_le_left _ _)
    have l₂' := l₂.trans_le (min_le_left _ _)
    have u₁ := (hspec₁ _ (interior_subset hm₁)).2.2 (τ₁ w d₁ - c₁)
      (by rw [abs_le]
          obtain ⟨p1, p2⟩ := abs_lt.1 e₁
          obtain ⟨p3, p4⟩ := abs_lt.1 l₁'
          constructor <;> linarith [min_le_left δ₁ δ₂])
            (by rwa [shiftForm_shiftForm, sub_add_cancel])
    have u₂ := (hspec₂ _ (interior_subset hm₂)).2.2 (τ₂ w d₂ - c₂)
      (by rw [abs_le]
          obtain ⟨p1, p2⟩ := abs_lt.1 e₂
          obtain ⟨p3, p4⟩ := abs_lt.1 l₂'
          constructor <;> linarith [min_le_right δ₁ δ₂])
            (by rwa [shiftForm_shiftForm, sub_add_cancel])
    exact ⟨by simp only [τ₁] at u₁ ⊢; linarith, by simp only [τ₂] at u₂ ⊢; linarith⟩
  set D : M → Prop := fun w => ∃ c : ℝ × ℝ, ε₀⁻¹ < c.2 - c.1 ∧ IsNearPair v₁ v₂ c.1 c.2 ε₀ w.1
  set len : M → ℝ := fun w => if h : D w then τ₂ w.1 h.choose.2 - τ₁ w.1 h.choose.1 else 0
  have hlen : ∀ {w : M} {c₁ c₂ : ℝ}, ε₀⁻¹ < c₂ - c₁ → IsNearPair v₁ v₂ c₁ c₂ ε₀ w.1 →
      len w = τ₂ w.1 c₂ - τ₁ w.1 c₁ := fun {w c₁ c₂} hc h => by
    have hD : D w := ⟨(c₁, c₂), hc, h⟩
    obtain ⟨e1, e2⟩ := heq hD.choose_spec.1 hc hD.choose_spec.2 h
    simp only [len, dif_pos hD, e1, e2]
  have hinvlen : ∀ w w' : M, (setoid M).r w w' → len w = len w' := by
    rintro w w' ⟨τ, hτ⟩
    by_cases hD : D w
    · obtain ⟨⟨c₁, c₂⟩, hc, h⟩ := hD
      have hc' : ε₀⁻¹ < (c₂ - τ) - (c₁ - τ) := by rwa [sub_sub_sub_cancel_right]
      rw [hlen hc h, hlen hc' (hτ ▸ h.translate τ)]
      simp only [τ₁, τ₂, ← hτ, arcForm_translate, shiftForm_shiftForm, sub_add_cancel]
      ring
    · have hD' : ¬ D w' := fun ⟨⟨c₁, c₂⟩, hc, h⟩ => hD ⟨(c₁ + τ, c₂ + τ), by simpa using hc, by
        have := h.translate (-τ)
        rw [← hτ, translate_translate, add_neg_cancel, translate_zero, sub_neg_eq_add,
          sub_neg_eq_add] at this
        exact this⟩
      simp [len, hD, hD']
  set L : Space M → ℝ := Quotient.lift len hinvlen
  have hdesc : ∀ {w : M} {ε : ℝ}, 0 < ε → ε ≤ ε₀ → mk M w ∈ brokenNhd M v₁ v₂ ε →
      ∃ c₁ c₂, ε⁻¹ < c₂ - c₁ ∧ IsNearPair v₁ v₂ c₁ c₂ ε w.1 ∧ ε₀⁻¹ < c₂ - c₁ ∧
        IsNearPair v₁ v₂ c₁ c₂ ε₀ w.1 := fun {w ε} hε hle hw => by
    obtain ⟨c₁, c₂, e, he, hc, h⟩ := mk_mem_brokenNhd.1 hw
    exact ⟨c₁, c₂, hc, h.mono he.le, (inv_anti₀ hε hle).trans_lt hc, h.mono (he.le.trans hle)⟩
  refine ⟨L, fun ε => isOpen_brokenNhd hinv v₁ v₂ ε, brokenNhd_mono v₁ v₂, ⟨ε₀, hε₀, ?_⟩, ?_, ?_,
    ?_, exists_eventually_notMem_brokenNhd hinv h₁ h₂⟩
  · -- continuity
    rintro p hp
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨c₁, c₂, e, he, hc, h⟩ := mk_mem_brokenNhd.1 hp
    refine ContinuousAt.continuousWithinAt ?_
    rw [← (isOpenQuotientMap_mk hinv).continuousAt_comp_iff]
    obtain ⟨-, -, hm₁, hm₂⟩ := hgood hc (h.mono he.le)
    have hc₁ : ContinuousAt (fun w' : M => shiftForm c₁ (arcForm w'.1)) w :=
      (continuous_shiftForm.comp (continuous_const.prodMk
        (continuous_arcForm.comp continuous_subtype_val))).continuousAt
    have hc₂ : ContinuousAt (fun w' : M => shiftForm c₂ (arcForm w'.1)) w :=
      (continuous_shiftForm.comp (continuous_const.prodMk
        (continuous_arcForm.comp continuous_subtype_val))).continuousAt
    have hcont : ContinuousAt (fun w' : M => τ₂ w'.1 c₂ - τ₁ w'.1 c₁) w :=
      (continuousAt_const.add (ContinuousAt.comp (f := fun w' : M => shiftForm c₂ (arcForm w'.1))
        (hT₂.continuousAt (mem_interior_iff_mem_nhds.1 hm₂)) hc₂)).sub
        (continuousAt_const.add (ContinuousAt.comp (f := fun w' : M => shiftForm c₁ (arcForm w'.1))
          (hT₁.continuousAt (mem_interior_iff_mem_nhds.1 hm₁)) hc₁))
    refine hcont.congr ?_
    have hnhd : {w' : M | dist w'.1 w.1 < ε₀ - e} ∈ 𝓝 w :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (sub_pos.2 he))
    filter_upwards [hnhd] with w' hw'
    refine (hlen hc fun s t => ⟨fun ht => ?_, fun ht => ?_⟩).symm
    · linarith [dist_triangle (w'.1 (stripPoint (t, s))) (w.1 (stripPoint (t, s)))
        (v₁ (stripPoint (t - c₁, s))), (h s t).1 ht,
        (ContinuousMap.dist_apply_le_dist (f := w'.1) (g := w.1) (stripPoint (t, s))).trans_lt hw']
    · linarith [dist_triangle (w'.1 (stripPoint (t, s))) (w.1 (stripPoint (t, s)))
        (v₂ (stripPoint (t - c₂, s))), (h s t).2 ht,
        (ContinuousMap.dist_apply_le_dist (f := w'.1) (g := w.1) (stripPoint (t, s))).trans_lt hw']
  · -- large
    intro T
    refine ⟨min ε₀ (1 / (|T| + 3)), lt_min hε₀ (by positivity), fun p hp => ?_⟩
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨c₁, c₂, hc, -, hc₀, h₀⟩ := hdesc (lt_min hε₀ (by positivity)) (min_le_left _ _) hp
    have hbig : |T| + 3 < c₂ - c₁ := lt_of_le_of_lt (by
      have h1 := inv_anti₀ (lt_min hε₀ (show (0 : ℝ) < 1 / (|T| + 3) by positivity))
        (min_le_right ε₀ (1 / (|T| + 3)))
      simpa only [one_div, inv_inv] using h1) hc
    obtain ⟨⟨k₁, -⟩, ⟨k₂, -⟩, -, -⟩ := hgood hc₀ h₀
    show T < len w
    rw [hlen hc₀ h₀]
    obtain ⟨a1, a2⟩ := abs_lt.1 k₁
    obtain ⟨a3, a4⟩ := abs_lt.1 k₂
    linarith [le_abs_self T, (min_le_right (δ / 2) (min r 1)).trans (min_le_right _ _)]
  · -- all large lengths
    intro ε hε
    have he : 0 < min ε ε₀ / 2 := half_pos (lt_min hε hε₀)
    obtain ⟨S, hS⟩ := eventually_atTop.1 ((hfamily _ he).and
      (eventually_gt_atTop ((ε⁻¹ + ε₀⁻¹) / 2)))
    refine ⟨2 * S, fun g hg => ?_⟩
    obtain ⟨⟨w, hw, hz₁, hz₂⟩, hgap⟩ := hS (g / 2) (by linarith)
    have hεinv : 0 < ε⁻¹ := inv_pos.2 hε
    have hε₀inv : 0 < ε₀⁻¹ := inv_pos.2 hε₀
    have hc₀ : ε₀⁻¹ < g / 2 - -(g / 2) := by linarith
    have h₀ : IsNearPair v₁ v₂ (-(g / 2)) (g / 2) ε₀ w.1 :=
      hw.mono (by linarith [min_le_right ε ε₀])
    refine ⟨mk M w, mk_mem_brokenNhd.2 ⟨_, _, _, ?_, ?_, hw⟩, ?_⟩
    · linarith [min_le_left ε ε₀]
    · linarith
    obtain ⟨-, -, hm₁, hm₂⟩ := hgood hc₀ h₀
    have u₁ := (hspec₁ _ (interior_subset hm₁)).2.2 0 (by simpa using hδ₁.le)
      (by rwa [shiftForm_zero])
    have u₂ := (hspec₂ _ (interior_subset hm₂)).2.2 0 (by simpa using hδ₂.le)
      (by rwa [shiftForm_zero])
    show len w = g
    rw [hlen hc₀ h₀]
    simp only [τ₁, τ₂, ← u₁, ← u₂]
    ring
  · -- uniqueness
    obtain ⟨S, hS⟩ := eventually_atTop.1 huniq
    refine ⟨min ε₀ (1 / (2 * |S| + 3)), lt_min hε₀ (by positivity), ?_⟩
    intro p hp p' hp' hpp
    -- each orbit has a map normalised at the opposite centres
    have hnorm : ∀ w : M, mk M w ∈ brokenNhd M v₁ v₂ (min ε₀ (1 / (2 * |S| + 3))) →
        ∃ w' : M, mk M w' = mk M w ∧ S ≤ len w / 2 ∧
          IsNearPair v₁ v₂ (-(len w / 2)) (len w / 2) εu w'.1 ∧
          G₁ (shiftForm (-(len w / 2)) (arcForm w'.1)) = 0 ∧
          G₂ (shiftForm (len w / 2) (arcForm w'.1)) = 0 := by
      intro w hw
      obtain ⟨c₁, c₂, hc, -, hc₀, h₀⟩ := hdesc (lt_min hε₀ (by positivity)) (min_le_left _ _) hw
      obtain ⟨⟨k₁, z₁⟩, ⟨k₂, z₂⟩, -, -⟩ := hgood hc₀ h₀
      have hbig : 2 * |S| + 3 < c₂ - c₁ := lt_of_le_of_lt (by
        have h1 := inv_anti₀ (lt_min hε₀ (show (0 : ℝ) < 1 / (2 * |S| + 3) by positivity))
          (min_le_right ε₀ (1 / (2 * |S| + 3)))
        simpa only [one_div, inv_inv] using h1) hc
      have hr₁ : |τ₁ w.1 c₁ - c₁| ≤ r :=
        (k₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
      have hr₂ : |τ₂ w.1 c₂ - c₂| ≤ r :=
        (k₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
      set m := (τ₁ w.1 c₁ + τ₂ w.1 c₂) / 2
      have hnear := (hrec w.1 c₁ c₂ _ _ ((inv_anti₀ hε₀ hler).trans_lt hc₀) hr₁ hr₂
        (h₀.mono hler)).translate m
      have hL : len w = τ₂ w.1 c₂ - τ₁ w.1 c₁ := hlen hc₀ h₀
      refine ⟨⟨_, hinv m _ w.2⟩, (mk_eq_mk_iff.2 ⟨m, rfl⟩).symm, ?_, ?_, ?_, ?_⟩
      · rw [hL]
        obtain ⟨a1, a2⟩ := abs_lt.1 (k₁.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        obtain ⟨a3, a4⟩ := abs_lt.1 (k₂.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        linarith [le_abs_self S]
      · convert hnear using 1 <;> rw [hL] <;> simp only [m] <;> ring
      · show G₁ (shiftForm _ (arcForm (translate m w.1))) = 0
        rw [arcForm_translate, shiftForm_shiftForm,
          show -(len w / 2) + m = τ₁ w.1 c₁ by rw [hL]; simp only [m]; ring]
        exact z₁
      · show G₂ (shiftForm _ (arcForm (translate m w.1))) = 0
        rw [arcForm_translate, shiftForm_shiftForm,
          show len w / 2 + m = τ₂ w.1 c₂ by rw [hL]; simp only [m]; ring]
        exact z₂
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨w', rfl⟩ := Quotient.mk_surjective p'
    obtain ⟨a, ha, hSa, hna, ha₁, ha₂⟩ := hnorm w hp
    obtain ⟨b, hb, -, hnb, hb₁, hb₂⟩ := hnorm w' hp'
    rw [← show len w = len w' from hpp] at hnb hb₁ hb₂
    show mk M w = mk M w'
    rw [← ha, ← hb, hS _ hSa a b hna hnb ha₁ ha₂ hb₁ hb₂]

end FloerAnalysis.Orbits
