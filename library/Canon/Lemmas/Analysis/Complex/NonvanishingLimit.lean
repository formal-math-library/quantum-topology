/-
Limits of nonvanishing holomorphic functions.
-/
import Canon.Lemmas.Analysis.Complex.HalfPlaneReflection
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Limits of nonvanishing holomorphic functions

The theorem of Hurwitz at one point: if nonvanishing holomorphic functions on a disc converge and
the limit vanishes at the centre, it vanishes near the centre.  By reflection the same holds on a
half disc for functions that are real and nonvanishing on the diameter.

## Main results

* `Complex.eventually_eq_zero_of_tendsto_ne_zero`: the theorem at a point.
* `Complex.eventually_eq_zero_of_tendsto_ne_zero_halfPlane`: the theorem at a point of the edge.
-/

open Set Filter Metric
open scoped ComplexConjugate Topology

namespace Complex

/-- **Hurwitz.**  A limit of nonvanishing holomorphic functions that vanishes at a point vanishes
near it. -/
theorem eventually_eq_zero_of_tendsto_ne_zero {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {b : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) (ball b r) ∧ ∀ z ∈ ball b r, F n z ≠ 0)
    (hlim : ∀ z ∈ ball b r, Tendsto (fun a : ι × ℂ => F a.1 a.2) (l ×ˢ 𝓝 z) (𝓝 (f z)))
    (h0 : f b = 0) : ∀ᶠ z in 𝓝 b, f z = 0 := by
  have hpt : ∀ z ∈ ball b r, Tendsto (F · z) l (𝓝 (f z)) := fun z hz =>
    (hlim z hz).comp (tendsto_id.prodMk tendsto_const_nhds)
  have huni : TendstoLocallyUniformlyOn F f l (ball b r) := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε z hz => ?_
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 ((hlim z hz).eventually
      (ball_mem_nhds (f z) (by positivity : (0 : ℝ) < ε / 3)))
    refine ⟨{y | Q y} ∩ ball b r, mem_nhdsWithin_of_mem_nhds
      (inter_mem hQ (isOpen_ball.mem_nhds hz)), ?_⟩
    filter_upwards [hP] with n hn y hy
    have h1 : dist (f y) (f z) ≤ ε / 3 := le_of_tendsto ((hpt y hy.2).dist tendsto_const_nhds)
      (hP.mono fun m hm => (hPQ hm hy.1).le)
    have h2 : dist (F n y) (f z) < ε / 3 := hPQ hn hy.1
    linarith [dist_triangle_right (f y) (F n y) (f z)]
  have hfd : DifferentiableOn ℂ f (ball b r) :=
    huni.differentiableOn (hF.mono fun n hn => hn.1) isOpen_ball
  rcases (hfd.analyticAt (ball_mem_nhds b hr)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  exfalso
  -- a circle about the centre without zeros of the limit
  obtain ⟨s, hs, hsne⟩ := Metric.mem_nhdsWithin_iff.1 h
  obtain ⟨ρ, hρ, hρs, hρr⟩ : ∃ ρ > 0, ρ < s ∧ ρ < r :=
    ⟨min s r / 2, by positivity, by linarith [min_le_left s r], by linarith [min_le_right s r]⟩
  have hK : closedBall b ρ ⊆ ball b r := closedBall_subset_ball hρr
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere b ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le)
    ((hfd.continuousOn.mono (sphere_subset_closedBall.trans hK)).norm)
  have hm : 0 < ‖f z₀‖ := norm_pos_iff.2 (hsne ⟨mem_ball.2 (mem_sphere.1 hz₀ ▸ hρs),
    ne_of_mem_sphere hz₀ hρ.ne'⟩)
  have hu : TendstoUniformlyOn F f l (closedBall b ρ) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
      (huni.mono hK)
  obtain ⟨n, ⟨hd, hne⟩, hn⟩ :=
    (hF.and (Metric.tendstoUniformlyOn_iff.1 hu (‖f z₀‖ / 3) (by positivity))).exists
  have hb := hn b (mem_closedBall_self hρ.le)
  rw [h0, dist_zero_left] at hb
  have hcl : closure (ball b ρ) = closedBall b ρ := closure_ball b hρ.ne'
  have hdc : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball b ρ) :=
    ⟨((hd.mono (ball_subset_closedBall.trans hK)).inv fun z hz =>
      hne z (hK (ball_subset_closedBall hz))), hcl ▸ ((hd.continuousOn.mono hK).inv₀ fun z hz =>
        hne z (hK hz))⟩
  have hbound := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
    (C := (2 / 3 * ‖f z₀‖)⁻¹) (fun z hz => ?_) (hcl ▸ mem_closedBall_self hρ.le)
  · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.2 (hne b (mem_ball_self hr))) (by positivity)] at hbound
    linarith
  · rw [frontier_ball b hρ.ne'] at hz
    have h1 : ‖f z₀‖ ≤ ‖f z‖ := hmin hz
    have h2 := hn z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h2
    rw [norm_inv]
    refine (inv_le_inv₀ (norm_pos_iff.2 (hne z (hK (sphere_subset_closedBall hz))))
      (by positivity)).2 ?_
    linarith [norm_le_norm_add_norm_sub' (f z) (F n z)]

/-- **Hurwitz on the edge.**  A limit on a half disc of functions continuous up to the diameter,
holomorphic inside, real on the diameter and without zeros, that vanishes at the centre, vanishes
near it. -/
theorem eventually_eq_zero_of_tendsto_ne_zero_halfPlane {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {b : ℂ} {r : ℝ} (hr : 0 < r) (hb : b.im = 0)
    (hF : ∀ᶠ n in l, ContinuousOn (F n) (ball b r ∩ {z | 0 ≤ z.im}) ∧
      DifferentiableOn ℂ (F n) (ball b r ∩ {z | 0 < z.im}) ∧
      (∀ z ∈ ball b r, z.im = 0 → (F n z).im = 0) ∧
      ∀ z ∈ ball b r, 0 ≤ z.im → F n z ≠ 0)
    (hlim : ∀ z ∈ ball b r, 0 ≤ z.im →
      Tendsto (fun a : ι × ℂ => F a.1 a.2) (l ×ˢ 𝓝[{z | 0 ≤ z.im}] z) (𝓝 (f z)))
    (h0 : f b = 0) : ∀ᶠ z in 𝓝[{z | 0 ≤ z.im}] b, f z = 0 := by
  classical
  set U := ball b r
  have hconj : ∀ z ∈ U, conj z ∈ U := fun z hz => by
    rw [mem_ball, ← conj_eq_iff_im.2 hb, dist_conj_conj]
    exact hz
  let G : ι → ℂ → ℂ := fun n z => if 0 ≤ z.im then F n z else conj (F n (conj z))
  let g : ℂ → ℂ := fun z => if 0 ≤ z.im then f z else conj (f (conj z))
  have hG : ∀ᶠ n in l, DifferentiableOn ℂ (G n) U ∧ ∀ z ∈ U, G n z ≠ 0 := hF.mono fun n hn => by
    obtain ⟨hc, hd, hreal, hne⟩ := hn
    obtain ⟨e, hed, hee, hes⟩ :=
      exists_differentiableOn_eqOn_conj_symm isOpen_ball hconj hc hd hreal
    have hval : ∀ z ∈ U, G n z = e z := fun z hz => by
      by_cases h : 0 ≤ z.im
      · simp only [G, if_pos h]
        exact (hee ⟨hz, h⟩).symm
      · simp only [G, if_neg h]
        have h2 := hee (x := conj z) ⟨hconj z hz, by simpa using (not_le.1 h).le⟩
        rw [← h2, hes z hz, conj_conj]
    refine ⟨hed.congr hval, fun z hz => ?_⟩
    by_cases h : 0 ≤ z.im
    · simpa only [G, if_pos h] using hne z hz h
    · simp only [G, if_neg h, ne_eq, map_eq_zero]
      exact hne _ (hconj z hz) (by simpa using (not_le.1 h).le)
  have hzero : ∀ z ∈ U, z.im = 0 → (f z).im = 0 := fun z hz h =>
    tendsto_nhds_unique ((continuous_im.tendsto _).comp ((hlim z hz h.ge).comp
      ((tendsto_id (x := l)).prodMk (tendsto_nhdsWithin_iff.2
        ⟨tendsto_const_nhds, .of_forall fun _ => h.ge⟩))))
      (tendsto_const_nhds.congr' (hF.mono fun n hn => (hn.2.2.1 z hz h).symm))
  have hlimG : ∀ z ∈ U, Tendsto (fun a : ι × ℂ => G a.1 a.2) (l ×ˢ 𝓝 z) (𝓝 (g z)) := by
    intro z hz
    have hc : Tendsto (fun a : ℂ => conj a) (𝓝 z) (𝓝 (conj z)) := continuous_conj.tendsto z
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hev : ∀ᶠ a in l ×ˢ 𝓝 z, a.2.im < 0 :=
        (((isOpen_lt continuous_im continuous_const).mem_nhds h) : {a : ℂ | a.im < 0} ∈ 𝓝 z) |>
          tendsto_snd.eventually
      have h1 : Tendsto (fun a : ι × ℂ => (a.1, conj a.2)) (l ×ˢ 𝓝 z)
          (l ×ˢ 𝓝[{z | 0 ≤ z.im}] conj z) :=
        tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨hc.comp tendsto_snd,
          hev.mono fun a ha => by simpa using ha.le⟩)
      rw [show g z = conj (f (conj z)) from if_neg (not_le.2 h)]
      refine ((continuous_conj.tendsto _).comp ((hlim _ (hconj z hz) (by simpa using h.le)).comp
        h1)).congr' (hev.mono fun a ha => ?_)
      simp [G, not_le.2 ha]
    · have hz' : conj z = z := conj_eq_iff_im.2 h
      have hc' : Tendsto (fun a : ι × ℂ => conj a.2) (l ×ˢ 𝓝 z) (𝓝 z) := by
        have h' := hc.comp (tendsto_snd (f := l))
        rwa [hz'] at h'
      rw [show g z = f z from if_pos h.ge]
      refine Tendsto.if ?_ ?_
      · have h1 : Tendsto (fun a : ι × ℂ => (a.1, a.2))
            ((l ×ˢ 𝓝 z) ⊓ 𝓟 {a | 0 ≤ a.2.im}) (l ×ˢ 𝓝[{z | 0 ≤ z.im}] z) :=
          (tendsto_fst.mono_left inf_le_left).prodMk (tendsto_nhdsWithin_iff.2
            ⟨tendsto_snd.mono_left inf_le_left,
              mem_inf_of_right (mem_principal.2 fun a ha => ha)⟩)
        exact (hlim z hz h.ge).comp h1
      · have h1 : Tendsto (fun a : ι × ℂ => (a.1, conj a.2))
            ((l ×ˢ 𝓝 z) ⊓ 𝓟 {a | ¬ 0 ≤ a.2.im}) (l ×ˢ 𝓝[{z | 0 ≤ z.im}] z) :=
          (tendsto_fst.mono_left inf_le_left).prodMk (tendsto_nhdsWithin_iff.2
            ⟨hc'.mono_left inf_le_left,
              mem_inf_of_right (mem_principal.2 fun a ha => by
                have : ¬ 0 ≤ a.2.im := ha
                simpa using (not_le.1 this).le)⟩)
        have h2 := (continuous_conj.tendsto _).comp ((hlim z hz h.ge).comp h1)
        rw [conj_eq_iff_im.2 (hzero z hz h)] at h2
        exact h2
    · have hev : ∀ᶠ a in l ×ˢ 𝓝 z, 0 < a.2.im :=
        (((isOpen_lt continuous_const continuous_im).mem_nhds h) : {a : ℂ | 0 < a.im} ∈ 𝓝 z) |>
          tendsto_snd.eventually
      rw [show g z = f z from if_pos h.le]
      refine ((hlim z hz h.le).comp (tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2
        ⟨tendsto_snd, hev.mono fun a ha => le_of_lt ha⟩))).congr' (hev.mono fun a ha => ?_)
      simp [G, le_of_lt ha]
  have := eventually_eq_zero_of_tendsto_ne_zero hr hG hlimG
    (show g b = 0 by simp only [g, if_pos hb.ge]; exact h0)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with z hz hz'
  simpa only [g, if_pos (show 0 ≤ z.im from hz')] using hz

end Complex
