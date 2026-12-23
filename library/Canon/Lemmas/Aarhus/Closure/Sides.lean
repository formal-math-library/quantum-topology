/-
The sides of the box on which the returning arcs pass.
-/
import Canon.Lemmas.Aarhus.Closure.Gauge
import Canon.Lemmas.Aarhus.Closure.Interval
import Canon.Lemmas.Aarhus.Closure.HalfPlane

/-!
# The sides of the returning arcs

In polar coordinates around the box the returning arcs are paths in a half plane, and so are
their translates by whole turns; as they are disjoint their ends cannot alternate. Hence every
arc passes either to the right of the box (turn `0`) or to the left of it (turn `-1`), and every
arc of the left lies to the left of every arc of the right.

* `Aarhus.Closure.IsRoomy`: normal pictures whose returning arcs keep away from the rectangle
  `[-δ, 1 + δ] × [-δ, h + δ]` outside their straight ends.
* `Aarhus.Closure.IsRoomy.exists_side`: the sides.
-/

open Set Filter Topology Complex Function
open scoped ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- The point of the projection plane under a point of space. -/
def planar (q : ℝ × ℝ × ℝ) : ℝ × ℝ := (q.1, q.2.2)

theorem contDiff_planar : ContDiff ℝ ∞ planar :=
  contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)

/-- A normal picture with straight ends of length `4 δ` whose returning arcs are otherwise more
than `δ` away from the box. -/
structure IsRoomy (p : Fin n → ℝ) (h δ : ℝ) (γ : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop where
  normal : IsNormal p h (4 * δ) γ
  le_pi : 8 * δ ≤ π
  lt_end : ∀ i, δ < p i ∧ δ < 1 - p i
  margin : ∀ i, ∀ t ∈ Ioo (π + δ) (2 * π - δ),
    ¬((γ i t).1 ∈ Icc (-δ) (1 + δ) ∧ (γ i t).2.2 ∈ Icc (-δ) (h + δ))

variable {p : Fin n → ℝ} {h δ : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ}

theorem IsRoomy.delta_pos (hR : IsRoomy p h δ γ) : 0 < δ := by
  linarith [hR.normal.delta_pos]

/-- The lower straight end. -/
theorem IsRoomy.eq_low (hR : IsRoomy p h δ γ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc π (π + 4 * δ)) : γ i t = (p i, 0, π - t) :=
  hR.normal.bottom_line i t
    (abs_le.2 ⟨by linarith [ht.1, hR.delta_pos], by linarith [ht.2]⟩)

/-- The upper straight end. -/
theorem IsRoomy.eq_high (hR : IsRoomy p h δ γ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (2 * π - 4 * δ) (2 * π)) : γ i t = (p i, 0, h + 2 * π - t) := by
  rw [← hR.normal.picture.isLink.periodic i |>.sub_eq t,
    hR.normal.top_line i _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2, hR.delta_pos]⟩)]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

/-- All small `δ` leave room. -/
theorem IsNormal.eventually_isRoomy {δ₀ : ℝ} (hN : IsNormal p h δ₀ γ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsRoomy p h δ γ := by
  have hP := hN.picture
  set d := min δ₀ π with hd
  have hd0 : 0 < d := lt_min hN.delta_pos Real.pi_pos
  have hcomp : ∀ i, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (π + d) (2 * π - d),
      ¬((γ i t).1 ∈ Icc (-δ) (1 + δ) ∧ (γ i t).2.2 ∈ Icc (-δ) (h + δ)) := by
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hopen : IsOpen {q : ℝ × ℝ |
        ¬((γ i q.2).1 ∈ Icc (-q.1) (1 + q.1) ∧ (γ i q.2).2.2 ∈ Icc (-q.1) (h + q.1))} := by
      have hc : Continuous fun q : ℝ × ℝ => γ i q.2 :=
        (hP.isLink.contDiff i).continuous.comp continuous_snd
      have h1 := continuous_fst.comp hc
      have h2 := continuous_snd.comp (continuous_snd.comp hc)
      exact (((isClosed_le continuous_fst.neg h1).inter
        (isClosed_le h1 (continuous_const.add continuous_fst))).inter
        ((isClosed_le continuous_fst.neg h2).inter
          (isClosed_le h2 (continuous_const.add continuous_fst)))).isOpen_compl
    refine hopen.mem_nhds (show ¬_ from ?_)
    simpa using (hP.outside i t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), 4 * δ < d ∧ 8 * δ < π ∧ (∀ i, δ < p i ∧ δ < 1 - p i) ∧
      ∀ i, ∀ t ∈ Icc (π + d) (2 * π - d),
        ¬((γ i t).1 ∈ Icc (-δ) (1 + δ) ∧ (γ i t).2.2 ∈ Icc (-δ) (h + δ)) := by
    refine ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const
      (by simpa using hd0)).and (((continuous_const.mul continuous_id).continuousAt
        |>.eventually_lt_const (by simpa using Real.pi_pos)).and ((eventually_all.2 fun i => ?_).and
          (eventually_all.2 hcomp)))
    exact (eventually_lt_nhds (hP.mem i).1).and (eventually_lt_nhds (sub_pos.2 (hP.mem i).2))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with δ ⟨h1, h2, h3, h4⟩ (hδ : 0 < δ)
  have hN' := hN.mono (show 0 < 4 * δ by linarith) (h1.le.trans (min_le_left _ _))
  refine ⟨hN', h2.le, h3, fun i t ht hcon => ?_⟩
  rcases lt_or_ge t (π + d) with ha | ha
  · rw [hN.bottom_line i t (abs_le.2 ⟨by linarith [ht.1, hN.delta_pos],
      by linarith [min_le_left δ₀ π]⟩)] at hcon
    linarith [hcon.2.1, ht.1]
  rcases le_or_gt t (2 * π - d) with hb | hb
  · exact h4 i t ⟨ha, hb⟩ hcon
  · rw [← hP.isLink.periodic i |>.sub_eq t, hN.top_line i _
      (abs_le.2 ⟨by linarith [min_le_left δ₀ π], by linarith [ht.2, hN.delta_pos]⟩)] at hcon
    linarith [hcon.2.2, ht.2]

/-- A point of a returning arc is not the centre of a rectangle that spans less of the plane. -/
theorem IsRoomy.frame_ne_zero (hR : IsRoomy p h δ γ) {l r : ℝ} (hlr : l < r)
    (hc : (l + r) / 2 ∈ Icc (0 : ℝ) 1) (i : Fin n) {t : ℝ} (ht : t ∈ Icc π (2 * π)) :
    frame l r h δ (planar (γ i t)) ≠ 0 := by
  intro h0
  have hh := hR.normal.picture.height_pos
  have hu := unframe_frame hlr (show 0 < h + 2 * δ by linarith [hR.delta_pos]) (planar (γ i t))
  rw [h0, unframe] at hu
  obtain ⟨hx, hz⟩ := Prod.ext_iff.1 hu
  simp only [Complex.zero_re, Complex.zero_im, planar, mul_zero, zero_add] at hx hz
  rcases ht.1.eq_or_lt with rfl | ha
  · rw [show γ i π = (p i, 0, 0) from hR.normal.picture.bottom i] at hz
    linarith [show h / 2 = (0 : ℝ) from hz]
  rcases ht.2.eq_or_lt with rfl | hb
  · rw [hR.eq_high i ⟨by linarith [hR.delta_pos], le_rfl⟩] at hz
    linarith [show h / 2 = h + 2 * π - 2 * π from hz]
  · refine (hR.normal.picture.outside i t ⟨ha, by linarith⟩).2 ⟨?_, ?_⟩
    · rw [← hx]; exact hc
    · rw [← hz]; exact ⟨by linarith, by linarith⟩

/-- Two points of the lower half plane on one gauge level lie in the order of their real parts. -/
theorem arg_lt_arg_of_gauge_eq {k : ℕ} (hk : k ≠ 0) {v w : ℂ} (hv : v.im < 0) (hw : w.im < 0)
    (he : gauge k v = gauge k w) (hre : v.re < w.re) : arg v < arg w := by
  have hne : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  have key : ∀ {a b : ℝ}, 0 ≤ a → a < b → a ^ (2 * k) < b ^ (2 * k) := fun ha hab =>
    pow_lt_pow_left₀ hab ha hne
  have hpow : ∀ x : ℝ, (-x) ^ (2 * k) = x ^ (2 * k) := fun x => (even_two_mul k).neg_pow x
  have hcross : v.re * (-w.im) < w.re * (-v.im) := by
    have hv' : 0 < -v.im := neg_pos.2 hv
    have hw' : 0 < -w.im := neg_pos.2 hw
    unfold gauge at he
    rcases le_or_gt 0 v.re with h0 | h0
    · have h1 := key h0 hre
      have h2 : -w.im < -v.im := by
        by_contra hcon
        have := pow_le_pow_left₀ hv'.le (not_lt.1 hcon) (2 * k)
        rw [hpow, hpow] at this
        linarith
      exact (mul_le_mul_of_nonneg_left h2.le h0).trans_lt (mul_lt_mul_of_pos_right hre hv')
    rcases le_or_gt 0 w.re with h1 | h1
    · exact (mul_neg_of_neg_of_pos h0 hw').trans_le (mul_nonneg h1 hv'.le)
    · have h2 := key (neg_nonneg.2 h1.le) (neg_lt_neg hre)
      rw [hpow, hpow] at h2
      have h3 : -v.im < -w.im := by
        by_contra hcon
        have := pow_le_pow_left₀ hw'.le (not_lt.1 hcon) (2 * k)
        rw [hpow, hpow] at this
        linarith
      exact (mul_lt_mul_of_pos_right hre hw').trans_le
        (mul_le_mul_of_nonpos_left h3.le h1.le)
  have hv0 : v ≠ 0 := fun h => hv.ne (by rw [h]; rfl)
  have hw0 : w ≠ 0 := fun h => hw.ne (by rw [h]; rfl)
  by_contra hcon
  have h1 : Real.sin (arg v - arg w) ≥ 0 := Real.sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.2 (not_lt.1 hcon)) (by linarith [arg_neg_iff.2 hv, neg_pi_lt_arg w])
  rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hv0,
    Complex.cos_arg hw0] at h1
  have hpos : 0 < ‖v‖ * ‖w‖ := mul_pos (norm_pos_iff.2 hv0) (norm_pos_iff.2 hw0)
  have e : v.im / ‖v‖ * (w.re / ‖w‖) - v.re / ‖v‖ * (w.im / ‖w‖)
      = -(w.re * (-v.im) - v.re * (-w.im)) / (‖v‖ * ‖w‖) := by
    field_simp
    ring
  rw [e] at h1
  have h2 := (div_nonneg_iff.1 h1).resolve_right fun h3 => by linarith [h3.2]
  linarith [h2.1]

/-- A path in a half plane and one with alternating ends, either of them possibly run backwards,
cannot be disjoint. -/
theorem not_alternating {u v : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hu' : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (u s).re)
    (hv' : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (v s).re) (hu₀ : (u 0).re = 0) (hu₁ : (u 1).re = 0)
    (hv₀ : (v 0).re = 0) (hv₁ : (v 1).re = 0)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, u s ≠ v s') :
    ¬((u 0).im < (v 0).im ∧ (v 0).im < (u 1).im ∧ (u 1).im < (v 1).im) := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨s, hs, t, ht, he⟩ :=
    exists_eq_of_interleaved hu hv hu' hv' hu₀ hu₁ hv₀ hv₁ h1 h2 h3
  exact hne s hs t ht he

/-- **The sides of the returning arcs.** Every arc passes to the right or to the left of the box,
and the arcs of the left are to the left of those of the right. -/
theorem IsRoomy.exists_side (hR : IsRoomy p h δ γ) :
    ∃ right : Fin n → Bool,
      (∀ i, IsTurn (fun t => frame (-δ) (1 + δ) h δ (planar (γ i t)))
        (if right i then 0 else -1)) ∧
      ∀ i j, right i → right j = false → p j < p i := by
  classical
  have hP := hR.normal.picture
  have hh := hP.height_pos
  have hδ := hR.delta_pos
  have hlr : -δ < 1 + δ := by linarith
  have hhδ : 0 < h + 2 * δ := by linarith
  have hπ := Real.pi_pos
  have hδπ := hR.le_pi
  obtain ⟨k, hk, hkin⟩ : ∃ k : ℕ, k ≠ 0 ∧ ∀ i, ∀ z ∈ Icc (-(δ / 2)) (h + δ / 2),
      gauge k (frame (-δ) (1 + δ) h δ (p i, z)) < 1 := by
    obtain ⟨k, hk, hk'⟩ := ((eventually_all.2 fun i => eventually_gauge_frame_lt
      (l := -δ) (r := 1 + δ) (x := p i) ⟨by linarith [(hP.mem i).1], by linarith [(hP.mem i).2]⟩
      hh hδ).and
      (eventually_ne_atTop (0 : ℕ))).exists
    exact ⟨k, hk', hk⟩
  set w : Fin n → ℝ → ℂ := fun i t => frame (-δ) (1 + δ) h δ (planar (γ i t)) with hw
  have hwc : ∀ i, Continuous (w i) := fun i => (contDiff_frame _ _ _ _).continuous.comp
    (contDiff_planar.continuous.comp (hP.isLink.contDiff i).continuous)
  have hw0 : ∀ i, ∀ t ∈ Icc π (2 * π), w i t ≠ 0 := fun i t ht =>
    hR.frame_ne_zero hlr ⟨by linarith, by linarith⟩ i ht
  have hlow : ∀ i, ∀ t ∈ Icc π (π + 4 * δ),
      (w i t).re = (2 * p i - 1) / (1 + 2 * δ) ∧ (w i t).im = (2 * (π - t) - h) / (h + 2 * δ) :=
    fun i t ht => by
    simp only [hw, frame_re, frame_im, planar, hR.eq_low i ht, and_true]
    ring
  have hhigh : ∀ i, ∀ t ∈ Icc (2 * π - 4 * δ) (2 * π),
      (w i t).re = (2 * p i - 1) / (1 + 2 * δ) ∧
        (w i t).im = (2 * (h + 2 * π - t) - h) / (h + 2 * δ) := fun i t ht => by
    simp only [hw, frame_re, frame_im, planar, hR.eq_high i ht, and_true]
    ring
  have hneg : ∀ i, ∀ t ∈ Icc π (π + 4 * δ), (w i t).im < 0 := fun i t ht => by
    rw [(hlow i t ht).2]
    exact div_neg_of_neg_of_pos (by linarith [ht.1]) hhδ
  have hpos : ∀ i, ∀ t ∈ Icc (2 * π - 4 * δ) (2 * π), 0 < (w i t).im := fun i t ht => by
    rw [(hhigh i t ht).2]
    exact div_pos (by linarith [ht.2]) hhδ
  have hgc : ∀ i, Continuous fun t => gauge k (w i t) := fun i =>
    (contDiff_gauge k).continuous.comp (hwc i)
  have hmid : ∀ i, ∀ t ∈ Ioo (π + δ) (2 * π - δ), 1 < gauge k (w i t) := fun i t ht =>
    one_lt_gauge_frame hk hlr hhδ (hR.margin i t ht)
  -- the times at which the arcs leave and reach the rounded box
  have hends : ∀ i, ∃ α ∈ Icc π (π + δ), ∃ β ∈ Icc (2 * π - δ) (2 * π),
      gauge k (w i α) = 1 ∧ gauge k (w i β) = 1 ∧ ∀ t ∈ Icc α β, 1 ≤ gauge k (w i t) := by
    intro i
    have hA : gauge k (w i π) < 1 := by
      rw [show w i π = frame (-δ) (1 + δ) h δ (p i, 0) by
        simp [hw, planar, show γ i π = (p i, 0, 0) from hP.bottom i]]
      exact hkin i 0 ⟨by linarith, by linarith⟩
    have hB : gauge k (w i (2 * π)) < 1 := by
      rw [show w i (2 * π) = frame (-δ) (1 + δ) h δ (p i, h) by
        simp [hw, planar, hR.eq_high i (t := 2 * π) ⟨by linarith, le_rfl⟩]]
      exact hkin i h ⟨by linarith, by linarith⟩
    have hA' : 1 ≤ gauge k (w i (π + δ)) := by
      have him : (w i (π + δ)).im ^ (2 * k) = 1 := by
        rw [(hlow i _ ⟨by linarith, by linarith⟩).2,
          show 2 * (π - (π + δ)) - h = -(h + 2 * δ) by ring, neg_div, div_self hhδ.ne',
          (even_two_mul k).neg_pow, one_pow]
      unfold gauge
      linarith [(even_two_mul k).pow_nonneg (w i (π + δ)).re]
    have hB' : 1 ≤ gauge k (w i (2 * π - δ)) := by
      have him : (w i (2 * π - δ)).im ^ (2 * k) = 1 := by
        rw [(hhigh i _ ⟨by linarith, by linarith⟩).2,
          show 2 * (h + 2 * π - (2 * π - δ)) - h = h + 2 * δ by ring, div_self hhδ.ne', one_pow]
      unfold gauge
      linarith [(even_two_mul k).pow_nonneg (w i (2 * π - δ)).re]
    obtain ⟨α, hα, hαe⟩ := intermediate_value_Icc (show π ≤ π + δ by linarith)
      (hgc i).continuousOn ⟨hA.le, hA'⟩
    obtain ⟨β, hβ, hβe⟩ := intermediate_value_Icc' (show 2 * π - δ ≤ 2 * π by linarith)
      (hgc i).continuousOn ⟨hB.le, hB'⟩
    simp only at hαe hβe
    refine ⟨α, hα, β, hβ, hαe, hβe, fun t ht => ?_⟩
    rcases le_or_gt t (π + δ) with h1 | h1
    · rw [← hαe]
      obtain ⟨e1, e2⟩ := hlow i t ⟨by linarith [hα.1, ht.1], by linarith⟩
      obtain ⟨e3, e4⟩ := hlow i α ⟨hα.1, by linarith [hα.2]⟩
      unfold gauge
      rw [e1, e2, e3, e4]
      refine add_le_add le_rfl ?_
      rw [← (even_two_mul k).neg_pow, ← (even_two_mul k).neg_pow ((2 * (π - t) - h) / (h + 2 * δ))]
      refine pow_le_pow_left₀ ?_ ?_ _
      · rw [← neg_div]; exact div_nonneg (by linarith [hα.1]) hhδ.le
      · rw [← neg_div, ← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [ht.1]) hhδ.le
    rcases le_or_gt (2 * π - δ) t with h2 | h2
    · rw [← hβe]
      obtain ⟨e1, e2⟩ := hhigh i t ⟨by linarith, by linarith [hβ.2, ht.2]⟩
      obtain ⟨e3, e4⟩ := hhigh i β ⟨by linarith [hβ.1], hβ.2⟩
      unfold gauge
      rw [e1, e2, e3, e4]
      refine add_le_add le_rfl (pow_le_pow_left₀ ?_ ?_ _)
      · exact div_nonneg (by linarith [hβ.2]) hhδ.le
      · exact div_le_div_of_nonneg_right (by linarith [ht.2]) hhδ.le
    · exact (hmid i t ⟨h1, h2⟩).le
  choose α hα β hβ hαe hβe hout using hends
  choose m hm using fun i => exists_isTurn (hwc i).continuousOn (hw0 i)
  choose L hLc hLe hL0 hL1 using hm
  have hI : ∀ i, Icc (α i) (β i) ⊆ Icc π (2 * π) := fun i =>
    Icc_subset_Icc (hα i).1 (hβ i).2
  -- the coordinates of the ends
  have hLα : ∀ i, L i (α i) = Complex.log (w i (α i)) := fun i =>
    eqOn_of_exp_eqOn isPreconnected_Icc
      ((hLc i).mono (Icc_subset_Icc le_rfl (by linarith [(hα i).2])))
      ((hwc i).continuousOn.clog fun t ht => Or.inr (hneg i t
        ⟨ht.1, ht.2.trans (by linarith [(hα i).2])⟩).ne)
      (fun t ht => (hLe i ⟨ht.1, by linarith [ht.2, (hα i).2]⟩).trans
        (Complex.exp_log (hw0 i t ⟨ht.1, by linarith [ht.2, (hα i).2]⟩)).symm)
      (show π ∈ Icc π (α i) from ⟨le_rfl, (hα i).1⟩) (hL0 i) ⟨(hα i).1, le_rfl⟩
  have hLβ : ∀ i, L i (β i) = Complex.log (w i (β i)) + m i * (2 * π * I) := fun i =>
    eqOn_of_exp_eqOn (S := Icc (β i) (2 * π)) isPreconnected_Icc
      ((hLc i).mono (Icc_subset_Icc (by linarith [(hβ i).1]) le_rfl))
      (((hwc i).continuousOn.clog fun t ht => Or.inr (hpos i t
        ⟨by linarith [(hβ i).1, ht.1], ht.2⟩).ne').add continuousOn_const)
      (fun t ht => by
        have hmem : t ∈ Icc π (2 * π) := ⟨by linarith [(hβ i).1, ht.1], ht.2⟩
        show Complex.exp (L i t) = Complex.exp (_ + _)
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_log (hw0 i t hmem)]
        exact hLe i hmem)
      (show 2 * π ∈ Icc (β i) (2 * π) from ⟨(hβ i).2, le_rfl⟩) (hL1 i) ⟨le_rfl, (hβ i).2⟩
  set τ : Fin n → ℝ → ℝ := fun i s => α i + (β i - α i) * s with hτ
  have hτm : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, τ i s ∈ Icc (α i) (β i) := fun i s hs => by
    have : α i ≤ β i := by linarith [(hα i).2, (hβ i).1, hR.le_pi]
    constructor <;> simp only [hτ] <;> nlinarith [hs.1, hs.2]
  set u : Fin n → ℤ → ℝ → ℂ := fun i c s =>
    ⟨Real.log (gauge k (w i (τ i s))), (L i (τ i s)).im + 2 * π * c⟩ with hu
  have huc : ∀ i c, ContinuousOn (u i c) (Icc 0 1) := by
    intro i c
    have hτc : ContinuousOn (τ i) (Icc 0 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have h1 : ContinuousOn (fun s => Real.log (gauge k (w i (τ i s)))) (Icc 0 1) :=
      ((hgc i).comp_continuousOn hτc).log fun s hs =>
        (zero_lt_one.trans_le (hout i _ (hτm i s hs))).ne'
    have h2 : ContinuousOn (fun s => (L i (τ i s)).im + 2 * π * c) (Icc 0 1) :=
      (Complex.continuous_im.comp_continuousOn
        ((hLc i).comp hτc fun s hs => hI i (hτm i s hs))).add continuousOn_const
    exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h1.prodMk h2)).congr
      fun s _ => Complex.ext (by simp [hu]) (by simp [hu])
  have hure : ∀ i c, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (u i c s).re := fun i c s hs =>
    Real.log_nonneg (hout i _ (hτm i s hs))
  have hu0 : ∀ i c, (u i c 0).re = 0 ∧ (u i c 0).im = arg (w i (α i)) + 2 * π * c := fun i c => by
    simp [hu, hτ, hαe, hLα, Complex.log_im]
  have hu1 : ∀ i c, (u i c 1).re = 0 ∧
      (u i c 1).im = arg (w i (β i)) + 2 * π * m i + 2 * π * c := fun i c => by
    simp [hu, hτ, hβe, hLβ, Complex.log_im, mul_comm (m i : ℝ)]
  have hmeet : ∀ i j c, (i = j → c ≠ 0) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      u i 0 s ≠ u j c s' := by
    intro i j c hij s hs s' hs' he
    simp only [hu, Complex.mk.injEq, Int.cast_zero, mul_zero, add_zero] at he
    obtain ⟨h1, h2⟩ := he
    have hw' : w i (τ i s) = w j (τ j s') := by
      rw [← polar_eq hk (hLe i (hI i (hτm i s hs))), ← polar_eq hk (hLe j (hI j (hτm j s' hs'))),
        h1, h2]
      simp only [polar]
      rw [show (((L j (τ j s')).im + 2 * π * c : ℝ) : ℂ) * I
          = ((L j (τ j s')).im : ℂ) * I + c * (2 * π * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hin : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, τ j s ∈ Ioo π (2 * π) := fun j s hs => by
      have hjI := hτm j s hs
      refine ⟨lt_of_le_of_ne (hI j hjI).1 fun he => ?_, lt_of_le_of_ne (hI j hjI).2 fun he => ?_⟩
      · have := hout j _ hjI
        rw [← he, show w j π = frame (-δ) (1 + δ) h δ (p j, 0) by
          simp [hw, planar, show γ j π = (p j, 0, 0) from hP.bottom j]] at this
        linarith [hkin j 0 ⟨by linarith, by linarith⟩]
      · have := hout j _ hjI
        rw [he, show w j (2 * π) = frame (-δ) (1 + δ) h δ (p j, h) by
          simp [hw, planar, hR.eq_high j (t := 2 * π) ⟨by linarith, le_rfl⟩]] at this
        linarith [hkin j h ⟨by linarith, by linarith⟩]
    have hy : ∀ j, ∀ t ∈ Ioo π (2 * π), (γ j t).2.1 = 0 := fun j t ht =>
      (hP.outside j t ⟨ht.1, by linarith [ht.2]⟩).1
    have hpl : planar (γ i (τ i s)) = planar (γ j (τ j s')) := by
      have := congrArg (unframe (-δ) (1 + δ) h δ) hw'
      rwa [unframe_frame hlr hhδ, unframe_frame hlr hhδ] at this
    obtain ⟨rfl, hts⟩ := hP.eq_of_eq
      ⟨by linarith [(hin i s hs).1], by linarith [(hin i s hs).2]⟩
      ⟨by linarith [(hin j s' hs').1], by linarith [(hin j s' hs').2]⟩
      (Prod.ext (Prod.ext_iff.1 hpl).1 (Prod.ext
        ((hy i _ (hin i s hs)).trans (hy j _ (hin j s' hs')).symm) (Prod.ext_iff.1 hpl).2))
    rw [hts] at h2
    exact hij rfl (by simpa [Real.pi_ne_zero] using h2)
  -- the ends of the paths
  have hA : ∀ i, arg (w i (α i)) ∈ Ioo (-π) 0 := fun i =>
    ⟨neg_pi_lt_arg _, arg_neg_iff.2 (hneg i _ ⟨(hα i).1, by linarith [(hα i).2]⟩)⟩
  have hBim : ∀ i, 0 < (w i (β i)).im := fun i =>
    hpos i _ ⟨by linarith [(hβ i).1], (hβ i).2⟩
  have hB : ∀ i, arg (w i (β i)) ∈ Ioo 0 π := fun i => by
    refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 (hBim i).le) fun he => ?_,
      lt_of_le_of_ne (arg_le_pi _) fun he => ?_⟩
    · exact (hBim i).ne' (arg_eq_zero_iff.1 he.symm).2
    · exact (hBim i).ne' (arg_eq_pi_iff.1 he).2
  have hm' : ∀ i, m i = 0 ∨ m i = -1 := by
    intro i
    by_contra hcon
    rcases (show 1 ≤ m i ∨ m i ≤ -2 by omega) with h1 | h1
    · refine not_alternating (huc i 0) (huc i 1) (hure i 0) (hure i 1) (hu0 i 0).1 (hu1 i 0).1
        (hu0 i 1).1 (hu1 i 1).1 (hmeet i i 1 fun _ => one_ne_zero) ?_
      rw [(hu0 i 0).2, (hu1 i 0).2, (hu0 i 1).2, (hu1 i 1).2]
      push_cast
      have h1' : (1 : ℝ) ≤ m i := by exact_mod_cast h1
      exact ⟨by linarith, by nlinarith [(hA i).2, (hB i).1], by linarith⟩
    · have hrev : ContinuousOn (fun s : ℝ => 1 - s) (Icc 0 1) :=
        (continuous_const.sub continuous_id).continuousOn
      have hmap : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine not_alternating ((huc i 0).comp hrev hmap) ((huc i 1).comp hrev hmap)
        (fun s hs => hure i 0 _ (hmap hs)) (fun s hs => hure i 1 _ (hmap hs))
        (by simpa using (hu1 i 0).1) (by simpa using (hu0 i 0).1) (by simpa using (hu1 i 1).1)
        (by simpa using (hu0 i 1).1)
        (fun s hs s' hs' => hmeet i i 1 (fun _ => one_ne_zero) _ (hmap hs) _ (hmap hs')) ?_
      simp only [Function.comp_apply, sub_zero, sub_self]
      rw [(hu0 i 0).2, (hu1 i 0).2, (hu0 i 1).2, (hu1 i 1).2]
      push_cast
      have h1' : (m i : ℝ) ≤ -2 := by exact_mod_cast h1
      exact ⟨by linarith, by nlinarith [(hA i).1, (hB i).2], by linarith⟩
  refine ⟨fun i => decide (m i = 0), fun i => ?_, fun i j hi hj => ?_⟩
  · have e : (if decide (m i = 0) then (0 : ℤ) else -1) = m i := by
      rcases hm' i with h' | h' <;> simp [h']
    rw [e]
    exact ⟨L i, hLc i, hLe i, hL0 i, hL1 i⟩
  · have hi' : m i = 0 := of_decide_eq_true hi
    have hj' : m j = -1 := (hm' j).resolve_left (of_decide_eq_false hj)
    have hij : i ≠ j := fun he => by rw [he, hj'] at hi'; omega
    by_contra hcon
    have hlt : p i < p j := lt_of_le_of_ne (not_lt.1 hcon) fun he => hij (hP.inj he)
    have hre : (2 * p i - 1) / (1 + 2 * δ) < (2 * p j - 1) / (1 + 2 * δ) :=
      div_lt_div_of_pos_right (by linarith) (by linarith)
    have ha : arg (w i (α i)) < arg (w j (α j)) := by
      refine arg_lt_arg_of_gauge_eq hk (hneg i _ ⟨(hα i).1, by linarith [(hα i).2]⟩)
        (hneg j _ ⟨(hα j).1, by linarith [(hα j).2]⟩) ((hαe i).trans (hαe j).symm) ?_
      rwa [(hlow i _ ⟨(hα i).1, by linarith [(hα i).2]⟩).1,
        (hlow j _ ⟨(hα j).1, by linarith [(hα j).2]⟩).1]
    -- the arc of the left, run backwards, starts below the arc of the right
    have hrev : ContinuousOn (fun s : ℝ => 1 - s) (Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn
    have hmap : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine not_alternating ((huc j 0).comp hrev hmap) (huc i 0) (fun s hs => hure j 0 _ (hmap hs))
      (hure i 0) (by simpa using (hu1 j 0).1) (by simpa using (hu0 j 0).1) (hu0 i 0).1 (hu1 i 0).1
      (fun s hs s' hs' => hmeet j i 0 (fun he => absurd he.symm hij) _ (hmap hs) _ hs') ?_
    simp only [Function.comp_apply, sub_zero, sub_self]
    rw [(hu0 i 0).2, (hu1 i 0).2, (hu0 j 0).2, (hu1 j 0).2, hi', hj']
    push_cast
    exact ⟨by linarith [(hB j).2, (hA i).1], by linarith, by linarith [(hA j).2, (hB i).1]⟩

end Aarhus.Closure

end
