/-
The finger is the first curve of the band up to a motion in the band.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.BandCoord
import Canon.Bridge.Proofs.Kirby.FlatArcs

/-!
# The finger shrinks to the first curve

Detours into the band whose height does not fall and rises where they move along the band do not
cross themselves.  Shrinking the way across the band while the height is made strictly rising
moves the finger to the first curve in another parameter, off the spectators and off the far edge
of the annulus.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.exists_fingerMotion`: the motion.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein.Slide Real
open scoped ContDiff Topology

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A family of functions of period one given on one period is smooth if it is smooth there and
agrees near the start with its translate from the end. -/
theorem contDiff_uncurry_periodicContinuation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ ∞ (uncurry f)) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u t, |t| < δ → f u (t + 1) = f u t) :
    ContDiff ℝ ∞ (uncurry fun u => periodicContinuation one_pos (f u)) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨u, t⟩ => ?_
  set n := ⌊t⌋
  refine ((hf.comp (contDiff_fst.prodMk
    (contDiff_snd.sub (contDiff_const (c := (n : ℝ)))))).contDiffAt).congr_of_eventuallyEq ?_
  have hfr : ∀ {g : ℝ → E} (x : ℝ), periodicContinuation one_pos g x = g (Int.fract x) :=
    fun {g} x => by simp [periodicContinuation, toIcoMod_eq_fract_mul]
  have hnear : ∀ᶠ x in 𝓝 t, |x - t| < δ ∧ |x - t| < 1 / 2 ∧ x < (n : ℝ) + 1 := by
    filter_upwards [Metric.ball_mem_nhds t hδ, Metric.ball_mem_nhds t (one_half_pos (α := ℝ)),
      eventually_lt_nhds (show t < (n : ℝ) + 1 from Int.lt_floor_add_one t)] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [(continuous_snd.tendsto (u, t)).eventually hnear,
    (continuous_snd.tendsto (u, t)).eventually
      (show ∀ᶠ x in 𝓝 t, (n : ℝ) < t → (n : ℝ) < x by
        by_cases hn : (n : ℝ) < t
        · exact (eventually_gt_nhds hn).mono fun x hx _ => hx
        · exact Eventually.of_forall fun x hx => absurd hx hn)] with ⟨v, x⟩ ⟨hx, hx', hx1⟩ hgt
  simp only at hx hx' hx1 hgt
  have hnt : (n : ℝ) ≤ t := Int.floor_le t
  simp only [uncurry, comp_apply, hfr]
  rcases le_or_gt (n : ℝ) x with hle | hlt
  · rw [show Int.fract x = x - n by
      rw [← Int.fract_sub_intCast x n, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]]
  · have ht : t = n := le_antisymm (not_lt.1 fun h => (hgt h).not_ge hlt.le) hnt
    rw [show Int.fract x = x - n + 1 by
      rw [← Int.fract_sub_intCast x n, ← Int.fract_add_one,
        Int.fract_eq_self.2 ⟨by linarith [(abs_lt.1 hx').1], by linarith⟩]]
    refine h v _ ?_
    rwa [← ht]

/-- The cut-off of the change of height of a finger. -/
def heightBump : ContDiffBump (11 / 15 : ℝ) := ⟨122 / 480, 126 / 480, by norm_num, by norm_num⟩

/-- The change of height of a finger. -/
def heightShift (t : ℝ) : ℝ := (t - 11 / 15) * heightBump t

/-- The change is smooth, vanishes near the ends of the window and has slope one in between. -/
theorem heightShift_props : ContDiff ℝ ∞ heightShift ∧
    (∀ t, 480 * t ≤ 226 ∨ 478 ≤ 480 * t → heightShift t = 0) ∧
    (∀ t, 480 * t ∈ Icc (230 : ℝ) 474 → deriv heightShift t = 1) ∧
    ∃ M, ∀ t, |deriv heightShift t| ≤ M := by
  have hs : ContDiff ℝ ∞ heightShift :=
    (contDiff_id.sub contDiff_const).mul heightBump.contDiff
  refine ⟨hs, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [heightShift, heightBump.zero_of_le_dist, mul_zero]
    rw [Real.dist_eq, le_abs]
    show 126 / 480 ≤ _ ∨ 126 / 480 ≤ _
    rcases ht with ht | ht
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  · have hone : ∀ x, 480 * x ∈ Icc (230 : ℝ) 474 → heightBump x = 1 := fun x hx =>
      heightBump.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        show -(122 / 480) ≤ _ ∧ _ ≤ 122 / 480
        constructor <;> linarith [hx.1, hx.2])
    have h1 : deriv (fun x => heightBump x) t = 0 := IsLocalMax.deriv_eq_zero
      (Eventually.of_forall fun x => heightBump.le_one.trans (hone t ht).ge)
    have hd := ((hasDerivAt_id' t).sub_const (11 / 15)).fun_mul
      ((heightBump.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
    rw [show deriv heightShift t = _ from hd.deriv, h1, hone t ht]
    ring
  · have hc : Continuous (deriv heightShift) := (contDiff_infty_iff_deriv.1 hs).2.continuous
    have hsupp : HasCompactSupport (deriv heightShift) :=
      (HasCompactSupport.mul_left heightBump.hasCompactSupport).deriv
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hc
    exact ⟨M, fun t => (Real.norm_eq_abs _).symm.trans_le (hM t)⟩

namespace SlideWindow

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S} (C : SlideWindow D)

/-- What a detour into the band of a window needs: it does not fall, is straight near the ends of
the window and has no double point. -/
structure IsWay (x y : ℝ → ℝ) : Prop where
  smooth_x : ContDiff ℝ ∞ x
  smooth_y : ContDiff ℝ ∞ y
  monotone : Monotone y
  low : ∀ t, 480 * t ≤ 226 → y t = 30 * t - 15
  high : ∀ t, 478 ≤ 480 * t → y t = 30 * t - 29
  side : ∀ t, 480 * t ≤ 230 ∨ 474 ≤ 480 * t → x t = -1
  deriv_pos : ∀ t, 480 * t < 230 ∨ 474 < 480 * t → 0 < deriv y t
  regular : ∀ t, deriv x t ≠ 0 ∨ deriv y t ≠ 0
  abs_x : ∀ t, |x t| ≤ 1
  injective : Injective fun t => (x t, y t)

variable {x y : ℝ → ℝ}

/-- The height of a way in the window. -/
theorem IsWay.height_mem (h : IsWay x y) {t : ℝ} (h0 : 224 < 480 * t) (h1 : t < 1) :
    y t ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · have := h.monotone (min_le_left t (226 / 480))
    rw [h.low (min t (226 / 480)) (by linarith [min_le_right t (226 / 480 : ℝ)])] at this
    have : 224 / 480 < min t (226 / 480) := lt_min (by linarith) (by norm_num)
    linarith
  · have := h.monotone (le_max_left t (478 / 480))
    rw [h.high (max t (478 / 480)) (by linarith [le_max_right t (478 / 480 : ℝ)])] at this
    have : max t (478 / 480) < 1 := max_lt h1 (by norm_num)
    linarith

/-- Near the ends of the period the detour repeats. -/
theorem IsWay.detourRaw_wrap (h : IsWay x y) {t : ℝ} (ht : |t| < 1 / 256) :
    detourRaw D x y (t + 1) = detourRaw D x y t := by
  obtain ⟨h0, h1⟩ := abs_lt.1 ht
  rw [detourRaw_of_eq (h.side _ (.inr (by linarith))), detourRaw_of_eq (h.side _ (.inl
    (by linarith))), h.high _ (by linarith), h.low _ (by linarith),
    show 1 + (30 * (t + 1) - 29 + 2) / 16 = 1 + (30 * t - 15 + 2) / 16 + 1 by ring, D.periodic_a]

/-- Smooth detour maps. -/
theorem contDiff_detourRaw {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun p =>
      D.a (1 + (g p + 2) / 16) + (D.φ (bandPoint (f p) (g p)) - D.φ (bandPoint (-1) (g p))) :=
  (D.smooth_a.comp (contDiff_const.add ((hg.add contDiff_const).div_const _))).add
    ((D.smooth_chart.comp (contDiff_bandPoint hf hg)).sub
      (D.smooth_chart.comp (contDiff_bandPoint contDiff_const hg)))

/-- The velocity of a detour: flat in the band, that of the first curve on the side. -/
theorem IsWay.deriv_detour (h : IsWay x y) (t : ℝ) :
    (y (Int.fract t) ∈ Icc (-2 : ℝ) 2 ∧
      deriv (detour D x y) t =
        fderiv ℝ D.φ (bandPoint (x (Int.fract t)) (y (Int.fract t)))
          (bandPoint (deriv x (Int.fract t)) (deriv y (Int.fract t))) ∧
      (deriv x (Int.fract t) ≠ 0 ∨ deriv y (Int.fract t) ≠ 0)) ∨
    (x (Int.fract t) = -1 ∧ ∃ c : ℝ, c ≠ 0 ∧
      deriv (detour D x y) t = c • deriv D.a (1 + (y (Int.fract t) + 2) / 16)) := by
  have hwrap : ∀ᶠ t in 𝓝 (0 : ℝ), detourRaw D x y (t + 1) = detourRaw D x y t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 256)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact h.detourRaw_wrap ht
  have hmem : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hper : deriv (detour D x y) t = deriv (detour D x y) (Int.fract t) := by
    have hk : (fun r => detour D x y (r + ⌊t⌋)) = detour D x y := funext fun r => by
      have := (periodicContinuation_periodic one_pos (detourRaw D x y)).int_mul ⌊t⌋ r
      simpa [detour] using this
    conv_lhs => rw [← Int.fract_add_floor t, ← deriv_comp_add_const, hk]
  rw [hper, detour, (periodicContinuation_eventuallyEq one_pos hwrap hmem).deriv_eq]
  set r := Int.fract t
  rcases lt_or_ge (480 * r) 230 with hr | hr
  swap
  rcases lt_or_ge 474 (480 * r) with hr' | hr'
  swap
  · -- in the band
    have hy : y r ∈ Ioo (-1 : ℝ) 1 := h.height_mem (by linarith) (by linarith)
    have hev : detourRaw D x y =ᶠ[𝓝 r] fun s => D.φ (bandPoint (x s) (y s)) := by
      filter_upwards [h.smooth_y.continuous.continuousAt.eventually
        (isOpen_Ioo.mem_nhds hy)] with s hs
      exact detourRaw_of_abs_le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hq : HasDerivAt (fun s => bandPoint (x s) (y s))
        (bandPoint (deriv x r) (deriv y r)) r := by
      have hpi : HasDerivAt (fun s => ![x s, y s, (0 : ℝ)]) ![deriv x r, deriv y r, 0] r := by
        refine hasDerivAt_pi.2 fun k => ?_
        fin_cases k
        exacts [(h.smooth_x.differentiable (by simp) r).hasDerivAt,
          (h.smooth_y.differentiable (by simp) r).hasDerivAt, hasDerivAt_const r 0]
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt r hpi
    rw [hev.deriv_eq, show deriv (fun s => D.φ (bandPoint (x s) (y s))) r = _ from
      ((D.smooth_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hq).deriv]
    exact .inl ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl, h.regular r⟩
  all_goals
    -- on the first curve
    have hpos := h.deriv_pos r (by first | exact .inl hr | exact .inr hr')
    have hev : detourRaw D x y =ᶠ[𝓝 r] fun s => D.a (1 + (y s + 2) / 16) := by
      first
      | (filter_upwards [eventually_lt_nhds (show r < 230 / 480 by linarith)] with s hs
         exact detourRaw_of_eq (h.side s (.inl (by linarith))))
      | (filter_upwards [eventually_gt_nhds (show (474 / 480 : ℝ) < r by linarith)] with s hs
         exact detourRaw_of_eq (h.side s (.inr (by linarith))))
    rw [hev.deriv_eq, show deriv (fun s => D.a (1 + (y s + 2) / 16)) r = _ from
      ((D.smooth_a.differentiable (by simp) _).hasDerivAt.scomp r
        ((((h.smooth_y.differentiable (by simp) r).hasDerivAt.add_const 2).div_const
          16).const_add 1)).deriv]
    exact .inr ⟨h.side r (by first | exact .inl hr.le | exact .inr hr'.le), _,
      div_ne_zero hpos.ne' (by norm_num), rfl⟩

/-- **A detour without double point.** -/
theorem IsWay.isEmbeddedLoop (h : IsWay x y) : IsEmbeddedLoop (detour D x y) := by
  have hwrap : ∀ᶠ t in 𝓝 (0 : ℝ), detourRaw D x y (t + 1) = detourRaw D x y t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 256)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact h.detourRaw_wrap ht
  have hs : ContDiff ℝ ∞ (detourRaw D x y) := contDiff_detourRaw h.smooth_x h.smooth_y
  refine ⟨contDiff_periodicContinuation one_pos hs hwrap, periodicContinuation_periodic _ _,
    fun t => ?_, fun s t e => ?_⟩
  · rcases h.deriv_detour t with ⟨-, e, hreg⟩ | ⟨-, c, hc, e⟩
    · rw [e]
      intro h0
      have h0' := D.injective_fderiv _ (h0.trans (map_zero _).symm)
      rcases hreg with hx | hy
      · exact hx (by simpa using congrArg (fun q : E3 => q 0) h0')
      · exact hy (by simpa using congrArg (fun q : E3 => q 1) h0')
    · rw [e]
      exact smul_ne_zero hc ((D.independent_a _).ne_zero 0)
  · have key : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
        detourRaw D x y s = detourRaw D x y t → s = t := by
      intro s hs t ht e
      have hleft : ∀ {r : ℝ}, 480 * r ≤ 224 →
          detourRaw D x y r = D.a (15 / 8 * r + 3 / 16) := fun {r} hr => by
        rw [detourRaw_of_eq (h.side r (.inl (by linarith))), h.low r (by linarith)]
        ring_nf
      have hmix : ∀ {r q : ℝ}, r ∈ Ico (0 : ℝ) 1 → q ∈ Ico (0 : ℝ) 1 → 480 * r ≤ 224 →
          224 < 480 * q → detourRaw D x y r ≠ detourRaw D x y q := fun {r q} hr hq h1 h2 e => by
        obtain ⟨hy0, hy1⟩ := h.height_mem h2 hq.2
        rw [hleft h1, detourRaw_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)] at e
        have hcube : bandPoint (x q) (y q) ∈ bandCube := fun k => by
          obtain ⟨x0, x1⟩ := abs_le.1 (h.abs_x q)
          fin_cases k <;> simp [abs_le] <;> constructor <;> linarith
        have hx : x q = -1 := by simpa using (D.cube_a _ _ hcube e.symm).1
        have hside : D.a ((y q + 2) / 16) = D.φ (bandPoint (x q) (y q)) := by
          rw [(D.side_a _ ⟨by linarith, by linarith⟩).1, hx, bandPoint]
          ring_nf
        obtain ⟨k, hk⟩ := D.injective_a _ _ (hside.trans e.symm)
        have h3 : (-1 : ℝ) < k := by linarith [hr.1]
        have h4 : (k : ℝ) < 2 := by linarith
        have h3' : (-1 : ℤ) < k := by exact_mod_cast h3
        have h4' : k < 2 := by exact_mod_cast h4
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        all_goals norm_num at hk <;> linarith [hr.1]
      rcases le_or_gt (480 * s) 224 with h1 | h1 <;> rcases le_or_gt (480 * t) 224 with h2 | h2
      · rw [hleft h1, hleft h2] at e
        obtain ⟨k, hk⟩ := D.injective_a _ _ e
        have h3 : (-1 : ℝ) < k := by linarith [hs.1, ht.1]
        have h4 : (k : ℝ) < 1 := by linarith [hs.1, ht.1]
        have h3' : (-1 : ℤ) < k := by exact_mod_cast h3
        have h4' : k < 1 := by exact_mod_cast h4
        obtain rfl : k = 0 := by omega
        simp at hk
        linarith
      · exact absurd e (hmix hs ht h1 h2)
      · exact absurd e.symm (hmix ht hs h2 h1)
      · obtain ⟨s0, s1⟩ := h.height_mem h1 hs.2
        obtain ⟨t0, t1⟩ := h.height_mem h2 ht.2
        rw [detourRaw_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
          detourRaw_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)] at e
        have e' := D.injective_chart e
        exact h.injective (Prod.ext (by simpa using congrArg (fun q : E3 => q 0) e')
          (by simpa using congrArg (fun q : E3 => q 1) e'))
    have hfr : ∀ r, detour D x y r = detourRaw D x y (Int.fract r) := fun r => by
      simp [detour, periodicContinuation, toIcoMod_eq_fract_mul]
    rw [hfr, hfr] at e
    have := key _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ e
    exact ⟨⌊t⌋ - ⌊s⌋, by
      rw [← Int.self_sub_floor s, ← Int.self_sub_floor t] at this
      push_cast
      linarith⟩

/-- A detour keeps off the spectators and off the far edge of the annulus. -/
theorem IsWay.detour_avoids (h : IsWay x y) (t : ℝ) :
    detour D x y t ∉ S ∧ ∀ s, detour D x y t ≠ D.b s - D.width • D.vb s := by
  have hw : D.width ∈ Icc 0 D.width := right_mem_Icc.2 D.width_pos.le
  rw [show detour D x y t = detourRaw D x y (Int.fract t) by
    simp [detour, periodicContinuation, toIcoMod_eq_fract_mul]]
  rcases le_or_gt (480 * Int.fract t) 224 with h1 | h1
  · rw [detourRaw_of_eq (h.side _ (.inl (by linarith)))]
    exact ⟨D.spectators_a _, fun s e => D.annulus_ne_a _ hw s _ e.symm⟩
  · obtain ⟨y0, y1⟩ := h.height_mem h1 (Int.fract_lt_one t)
    obtain ⟨x0, x1⟩ := abs_le.1 (h.abs_x (Int.fract t))
    rw [detourRaw_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    have hcube : bandPoint (x (Int.fract t)) (y (Int.fract t)) ∈ bandCube := fun k => by
      fin_cases k <;> simp [abs_le] <;> constructor <;> linarith
    exact ⟨disjoint_left.1 D.spectators_cube (mem_image_of_mem _ hcube), fun s =>
      D.annulus_ne_band _ ⟨D.width_pos, le_rfl⟩ s _ hcube (by simp)⟩

/-- The framing of a detour on one period: that of the first curve, vertical in the band. -/
def detourFramingRaw (D : SlideData S) (x y : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  D.va (1 + (y t + 2) / 16) +
    (chartVertical D.φ (bandPoint (x t) (y t)) - chartVertical D.φ (bandPoint (-1) (y t)))

/-- The framing of a detour. -/
def detourFraming (D : SlideData S) (x y : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  periodicContinuation one_pos (detourFramingRaw D x y)

/-- In the band the framing of a detour is vertical. -/
theorem detourFramingRaw_of_abs_le {t : ℝ} (h : |y t| ≤ 2) :
    detourFramingRaw D x y t = chartVertical D.φ (bandPoint (x t) (y t)) := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rw [detourFramingRaw, add_comm (1 : ℝ), D.periodic_va,
    (D.side_a ((y t + 2) / 16) ⟨by linarith, by linarith⟩).2, bandPoint, bandPoint,
    show 16 * ((y t + 2) / 16) - 2 = y t by ring, add_sub_cancel]

/-- On the side the framing of a detour is that of the first curve. -/
theorem detourFramingRaw_of_eq {t : ℝ} (h : x t = -1) :
    detourFramingRaw D x y t = D.va (1 + (y t + 2) / 16) := by
  rw [detourFramingRaw, h, sub_self, add_zero]

/-- Smooth framings of detours. -/
theorem contDiff_detourFramingRaw {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun p =>
      D.va (1 + (g p + 2) / 16) +
        (chartVertical D.φ (bandPoint (f p) (g p)) - chartVertical D.φ (bandPoint (-1) (g p))) :=
  (D.smooth_va.comp (contDiff_const.add ((hg.add contDiff_const).div_const _))).add
    (((contDiff_chartVertical D.smooth_chart).comp (contDiff_bandPoint hf hg)).sub
      ((contDiff_chartVertical D.smooth_chart).comp (contDiff_bandPoint contDiff_const hg)))

/-- Near the ends of the period the framing repeats. -/
theorem IsWay.detourFramingRaw_wrap (h : IsWay x y) {t : ℝ} (ht : |t| < 1 / 256) :
    detourFramingRaw D x y (t + 1) = detourFramingRaw D x y t := by
  obtain ⟨h0, h1⟩ := abs_lt.1 ht
  rw [detourFramingRaw_of_eq (h.side _ (.inr (by linarith))), detourFramingRaw_of_eq (h.side _
    (.inl (by linarith))), h.high _ (by linarith), h.low _ (by linarith),
    show 1 + (30 * (t + 1) - 29 + 2) / 16 = 1 + (30 * t - 15 + 2) / 16 + 1 by ring,
    D.periodic_va]

/-- The framing of a detour is one. -/
theorem IsWay.isFraming_detour (h : IsWay x y) :
    IsFraming (detour D x y) (detourFraming D x y) where
  smooth := contDiff_periodicContinuation one_pos (contDiff_detourFramingRaw h.smooth_x h.smooth_y)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 256)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact h.detourFramingRaw_wrap ht)
  periodic := periodicContinuation_periodic _ _
  ne_smul_deriv t c e := by
    rw [show detourFraming D x y t = detourFramingRaw D x y (Int.fract t) by
      simp [detourFraming, periodicContinuation, toIcoMod_eq_fract_mul]] at e
    rcases h.deriv_detour t with ⟨⟨y0, y1⟩, ed, -⟩ | ⟨hx, d, -, ed⟩
    · rw [detourFramingRaw_of_abs_le (abs_le.2 ⟨y0, y1⟩), ed, chartVertical, ← map_smul] at e
      have := congrArg (fun q : E3 => q 2) (D.injective_fderiv _ e)
      simp at this
    · rw [detourFramingRaw_of_eq hx, ed, smul_smul] at e
      have := (LinearIndependent.pair_iff.1 (D.independent_a (1 + (y (Int.fract t) + 2) / 16))
        (c * d) (-1) (by rw [e]; module)).2
      norm_num at this

/-- The framing of the finger. -/
def fingerFraming : ℝ → EuclideanSpace ℝ (Fin 3) :=
  detourFraming D (windowX C.eps) C.fingerY

/-- **The finger shrinks to the first curve.** -/
theorem exists_fingerMotion :
    ∃ (H W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (α : CircleReparam),
      ContDiff ℝ ∞ (uncurry H) ∧ ContDiff ℝ ∞ (uncurry W) ∧ (∀ u, IsEmbeddedLoop (H u)) ∧
      (∀ u, IsFraming (H u) (W u)) ∧ H 1 = C.fingerCurve ∧ W 1 = C.fingerFraming ∧
      (∀ t, H 0 t = D.a (α.toFun t) ∧ W 0 t = D.va (α.toFun t)) ∧ (∀ u t, H u t ∉ S) ∧
      ∀ u t s, H u t ≠ D.b s - D.width • D.vb s := by
  obtain ⟨hy, hym, hyl, hyh⟩ := C.fingerY_props
  obtain ⟨hB, hB0, hB1, M, hM⟩ := heightShift_props
  obtain ⟨hr, hr', -, -⟩ := C.reflect_props
  set δ : ℝ := min 1 (15 / (|M| + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδM : δ * |M| < 30 := by
    have h1 : δ * (|M| + 1) ≤ 15 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  set xμ : ℝ → ℝ → ℝ := fun μ t => -1 + μ * (windowX C.eps t + 1)
  set yμ : ℝ → ℝ → ℝ := fun μ t => C.fingerY t + (1 - μ) * δ * heightShift t
  have hd : ∀ μ t, HasDerivAt (yμ μ)
      (deriv C.fingerY t + (1 - μ) * δ * deriv heightShift t) t := fun μ t =>
    ((hy.differentiable (by simp) t).hasDerivAt.add
      ((hB.differentiable (by simp) t).hasDerivAt.const_mul _))
  have hpos : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ t, 0 ≤ deriv (yμ μ) t ∧
      (μ < 1 → 0 < deriv (yμ μ) t) ∧
      (480 * t < 230 ∨ 474 < 480 * t → 0 < deriv (yμ μ) t) := fun μ hμ t => by
    rw [(hd μ t).deriv]
    obtain ⟨d0, -, d2⟩ := deriv_windowHeight hr hr' t
    have d0' : 0 ≤ deriv C.fingerY t := d0
    have hc : 0 ≤ (1 - μ) * δ := mul_nonneg (by linarith [hμ.2]) hδ.le
    by_cases ht : 480 * t ∈ Icc (230 : ℝ) 474
    · rw [hB1 t ht, mul_one]
      exact ⟨by linarith, fun h => by nlinarith [mul_pos (sub_pos.2 h) hδ],
        fun h => by rcases h with h | h <;> linarith [ht.1, ht.2]⟩
    · have ht' : 480 * t < 230 ∨ 474 < 480 * t := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht; exact ht
      have h30 : deriv C.fingerY t = 30 := d2 (ht'.imp le_of_lt le_of_lt)
      have hb : (1 - μ) * δ * |deriv heightShift t| ≤ δ * |M| := by
        refine mul_le_mul ?_ ((hM t).trans (le_abs_self M)) (abs_nonneg _) hδ.le
        nlinarith [hμ.1]
      have : 0 < deriv C.fingerY t + (1 - μ) * δ * deriv heightShift t := by
        nlinarith [neg_abs_le (deriv heightShift t)]
      exact ⟨this.le, fun _ => this, fun _ => this⟩
  have hway : ∀ μ ∈ Icc (0 : ℝ) 1, IsWay (xμ μ) (yμ μ) := fun μ hμ => by
    have hsy : ContDiff ℝ ∞ (yμ μ) := hy.add (contDiff_const.mul hB)
    have hsx : ContDiff ℝ ∞ (xμ μ) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_windowX _).add contDiff_const))
    have hε := C.eps_pos.le
    have hε' := C.eps_le
    refine ⟨hsx, hsy, monotone_of_deriv_nonneg (hsy.differentiable (by simp))
      fun t => (hpos μ hμ t).1, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t => (hpos μ hμ t).2.2, fun t => ?_, fun t => ?_, ?_⟩
    · simp only [yμ, hB0 t (.inl ht), hyl t (by linarith), mul_zero, add_zero]
    · simp only [yμ, hB0 t (.inr ht), hyh t (by linarith), mul_zero, add_zero]
    · simp only [xμ]
      rw [windowX_of_outside hε (by rcases ht with ht | ht <;> [left; right] <;> linarith)]
      ring
    · rcases hμ.2.eq_or_lt with rfl | hlt
      · by_cases h : deriv (yμ 1) t = 0
        · left
          rw [(hd 1 t).deriv, sub_self, zero_mul, zero_mul, add_zero] at h
          have hx : deriv (xμ 1) t = deriv (windowX C.eps) t := by simp [xμ]
          rw [hx]
          have hz := (deriv_windowHeight hr hr' t).2.1
          refine deriv_windowX_ne_zero hε hε' ?_
          by_contra hcon
          simp only [mem_Ioo, not_or, not_and_or, not_lt] at hcon
          refine (hz (fun h' => ?_) (fun h' => ?_)).ne' h
          · rcases hcon.1 with hc | hc <;> linarith [h'.1, h'.2, C.eps_pos]
          · rcases hcon.2 with hc | hc <;> linarith [h'.1, h'.2, C.eps_pos]
        · exact .inr h
      · exact .inr ((hpos μ hμ t).2.1 hlt).ne'
    · obtain ⟨x0, x1⟩ := abs_le.1 (abs_windowX_le hε t)
      simp only [xμ, abs_le]
      constructor <;> nlinarith [hμ.1, hμ.2]
    · rcases hμ.2.eq_or_lt with rfl | hlt
      · intro s t e
        refine windowHeight_injOn hr hr' C.eps_pos hε' ?_
        simpa [xμ, yμ, fingerY] using e
      · intro s t e
        exact (strictMono_of_deriv_pos fun r => (hpos μ hμ r).2.1 hlt).injective
          (congrArg Prod.snd e)
  have hμ : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  set H : ℝ → ℝ → E3 := fun u => detour D (xμ (smoothTransition u)) (yμ (smoothTransition u))
  have hHs : ContDiff ℝ ∞ (uncurry H) := by
    have hμ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    exact contDiff_uncurry_periodicContinuation
      (f := fun u => detourRaw D (xμ (smoothTransition u)) (yμ (smoothTransition u)))
      (contDiff_detourRaw
        (contDiff_const.add (hμ'.mul (((contDiff_windowX _).comp contDiff_snd).add contDiff_const)))
        ((hy.comp contDiff_snd).add
          (((contDiff_const.sub hμ').mul contDiff_const).mul (hB.comp contDiff_snd))))
      (δ := 1 / 256) (by norm_num) fun u t ht => (hway _ (hμ u)).detourRaw_wrap ht
  set W : ℝ → ℝ → E3 := fun u =>
    detourFraming D (xμ (smoothTransition u)) (yμ (smoothTransition u))
  have hWs : ContDiff ℝ ∞ (uncurry W) := by
    have hμ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    exact contDiff_uncurry_periodicContinuation
      (f := fun u => detourFramingRaw D (xμ (smoothTransition u)) (yμ (smoothTransition u)))
      (contDiff_detourFramingRaw
        (contDiff_const.add (hμ'.mul (((contDiff_windowX _).comp contDiff_snd).add contDiff_const)))
        ((hy.comp contDiff_snd).add
          (((contDiff_const.sub hμ').mul contDiff_const).mul (hB.comp contDiff_snd))))
      (δ := 1 / 256) (by norm_num) fun u t ht => (hway _ (hμ u)).detourFramingRaw_wrap ht
  -- the first curve in another parameter
  set α₀ : ℝ → ℝ := fun t => 1 + (yμ 0 t + 2) / 16
  have h0 := hway 0 ⟨le_rfl, zero_le_one⟩
  have hα₀ : ContDiff ℝ ∞ α₀ := contDiff_const.add ((h0.smooth_y.add contDiff_const).div_const _)
  have hwrap : ∀ᶠ t in 𝓝 (0 : ℝ), α₀ (t + 1) - (t + 1) = α₀ t - t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 256)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    simp only [α₀, h0.high (t + 1) (by linarith [ht.1]), h0.low t (by linarith [ht.2])]
    ring
  set P : ℝ → ℝ := periodicContinuation one_pos fun t => α₀ t - t
  have hP : ContDiff ℝ ∞ P :=
    contDiff_periodicContinuation one_pos (hα₀.sub contDiff_id) hwrap
  let α : CircleReparam :=
    { toFun := fun t => t + P t
      smooth := contDiff_id.add hP
      deriv_pos := fun t => by
        set n : ℤ := ⌊t⌋
        have hev : (fun r => r + P r) =ᶠ[𝓝 t] fun r => α₀ (r - n) + n := by
          have hmem : t - n ∈ Ico (0 : ℝ) 1 :=
            ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
          have h := periodicContinuation_eventuallyEq (f := fun t => α₀ t - t) one_pos hwrap hmem
          filter_upwards [((continuous_id.sub continuous_const).tendsto t).eventually h] with r hr
          have hper : P (r - n) = P r := by
            simpa using ((periodicContinuation_periodic one_pos fun t => α₀ t - t).int_mul
              n).sub_eq r
          have : P (r - n) = α₀ (r - n) - (r - n) := hr
          rw [← hper, this]
          ring
        have hdα : HasDerivAt (fun r => α₀ (r - n) + n) (deriv (yμ 0) (t - n) / 16) t := by
          have hdy : HasDerivAt (yμ 0) (deriv (yμ 0) (t - n)) (t - n) :=
            (h0.smooth_y.differentiable (by simp) _).hasDerivAt
          simpa [α₀, Function.comp_def] using
            ((((hdy.comp t ((hasDerivAt_id' t).sub_const (n : ℝ))).add_const 2).div_const
              16).const_add 1).add_const (n : ℝ)
        rw [hev.deriv_eq, hdα.deriv]
        exact div_pos ((hpos 0 ⟨le_rfl, zero_le_one⟩ _).2.1 one_pos) (by norm_num)
      map_add_one := fun t => by
        simp only [show P (t + 1) = P t from periodicContinuation_periodic one_pos _ t]
        ring }
  refine ⟨H, W, α, hHs, hWs, fun u => (hway _ (hμ u)).isEmbeddedLoop,
    fun u => (hway _ (hμ u)).isFraming_detour, ?_, ?_, fun t => ?_,
    fun u t => ((hway _ (hμ u)).detour_avoids t).1, fun u t => ((hway _ (hμ u)).detour_avoids t).2⟩
  · simp [H, xμ, yμ, fingerCurve, smoothTransition.one]
  · simp [W, xμ, yμ, fingerFraming, smoothTransition.one]
  · show detour D (xμ (smoothTransition 0)) (yμ (smoothTransition 0)) t = D.a (t + P t) ∧
      detourFraming D (xμ (smoothTransition 0)) (yμ (smoothTransition 0)) t = D.va (t + P t)
    simp only [smoothTransition.zero, detour, detourFraming, P, periodicContinuation,
      toIcoMod_eq_fract_mul, div_one, mul_one]
    rw [detourRaw_of_eq (by simp [xμ]), detourFramingRaw_of_eq (by simp [xμ])]
    simp only [α₀]
    rw [show t + (1 + (yμ 0 (Int.fract t) + 2) / 16 - Int.fract t) =
      1 + (yμ 0 (Int.fract t) + 2) / 16 + ((⌊t⌋ : ℤ) : ℝ) * 1 by
      rw [← Int.self_sub_floor]; ring]
    exact ⟨(D.periodic_a.int_mul ⌊t⌋ _).symm, (D.periodic_va.int_mul ⌊t⌋ _).symm⟩

end SlideWindow

end Kirby.SlideHandlebody

end
