/-
The orbits of a completed side flow and their feet on the diagram read on the middle surface.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Basic
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.FloerAnalysis.Domain
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.BranchTwist

/-!
# The orbits of a completed side flow

An orbit that leaves the side never comes back to it, so the discs of the side flow are cut out of
the open side by the limits of the completed flow.  A point of the open side is regular exactly when
it lies over a point of the diagram off the curves; the sutures lie over the same places, joined
there to the two basepoints.

## Main results

* `Canon.Sutured.FilledFlow.mem_unstableIn_iff`, `mem_stableIn_iff`, `mem_connection_iff`
* `Canon.Sutured.FilledFlow.Reading.mem_regular_iff`
* `Canon.Sutured.FilledFlow.Reading.apply_back_eq_zero`: a function on the regions which is zero at
  the basepoints is zero under the sutures.
* `Canon.Sutured.FilledFlow.Reading.eqOn_zero`: if it is zero under the regular points it is zero
  off the curves.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Sutured.FilledFlow

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} (G : FilledFlow K F)

/-- The zeros of index one. -/
theorem mem_zeros_one_iff {q : M.carrier} : q ∈ G.flow.zeros 1 ↔ ∃ i, F.low i = q := by
  rw [← Finset.mem_coe, G.zeros_one, mem_range]

/-- The zeros of index two. -/
theorem mem_zeros_two_iff {q : M.carrier} : q ∈ G.flow.zeros 2 ↔ ∃ j, F.high j = q := by
  rw [← Finset.mem_coe, G.zeros_two, mem_range]

/-- The only source is that on the knot. -/
theorem mem_zeros_zero_iff {q : M.carrier} : q ∈ G.flow.zeros 0 ↔ q = K.toCircle 0 1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 G.flow.card_zeros_zero
  have hm := G.carries.source_mem
  rw [ha, Finset.mem_singleton] at hm ⊢
  rw [hm]

/-- The only sink is that on the knot. -/
theorem mem_zeros_three_iff {q : M.carrier} : q ∈ G.flow.zeros 3 ↔ q = K.toCircle 0 (-1) := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 G.flow.card_zeros_three
  have hm := G.carries.sink_mem
  rw [ha, Finset.mem_singleton] at hm ⊢
  rw [hm]

/-- The points off both graphs. -/
theorem mem_range_collar_iff {x : M.carrier} : x ∈ range G.middle.collar ↔
    (x ≠ K.toCircle 0 1 ∧ x ≠ K.toCircle 0 (-1)) ∧
      (∀ i, ¬ Tendsto (fun t => G.flow.flow t x) atTop (𝓝 (F.low i))) ∧
      ∀ j, ¬ Tendsto (fun t => G.flow.flow t x) atBot (𝓝 (F.high j)) := by
  simp only [G.middle.mem_range_iff, LinearZeroFlow.lowGraph, LinearZeroFlow.highGraph,
    mem_union, Finset.mem_coe, mem_ofPred_eq, G.mem_zeros_zero_iff, G.mem_zeros_three_iff,
    G.mem_zeros_one_iff, G.mem_zeros_two_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun e => h1 (.inl e), fun e => h2 (.inl e)⟩,
      fun i hi => h1 (.inr ⟨_, ⟨i, rfl⟩, hi⟩), fun j hj => h2 (.inr ⟨_, ⟨j, rfl⟩, hj⟩)⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_⟩
    · rintro (e | ⟨_, ⟨i, rfl⟩, hi⟩)
      exacts [h1 e, h3 i hi]
    · rintro (e | ⟨_, ⟨j, rfl⟩, hj⟩)
      exacts [h2 e, h4 j hj]

/-- Outside the side with a non-negative sign an orbit stays outside in the future. -/
theorem nonpos_of_le {x : M.carrier} {t t' : ℝ} (ht : t ≤ t')
    (hx : h (G.flow.flow t x) ≤ 0) (hs : 0 ≤ s (G.flow.flow t x)) :
    h (G.flow.flow t' x) ≤ 0 := by
  have e := G.forward_outside _ hx hs (t' - t) (sub_nonneg.2 ht)
  rwa [← G.flow.isFlow.map_add, sub_add_cancel] at e

/-- Outside the side with a non-positive sign an orbit was outside in the past. -/
theorem nonpos_of_ge {x : M.carrier} {t t' : ℝ} (ht : t' ≤ t)
    (hx : h (G.flow.flow t x) ≤ 0) (hs : s (G.flow.flow t x) ≤ 0) :
    h (G.flow.flow t' x) ≤ 0 := by
  have e := G.backward_outside _ hx hs (t' - t) (sub_nonpos.2 ht)
  rwa [← G.flow.isFlow.map_add, sub_add_cancel] at e

/-- At a point outside the side where the sign is zero the whole orbit is outside. -/
theorem flow_nonpos {x : M.carrier} (hx : h x ≤ 0) (hs : s x = 0) (t : ℝ) :
    h (G.flow.flow t x) ≤ 0 := by
  rcases le_total t 0 with ht | ht
  · exact G.backward_outside x hx hs.le t ht
  · exact G.forward_outside x hx hs.ge t ht

/-- An orbit that comes from the open side is outside only where the sign is positive. -/
theorem sign_pos_of_tendsto_atBot (hh : Continuous h) {x p : M.carrier} (hp : 0 < h p)
    (hlim : Tendsto (fun t => G.flow.flow t x) atBot (𝓝 p)) {t : ℝ}
    (hx : h (G.flow.flow t x) ≤ 0) : 0 < s (G.flow.flow t x) := by
  by_contra hs
  obtain ⟨u, hu, hut⟩ := (((hh.tendsto p).comp hlim).eventually (eventually_gt_nhds hp)
    |>.and (eventually_le_atBot t)).exists
  exact (G.nonpos_of_ge hut hx (not_lt.1 hs)).not_gt hu

/-- An orbit that goes into the open side is outside only where the sign is negative. -/
theorem sign_neg_of_tendsto_atTop (hh : Continuous h) {x p : M.carrier} (hp : 0 < h p)
    (hlim : Tendsto (fun t => G.flow.flow t x) atTop (𝓝 p)) {t : ℝ}
    (hx : h (G.flow.flow t x) ≤ 0) : s (G.flow.flow t x) < 0 := by
  by_contra hs
  obtain ⟨u, hu, hut⟩ := (((hh.tendsto p).comp hlim).eventually (eventually_gt_nhds hp)
    |>.and (eventually_ge_atTop t)).exists
  exact (G.nonpos_of_le hut hx (not_lt.1 hs)).not_gt hu

/-- Inside the side the curves of the side flow are those of the completed flow. -/
theorem unstableIn_field_eq (p : M.carrier) :
    unstableIn h F.field p = unstableIn h G.flow.field p ∧
      stableIn h F.field p = stableIn h G.flow.field p := by
  have key : ∀ (c : ℝ → M.carrier) (S : Set ℝ), (∀ t ∈ S, 0 < h (c t)) →
      (IsMIntegralCurveOn (I := 𝓡 3) c (fun y => F.field y) S ↔
        IsMIntegralCurveOn (I := 𝓡 3) c (fun y => G.flow.field y) S) := fun c S hc =>
    forall₂_congr fun t ht => by
      dsimp only
      erw [G.field_eq _ (hc t ht).le]
  constructor <;> ext x <;> constructor <;> rintro ⟨c, h1, h2, h3⟩
  exacts [⟨c, (key c _ h2).1 h1, h2, h3⟩, ⟨c, (key c _ h2).2 h1, h2, h3⟩,
    ⟨c, (key c _ h2).1 h1, h2, h3⟩, ⟨c, (key c _ h2).2 h1, h2, h3⟩]

/-- The set out of a point of the open side: the points of the open side that come from it. -/
theorem mem_unstableIn_iff (hh : Continuous h) {x p : M.carrier} (hp : 0 < h p) :
    x ∈ unstableIn h F.field p ↔
      0 < h x ∧ Tendsto (fun t => G.flow.flow t x) atBot (𝓝 p) := by
  rw [(G.unstableIn_field_eq p).1,
    Sutured.mem_unstableIn_iff G.flow.contMDiff_field G.flow.isFlow]
  refine ⟨fun ⟨h1, h2⟩ => ⟨by simpa [G.flow.isFlow.map_zero] using h1 0 le_rfl, h2⟩,
    fun ⟨h1, h2⟩ => ⟨fun t ht => ?_, h2⟩⟩
  by_contra hle
  have := G.nonpos_of_le ht (not_lt.1 hle)
    (G.sign_pos_of_tendsto_atBot hh hp h2 (not_lt.1 hle)).le
  rw [G.flow.isFlow.map_zero] at this
  exact this.not_gt h1

/-- The set into a point of the open side: the points of the open side that go to it. -/
theorem mem_stableIn_iff (hh : Continuous h) {x p : M.carrier} (hp : 0 < h p) :
    x ∈ stableIn h F.field p ↔
      0 < h x ∧ Tendsto (fun t => G.flow.flow t x) atTop (𝓝 p) := by
  rw [(G.unstableIn_field_eq p).2,
    Sutured.mem_stableIn_iff G.flow.contMDiff_field G.flow.isFlow]
  refine ⟨fun ⟨h1, h2⟩ => ⟨by simpa [G.flow.isFlow.map_zero] using h1 0 le_rfl, h2⟩,
    fun ⟨h1, h2⟩ => ⟨fun t ht => ?_, h2⟩⟩
  by_contra hle
  have := G.nonpos_of_ge ht (not_lt.1 hle)
    (G.sign_neg_of_tendsto_atTop hh hp h2 (not_lt.1 hle)).le
  rw [G.flow.isFlow.map_zero] at this
  exact this.not_gt h1

/-- The orbits from a zero of index one to one of index two stay in the open side. -/
theorem mem_connection_iff (hh : Continuous h) {x : M.carrier} {i j : Fin F.size} :
    x ∈ F.connection i j ↔ Tendsto (fun t => G.flow.flow t x) atBot (𝓝 (F.low i)) ∧
      Tendsto (fun t => G.flow.flow t x) atTop (𝓝 (F.high j)) := by
  rw [SideFlow.connection, mem_inter_iff, G.mem_unstableIn_iff hh (F.low_zero i).1,
    G.mem_stableIn_iff hh (F.high_zero j).1]
  refine ⟨fun ⟨⟨_, h1⟩, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < h x := by
    by_contra hle
    have hle' : h (G.flow.flow 0 x) ≤ 0 := by rwa [G.flow.isFlow.map_zero, ← not_lt]
    exact lt_asymm (G.sign_pos_of_tendsto_atBot hh (F.low_zero i).1 h1 hle')
      (G.sign_neg_of_tendsto_atTop hh (F.high_zero j).1 h2 hle')
  exact ⟨⟨hx, h1⟩, hx, h2⟩

/-- Connecting orbits lie off both graphs. -/
theorem connection_subset_range (hh : Continuous h) (i j : Fin F.size) :
    F.connection i j ⊆ range G.middle.collar := by
  intro x hx
  obtain ⟨h1, h2⟩ := (G.mem_connection_iff hh).1 hx
  have hx0 : 0 < h x := ((G.mem_unstableIn_iff hh (F.low_zero i).1).1 hx.1).1
  refine G.mem_range_collar_iff.2 ⟨⟨?_, ?_⟩, fun k hk => ?_, fun k hk => ?_⟩
  · rintro rfl
    exact (G.knot_outside 1).not_gt hx0
  · rintro rfl
    exact (G.knot_outside (-1)).not_gt hx0
  · exact Sum.inl_ne_inr (F.injective (tendsto_nhds_unique hk h2 :
      Sum.elim F.low F.high (.inl k) = Sum.elim F.low F.high (.inr j)))
  · exact Sum.inr_ne_inl (F.injective (tendsto_nhds_unique hk h1 :
      Sum.elim F.low F.high (.inr k) = Sum.elim F.low F.high (.inl i)))

namespace Reading

variable {G} {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)

/-- The point of the diagram below a point off both graphs. -/
def back (x : M.carrier) : D.Surface := R.foot.symm (G.middle.foot x)

/-- The point below a point of the collar. -/
@[simp]
theorem back_collar (p : D.Surface) (t : ℝ) : R.back (G.middle.collar (R.foot p, t)) = p := by
  simp [back, HeegaardFlow.MiddleSurface.foot]

/-- A point off both graphs is on the line over the point below it. -/
theorem collar_back {x : M.carrier} (hx : x ∈ range G.middle.collar) :
    G.middle.collar (R.foot (R.back x), (G.middle.coords x).2) = x := by
  rw [back, R.foot.apply_symm_apply]
  exact G.middle.collar_coords hx

/-- The point below depends continuously on the point. -/
theorem continuousAt_back {x : M.carrier} (hx : x ∈ range G.middle.collar) :
    ContinuousAt R.back x :=
  R.foot.symm.continuous.continuousAt.comp
    (continuous_fst.continuousAt.comp (G.middle.contMDiffAt_coords hx).continuousAt)

/-- A point is over a lower circle exactly when it comes from its zero. -/
theorem back_mem_lower_iff {x : M.carrier} (hx : x ∈ range G.middle.collar) (a : Fin D.d) :
    R.back x ∈ range (D.lower a) ↔
      Tendsto (fun t => G.flow.flow t x) atBot (𝓝 (F.low (R.lowIndex a))) := by
  rw [← G.middle.foot_mem_comingFrom_iff hx, ← R.lower_eq a, back]
  constructor
  · intro hm
    exact ⟨_, hm, R.foot.apply_symm_apply _⟩
  · rintro ⟨y, hy, e⟩
    rwa [← e, R.foot.symm_apply_apply]

/-- A point is over an upper circle exactly when it goes to its zero. -/
theorem back_mem_upper_iff {x : M.carrier} (hx : x ∈ range G.middle.collar) (b : Fin D.d) :
    R.back x ∈ range (D.upper b) ↔
      Tendsto (fun t => G.flow.flow t x) atTop (𝓝 (F.high (R.highIndex b))) := by
  have hrev : G.middle.foot x ∈ G.middle.reverse.comingFrom (F.high (R.highIndex b)) ↔
      Tendsto (fun t => G.flow.flow t x) atTop (𝓝 (F.high (R.highIndex b))) := by
    rw [G.middle.mem_reverse_comingFrom_iff, ← G.middle.flow_eq_collar_foot hx,
      G.flow.toLinearZeroFlow.tendsto_atTop_flow_iff]
  rw [← hrev, ← R.upper_eq b, back]
  constructor
  · intro hm
    exact ⟨_, hm, R.foot.apply_symm_apply _⟩
  · rintro ⟨y, hy, e⟩
    rwa [← e, R.foot.symm_apply_apply]

/-- A point is over the complement of the curves exactly when it neither comes from a zero of
index one nor goes to one of index two. -/
theorem back_mem_offCurves_iff {x : M.carrier} (hx : x ∈ range G.middle.collar) :
    R.back x ∈ FloerAnalysis.offCurves (range ∘ D.lower) (range ∘ D.upper) ↔
      (∀ i, ¬ Tendsto (fun t => G.flow.flow t x) atBot (𝓝 (F.low i))) ∧
        ∀ j, ¬ Tendsto (fun t => G.flow.flow t x) atTop (𝓝 (F.high j)) := by
  simp only [FloerAnalysis.offCurves, FloerAnalysis.curveUnion, comp_apply, mem_compl_iff,
    mem_union, mem_iUnion, not_or, not_exists, R.back_mem_lower_iff hx, R.back_mem_upper_iff hx]
  exact and_congr (R.lowIndex.forall_congr_left.trans (by simp))
    (R.highIndex.forall_congr_left.trans (by simp))

/-- The regular points: those of the open side over the complement of the curves. -/
theorem mem_regular_iff (hh : Continuous h) {x : M.carrier} : x ∈ F.regular ↔ 0 < h x ∧
    x ∈ range G.middle.collar ∧
      R.back x ∈ FloerAnalysis.offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  simp only [SideFlow.regular, Set.mem_sdiff, mem_ofPred_eq, mem_union, mem_iUnion, not_or,
    not_exists, G.mem_unstableIn_iff hh (F.low_zero _).1, G.mem_stableIn_iff hh (F.low_zero _).1,
    G.mem_unstableIn_iff hh (F.high_zero _).1, G.mem_stableIn_iff hh (F.high_zero _).1, not_and]
  constructor
  · rintro ⟨hx, hl, hu⟩
    have hr : x ∈ range G.middle.collar := G.mem_range_collar_iff.2
      ⟨⟨fun e => (G.knot_outside 1).not_gt (e ▸ hx),
          fun e => (G.knot_outside (-1)).not_gt (e ▸ hx)⟩,
        fun i => (hl i).2 hx, fun j => (hu j).1 hx⟩
    exact ⟨hx, hr, (R.back_mem_offCurves_iff hr).2 ⟨fun i => (hl i).1 hx, fun j => (hu j).2 hx⟩⟩
  · rintro ⟨hx, hr, ho⟩
    obtain ⟨h1, h2⟩ := (R.back_mem_offCurves_iff hr).1 ho
    obtain ⟨-, h3, h4⟩ := G.mem_range_collar_iff.1 hr
    exact ⟨hx, fun i => ⟨fun _ => h1 i, fun _ => h3 i⟩, fun j => ⟨fun _ => h4 j, fun _ => h2 j⟩⟩

variable {T : Knot.Tube K} {r : ℝ} (he : IsExteriorSide T r h s)
include he

omit R in
/-- The sign at the points of the knot. -/
theorem sign_toCircle_exp (t : ℝ) : s (K.toCircle 0 (Circle.exp t)) = -Real.cos t := by
  rw [Knot.Link.toCircle_exp, ← T.core]
  exact he.sign_eq t 0 (by simpa using he.radius_pos.le)

omit R in
/-- The source and the sink have the signs `-1` and `1`. -/
theorem sign_ends : s (K.toCircle 0 1) = -1 ∧ s (K.toCircle 0 (-1)) = 1 := by
  constructor
  · have := sign_toCircle_exp he 0
    rwa [Circle.exp_zero, Real.cos_zero] at this
  · have := sign_toCircle_exp he π
    rwa [show Circle.exp π = -1 from Circle.ext (by simp), Real.cos_pi, neg_neg] at this

/-- A point outside the side where the sign is zero is over the complement of the curves. -/
theorem back_mem_offCurves_of_outside {x : M.carrier} (hx : h x ≤ 0) (hs : s x = 0) :
    x ∈ range G.middle.collar ∧
      R.back x ∈ FloerAnalysis.offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  have hh := he.contMDiff_height.continuous
  have key : ∀ {l : Filter ℝ} [l.NeBot] {p : M.carrier}, 0 < h p →
      ¬ Tendsto (fun t => G.flow.flow t x) l (𝓝 p) := fun {l _ p} hp hl =>
    (le_of_tendsto ((hh.tendsto p).comp hl)
      (Eventually.of_forall fun t => G.flow_nonpos hx hs t)).not_gt hp
  have hr : x ∈ range G.middle.collar := by
    refine G.mem_range_collar_iff.2 ⟨⟨?_, ?_⟩, fun i => key (F.low_zero i).1,
      fun j => key (F.high_zero j).1⟩
    · rintro rfl
      linarith [(sign_ends he).1]
    · rintro rfl
      linarith [(sign_ends he).2]
  exact ⟨hr, (R.back_mem_offCurves_iff hr).2
    ⟨fun i => key (F.low_zero i).1, fun j => key (F.high_zero j).1⟩⟩

variable {f : D.Surface → ℤ}
  (hf : ∀ p ∈ FloerAnalysis.offCurves (range ∘ D.lower) (range ∘ D.upper),
    ∀ᶠ q in 𝓝 p, f q = f p)
  (hw : ∀ m, f (D.w m) = 0) (hz : ∀ m, f (z m) = 0)
include hf hw hz

/-- **Under the sutures a function on the regions has its value at a basepoint**: outside the side,
where the sign is zero, such a point is joined to the knot. -/
theorem apply_back_eq_zero {q : M.carrier} (hq : h q ≤ 0) (hs : s q = 0) :
    f (R.back q) = 0 := by
  obtain ⟨t, w, hwr, rfl⟩ : ∃ (t : ℝ) (w : ℂ), ‖w‖ ≤ r ∧ T.toFun 0 (t, w) = q := by
    by_contra hne
    push Not at hne
    exact hq.not_gt (he.height_pos q hne)
  have h2 : r ≤ 2 * r := by linarith [he.radius_pos]
  have hcos : Real.cos t = 0 := by
    rw [he.sign_eq t w (hwr.trans h2)] at hs
    exact neg_eq_zero.1 hs
  set γ : ℝ → M.carrier := fun u => T.toFun 0 (t, u • w) with hγ
  have hγc : Continuous γ := (T.contMDiff 0).continuous.comp (by fun_prop)
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, h (γ u) ≤ 0 ∧ s (γ u) = 0 := fun u hu => by
    have hn : ‖u • w‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hu.2).trans hwr
    rw [hγ]
    refine ⟨?_, ?_⟩
    · rw [he.height_eq t _ (hn.trans h2), sub_nonpos]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    · rw [he.sign_eq t _ (hn.trans h2), hcos, neg_zero]
  have hc : ContinuousOn (fun u => f (R.back (γ u))) (Icc 0 1) := fun u hu => by
    obtain ⟨hr, ho⟩ := R.back_mem_offCurves_of_outside he (hout u hu).1 (hout u hu).2
    have hev := ((R.continuousAt_back hr).comp hγc.continuousAt).eventually (hf _ ho)
    exact (continuousAt_const.congr (EventuallyEq.symm hev)).continuousWithinAt
  have hq1 : γ 1 = T.toFun 0 (t, w) := by simp [hγ]
  rw [← hq1, isPreconnected_Icc.constant hc (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one)]
  have h0 : γ 0 = K.toCircle 0 (Circle.exp t) := by
    simp only [hγ, zero_smul, Knot.Link.toCircle_exp]
    exact T.core 0 t
  have him : (Circle.exp t : ℂ).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hne : Real.sin t ≠ 0 := fun h0 => by
    have := Real.sin_sq_add_cos_sq t
    rw [h0, hcos] at this
    norm_num at this
  have hm : 0 < D.k := by simp [R.k_eq]
  rw [h0, back]
  rcases hne.lt_or_gt with hl | hl
  · rw [G.middle.foot_eq_lowerFoot G.carries (by rwa [him]), ← R.z_eq ⟨0, hm⟩,
      R.foot.symm_apply_apply, hz]
  · rw [G.middle.foot_eq_upperFoot G.carries (by rwa [him]), ← R.w_eq ⟨0, hm⟩,
      R.foot.symm_apply_apply, hw]

/-- If a function on the regions is zero at the basepoints and under all regular points, it is
zero off the curves. -/
theorem eqOn_zero (h0 : ∀ q ∈ F.regular, f (R.back q) = 0) :
    EqOn f 0 (FloerAnalysis.offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
  intro y hy
  have hh := he.contMDiff_height.continuous
  set c : ℝ → M.carrier := fun u => G.middle.collar (R.foot y, u)
  have hback : ∀ u, R.back (c u) = y := fun u => R.back_collar y u
  by_cases hpos : ∃ u, 0 < h (c u)
  · obtain ⟨u, hu⟩ := hpos
    have := h0 (c u) ((R.mem_regular_iff hh).2
      ⟨hu, mem_range_self _, by rw [hback]; exact hy⟩)
    rwa [hback] at this
  push Not at hpos
  have hc : c = fun u => G.flow.flow u (c 0) :=
    funext fun u => G.middle.collar_eq_flow (R.foot y) u
  have hcc : Continuous c :=
    G.middle.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hnot : ∀ {l : Filter ℝ} [l.NeBot] {p : M.carrier}, Tendsto c l (𝓝 p) → h p ≤ 0 :=
    fun {l _ p} hl => le_of_tendsto ((hh.tendsto p).comp hl) (Eventually.of_forall hpos)
  obtain ⟨hlow, hhigh⟩ := G.middle.mem_range_iff.1
    (mem_range_self (R.foot y, (0 : ℝ)) : c 0 ∈ range G.middle.collar)
  have hbot : Tendsto c atBot (𝓝 (K.toCircle 0 1)) := by
    obtain ⟨p, hp, hl⟩ := G.flow.toLinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph hhigh
    rw [← hc] at hl
    rcases hp with hp | hp
    · rwa [← G.mem_zeros_zero_iff.1 hp]
    · obtain ⟨i, rfl⟩ := G.mem_zeros_one_iff.1 hp
      exact absurd (hnot hl) (F.low_zero i).1.not_ge
  have htop : Tendsto c atTop (𝓝 (K.toCircle 0 (-1))) := by
    obtain ⟨p, hp, hl⟩ := G.flow.toLinearZeroFlow.exists_tendsto_atTop_of_notMem_lowGraph hlow
    rw [← hc] at hl
    rcases hp with hp | hp
    · rwa [← G.mem_zeros_three_iff.1 hp]
    · obtain ⟨j, rfl⟩ := G.mem_zeros_two_iff.1 hp
      exact absurd (hnot hl) (F.high_zero j).1.not_ge
  have hs := he.contMDiff_sign.continuous
  obtain ⟨u₁, h₁⟩ := (((hs.tendsto _).comp hbot).eventually
    (eventually_lt_nhds (by rw [(sign_ends he).1]; norm_num : s (K.toCircle 0 1) < 0))).exists
  obtain ⟨u₂, h₂⟩ := (((hs.tendsto _).comp htop).eventually
    (eventually_gt_nhds (by rw [(sign_ends he).2]; norm_num : 0 < s (K.toCircle 0 (-1))))).exists
  obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ u₁) (mem_univ u₂)
    (hs.comp hcc).continuousOn ⟨le_of_lt h₁, le_of_lt h₂⟩
  have := R.apply_back_eq_zero he hf hw hz (hpos u) hu
  rwa [hback] at this

end Reading

end Canon.Sutured.FilledFlow

end
