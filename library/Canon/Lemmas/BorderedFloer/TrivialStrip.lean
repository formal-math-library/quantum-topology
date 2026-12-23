/-
The trivial strip over the crossing of the diagram of genus one with empty boundary circle.
-/
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The trivial strip

The closed disc, punctured at `1` and `-1`, is the strip `[0, 1] × ℝ` by the logarithm of its
Cayley coordinate.  With the height scaled by `c` it is still a strip with the same boundary
behaviour, but it is holomorphic only for `c = 1`.  Over the one crossing of the circles of
`crossing` it is the source of the trivial curve.
-/

noncomputable section

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

namespace BorderedFloer.TrivialStrip

open Canon.Models Canon.Models.CayleyDisc AnalyticDiagramTest EuclideanHalfSpace

/-- The crossing of the two circles. -/
def point : crossing.Surface := AngleTorus.mk 1 1

/-- The crossing is not the puncture. -/
theorem point_ne_puncture : point ≠ crossing.puncture := fun h =>
  exp_pi_ne_one (congrArg Prod.fst h).symm

/-- The crossing lies on both circles. -/
theorem point_mem :
    point ∈ range (crossing.alpha ⟨0, Nat.one_pos⟩) ∧
      point ∈ range (crossing.beta ⟨0, Nat.one_pos⟩) :=
  ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩

/-- The crossing is a generator. -/
theorem isGenerator_point : crossing.IsGenerator {point} := by
  refine ⟨fun a (ha : a = point) => ?_, fun j => ?_, fun i => ?_, fun i => i.elim0⟩
  · subst ha
    exact ⟨⟨Or.inl (Or.inr (mem_iUnion.2 ⟨_, point_mem.1⟩)), point_ne_puncture⟩,
      mem_iUnion.2 ⟨_, point_mem.2⟩⟩
  · exact ⟨point, ⟨rfl, ⟨1, rfl⟩⟩, fun _ h => h.1⟩
  · exact ⟨point, ⟨rfl, ⟨1, rfl⟩⟩, fun _ h => h.1⟩

/-- The generator of the crossing. -/
def gen : crossing.Generator := ⟨{point}, isGenerator_point⟩

/-- The constant map to the crossing. -/
def constMap (_ : CayleyDisc.Surface) : crossing.Surface := point

/-- The Cayley coordinate of the disc, zero at both punctures. -/
def coord (z : CayleyDisc.Surface) : ℂ := cayley true (val z)

/-- The strip, its height scaled by `c`. -/
def strip (c : ℝ) (z : CayleyDisc.Surface) : ℂ :=
  ⟨(coord z).arg / π, -c * Real.log ‖coord z‖ / π⟩

/-- The puncture at minus infinity. -/
def bottom : Set CayleyDisc.Surface := {pole true}

/-- The puncture at plus infinity. -/
def top : Set CayleyDisc.Surface := {pole false}

/-- A point is a puncture exactly when its coordinate vanishes. -/
theorem coord_eq_zero_iff (z : CayleyDisc.Surface) : coord z = 0 ↔ z ∈ bottom ∪ top := by
  simp only [coord, cayley, bottom, top, mem_union, mem_singleton_iff, ← val_injective.eq_iff,
    val_pole, centre, if_true, Bool.false_eq_true, if_false, div_eq_zero_iff, mul_eq_zero,
    Complex.I_ne_zero, false_or, sub_eq_zero]
  rw [or_comm, eq_comm (a := (1 : ℂ)), add_comm, add_eq_zero_iff_eq_neg]

/-- The coordinate lies in the closed upper half-plane. -/
theorem im_coord_nonneg (z : CayleyDisc.Surface) : 0 ≤ (coord z).im := im_cayley_nonneg true z

/-- The strip lies over `[0, 1]`. -/
theorem strip_re_mem (c : ℝ) (z : CayleyDisc.Surface) : (strip c z).re ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Complex.arg_nonneg_iff.2 (im_coord_nonneg z)) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Complex.arg_le_pi _)⟩

/-- On the boundary off the punctures the strip is over `0` or `1`. -/
theorem strip_boundary (c : ℝ) {z : CayleyDisc.Surface}
    (hz : z ∈ (𝓡∂ 2).boundary CayleyDisc.Surface) :
    (strip c z).re = 1 ∨ (strip c z).re = 0 := by
  rw [mem_boundary_iff] at hz
  have him : (coord z).im = 0 := by rw [coord, im_cayley, hz]; simp
  rcases lt_or_ge (coord z).re 0 with h | h
  · left
    show (coord z).arg / π = 1
    rw [Complex.arg_eq_pi_iff.2 ⟨h, him⟩, div_self Real.pi_ne_zero]
  · right
    show (coord z).arg / π = 0
    rw [Complex.arg_eq_zero_iff.2 ⟨h, him⟩, zero_div]

/-- The coordinate is continuous off the puncture at minus infinity. -/
theorem continuousAt_coord {z : CayleyDisc.Surface} (hz : z ∉ bottom) : ContinuousAt coord z := by
  refine ContinuousAt.div ?_ ?_ (sub_ne_zero.2 fun h => hz (val_injective h.symm))
  · exact (continuous_const.mul (continuous_const.add continuous_val)).continuousAt
  · exact (continuous_const.sub continuous_val).continuousAt

/-- The strip is continuous off the punctures. -/
theorem continuousOn_strip (c : ℝ) : ContinuousOn (strip c) (bottom ∪ top)ᶜ := by
  intro z hz
  have h0 : coord z ≠ 0 := fun h => hz ((coord_eq_zero_iff z).1 h)
  have hc := continuousAt_coord fun h => hz (Or.inl h)
  have harg : ContinuousWithinAt Complex.arg {w | 0 ≤ w.im} (coord z) := by
    by_cases hs : coord z ∈ Complex.slitPlane
    · exact (Complex.continuousAt_arg hs).continuousWithinAt
    · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero
        (lt_of_le_of_ne hs.1 fun h => h0 (Complex.ext h hs.2)) hs.2
  have h1 : ContinuousWithinAt (fun w => (coord w).arg) (bottom ∪ top)ᶜ z :=
    harg.comp hc.continuousWithinAt fun w _ => im_coord_nonneg w
  have h2 : ContinuousAt (fun w => Real.log ‖coord w‖) z :=
    ContinuousAt.log hc.norm (norm_ne_zero_iff.2 h0)
  have : strip c = fun w => (((coord w).arg / π : ℝ) : ℂ) +
      ((-c * Real.log ‖coord w‖ / π : ℝ) : ℂ) * Complex.I :=
    funext fun w => Complex.ext (by simp [strip]) (by simp [strip])
  rw [this]
  exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (h1.div_const π)).add
    ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((h2.const_mul (-c)).div_const π).continuousWithinAt).mul continuousWithinAt_const)

/-- Each point of the closed strip is the image of exactly one point off the punctures. -/
theorem existsUnique_strip {c : ℝ} (hc : c ≠ 0) {p : ℂ} (hp : p.re ∈ Icc (0 : ℝ) 1) :
    ∃! z, z ∉ bottom ∪ top ∧ strip c z = p := by
  let w : ℂ := Complex.exp ⟨-π * p.im / c, π * p.re⟩
  have hw : Complex.log w = ⟨-π * p.im / c, π * p.re⟩ :=
    Complex.log_exp (show -π < π * p.re by nlinarith [Real.pi_pos, hp.1])
      (show π * p.re ≤ π by nlinarith [Real.pi_pos, hp.2])
  have hl : Real.log ‖w‖ = -π * p.im / c := by
    rw [← Complex.log_re, hw]
  have ha : w.arg = π * p.re := by
    rw [← Complex.log_im, hw]
  have him : 0 ≤ w.im := by
    rw [← Complex.arg_nonneg_iff, ha]
    exact mul_nonneg Real.pi_pos.le hp.1
  have h1 : w + Complex.I ≠ 0 := CayleyDisc.add_I_ne_zero him
  obtain ⟨hne, hcy⟩ := cayley_invCayley (b := true) h1
  let z₀ : CayleyDisc.Surface :=
    ⟨invCayley true w, mem_closedBall_zero_iff.2 (norm_invCayley_le true him)⟩
  have e : coord z₀ = w := hcy
  have hz₀ : z₀ ∉ bottom ∪ top := fun h => Complex.exp_ne_zero _
    (e.symm.trans ((coord_eq_zero_iff z₀).2 h))
  refine ⟨z₀, ⟨hz₀, Complex.ext ?_ ?_⟩, ?_⟩
  · show (coord z₀).arg / π = p.re
    rw [e, ha]
    field_simp
  · show -c * Real.log ‖coord z₀‖ / π = p.im
    rw [e, hl]
    field_simp
  · rintro z ⟨hz, hzp⟩
    have h0 : coord z ≠ 0 := fun h => hz ((coord_eq_zero_iff z).1 h)
    have r1 : (coord z).arg / π = p.re := congrArg Complex.re hzp
    have r2 : -c * Real.log ‖coord z‖ / π = p.im := congrArg Complex.im hzp
    have e' : coord z = w := by
      refine Complex.ext_norm_arg (Real.log_injOn_pos (norm_pos_iff.2 h0)
        (norm_pos_iff.2 (Complex.exp_ne_zero _)) ?_) (by rw [ha, ← r1]; field_simp)
      rw [hl, ← r2]
      field_simp
    have hzb : val z ≠ centre true := fun h => hz (Or.inl (val_injective h))
    exact val_injective (((invCayley_cayley hzb).symm).trans (congrArg (invCayley true) e'))

/-- The strip is injective off the punctures. -/
theorem injOn_strip {c : ℝ} (hc : c ≠ 0) : InjOn (strip c) (bottom ∪ top)ᶜ := fun z hz _ hz' e =>
  (existsUnique_strip hc (strip_re_mem c z)).unique ⟨hz, rfl⟩ ⟨hz', e.symm⟩

/-- The fibre over a point of the closed strip has one point. -/
theorem ncard_fibre {c : ℝ} (hc : c ≠ 0) {p : ℂ} (hp : p.re ∈ Icc (0 : ℝ) 1) :
    {z | z ∉ bottom ∪ top ∧ strip c z = p}.ncard = 1 := by
  obtain ⟨z, hz, hu⟩ := existsUnique_strip hc hp
  rw [ncard_eq_one]
  exact ⟨z, eq_singleton_iff_unique_mem.2 ⟨hz, hu⟩⟩

/-- The height tends to `∓∞` at the two punctures. -/
theorem tendsto_strip {c : ℝ} (hc : 0 < c) :
    (∀ q ∈ bottom, Tendsto (fun r => (strip c r).im) (𝓝[≠] q) atBot) ∧
      ∀ q ∈ top, Tendsto (fun r => (strip c r).im) (𝓝[≠] q) atTop := by
  have hk : -c / π < 0 := div_neg_of_neg_of_pos (by linarith) Real.pi_pos
  have him : (fun r => (strip c r).im) = fun r => -c / π * Real.log ‖coord r‖ :=
    funext fun r => by show -c * Real.log ‖coord r‖ / π = _; ring
  rw [him]
  constructor <;> rintro q (rfl : q = _)
  · refine Tendsto.const_mul_atTop_of_neg hk (Real.tendsto_log_atTop.comp ?_)
    have hn : ∀ r, ‖coord r‖ = ‖(1 : ℂ) + val r‖ / ‖(1 : ℂ) - val r‖ := fun r => by
      simp [coord, cayley, centre]
    rw [funext hn]
    have h1 : Tendsto (fun r : CayleyDisc.Surface => ‖(1 : ℂ) + val r‖) (𝓝[≠] pole true)
        (𝓝 2) := by
      have := ((continuous_const.add continuous_val).norm.tendsto (pole true)).mono_left
        (nhdsWithin_le_nhds (s := {pole true}ᶜ)) (f := fun r => ‖(1 : ℂ) + val r‖)
      norm_num [val_pole, centre] at this ⊢
      exact this
    have h2 : Tendsto (fun r : CayleyDisc.Surface => ‖(1 : ℂ) - val r‖) (𝓝[≠] pole true)
        (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r hr =>
        norm_pos_iff.2 (sub_ne_zero.2 fun h => hr (val_injective (by simpa [val_pole, centre]
          using h.symm)))⟩
      have := ((continuous_const.sub continuous_val).norm.tendsto (pole true)).mono_left
        (nhdsWithin_le_nhds (s := {pole true}ᶜ)) (f := fun r => ‖(1 : ℂ) - val r‖)
      simpa [val_pole, centre] using this
    simp only [div_eq_mul_inv]
    exact h1.pos_mul_atTop two_pos h2.inv_tendsto_nhdsGT_zero
  · refine Tendsto.const_mul_atBot_of_neg hk (Real.tendsto_log_nhdsGT_zero.comp ?_)
    have hf : pole false ∉ bottom := fun h => by
      have := congrArg val (show pole false = pole true from h)
      norm_num [val_pole, centre] at this
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuousAt_coord hf).norm.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {pole false}ᶜ))
      rwa [(coord_eq_zero_iff _).2 (Or.inr rfl), norm_zero] at this
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (isOpen_compl_singleton.mem_nhds hf)] with r hr hr'
      exact norm_pos_iff.2 fun h => ((coord_eq_zero_iff r).1 h).elim hr' hr

/-- A chart of the disc followed by the coordinate is the identity or `w ↦ -1 / w`. -/
theorem coord_symm (b : Bool) {w : ℂ} (hw : 0 ≤ w.im) :
    coord ((chart b).symm (ofComplex w)) = if b then w else -w⁻¹ := by
  have h1 := CayleyDisc.add_I_ne_zero hw
  show cayley true (invCayley b (toComplex (ofComplex w))) = _
  rw [toComplex_ofComplex hw]
  cases b
  · simp only [cayley, invCayley, centre, Bool.false_eq_true, if_false, if_true]
    rcases eq_or_ne w 0 with rfl | h0
    · simp [Complex.I_ne_zero]
    · rw [show (1 : ℂ) + -1 * (w - Complex.I) / (w + Complex.I) =
          2 * Complex.I / (w + Complex.I) by field_simp; ring,
        show (1 : ℂ) - -1 * (w - Complex.I) / (w + Complex.I) =
          2 * w / (w + Complex.I) by field_simp; ring]
      field_simp
      rw [Complex.I_sq]
  · simpa using (cayley_invCayley (b := true) h1).2

/-- The strip of unit scale in a chart is the logarithm, up to a constant factor. -/
theorem strip_one_eq (z : CayleyDisc.Surface) :
    strip 1 z = Complex.log (coord z) / (π * Complex.I) := by
  apply Complex.ext <;>
    simp [strip, Complex.div_re, Complex.div_im, Complex.log_re, Complex.log_im, Complex.normSq]
      <;> field_simp

/-- Inside, the strip of unit scale is holomorphic with non-zero derivative. -/
theorem holomorphic_strip_one (b : Bool) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (strip 1 ∘ (chart b).symm ∘ ofComplex) z ∧
      deriv (strip 1 ∘ (chart b).symm ∘ ofComplex) z ≠ 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  let k : ℂ := π * Complex.I
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero]
  have he : (strip 1 ∘ (chart b).symm ∘ ofComplex) =ᶠ[𝓝 z]
      fun w => Complex.log (if b then w else -w⁻¹) / k := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    rw [Function.comp_apply, Function.comp_apply, strip_one_eq, coord_symm b hw.le]
  have hd : ∃ d, d ≠ 0 ∧
      HasDerivAt (fun w => Complex.log (if b then w else -w⁻¹) / k) d z := by
    cases b
    · have hs : -z⁻¹ ∈ Complex.slitPlane := Or.inr (by
        simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact (div_pos hz (Complex.normSq_pos.2 hz0)).ne')
      have h1 : HasDerivAt (fun w : ℂ => -w⁻¹) ((z ^ 2)⁻¹) z := by
        simpa using! (hasDerivAt_inv hz0).neg
      exact ⟨(z ^ 2)⁻¹ / (-z⁻¹) / k, by simp [hz0, hk],
        by simpa using! (h1.clog hs).div_const k⟩
    · exact ⟨z⁻¹ / k, by simp [hz0, hk],
        by simpa using! (Complex.hasDerivAt_log (Or.inr hz.ne')).div_const k⟩
  obtain ⟨d, hd0, hd⟩ := hd
  exact ⟨(hd.congr_of_eventuallyEq he).differentiableAt,
    by rwa [(hd.congr_of_eventuallyEq he).deriv]⟩

/-- A stretched strip is not holomorphic. -/
theorem not_holomorphic_strip {c : ℝ} (hc : c ≠ 1) :
    ¬ DifferentiableAt ℂ (strip c ∘ (chart true).symm ∘ ofComplex) Complex.I := by
  intro h
  have hI : (0 : ℝ) < Complex.I.im := by simp
  let g : ℂ → ℂ := fun w => (((1 - c) / π * w.arg : ℝ) : ℂ)
  have hg : DifferentiableAt ℂ g Complex.I := by
    have h' := h.sub ((holomorphic_strip_one true hI).1.const_mul (c : ℂ))
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hI)] with w hw
    have e : coord ((chart true).symm (ofComplex w)) = w := coord_symm true hw.le
    apply Complex.ext <;> simp [g, strip, e] <;> ring
  have hd := hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hray : HasDerivAt (fun t : ℝ => g ((1 + t : ℝ) * Complex.I))
      (Complex.I * deriv g Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp.mul_const Complex.I)
    have := hd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    simpa [mul_comm] using! this
  have hD : deriv g Complex.I = 0 := by
    have hconst : (fun t : ℝ => g ((1 + t : ℝ) * Complex.I)) =ᶠ[𝓝 0]
        fun _ => g Complex.I := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
      simp only [g, Complex.arg_real_mul Complex.I (show (0 : ℝ) < 1 + t by linarith)]
    have := hray.unique ((hasDerivAt_const (0 : ℝ) (g Complex.I)).congr_of_eventuallyEq hconst)
    simpa [Complex.I_ne_zero] using this
  have hturn : HasDerivAt (fun t : ℝ => g (Complex.exp (((π / 2 + t : ℝ) : ℂ) * Complex.I)))
      0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (((π / 2 + t : ℝ) : ℂ) * Complex.I))
        (Complex.I * Complex.I) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (π / 2)).ofReal_comp).mul_const
        Complex.I).cexp
    have := hd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    simpa [hD] using! this
  have hlin : (fun t : ℝ => g (Complex.exp (((π / 2 + t : ℝ) : ℂ) * Complex.I))) =ᶠ[𝓝 0]
      fun t => (((1 - c) / π * (π / 2 + t) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhds (show -(π / 2) < 0 by linarith [Real.pi_pos])
      (show (0 : ℝ) < π / 2 by linarith [Real.pi_pos])] with t ht
    have ha : (Complex.exp (((π / 2 + t : ℝ) : ℂ) * Complex.I)).arg = π / 2 + t := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    simp only [g, ha]
  have h2 : HasDerivAt (fun t : ℝ => (((1 - c) / π * (π / 2 + t) : ℝ) : ℂ))
      (((1 - c) / π : ℝ) : ℂ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (π / 2)).const_mul ((1 - c) / π)).ofReal_comp
  have := Complex.ofReal_eq_zero.1 (h2.unique (hturn.congr_of_eventuallyEq hlin.symm))
  rw [div_eq_zero_iff, sub_eq_zero] at this
  exact this.elim (fun e => hc e.symm) Real.pi_ne_zero

end BorderedFloer.TrivialStrip
