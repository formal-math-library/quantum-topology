/-
The torus summand of a one-handle.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.LensLoop
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.HeegaardFloer.TorusDisk

/-!
# The torus summand of a one-handle

On the torus of two angles the circle `torusLower` and the graph `u ↦ (u, exp (i profile (Im u)))` over it
meet in two points, the top and the bottom, and form the genus one diagram of `S¹ × S²`.  Both
lie in a closed band about the lower circle that misses the disc at which the connected sum is
formed.  A holomorphic disc with boundary on the two circles lifts to the plane, where it is a
disc between the real axis and the graph of the height of the lenses.  So it stays in the band, it is constant
when its corners are equal, and otherwise it runs from the top to the bottom.  The half turn
`(u, v) ↦ (u⁻¹, v⁻¹)` keeps the two circles, the band and the disc of the sum, and has finitely
many fixed points.

## Main definitions

* `FloerAnalysis.OneHandle.handleUpper`, `handleTop`, `handleBottom`, `handleCore`: the second
  circle, the two crossings and the band.
* `FloerAnalysis.OneHandle.halfTurn`: the half turn.

## Main results

* `FloerAnalysis.OneHandle.range_torusLower_inter_range_handleUpper`: the two crossings.
* `FloerAnalysis.OneHandle.handleDisc`: the holomorphic discs.
-/

open Set Metric Complex HeegaardFloer Topology Filter
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerAnalysis.OneHandle

open AngleTorus Stab ModelDisk

/-- The upper circle of the summand: the graph of the height of the lenses over the lower circle. -/
def handleUpper (t : Circle) : AngleTorus := AngleTorus.mk t (Circle.exp (profile (t : ℂ).im))

/-- The crossing from which the two bigons leave. -/
def handleTop : AngleTorus := AngleTorus.mk 1 1

/-- The crossing at which the two bigons arrive. -/
def handleBottom : AngleTorus := AngleTorus.mk (Circle.exp π) 1

/-- The band of the points whose second angle lies in `[-1, 1]`. -/
def handleCore : Set AngleTorus := {q | q.2 ∈ Circle.exp '' Icc (-1) 1}

/-- The upper circle along an angle is the projection of the graph of the height. -/
theorem handleUpper_exp (θ : ℝ) :
    handleUpper (Circle.exp θ) = proj ((θ : ℂ) + (lensHeight θ : ℂ) * I) := by
  rw [proj_ofReal_add, handleUpper, lensHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The upper circle is continuous. -/
theorem continuous_handleUpper : Continuous handleUpper :=
  AngleTorus.continuous_mk continuous_id
    (Circle.exp.continuous.comp
      (contDiff_profile.continuous.comp (continuous_im.comp continuous_subtype_val)))

/-- The sine of the angle of a point of the circle is its imaginary part. -/
theorem sin_arg_eq_im (t : Circle) : Real.sin (t : ℂ).arg = (t : ℂ).im := by
  rw [Complex.sin_arg, Circle.norm_coe, div_one]

/-- An angle of absolute value less than `2π` whose exponential is one is zero. -/
theorem eq_zero_of_exp_eq_one {y : ℝ} (h : Circle.exp y = 1) (hy : |y| < 2 * π) : y = 0 := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hy
  have h1 : |(m : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have h2 : |m| < 1 := by exact_mod_cast h1
  rw [hm, Int.abs_lt_one_iff.1 h2]
  simp

/-- The top and the bottom are different. -/
theorem handleTop_ne_handleBottom : handleTop ≠ handleBottom := fun h => by
  have := congrArg (fun q : AngleTorus => ((q.1 : Circle) : ℂ)) h
  simp [handleTop, handleBottom, AngleTorus.mk, Circle.coe_exp] at this
  norm_num at this

/-- A projected multiple of `π` on the axis is the top or the bottom, by its parity. -/
theorem proj_int_mul_pi (j : ℤ) :
    proj (((j * π : ℝ) : ℂ)) = if Even j then handleTop else handleBottom := by
  have h := proj_ofReal_add (j * π) 0
  simp only [ofReal_zero, zero_mul, add_zero, Circle.exp_zero] at h
  rw [h]
  rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [if_pos (by simp), handleTop]
    congr 1
    exact Circle.exp_eq_one.2 ⟨i, by push_cast; ring⟩
  · rw [if_neg (by simp [parity_simps]), handleBottom]
    congr 1
    rw [show ((2 * i + 1 : ℤ) : ℝ) * π = i * (2 * π) + π by push_cast; ring, Circle.exp_add,
      Circle.exp_eq_one.2 ⟨i, rfl⟩, one_mul]

/-- **The two crossings.** -/
theorem range_torusLower_inter_range_handleUpper :
    range torusLower ∩ range handleUpper = {handleTop, handleBottom} := by
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨⟨s, rfl⟩, t, ht⟩
    obtain rfl : t = s := congrArg Prod.fst ht
    have him : (t : ℂ).im = 0 := by
      have h : lensHeight (t : ℂ).arg = 0 := by
        refine eq_zero_of_exp_eq_one ?_
          ((abs_lensHeight_le_one _).trans_lt (by linarith [Real.two_le_pi]))
        rw [lensHeight, sin_arg_eq_im]
        exact congrArg Prod.snd ht
      rwa [lensHeight_eq_zero_iff, sin_arg_eq_im] at h
    have hn : (t : ℂ).re ^ 2 = 1 := by
      have h := Complex.sq_norm (t : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply, him] at h
      nlinarith
    rcases sq_eq_one_iff.1 hn with h | h
    · left
      obtain rfl : t = 1 := Circle.ext (Complex.ext (by simpa using h) (by simpa using him))
      rfl
    · right
      obtain rfl : t = Circle.exp π :=
        Circle.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
                       exact Complex.ext (by simpa using h) (by simpa using him))
      rfl
  · rintro q (rfl | rfl)
    · exact ⟨⟨1, rfl⟩, 1, by simp [handleUpper, handleTop]⟩
    · exact ⟨⟨_, rfl⟩, Circle.exp π, by simp [handleUpper, handleBottom, Circle.coe_exp]⟩

/-- Both crossings lie on both circles. -/
theorem crossings_mem :
    handleTop ∈ range torusLower ∩ range handleUpper ∧
      handleBottom ∈ range torusLower ∩ range handleUpper := by
  rw [range_torusLower_inter_range_handleUpper]
  simp

/-- The band is compact. -/
theorem isCompact_handleCore : IsCompact handleCore := by
  have h : handleCore =
      (fun q : Circle × Circle => AngleTorus.mk q.1 q.2) '' (univ ×ˢ (Circle.exp '' Icc (-1) 1)) :=
    Set.ext fun q => ⟨fun h => ⟨(q.1, q.2), ⟨mem_univ _, h⟩, rfl⟩, by
      rintro ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩; exact hb⟩
  rw [h]
  exact (isCompact_univ.prod (isCompact_Icc.image Circle.exp.continuous)).image
    (AngleTorus.continuous_mk _root_.continuous_fst _root_.continuous_snd)

/-- The two circles lie in the band. -/
theorem circles_subset_handleCore : range torusLower ∪ range handleUpper ⊆ handleCore := by
  rintro q (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · exact ⟨0, by simp, Circle.exp_zero⟩
  · exact ⟨profile (t : ℂ).im,
      abs_le.1 (by rw [← sin_arg_eq_im]; exact abs_lensHeight_le_one _), rfl⟩

/-- The band misses the disc at which the connected sum is formed. -/
theorem disjoint_torusCoord_source_handleCore :
    Disjoint (torusCoordinates.coord 0).source handleCore := by
  rw [Set.disjoint_left]
  rintro q hq ⟨s, hs, hsq⟩
  obtain ⟨hq', h4⟩ := (mem_scaledChart_source _ 0 _ q).1 hq
  obtain ⟨u, v, rfl⟩ : ∃ u v, q = AngleTorus.mk u v := ⟨q.1, q.2, rfl⟩
  rw [sub_zero, norm_mul, torusCenter, AngleTorus.chartAt_mk_apply,
    show ‖(4 : ℂ)‖ = 4 by norm_num] at h4
  have him := abs_im_le_norm ((((u / Circle.exp π : Circle) : ℂ).arg : ℂ) +
    (((v / Circle.exp π : Circle) : ℂ).arg : ℂ) * I)
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add,
    add_zero] at him
  set t := ((v / Circle.exp π : Circle) : ℂ).arg
  have ht : |t| < 1 := by linarith
  have hv : Circle.exp t = v / Circle.exp π := Circle.exp_arg _
  have hval : Circle.exp (s - π - t) = 1 := by
    rw [Circle.exp_sub, Circle.exp_sub, hsq, hv]
    simp [AngleTorus.mk]
  have h2 := abs_lt.1 ht
  have h0 := eq_zero_of_exp_eq_one hval (abs_lt.2
    ⟨by linarith [hs.1, Real.two_le_pi], by linarith [hs.2, Real.two_le_pi]⟩)
  linarith [hs.2, Real.two_le_pi]

/-- The two circles miss the disc of the sum. -/
theorem handleCircle_notMem_torusCoord_source (t : Circle) :
    handleUpper t ∉ (torusCoordinates.coord 0).source := fun h =>
  Set.disjoint_left.1 disjoint_torusCoord_source_handleCore h
    (circles_subset_handleCore (Or.inr ⟨t, rfl⟩))

/-- The torus without the band is connected. -/
theorem isPreconnected_compl_handleCore : IsPreconnected handleCoreᶜ := by
  have h : (Circle.exp '' Icc (-1) 1)ᶜ = Circle.exp '' Ioo 1 (2 * π - 1) := by
    ext u
    constructor
    · intro hu
      have hne : ¬ ((u : ℂ).arg ∈ Icc (-1) 1) := fun h => hu ⟨_, h, Circle.exp_arg u⟩
      rcases not_and_or.1 hne with h | h
      · exact ⟨(u : ℂ).arg + 2 * π,
          ⟨by linarith [Complex.neg_pi_lt_arg (u : ℂ), Real.two_le_pi], by linarith [not_le.1 h]⟩,
          by simp [Circle.exp_add]⟩
      · exact ⟨(u : ℂ).arg, ⟨not_le.1 h,
          by linarith [Complex.arg_le_pi (u : ℂ), Real.two_le_pi]⟩, Circle.exp_arg u⟩
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩ ⟨s, ⟨hs1, hs2⟩, he⟩
      have := eq_zero_of_exp_eq_one (y := θ - s) (by simp [Circle.exp_sub, he])
        (abs_lt.2 ⟨by linarith [Real.two_le_pi], by linarith⟩)
      linarith
  have e : handleCoreᶜ = (fun q : Circle × Circle => AngleTorus.mk q.1 q.2) ''
      (univ ×ˢ (Circle.exp '' Icc (-1) 1)ᶜ) :=
    Set.ext fun q => ⟨fun h => ⟨(q.1, q.2), ⟨mem_univ _, h⟩, rfl⟩, by
      rintro ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩; exact hb⟩
  rw [e, h]
  exact (isPreconnected_univ.prod (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn))
    |>.image _
      (AngleTorus.continuous_mk _root_.continuous_fst _root_.continuous_snd).continuousOn

/-- The torus without the upper circle is connected. -/
theorem isPreconnected_compl_handleUpper : IsPreconnected (range handleUpper)ᶜ := by
  have hc : Continuous fun q : Circle × Circle =>
      AngleTorus.mk q.1 (q.2 * Circle.exp (profile (q.1 : ℂ).im)) :=
    AngleTorus.continuous_mk _root_.continuous_fst (_root_.continuous_snd.mul
      (Circle.exp.continuous.comp (contDiff_profile.continuous.comp (continuous_im.comp
        (continuous_subtype_val.comp _root_.continuous_fst)))))
  have h : (range handleUpper)ᶜ =
      (fun q : Circle × Circle => AngleTorus.mk q.1 (q.2 * Circle.exp (profile (q.1 : ℂ).im))) ''
        (univ ×ˢ {1}ᶜ) := by
    ext q
    constructor
    · intro h
      refine ⟨(q.1, q.2 / Circle.exp (profile (q.1 : ℂ).im)), ⟨mem_univ _, fun h1 => h ⟨q.1, ?_⟩⟩, ?_⟩
      · exact Prod.ext rfl (div_eq_one.1 (mem_singleton_iff.1 h1)).symm
      · exact Prod.ext rfl (div_mul_cancel _ _)
    · rintro ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩ ⟨t, ht⟩
      obtain rfl : t = a := congrArg Prod.fst ht
      exact hb (mul_eq_right.1 (congrArg Prod.snd ht).symm)
  rw [h]
  exact (isPreconnected_univ.prod isPreconnected_compl_one).image _ hc.continuousOn

/-- The upper circle is a smooth curve. -/
theorem contMDiff_handleUpper :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => handleUpper (Circle.exp θ) :=
  AngleTorus.contMDiff_of_eq_proj (φ := fun θ : ℝ => (θ : ℂ) + (lensHeight θ : ℂ) * I)
    handleUpper_exp (Complex.ofRealCLM.contDiff.add
      ((Complex.ofRealCLM.contDiff.comp contDiff_lensHeight).mul contDiff_const))

/-- The velocity of the upper circle. -/
theorem velocity_handleUpper (s : Circle) :
    velocity handleUpper s = 1 + ((deriv lensHeight (s : ℂ).arg : ℝ) : ℂ) * I := by
  set a := (s : ℂ).arg
  have hs : Circle.exp a = s := Circle.exp_arg s
  have h1 : HasDerivAt (fun θ : ℝ => ((a + θ : ℝ) : ℂ)) (1 : ℝ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add a).ofReal_comp
  have h2 : HasDerivAt (fun θ : ℝ => lensHeight (a + θ)) (deriv lensHeight a) 0 := by
    have hd : HasDerivAt lensHeight (deriv lensHeight a) (a + 0) := by
      rw [add_zero]
      exact ((contDiff_lensHeight.differentiable (by simp)) a).hasDerivAt
    exact hd.comp_const_add a 0
  have h : HasDerivAt (fun θ : ℝ => ((a + θ : ℝ) : ℂ) + (lensHeight (a + θ) : ℂ) * I)
      (1 + ((deriv lensHeight a : ℝ) : ℂ) * I) 0 := by
    have h12 := h1.fun_add (h2.ofReal_comp.mul_const I)
    rwa [ofReal_one] at h12
  exact AngleTorus.deriv_chartAt_of_eq_proj
    (fun θ => by rw [← hs, ← Circle.exp_add, handleUpper_exp]) h

/-- The velocity of the upper circle is not zero. -/
theorem velocity_handleUpper_ne_zero (s : Circle) : velocity handleUpper s ≠ 0 := fun h => by
  rw [velocity_handleUpper] at h
  simpa using congrArg Complex.re h

/-- The slope of the height at a multiple of `π` is one or minus one. -/
theorem deriv_lensHeight_int_mul_pi (j : ℤ) : deriv lensHeight (j * π) = (-1) ^ j := by
  have h : (fun x : ℝ => lensHeight x) =ᶠ[nhds ((j : ℝ) * π)]
      fun x => (-1) ^ j * (x - j * π) := by
    filter_upwards [Metric.closedBall_mem_nhds ((j : ℝ) * π) (show (0 : ℝ) < 1 / 4 by norm_num)]
      with x hx
    rw [← lensHeight_int_mul_pi_add j (δ := x - j * π)
      (by simpa [Real.dist_eq] using hx), add_sub_cancel]
  rw [h.deriv_eq]
  have hd : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ j * (x - j * π)) ((-1 : ℝ) ^ j * 1) (j * π) :=
    ((hasDerivAt_id _).sub_const _).const_mul _
  rw [hd.deriv, mul_one]

/-- The two circles cross transversally. -/
theorem transverse_handle {s t : Circle} (h : torusLower s = handleUpper t) :
    ((starRingEnd ℂ) (velocity torusLower s) * velocity handleUpper t).im ≠ 0 := by
  rw [show velocity torusLower s = 1 from AngleTorus.deriv_chartAt_fst 1 s, velocity_handleUpper]
  have hmem : handleUpper t ∈ range torusLower ∩ range handleUpper := ⟨⟨s, h⟩, t, rfl⟩
  rw [range_torusLower_inter_range_handleUpper] at hmem
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (t : ℂ).arg = j * π := by
    rcases hmem with h' | h'
    · exact ⟨0, by rw [show t = 1 from congrArg Prod.fst h']; simp⟩
    · refine ⟨1, ?_⟩
      rw [show t = Circle.exp π from congrArg Prod.fst h', Circle.arg_exp (by linarith [Real.pi_pos])
        le_rfl, Int.cast_one, one_mul]
  rcases Int.even_or_odd j with he | ho
  · simp [hj, deriv_lensHeight_int_mul_pi, he.neg_one_zpow]
  · simp [hj, deriv_lensHeight_int_mul_pi, ho.neg_one_zpow]

/-! ### The half turn -/

/-- The half turn of the torus about the top. -/
def halfTurn : AngleTorus ≃ₜ AngleTorus :=
  (Homeomorph.inv Circle).prodCongr (Homeomorph.inv Circle)

/-- The values of the half turn. -/
theorem halfTurn_apply (q : AngleTorus) : halfTurn q = AngleTorus.mk q.1⁻¹ q.2⁻¹ := rfl

/-- The half turn is an involution. -/
theorem halfTurn_halfTurn (q : AngleTorus) : halfTurn (halfTurn q) = q :=
  Prod.ext (inv_inv (G := Circle) q.1) (inv_inv (G := Circle) q.2)

/-- The half turn is holomorphic. -/
theorem contMDiff_halfTurn : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω halfTurn := by
  intro p
  refine contMDiffAt_iff.2 ⟨halfTurn.continuous.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ]
  refine contDiffAt_id.neg.congr_of_eventuallyEq ?_
  have hp := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds hp] with z hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : z.re ∈ Ioo (-π) π ∧ z.im ∈ Ioo (-π) π := hz
  change AngleTorus.chart (halfTurn p) (halfTurn ((AngleTorus.chart p).symm z)) = -z
  rw [AngleTorus.chart_symm_apply, halfTurn_apply, halfTurn_apply, AngleTorus.chart_apply]
  simp only [AngleTorus.mk, mul_inv, ← Circle.exp_neg]
  rw [AngleTorus.angleChart_mul_exp _ (by linarith) (by linarith),
    AngleTorus.angleChart_mul_exp _ (by linarith) (by linarith)]
  apply Complex.ext <;> simp

/-- The half turn keeps the lower circle. -/
theorem halfTurn_mem_lower {q : AngleTorus} (h : q ∈ range torusLower) :
    halfTurn q ∈ range torusLower := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t⁻¹, Prod.ext rfl (inv_one (G := Circle)).symm⟩

/-- The half turn keeps the upper circle. -/
theorem halfTurn_mem_upper {q : AngleTorus} (h : q ∈ range handleUpper) :
    halfTurn q ∈ range handleUpper := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t⁻¹, Prod.ext rfl ?_⟩
  show Circle.exp (profile ((t⁻¹ : Circle) : ℂ).im) = (Circle.exp (profile (t : ℂ).im))⁻¹
  rw [Circle.coe_inv_eq_conj, conj_im, profile_neg, Circle.exp_neg]

/-- The half turn keeps the band. -/
theorem halfTurn_mem_core {q : AngleTorus} (h : q ∈ handleCore) : halfTurn q ∈ handleCore := by
  obtain ⟨s, hs, he⟩ := h
  exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by rw [Circle.exp_neg, he]; rfl⟩

/-- The half turn fixes the two crossings. -/
theorem halfTurn_crossings :
    halfTurn handleTop = handleTop ∧ halfTurn handleBottom = handleBottom := by
  refine ⟨Prod.ext (inv_one (G := Circle)) (inv_one (G := Circle)),
    Prod.ext ?_ (inv_one (G := Circle))⟩
  show (Circle.exp π)⁻¹ = Circle.exp π
  apply Circle.ext
  simp [Circle.coe_exp]

/-- The half turn has finitely many fixed points. -/
theorem finite_halfTurn_fixed : {q : AngleTorus | halfTurn q = q}.Finite := by
  have key : ∀ u : Circle, u⁻¹ = u → u ∈ ({1, Circle.exp π} : Set Circle) := fun u hu => by
    have h1 : u * u = 1 := by
      nth_rw 1 [← hu]
      exact inv_mul_cancel u
    have h2 : (u : ℂ) * u = 1 := by rw [← Circle.coe_mul, h1, Circle.coe_one]
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · exact Or.inl (Circle.ext (by simpa using h))
    · exact Or.inr (Circle.ext (by rw [h, Circle.coe_exp, Complex.exp_pi_mul_I]))
  refine Finite.subset ((Set.toFinite ({1, Circle.exp π} : Set Circle)).prod
    (Set.toFinite ({1, Circle.exp π} : Set Circle))) fun q hq => ?_
  exact ⟨key _ (congrArg Prod.fst hq), key _ (congrArg Prod.snd hq)⟩

/-! ### The discs -/

/-- A lift of a disc of the torus is holomorphic where the disc is. -/
theorem differentiableAt_lift {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    {v : C(closedBall (0 : ℂ) 1, ℂ)} (hv : ∀ z, proj (v z) = u z) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension u) z) :
    DifferentiableAt ℂ (diskExtension v) z := by
  have hvc : ContinuousAt (diskExtension v) z :=
    (PlaneModel.continuousOn_diskExtension v).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hfg := TorusDisk.diskExtension_eq_proj hv
  obtain ⟨k, hk⟩ := eventually_chartAt_proj (diskExtension u z) (diskExtension v z)
    (by rw [← hfg]; exact mem_chart_source ℂ _)
  have h1 : DifferentiableAt ℂ (fun w => chartAt ℂ (diskExtension u z) (diskExtension u w)) z :=
    mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)).comp z h)
  refine (h1.sub_const k).congr_of_eventuallyEq ?_
  filter_upwards [hvc.eventually hk] with w hw
  rw [hfg w, hw, add_sub_cancel_right]

/-- **The holomorphic discs of the summand** lie in the band, are constant when their corners are
equal, and otherwise run from the top to the bottom. -/
theorem handleDisc {x y : AngleTorus} {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (hu : IsWhitneyDisk (range torusLower) (range handleUpper) x y u)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension u) z) :
    (∀ z, u z ∈ handleCore) ∧ (x = y → ∀ z, u z = x) ∧
      (x ≠ y → x = handleTop ∧ y = handleBottom) := by
  obtain ⟨hux, huy, hA, hB⟩ := hu
  set zm := circlePt (-(π / 2)) with hzm
  set zp := circlePt (π / 2) with hzp
  have hm : (zm : ℂ) = -I := coe_circlePt_neg_pi_div_two
  have hp : (zp : ℂ) = I := coe_circlePt_pi_div_two
  have hxm : u zm = x := hux zm hm
  have hyp : u zp = y := huy zp hp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x = proj (((k * π : ℝ) : ℂ)) := by
    have hmem : x ∈ range torusLower ∩ range handleUpper := hxm ▸
      ⟨hA zm (norm_circlePt _) (by rw [hm]; simp), hB zm (norm_circlePt _) (by rw [hm]; simp)⟩
    rw [range_torusLower_inter_range_handleUpper] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨0, by rw [proj_int_mul_pi]; simp⟩
    · exact ⟨1, by rw [proj_int_mul_pi]; simp⟩
  obtain ⟨v, hv0, hv⟩ := TorusDisk.exists_lift u zm (((k * π : ℝ) : ℂ)) (hk.symm.trans hxm.symm)
  have hA' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → (v z).im = 0 := by
    intro z hz hre
    obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonneg hz hre
    refine (TorusDisk.apply_circlePt_eq ⟨fun w => (v w).im, by fun_prop⟩ (c := 1)
      (t₀ := -(π / 2)) (t₁ := π / 2) (fun s hs => ?_) ht
      ⟨le_rfl, by linarith [Real.pi_pos]⟩).trans (by simp [← hzm, hv0])
    obtain ⟨r, hr⟩ := hA (circlePt s) (norm_circlePt s)
      (by rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc hs)
    exact (congrArg Prod.snd (hr.trans (hv _).symm)).symm
  have hB' : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      (v z).im = lensHeight (v z).re := by
    intro z hz hre
    obtain ⟨t, ht, rfl⟩ := exists_circlePt_of_re_nonpos hz hre
    have h := TorusDisk.apply_circlePt_eq
      ⟨fun w => (v w).im - lensHeight (v w).re, (continuous_im.comp v.continuous).sub
        (contDiff_lensHeight.continuous.comp (continuous_re.comp v.continuous))⟩ (c := 1)
      (t₀ := π / 2) (t₁ := 3 * π / 2) (fun s hs => ?_) ht
      (t' := 3 * π / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩
    · rw [TorusDisk.circlePt_three_pi_div_two] at h
      simp [← hzm, hv0, lensHeight_eq_zero_iff.2 (Real.sin_int_mul_pi k)] at h
      linarith
    · obtain ⟨r, hr⟩ := hB (circlePt s) (norm_circlePt s)
        (by rw [re_circlePt]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2]))
      rw [← hv] at hr
      obtain rfl : r = Circle.exp (v (circlePt s)).re := congrArg Prod.fst hr
      have h2 := congrArg Prod.snd hr
      rw [handleUpper, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h2
      show Circle.exp ((v (circlePt s)).im - lensHeight (v (circlePt s)).re) = 1
      rw [Circle.exp_sub]
      exact div_eq_one.2 h2.symm
  set F := diskExtension v with hF
  have hFv : ∀ z (h : z ∈ closedBall (0 : ℂ) 1), F z = v ⟨z, h⟩ := fun z h =>
    PlaneModel.diskExtension_of_mem v h
  have hloop : IsLensLoop F :=
    { continuousOn := PlaneModel.continuousOn_diskExtension v
      differentiableOn := fun z hz =>
        (differentiableAt_lift hv hz (hol z hz)).differentiableWithinAt
      im_eq_zero := fun z hz hre => by rw [hFv z (by simp [hz])]; exact hA' ⟨z, _⟩ hz hre
      im_eq_height := fun z hz hre => by rw [hFv z (by simp [hz])]; exact hB' ⟨z, _⟩ hz hre }
  have hFm : F (-I) = ((k * π : ℝ) : ℂ) := by
    rw [hFv (-I) (by simp), show (⟨-I, _⟩ : closedBall (0 : ℂ) 1) = zm from Subtype.ext hm.symm,
      hv0]
  have hFp : F I = v zp := by
    rw [hFv I (by simp), show (⟨I, _⟩ : closedBall (0 : ℂ) 1) = zp from Subtype.ext hp.symm]
  have hI0 : (F I).im = 0 := hloop.im_eq_zero I (by simp) (by simp)
  obtain ⟨m, hm'⟩ := Real.sin_eq_zero_iff.1 (hloop.sin_corner (z := I) (by simp) (by simp))
  have hFI : F I = ((m * π : ℝ) : ℂ) :=
    Complex.ext (by rw [hm', ofReal_re]) (by rw [hI0, ofReal_im])
  have hcorner := corners_of_lensLoop hloop (k := k) (m := m) (by rw [hFm, ofReal_re])
    (by rw [hFI, ofReal_re])
  have hy : y = proj (((m * π : ℝ) : ℂ)) := by rw [← hyp, ← hv, ← hFI, hFp]
  have hkm : k ≠ m → x = handleTop ∧ y = handleBottom := fun hne => by
    obtain ⟨hev, hm1⟩ := hcorner.resolve_left hne
    have hodd : ¬ Even m := by
      rcases hm1 with rfl | rfl <;> simp [parity_simps, hev]
    rw [hk, hy, proj_int_mul_pi, proj_int_mul_pi, if_pos hev, if_neg hodd]
    exact ⟨rfl, rfl⟩
  refine ⟨fun z => ?_, fun hxy z => ?_, fun hxy => hkm fun he => hxy ?_⟩
  · rw [← hv z]
    refine ⟨(v z).im, abs_le.1 ?_, rfl⟩
    have := abs_im_le_one_of_lensLoop hloop z z.2
    rwa [hFv z z.2] at this
  · have he : k = m := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hkm hne
      exact handleTop_ne_handleBottom (h1.symm.trans (hxy.trans h2))
    have := eqOn_const_of_lensLoop hloop (by rw [hFm, hFI, he]) z z.2
    rw [hFv z z.2] at this
    rw [← hv z, this, hFm, ← hk]
  · rw [hk, hy, he]

end FloerAnalysis.OneHandle
