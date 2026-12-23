/-
The half twist of two basepoints of the Riemann sphere, and a diagram that it changes.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.HalfPlaneCovering
import Canon.Lemmas.Surface.PlanarMatching.HalfTurns

/-!
# The half twist on the Riemann sphere

The biholomorphisms of the Riemann sphere that fix `∞` are affine, so only the identity also keeps
the set `{0, 1, 5}`.  A half twist is a diffeomorphism that keeps these points, exchanging `0` and
`1`: the half turn about `1 / 2` near the two points and the identity far from them.  It carries
the nested circles of radii `1 / 4` and `3` about `0` to two circles that do not go round `0`
both.

## Main definitions and results

* `FloerAnalysis.SphereHalfTwist.exists_affine`: biholomorphisms of the sphere that fix `∞`.
* `FloerAnalysis.SphereHalfTwist.eq_self_of_threePoints`: the identity is the only one that keeps
  the three basepoints.
* `FloerAnalysis.SphereHalfTwist.halfTwist`: the half twist.
* `FloerAnalysis.SphereHalfTwist.nestedDiagram`, `twistedDiagram`: a diagram with three basepoints
  and its image.
-/

open Set Metric Topology Filter
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.SphereHalfTwist

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

open PlaneCircles SphereDiagrams PlanarMatching

/-- A biholomorphism of the sphere that fixes `∞` is affine. -/
theorem exists_affine (e : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he : e OnePoint.infty = OnePoint.infty) :
    ∃ a b : ℂ, ∀ z : ℂ, e z = ((a * z + b : ℂ) : OnePoint ℂ) := by
  have hinj : Function.Injective e := e.injective
  have hne : ∀ z : ℂ, e z ≠ OnePoint.infty := fun z h => OnePoint.coe_ne_infty z (hinj (h.trans he.symm))
  choose f hf using fun z : ℂ => OnePoint.ne_infty_iff_exists.1 (hne z)
  have hfe : ∀ z, f z = chartZero (e z) := fun z => by rw [← hf z, chartZero_coe]
  have hd : Differentiable ℂ f := fun z => by
    have h : DifferentiableWithinAt ℂ (fun w => chartAt ℂ (e z) (e (chartZero.symm w)))
        (range 𝓘(ℂ)) (chartZero (z : OnePoint ℂ)) :=
      ((mdifferentiableAt_iff e (z : OnePoint ℂ)).1 (e.contMDiff.mdifferentiable (by simp) z)).2
    rw [show chartAt ℂ (e z) = chartZero by rw [← hf z]; rfl, chartZero_coe,
      modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at h
    exact h.congr_of_eventuallyEq (.of_forall fun w =>
      (hfe w).trans (congrArg (fun x => chartZero (e x)) (chartZero_symm_apply w).symm))
  obtain ⟨a, ha⟩ := StatementNotions.OpenModuli.exists_affine_of_injective hd fun z w h =>
    OnePoint.coe_injective (hinj ((hf z).symm.trans ((congrArg _ h).trans (hf w))))
  exact ⟨a, f 0, fun z => by rw [← hf z, ha z]⟩

/-- The identity is the only biholomorphism of the sphere that keeps `∞` and the set of the three
basepoints `0`, `1` and `5`. -/
theorem eq_self_of_threePoints (e : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (hw : e '' range (fun m => (threePoints m : OnePoint ℂ)) =
      range fun m => (threePoints m : OnePoint ℂ))
    (hz : e '' {OnePoint.infty} = {OnePoint.infty}) (x : OnePoint ℂ) : e x = x := by
  have he : e OnePoint.infty = OnePoint.infty := by simpa using hz
  obtain ⟨a, b, hab⟩ := exists_affine e he
  have ha : a ≠ 0 := by
    rintro rfl
    have h01 : e ((0 : ℂ) : OnePoint ℂ) = e ((1 : ℂ) : OnePoint ℂ) := by rw [hab, hab]; simp
    exact zero_ne_one (OnePoint.coe_injective (e.toEquiv.injective h01))
  have key : ∀ m, a * threePoints m + b = 0 ∨ a * threePoints m + b = 1 ∨
      a * threePoints m + b = 5 := fun m => by
    have hm : e (threePoints m) ∈ range fun m => (threePoints m : OnePoint ℂ) :=
      hw ▸ mem_image_of_mem e (mem_range_self m)
    obtain ⟨k, hk⟩ := hm
    have hk' := OnePoint.coe_injective (hk.trans (hab _))
    rw [← hk']
    fin_cases k <;> simp [threePoints]
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  simp only [threePoints, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, zero_add, mul_one] at h0 h1 h2
  have hid : a = 1 ∧ b = 0 := by
    rcases h0 with rfl | rfl | rfl
    · rcases h1 with h1 | h1 | h1
      · exact absurd (by simpa using h1) ha
      · exact ⟨by simpa using h1, rfl⟩
      · obtain rfl : a = 5 := by simpa using h1
        norm_num at h2
    · rcases h1 with h1 | h1 | h1
      · obtain rfl : a = -1 := by linear_combination h1
        norm_num at h2
      · exact absurd (by linear_combination h1) ha
      · obtain rfl : a = 4 := by linear_combination h1
        norm_num at h2
    · rcases h1 with h1 | h1 | h1
      · obtain rfl : a = -5 := by linear_combination h1
        norm_num at h2
      · obtain rfl : a = -4 := by linear_combination h1
        norm_num at h2
      · exact absurd (by linear_combination h1) ha
  induction x using OnePoint.rec with
  | infty => exact he
  | coe z => rw [hab, hid.1, hid.2, one_mul, add_zero]

/-- A smooth family of maps of the plane that fix the points outside a disc extends smoothly to
the sphere. -/
theorem contMDiff_map {f : ℝ → ℂ → ℂ} (hf : ContDiff ℝ ∞ fun p : ℝ × ℂ => f p.1 p.2) {R : ℝ}
    (hR : ∀ t z, R ≤ ‖z‖ → f t z = z) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × OnePoint ℂ => OnePoint.map (f p.1) p.2 := by
  rintro ⟨t, x⟩
  induction x using OnePoint.rec with
  | infty =>
    have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 R)ᶜ :=
      ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hmem : (OnePoint.infty : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' closedBall 0 R :=
      fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h
    filter_upwards [(hopen.preimage continuous_snd).mem_nhds hmem] with p hp
    obtain ⟨s, y⟩ := p
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg _ (hR s z (le_of_not_ge fun h => hp ⟨z, by simpa using h, rfl⟩))
  | coe z =>
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ chartZero (z : OnePoint ℂ) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := (z : OnePoint ℂ))).contMDiffAt
        (chart_source_mem_nhds ℂ _)
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : ℝ × OnePoint ℂ => ((f p.1 (chartZero p.2) : ℂ) : OnePoint ℂ)) (t, z) :=
      contMDiff_coe.contMDiffAt.comp (t, (z : OnePoint ℂ)) (hf.contMDiff.contMDiffAt.comp _
        (contMDiffAt_fst.prodMk_space (h1.comp (t, (z : OnePoint ℂ)) contMDiffAt_snd)))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(OnePoint.isOpen_range_coe.preimage continuous_snd).mem_nhds
      (mem_range_self z)] with p hp
    obtain ⟨s, y⟩ := p
    obtain ⟨w, rfl⟩ := hp
    exact congrArg (fun v => ((f s v : ℂ) : OnePoint ℂ)) (chartZero_coe w).symm

/-- The profile of the half twist, a function of the squared distance from `1 / 2`: one up to `1`
and zero from `2` on. -/
def profile (u : ℝ) : ℝ := Real.smoothTransition (2 - u)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The rotation of the plane about `1 / 2` by `t` turns times the profile. -/
abbrev planeTurn (t : ℝ) : ℂ ≃ₜ ℂ := Rotation.rotation (1 / 2) profile contDiff_profile t

/-- The points at distance at least `2` from `0` do not move. -/
theorem profile_of_far {z : ℂ} (hz : 2 ≤ ‖z‖) : profile (Complex.normSq (z - 1 / 2)) = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h := norm_sub_norm_le z (1 / 2)
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

/-- The rotations fix the points at distance at least `2` from `0`. -/
theorem planeTurn_of_far (t : ℝ) {z : ℂ} (hz : 2 ≤ ‖z‖) : planeTurn t z = z :=
  Rotation.rotation_apply_eq_self _ (.inr (profile_of_far hz))

/-- At distance at most `1` from `1 / 2` the rotation by half a turn is the half turn. -/
theorem planeTurn_of_near {z : ℂ} (hz : ‖z - 1 / 2‖ ≤ 1) : planeTurn (1 / 2) z = 1 - z := by
  show (1 / 2 : ℂ) + (z - 1 / 2) * Rotation.phase profile (1 / 2) (z - 1 / 2) = 1 - z
  have h : profile (Complex.normSq (z - 1 / 2)) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (z - 1 / 2)]
  rw [Rotation.phase, h, show 2 * Real.pi * (1 / 2) * 1 = Real.pi by ring, Complex.exp_pi_mul_I]
  ring

/-- The rotations of the sphere that extend those of the plane. -/
def sphereTurn (t : ℝ) : OnePoint ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ where
  toFun := OnePoint.map (planeTurn t)
  invFun := OnePoint.map (planeTurn t).symm
  left_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg _ ((planeTurn t).symm_apply_apply z)
  right_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg _ ((planeTurn t).apply_symm_apply z)
  contMDiff_toFun := (contMDiff_map (f := fun t => planeTurn t) (Rotation.contDiff_rotation _)
    fun t _ hz => planeTurn_of_far t hz).comp
      (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_map (f := fun t => (planeTurn t).symm)
    (Rotation.contDiff_rotation_symm _) fun t z hz => (planeTurn t).symm_apply_eq.2
      (planeTurn_of_far t hz).symm).comp
        (contMDiff_const.prodMk contMDiff_id)

/-- The rotations of the sphere form a smooth family. -/
theorem contMDiff_sphereTurn : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
    fun p : ℝ × OnePoint ℂ => sphereTurn p.1 p.2 :=
  contMDiff_map (f := fun t => planeTurn t) (Rotation.contDiff_rotation _)
    fun t _ hz => planeTurn_of_far t hz

/-- The family starts at the identity. -/
theorem sphereTurn_zero (x : OnePoint ℂ) : sphereTurn 0 x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    show (1 / 2 : ℂ) + (z - 1 / 2) * Rotation.phase profile 0 (z - 1 / 2) = z
    simp [Rotation.phase]

/-- The half twist of the sphere exchanging `0` and `1`. -/
def halfTwist : OnePoint ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ := sphereTurn (1 / 2)

/-- The half twist fixes `∞`. -/
theorem halfTwist_infty : halfTwist OnePoint.infty = OnePoint.infty := rfl

/-- At distance at least `2` from `0` the half twist is the identity. -/
theorem halfTwist_of_far {z : ℂ} (hz : 2 ≤ ‖z‖) : halfTwist (z : OnePoint ℂ) = z :=
  congrArg _ (planeTurn_of_far _ hz)

/-- At distance at most `1` from `1 / 2` the half twist is the half turn. -/
theorem halfTwist_of_near {z : ℂ} (hz : ‖z - 1 / 2‖ ≤ 1) :
    halfTwist (z : OnePoint ℂ) = ((1 - z : ℂ) : OnePoint ℂ) :=
  congrArg _ (planeTurn_of_near hz)

/-- The half twist turns the round circles near `0` and `1`. -/
theorem range_halfTwist_comp_of_near {c : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖c - 1 / 2‖ + r ≤ 1) :
    range (halfTwist ∘ planeCircle c r) = range (planeCircle (1 - c) r) := by
  have hnear : ∀ u : Circle, halfTwist (planeCircle c r u) = planeCircle (1 - c) r (-u) :=
    fun u => by
      refine (halfTwist_of_near ?_).trans (congrArg ((↑) : ℂ → OnePoint ℂ) ?_)
      · have h' := norm_add_le (c - 1 / 2) (r * u)
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h'
        rw [show c + r * u - 1 / 2 = c - 1 / 2 + r * u by ring]
        exact h'.trans h
      · rw [Circle.coe_neg]
        ring
  rw [show halfTwist ∘ planeCircle c r = planeCircle (1 - c) r ∘ Neg.neg from funext hnear]
  exact neg_surjective.range_comp _

/-- The half twist fixes the round circles about `0` of radius at least `2`. -/
theorem halfTwist_comp_of_far {r : ℝ} (hr : 2 ≤ r) :
    halfTwist ∘ planeCircle 0 r = planeCircle 0 r :=
  funext fun u => halfTwist_of_far (by
    rw [zero_add, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    exact hr.trans (le_abs_self r))

/-- Genus zero, three basepoints: lower circles of radii `1 / 4` and `3` about `0`, upper circles
of radius `1 / 8` about `0` and `1`. -/
abbrev nestedDiagram : PointedDiagram where
  genus := 0
  k := 3
  d := 2
  d_add_one := rfl
  d_pos := Nat.two_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  lower := ![planeCircle 0 (1 / 4), planeCircle 0 3]
  upper := ![planeCircle 0 (1 / 8), planeCircle 1 (1 / 8)]
  w m := (threePoints m : OnePoint ℂ)
  lower_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  upper_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  lower_disjoint := pairwise_disjoint_pair (by norm_num) (by norm_num) fun z a b => by
    simp only [sub_zero] at a b
    linarith
  upper_disjoint := pairwise_disjoint_pair (by norm_num) (by norm_num) fun z a b => by
    have := norm_sub_le z (z - 1)
    simp only [sub_zero, sub_sub_cancel, norm_one] at this a
    linarith
  transverse i j := by
    fin_cases i <;> fin_cases j <;>
      exact velocity_independent (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  w_injective := injective_threePoints
  w_notMem := threePoints_notMem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun m => by fin_cases m <;> norm_num [threePoints]
  lower_component := existsUnique_component_concentric (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  upper_component := existsUnique_component_discs (by norm_num) (by norm_num)

/-- The rotations keep the distance from `1 / 2`. -/
theorem norm_planeTurn_sub (t : ℝ) (z : ℂ) : ‖planeTurn t z - 1 / 2‖ = ‖z - 1 / 2‖ := by
  show ‖(1 / 2 : ℂ) + (z - 1 / 2) * Rotation.phase profile t (z - 1 / 2) - 1 / 2‖ = _
  rw [add_sub_cancel_left, norm_mul, Rotation.phase, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A disc of radius at least `3` about `0` without a closed disc of radius at most `1 / 4` about
`1` is connected, as the half twist carries it to an annulus. -/
theorem isPreconnected_disc_diff {r R : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) (hR : 3 ≤ R) :
    IsPreconnected {z : ℂ | r < ‖z - 1‖ ∧ ‖z‖ < R} := by
  have h : {z : ℂ | r < ‖z - 1‖ ∧ ‖z‖ < R} =
      (planeTurn (1 / 2)).symm '' {z : ℂ | ‖z‖ ∈ Ioo r R} := by
    rw [(planeTurn (1 / 2)).image_symm]
    ext z
    have hn := norm_planeTurn_sub (1 / 2) z
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    show r < ‖z - 1‖ ∧ ‖z‖ < R ↔ r < ‖planeTurn (1 / 2) z‖ ∧ ‖planeTurn (1 / 2) z‖ < R
    rcases le_or_gt ‖z - 1 / 2‖ 1 with h | h
    · rw [planeTurn_of_near h, norm_sub_rev z 1]
      refine and_congr_right fun _ => iff_of_true ?_ ?_
      · linarith [norm_sub_norm_le z (1 / 2)]
      · have := norm_add_le (1 / 2 : ℂ) (1 / 2 - z)
        rw [norm_sub_rev _ z, show (1 / 2 : ℂ) + (1 / 2 - z) = 1 - z by ring] at this
        linarith
    · set w := planeTurn (1 / 2) z
      have h3 := norm_sub_le (z - 1) (-(1 / 2))
      have h4 := norm_sub_le w (1 / 2)
      have h5 := norm_sub_norm_le w (1 / 2)
      have h6 := norm_sub_le z (1 / 2)
      rw [norm_neg, show z - 1 - -(1 / 2) = z - 1 / 2 by ring] at h3
      refine and_congr (iff_of_true (by linarith) (by linarith)) ?_
      by_cases hz : 2 ≤ ‖z‖
      · rw [show w = z from planeTurn_of_far _ hz]
      · exact iff_of_true (by linarith) (by linarith)
  rw [h]
  exact (Manifold3.SphereSlide.isPreconnected_norm_mem isPreconnected_Ioo fun t ht =>
    hr.trans ht.1.le).image _ (planeTurn _).symm.continuous.continuousOn

/-- A small circle about `1` and a large one about `0` separate `0`, `1` and `5`. -/
theorem existsUnique_component_shifted {r R : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) (hR : 3 ≤ R)
    (h5 : R < 5) :
    ∀ x ∉ ⋃ i : Fin 2, range (![planeCircle 1 r, planeCircle 0 R] i),
      ∃! m, (threePoints m : OnePoint ℂ) ∈ connectedComponentIn
        (⋃ i : Fin 2, range (![planeCircle 1 r, planeCircle 0 R] i))ᶜ x := by
  have hR0 : 0 < R := three_pos.trans_le hR
  refine existsUnique_component (n := 2) (w := threePoints)
    ![{z | r < ‖z - 1‖ ∧ ‖z‖ < R}, {z | ‖z - 1‖ < r}, {z | R < ‖z‖}] (R := R) ?_ ?_ ?_ ?_
    ?_ (infty_notMem_iUnion_pair _ _ _ _) ?_
  · intro i
    fin_cases i
    · exact (isOpen_lt continuous_const (continuous_norm.comp (continuous_sub_right 1))).inter
        (isOpen_lt continuous_norm continuous_const)
    · exact isOpen_lt (continuous_norm.comp (continuous_sub_right 1)) continuous_const
    · exact isOpen_lt continuous_const continuous_norm
  · intro i
    fin_cases i
    · exact isPreconnected_disc_diff hr.le hr' hR
    · simpa [ball, dist_eq_norm] using (convex_ball (1 : ℂ) r).isPreconnected
    · simpa using isPreconnected_outside 0 hR0.le
  · have h1 : ∀ z : ℂ, ‖z - 1‖ < r → ‖z‖ < R := fun z hz => by
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      linarith
    have d01 : Disjoint {z : ℂ | r < ‖z - 1‖ ∧ ‖z‖ < R} {z : ℂ | ‖z - 1‖ < r} :=
      disjoint_left.2 fun z a b => lt_asymm a.1 b
    have d02 : Disjoint {z : ℂ | r < ‖z - 1‖ ∧ ‖z‖ < R} {z : ℂ | R < ‖z‖} :=
      disjoint_left.2 fun z a b => lt_asymm a.2 b
    have d12 : Disjoint {z : ℂ | ‖z - 1‖ < r} {z : ℂ | R < ‖z‖} :=
      disjoint_left.2 fun z a b => lt_asymm (h1 z a) b
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact d01 | exact d02 | exact d12
      | exact d01.symm | exact d02.symm | exact d12.symm
  · exact fun z hz => hz
  · intro z
    rw [coe_mem_iUnion_pair hr hR0]
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    simp only [sub_zero, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mem_ofPred_eq, not_lt, not_and]
    constructor
    · rintro (e | e)
      · exact ⟨fun a => absurd e a.ne', e.ge, by linarith⟩
      · exact ⟨fun _ => e.ge, by linarith, e.le⟩
    · rintro ⟨a, b, c⟩
      rcases b.eq_or_lt with e | e
      · exact Or.inl e.symm
      · exact Or.inr (le_antisymm c (a e))
  · intro i
    fin_cases i <;> simp [threePoints]
    exacts [⟨by linarith, hR0⟩, hr, h5]

/-- Genus zero, three basepoints: lower circles of radius `1 / 4` about `1` and of radius `3` about
`0`, and the upper circles of `nestedDiagram`. -/
abbrev twistedDiagram : PointedDiagram where
  genus := 0
  k := 3
  d := 2
  d_add_one := rfl
  d_pos := Nat.two_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  lower := ![planeCircle 1 (1 / 4), planeCircle 0 3]
  upper := ![planeCircle 0 (1 / 8), planeCircle 1 (1 / 8)]
  w m := (threePoints m : OnePoint ℂ)
  lower_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  upper_isSmoothEmbedding := isSmoothEmbedding_pair (by norm_num) (by norm_num)
  lower_disjoint := pairwise_disjoint_pair (by norm_num) (by norm_num) fun z a b => by
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    simp only [sub_zero] at b
    linarith
  upper_disjoint := nestedDiagram.upper_disjoint
  transverse i j := by
    fin_cases i <;> fin_cases j <;>
      exact velocity_independent (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  w_injective := injective_threePoints
  w_notMem := threePoints_notMem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun m => by fin_cases m <;> norm_num [threePoints]
  lower_component := existsUnique_component_shifted (by norm_num) le_rfl le_rfl (by norm_num)
  upper_component := nestedDiagram.upper_component

/-- The half twist carries the lower circles of `nestedDiagram` to those of `twistedDiagram`. -/
theorem range_halfTwist_lower (i : Fin 2) :
    range (halfTwist ∘ nestedDiagram.lower i) = range (twistedDiagram.lower i) := by
  fin_cases i
  · exact (range_halfTwist_comp_of_near (by norm_num) (by norm_num)).trans (by rw [sub_zero]; rfl)
  · exact congrArg range (halfTwist_comp_of_far (by norm_num))

/-- The half twist exchanges the two upper circles. -/
theorem range_halfTwist_upper (i : Fin 2) :
    range (halfTwist ∘ nestedDiagram.upper i) = range (nestedDiagram.upper (Equiv.swap 0 1 i)) := by
  fin_cases i
  · exact (range_halfTwist_comp_of_near (by norm_num) (by norm_num)).trans (by rw [sub_zero]; rfl)
  · exact (range_halfTwist_comp_of_near (by norm_num) (by norm_num)).trans (by rw [sub_self]; rfl)

/-- The half twist exchanges the basepoints `0` and `1` and fixes `5`. -/
theorem halfTwist_threePoints (m : Fin 3) :
    halfTwist (threePoints m) = (threePoints (Equiv.swap 0 1 m) : OnePoint ℂ) := by
  fin_cases m
  · exact (halfTwist_of_near (z := 0) (by norm_num)).trans (congrArg _ (by simp [threePoints]))
  · exact (halfTwist_of_near (z := 1) (by norm_num)).trans (congrArg _ (by simp [threePoints]))
  · exact halfTwist_of_far (z := 5) (by norm_num)

end FloerAnalysis.SphereHalfTwist

end
