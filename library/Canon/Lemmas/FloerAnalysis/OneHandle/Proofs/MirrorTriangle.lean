/-
The triangle at the bottom of the torus summand.
-/
import Canon.Lemmas.FloerAnalysis.HS.EdgeGluing
import Canon.Lemmas.FloerAnalysis.OneHandle.Proofs.SummandTriangle
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The triangle at the bottom of the summand

The reflection `w ↦ π - conj w` of the plane keeps the axis, the graph of the height and the
upright line over `π / 2`, and exchanges the origin and `π`.  So it carries the triangle at the
top of the summand, reflected in the disc, to the one triangle between the lower circle, the
meridian and the upper circle with the bottom as third corner (Ozsváth and Szabó, holomorphic
triangles and invariants for smooth four-manifolds, section 4.3).

## Main definitions

* `FloerAnalysis.OneHandle.planeMirror`, `torusMirror`: the reflection of the plane and the torus.

## Main results

* `FloerAnalysis.OneHandle.exists_mirrorTriangle`: the triangle on the torus.
* `FloerAnalysis.OneHandle.exists_bottomTriangle`: the triangle in the band of the model.
-/

open Set Metric Complex Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open scoped Real Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab AngleTorus

/-- The reflection of the plane in the upright line over `π / 2`. -/
def planeMirror (w : ℂ) : ℂ := (π : ℂ) - conj w

/-- The reflection of the torus over that of the plane. -/
def torusMirror : C(AngleTorus, AngleTorus) :=
  ⟨fun q => AngleTorus.mk (Circle.exp π / q.1) q.2,
    AngleTorus.continuous_mk
      (continuous_const.div' AngleTorus.continuous_fst) AngleTorus.continuous_snd⟩

/-- The coordinates of the reflected point. -/
theorem planeMirror_re_im (w : ℂ) : (planeMirror w).re = π - w.re ∧ (planeMirror w).im = w.im := by
  simp [planeMirror]

/-- The reflections lie over one another. -/
theorem proj_planeMirror (w : ℂ) : proj (planeMirror w) = torusMirror (proj w) :=
  Prod.ext ((congrArg Circle.exp (planeMirror_re_im w).1).trans (Circle.exp_sub π w.re))
    (congrArg Circle.exp (planeMirror_re_im w).2)

/-- The reflection of the torus is an involution. -/
theorem torusMirror_torusMirror (q : AngleTorus) : torusMirror (torusMirror q) = q :=
  Prod.ext (div_div_cancel (Circle.exp π) q.1) rfl

/-- The reflection keeps the three circles and the two corners on the meridian, and exchanges the
top and the bottom. -/
theorem torusMirror_circles :
    MapsTo torusMirror (range torusLower) (range torusLower) ∧
      MapsTo torusMirror (range handleUpper) (range handleUpper) ∧
      MapsTo torusMirror (range handleMeridian) (range handleMeridian) ∧
      torusMirror lowerCorner = lowerCorner ∧ torusMirror upperCorner = upperCorner ∧
      torusMirror handleTop = handleBottom ∧ torusMirror handleBottom = handleTop := by
  have h2 : Circle.exp π / Circle.exp (π / 2) = Circle.exp (π / 2) := by
    rw [← Circle.exp_sub]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨Circle.exp π / s, rfl⟩
  · rintro _ ⟨s, rfl⟩
    refine ⟨Circle.exp π / s, Prod.ext rfl ?_⟩
    show Circle.exp (profile ((Circle.exp π / s : Circle) : ℂ).im) =
      Circle.exp (profile (s : ℂ).im)
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_exp, exp_pi_mul_I,
      neg_one_mul, neg_im, conj_im, neg_neg]
  · rintro _ ⟨s, rfl⟩
    exact ⟨s, Prod.ext h2.symm rfl⟩
  · rw [lowerCorner_eq]
    exact Prod.ext h2 rfl
  · rw [upperCorner_eq]
    exact Prod.ext h2 rfl
  · exact Prod.ext (div_one _) rfl
  · exact Prod.ext (div_self' _) rfl

/-- A triangle between the images is carried by the reflection of the torus and of the disc to one
between the images with the last two exchanged. -/
theorem isWhitneyTriangle_mirror {A B G A' B' G' : Set AngleTorus} {p q r : AngleTorus}
    (hA : MapsTo torusMirror A A') (hB : MapsTo torusMirror B B') (hG : MapsTo torusMirror G G')
    {u : C(closedBall (0 : ℂ) 1, AngleTorus)} (hu : IsWhitneyTriangle A B G p q r u) :
    IsWhitneyTriangle A' G' B' (torusMirror r) (torusMirror q) (torusMirror p)
      (torusMirror.comp (u.comp conjDisk)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := HS.isWhitneyTriangle_comp_conjDisk hu
  exact ⟨fun z hz => congrArg torusMirror (h1 z hz), fun z hz => congrArg torusMirror (h2 z hz),
    fun z hz => congrArg torusMirror (h3 z hz), fun z hz h => hA (h4 z hz h),
    fun z hz h h' => hG (h5 z hz h h'), fun z hz h h' => hB (h6 z hz h h')⟩

/-- A reflected holomorphic map of the disc is holomorphic. -/
theorem differentiableAt_planeMirror {v : C(closedBall (0 : ℂ) 1, ℂ)} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hv : DifferentiableAt ℂ (diskExtension v) (conj z)) :
    DifferentiableAt ℂ (diskExtension
      ⟨fun z => planeMirror (v (conjDisk z)), (continuous_const.sub
        (continuous_conj.comp (v.continuous.comp conjDisk.continuous)))⟩) z := by
  have h := hv.conj_conj
  rw [Complex.conj_conj] at h
  refine (h.const_sub (π : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [diskExtension, dif_pos (ball_subset_closedBall hw), Function.comp_apply, Function.comp_apply,
    diskExtension, dif_pos (by simpa using (mem_ball_zero_iff.1 hw).le)]
  rfl

/-- **The triangle at the bottom on the torus.**  Exactly one holomorphic triangle between the
lower circle, the meridian and the upper circle has the bottom as third corner. -/
theorem exists_mirrorTriangle : ∃ g : C(closedBall (0 : ℂ) 1, ℂ),
    (∀ z, (g z).re ∈ Icc 0 π ∧ (g z).im ∈ Icc 0 1) ∧
    (∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (diskExtension g) z) ∧
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (0 ≤ (z : ℂ).re → (g z).im = 0) ∧
      ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → (g z).re = π / 2) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → (g z).im = lensHeight (g z).re)) ∧
    (g (circlePt (π / 2))).re = π ∧
    IsWhitneyTriangle (range torusLower) (range handleMeridian) (range handleUpper) lowerCorner
      upperCorner handleBottom ⟨fun z => proj (g z), continuous_proj.comp g.continuous⟩ ∧
    ∀ u : C(closedBall (0 : ℂ) 1, AngleTorus),
      IsWhitneyTriangle (range torusLower) (range handleMeridian) (range handleUpper) lowerCorner
        upperCorner handleBottom u →
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension u) z) →
      ∀ z, u z = proj (g z) := by
  obtain ⟨g, hg, hgd, hgs, hgw, huniq⟩ := exists_handleTriangle
  obtain ⟨mA, mB, mG, mp, mq, mt, mb⟩ := torusMirror_circles
  have hconj : ∀ z ∈ ball (0 : ℂ) 1, conj z ∈ ball (0 : ℂ) 1 := fun z hz => by simpa using hz
  set g' : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => planeMirror (g (conjDisk z)),
    continuous_const.sub (continuous_conj.comp (g.continuous.comp conjDisk.continuous))⟩
  have hval : ∀ z, (g' z).re = π - (g (conjDisk z)).re ∧ (g' z).im = (g (conjDisk z)).im :=
    fun z => planeMirror_re_im _
  have hlens : ∀ x : ℝ, lensHeight (π - x) = lensHeight x := fun x => by
    rw [lensHeight, lensHeight, Real.sin_pi_sub]
  refine ⟨g', fun z => ?_, fun z hz => differentiableAt_planeMirror hz (hgd _ (hconj z hz)),
    fun z hz => ?_, ?_, ?_, fun u hu hol z => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg (conjDisk z)
    rw [(hval z).1, (hval z).2]
    exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩, h3,
      h4.trans (abs_le.1 (abs_lensHeight_le_one _)).2⟩
  · obtain ⟨s1, s2, s3⟩ := hgs (conjDisk z) (by simpa [coe_conjDisk] using hz)
    rw [(hval z).1, (hval z).2, hlens]
    refine ⟨fun h => s1 (by simpa [coe_conjDisk] using h), fun h h' => ?_,
      fun h h' => s2 (by simpa [coe_conjDisk] using h) (by simpa [coe_conjDisk] using h')⟩
    rw [s3 (by simpa [coe_conjDisk] using h) (by simpa [coe_conjDisk] using h')]
    ring
  · rw [(hval _).1, eq_zero_of_mem_handleWedge (hg _) (hgw.1 (conjDisk (circlePt (π / 2)))
      (by rw [coe_conjDisk, coe_circlePt_pi_div_two, conj_I]))]
    simp
  · have h := isWhitneyTriangle_mirror mA mB mG hgw
    rw [mp, mq, mt] at h
    convert h using 1
    ext1 z
    exact proj_planeMirror _
  · have hu' := isWhitneyTriangle_mirror mA mG mB hu
    rw [mb, mq, mp] at hu'
    obtain ⟨v, -, hv⟩ := TorusDisk.exists_lift u (circlePt 0)
      ((((u (circlePt 0)).1 : ℂ).arg : ℂ) + (((u (circlePt 0)).2 : ℂ).arg : ℂ) * I)
      (by rw [proj_ofReal_add, Circle.exp_arg, Circle.exp_arg]; rfl)
    have hol' : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (diskExtension (torusMirror.comp (u.comp conjDisk))) z := fun z hz => by
      rw [funext (TorusDisk.diskExtension_eq_proj (v := ⟨fun z => planeMirror (v (conjDisk z)),
        continuous_const.sub (continuous_conj.comp (v.continuous.comp conjDisk.continuous))⟩)
        fun z => (proj_planeMirror _).trans (congrArg torusMirror (hv _)))]
      exact (mdifferentiableAt_proj _).comp z (mdifferentiableAt_iff_differentiableAt.2
        (differentiableAt_planeMirror hz (differentiableAt_lift hv (hconj z hz)
          (hol _ (hconj z hz)))))
    have h := congrArg torusMirror (huniq _ hu' hol' (conjDisk z))
    rw [← proj_planeMirror, show (torusMirror.comp (u.comp conjDisk)) (conjDisk z) =
      torusMirror (u z) from congrArg (fun y => torusMirror (u y))
        (Subtype.ext (Complex.conj_conj _)), torusMirror_torusMirror] at h
    exact h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1) (hc : (c.coord 0).target = ball 0 4)

include hc

/-- **The triangle at the bottom of the summand**: in the band of the model exactly one holomorphic
triangle between the lower circle, the meridian and the upper circle has the bottom as third
corner, and it turns as a straight one. -/
theorem exists_bottomTriangle :
    ∃ (e₀ : C(closedBall (0 : ℂ) 1, ModelSurface c)) (φ : OpenPartialHomeomorph (ModelSurface c) ℂ),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (ModelSurface c) ∧
      IsWhitneyTriangle (range (newMap c ∘ torusLower)) (range (newMap c ∘ handleMeridian))
        (range (newMap c ∘ handleUpper)) (newMap c lowerCorner) (newMap c upperCorner)
        (summandBottom c) e₀ ∧
      (∀ z, e₀ z ∈ summandCore c) ∧
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e₀) z) ∧
      IsStraightTriangle e₀ φ (newMap c ∘ torusLower) (newMap c ∘ handleMeridian)
        (newMap c ∘ handleUpper) ∧
      ∀ f : C(closedBall (0 : ℂ) 1, ModelSurface c), (∀ z, f z ∈ torusBand c) →
        IsWhitneyTriangle (range (newMap c ∘ torusLower)) (range (newMap c ∘ handleMeridian))
          (range (newMap c ∘ handleUpper)) (newMap c lowerCorner) (newMap c upperCorner)
          (summandBottom c) f →
        (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) → f = e₀ := by
  obtain ⟨g, hg, hgd, hgs, hI, hgw, huniq⟩ := exists_mirrorTriangle
  have hA₀ := fun t => notMem_torusCoord_source_of_mem_core (torusLower_mem_core t)
  have hU₀ := fun t => notMem_torusCoord_source_of_mem_core (handleUpper_mem_core t)
  have hcore : ∀ z, proj (g z) ∈ handleCore := fun z =>
    ⟨(g z).im, ⟨by linarith [(hg z).2.1], (hg z).2.2⟩, rfl⟩
  have hsrc : ∀ z, proj (g z) ∈ (AngleTorus.chart lowerCorner).source := fun z =>
    proj_mem_chart_lowerCorner (hg z).1 (hg z).2
  obtain ⟨e₀, he₀, hmem, hol, hw, hu⟩ :=
    exists_bandTriangle c hc hA₀ handleMeridian_notMem hU₀ hcore hgd hgw huniq
  refine ⟨e₀, _, modelChart_mem_maximalAtlas c lowerCorner, hw, hmem, hol,
    isStraightTriangle_band c hc hA₀ handleMeridian_notMem hU₀ he₀ hcore hsrc
      (vA := fun _ => 1) (vB := fun _ => I)
      (vG := fun w => 1 + ((deriv lensHeight w.re : ℝ) : ℂ) * I) (mx := 0) (my := 1) (mv := 1)
      continuous_const continuous_const continuous_upperVelocity (fun _ => one_mem_slitPlane)
      (fun _ => Or.inr (by simp)) (fun _ => Or.inl (by simp))
      (fun z hz h => ⟨_, (proj_eq_circle _).1 ((hgs z hz).1 h),
        (chartVelocity_circles (hsrc z)).1 ((hgs z hz).1 h)⟩)
      (fun z hz h h' => ⟨_, (proj_eq_circle _).2.2 ((hgs z hz).2.1 h h'),
        (chartVelocity_circles (hsrc z)).2.2 ((hgs z hz).2.1 h h')⟩)
      (fun z hz h h' => ⟨_, (proj_eq_circle _).2.1 ((hgs z hz).2.2 h h'),
        (chartVelocity_circles (hsrc z)).2.1 ((hgs z hz).2.2 h h')⟩) ?_ ?_ ?_ rfl, hu⟩
  · simp only [arg_one, arg_I, Int.cast_zero, zero_mul, add_zero, sub_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · -- the angle at the upper corner
    have h : (g (circlePt π)).re = π / 2 := (hgs _ (norm_circlePt π)).2.1
      (by rw [re_circlePt, Real.cos_pi]; norm_num)
      (by rw [coe_circlePt, Complex.exp_ofReal_mul_I_im, Real.sin_pi])
    simp only [h, deriv_lensHeight_pi_div_two, ofReal_zero, zero_mul, add_zero, arg_one, arg_I,
      Int.cast_one, one_mul]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · -- the angle at the bottom
    have h1 : deriv lensHeight π = -1 := by simpa using deriv_lensHeight_int_mul_pi 1
    simp only [hI, h1, arg_one, sub_zero, Int.cast_one, one_mul]
    have h2 : ((1 : ℂ) + ((-1 : ℝ) : ℂ) * I).im < 0 := by simp
    exact ⟨by linarith [neg_pi_lt_arg ((1 : ℂ) + ((-1 : ℝ) : ℂ) * I)],
      by linarith [arg_neg_iff.2 h2]⟩

end FloerAnalysis.OneHandle
