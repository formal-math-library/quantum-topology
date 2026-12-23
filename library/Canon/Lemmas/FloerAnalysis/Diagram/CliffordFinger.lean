/-
A finger of a circle of the Clifford torus, with the twist of the three-sphere that makes it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCross
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSymmetries
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Manifold.Orientation.Sphere
import Mathlib.Tactic

/-!
# A finger move on the Clifford torus

On the torus of two angles `(x, y)` the longitude `x = π` is moved to the graph `x = π + cos y`.
It crosses the longitude twice and cuts two bigons off with it, neither of which holds the point
`(0, -π / 2)`; it crosses the meridian `y = π` once.  The twist of the three-sphere that turns
the first pair of coordinates by an angle which depends on the third one keeps the two solid
tori and the orientation and carries the longitude to the graph.  Exchanging the angles gives the
same move of the meridian.

## Main definitions and results

* `FloerAnalysis.CliffordFinger.finger`, `FloerAnalysis.CliffordFinger.finger'`: the moved
  longitude and the moved meridian.
* `FloerAnalysis.CliffordFinger.sphereTwist`, `FloerAnalysis.CliffordFinger.sphereTwist'`: the
  twists of the three-sphere.
* `FloerAnalysis.CliffordFinger.isAdmissibleDiagram_finger`: the longitude and its finger, in
  either order, are admissible for the point.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter HeegaardFloer AngleTorus TorusSphereMaps

noncomputable section

namespace FloerAnalysis.CliffordFinger

open TorusCircles TorusCross

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-! ### Maps of the torus -/

/-- The exchange of the two angles. -/
def swapFun (q : AngleTorus) : AngleTorus := AngleTorus.mk q.2 q.1

/-- In the charts the exchange of the two angles is `z ↦ i conj z`. -/
theorem isChartLinear_swapFun :
    TorusSymmetries.IsChartLinear swapFun (Complex.I • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
  refine ⟨AngleTorus.continuous_mk AngleTorus.continuous_snd AngleTorus.continuous_fst,
    fun p w hw => ?_⟩
  obtain ⟨h1, h2⟩ := TorusSymmetries.mem_Ioo_of_mem_target hw
  rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
  change ((AngleTorus.angleChart p.2 (p.2 * Circle.exp w.im) : ℝ) : ℂ) +
    ((AngleTorus.angleChart p.1 (p.1 * Circle.exp w.re) : ℝ) : ℂ) * Complex.I = _
  rw [AngleTorus.angleChart_mul_exp _ h1.1 h1.2, AngleTorus.angleChart_mul_exp _ h2.1 h2.2]
  apply Complex.ext <;> simp

/-- The exchange of the two angles, as a diffeomorphism. -/
def swap : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toFun := swapFun
  invFun := swapFun
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := isChartLinear_swapFun.contMDiff
  contMDiff_invFun := isChartLinear_swapFun.contMDiff

/-- The exchange of the angles, on a point. -/
theorem swap_apply (q : AngleTorus) : swap q = AngleTorus.mk q.2 q.1 := rfl

/-- The twist `(u, v) ↦ (u e^{i Re v}, v)` of the torus. -/
def torusTwist : AngleTorus ≃ₜ AngleTorus where
  toFun q := AngleTorus.mk (q.1 * Circle.exp (q.2 : ℂ).re) q.2
  invFun q := AngleTorus.mk (q.1 * (Circle.exp (q.2 : ℂ).re)⁻¹) q.2
  left_inv q := Prod.ext (mul_inv_cancel_right q.1 _) rfl
  right_inv q := Prod.ext (inv_mul_cancel_right q.1 _) rfl
  continuous_toFun := AngleTorus.continuous_mk (AngleTorus.continuous_fst.mul
    (Circle.exp.continuous.comp (Complex.continuous_re.comp
      (continuous_subtype_val.comp AngleTorus.continuous_snd)))) AngleTorus.continuous_snd
  continuous_invFun := AngleTorus.continuous_mk (AngleTorus.continuous_fst.mul
    (Circle.exp.continuous.comp (Complex.continuous_re.comp
      (continuous_subtype_val.comp AngleTorus.continuous_snd))).inv) AngleTorus.continuous_snd

/-- The same twist with the two angles exchanged. -/
def torusTwist' : AngleTorus ≃ₜ AngleTorus :=
  (swap.toHomeomorph.trans torusTwist).trans swap.toHomeomorph

/-- The exchanged twist, on a point. -/
theorem torusTwist'_apply (q : AngleTorus) : torusTwist' q = swap (torusTwist (swap q)) := rfl

/-! ### The finger -/

/-- The function `t cos y + π`, of the point `e^{iy}`. -/
def fingerHeight (t : ℝ) (q : ℂ) : ℝ := π + t * q.re

/-- The function of time and point is smooth. -/
theorem contDiff_fingerHeight : ContDiff ℝ ∞ fun p : ℝ × ℂ => fingerHeight p.1 p.2 :=
  contDiff_const.add (contDiff_fst.mul (Complex.reCLM.contDiff.comp contDiff_snd))

/-- The longitude moved by the share `t` of the whole finger. -/
def fingerAt (t : ℝ) : Fin (1 + 1 - 1) → Circle → AngleTorus := graph (fingerHeight t)

/-- The finger `x = π + cos y`. -/
def finger : Fin (1 + 1 - 1) → Circle → AngleTorus := fingerAt 1

/-- The finger of the meridian, `y = π + cos x`. -/
def finger' : Fin (1 + 1 - 1) → Circle → AngleTorus := fun i => swap ∘ finger i

/-- The basepoint `(0, -π / 2)`, outside the bigons. -/
def point : AngleTorus := AngleTorus.mk 1 (Circle.exp (-(π / 2)))

/-- At time zero the moving circle is the longitude through the angle `π`. -/
theorem fingerAt_zero : fingerAt 0 = upperCircle := by
  funext i u
  simp only [fingerAt, graph, fingerHeight, zero_mul, add_zero]
  rfl

/-- The finger is the twisted longitude. -/
theorem finger_eq (i : Fin (1 + 1 - 1)) : finger i = torusTwist ∘ upperCircle i := by
  funext u
  refine Prod.ext ?_ rfl
  show Circle.exp (fingerHeight 1 u) = Circle.exp π * Circle.exp (u : ℂ).re
  rw [← Circle.exp_add, fingerHeight, one_mul]

/-- The finger of the meridian is the twisted meridian. -/
theorem finger'_eq (i : Fin (1 + 1 - 1)) : finger' i = torusTwist' ∘ lowerCircle i :=
  funext fun u => congrArg swap (congrFun (finger_eq i) u)

/-- The cosine of an angle at distance at most one from `π` is negative. -/
theorem re_exp_lt {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : |r| ≤ 1) :
    (Circle.exp (π + t * r) : ℂ).re < -(1 / 2) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi]
  have h : |t * r| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_one₀ ht.2 (abs_nonneg r) hr
  have h1 : Real.cos 1 ≤ Real.cos (t * r) := by
    rw [← Real.cos_abs (t * r)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) h
  have h2 : (1 / 2 : ℝ) < Real.cos 1 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi zero_le_one (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three])
  linarith

/-- A point of a moving finger has first angle of cosine less than minus one half. -/
theorem re_fst_fingerAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : Fin (1 + 1 - 1)} {q : AngleTorus}
    (hq : q ∈ range (fingerAt t i)) : (q.1 : ℂ).re < -(1 / 2) := by
  obtain ⟨u, rfl⟩ := hq
  exact re_exp_lt ht ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u))

/-- A point of the finger of the meridian has second angle of cosine less than minus one
half. -/
theorem re_snd_finger' {i : Fin (1 + 1 - 1)} {q : AngleTorus} (hq : q ∈ range (finger' i)) :
    (q.2 : ℂ).re < -(1 / 2) := by
  obtain ⟨u, rfl⟩ := hq
  exact re_fst_fingerAt (q := finger i u) ⟨zero_le_one, le_rfl⟩ (mem_range_self u)

/-- The moving finger is a smoothly embedded circle. -/
theorem isSmoothEmbedding_fingerAt (t : ℝ) (i : Fin (1 + 1 - 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fingerAt t i) :=
  isSmoothEmbedding_graph
    (contDiff_fingerHeight.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ fun q : ℂ =>
      fingerHeight t q) i

/-- The finger of the meridian is a smoothly embedded circle. -/
theorem isSmoothEmbedding_finger' (i : Fin (1 + 1 - 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (finger' i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  (isSmoothEmbedding_fingerAt 1 i).diffeomorph_comp swap

/-- The real part of a point of the circle turned by an angle. -/
theorem re_mul_exp (s : Circle) (θ : ℝ) :
    ((s * Circle.exp θ : Circle) : ℂ).re = Real.cos ((s : ℂ).arg + θ) := by
  conv_lhs => rw [← Circle.exp_arg s, ← Circle.exp_add, Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_re _

/-- The velocity of the finger at `e^{iy}` is `-sin y + i`. -/
theorem velocity_finger (i : Fin (1 + 1 - 1)) (s : Circle) :
    velocity (finger i) s = ((-(s : ℂ).im : ℝ) : ℂ) + Complex.I := by
  have h1 : HasDerivAt (fun θ : ℝ => (s : ℂ).arg + θ) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add _
  have e : Real.sin (s : ℂ).arg = (s : ℂ).im := by
    rw [Complex.sin_arg, Circle.norm_coe, div_one]
  have h : HasDerivAt (fun θ : ℝ => ((π + Real.cos ((s : ℂ).arg + θ) : ℝ) : ℂ) +
      (((s : ℂ).arg + θ : ℝ) : ℂ) * Complex.I) (((-(s : ℂ).im : ℝ) : ℂ) + Complex.I) 0 := by
    have h2 := ((h1.cos.const_add π).ofReal_comp).add (h1.ofReal_comp.mul_const Complex.I)
    simpa [e, Pi.add_def] using h2
  refine AngleTorus.deriv_chartAt_of_eq_proj (fun θ => ?_) h
  rw [proj_ofReal_add]
  refine Prod.ext ?_ ?_
  · show Circle.exp (fingerHeight 1 ((s * Circle.exp θ : Circle) : ℂ)) = _
    rw [fingerHeight, one_mul, re_mul_exp]
    rfl
  · show s * Circle.exp θ = Circle.exp ((s : ℂ).arg + θ)
    rw [Circle.exp_add, Circle.exp_arg]

/-- The velocity of the finger of the meridian at `e^{ix}` is `1 - i sin x`. -/
theorem velocity_finger' (i : Fin (1 + 1 - 1)) (s : Circle) :
    velocity (finger' i) s = 1 + ((-(s : ℂ).im : ℝ) : ℂ) * Complex.I := by
  have h1 : HasDerivAt (fun θ : ℝ => (s : ℂ).arg + θ) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add _
  have e : Real.sin (s : ℂ).arg = (s : ℂ).im := by
    rw [Complex.sin_arg, Circle.norm_coe, div_one]
  have h : HasDerivAt (fun θ : ℝ => (((s : ℂ).arg + θ : ℝ) : ℂ) +
      ((π + Real.cos ((s : ℂ).arg + θ) : ℝ) : ℂ) * Complex.I)
      (1 + ((-(s : ℂ).im : ℝ) : ℂ) * Complex.I) 0 := by
    have h2 := h1.ofReal_comp.add (((h1.cos.const_add π).ofReal_comp).mul_const Complex.I)
    simpa [e, Pi.add_def] using h2
  refine AngleTorus.deriv_chartAt_of_eq_proj (fun θ => ?_) h
  rw [proj_ofReal_add]
  refine Prod.ext ?_ ?_
  · show s * Circle.exp θ = Circle.exp ((s : ℂ).arg + θ)
    rw [Circle.exp_add, Circle.exp_arg]
  · show Circle.exp (fingerHeight 1 ((s * Circle.exp θ : Circle) : ℂ)) = _
    rw [fingerHeight, one_mul, re_mul_exp]
    rfl

/-- Where the finger meets the longitude, the sine is not zero. -/
theorem im_ne_zero_of_exp_eq {u : Circle} (h : Circle.exp (fingerHeight 1 u) = Circle.exp π) :
    (u : ℂ).im ≠ 0 := by
  intro him
  have hr := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u)
  have hsq : (u : ℂ).re * (u : ℂ).re = 1 := by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply, him] at this
    linarith
  have h3 := Real.pi_gt_three
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  rw [fingerHeight, one_mul] at hn
  have hlt : |(n : ℝ) * (2 * π)| < 2 * π := by
    have : (u : ℂ).re = n * (2 * π) := by linarith
    rw [← this]
    linarith
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have h1 : |(n : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [abs_lt] at h2
  obtain rfl : n = 0 := by omega
  rw [show (u : ℂ).re = 0 by push_cast at hn; linarith] at hsq
  norm_num at hsq

/-- The longitude and its finger cross transversally. -/
theorem transverse_upper_finger {i j : Fin (1 + 1 - 1)} {s t : Circle}
    (h : upperCircle i s = finger j t) :
    ((starRingEnd ℂ) (velocity (upperCircle i) s) * velocity (finger j) t).im ≠ 0 := by
  rw [velocity_finger, show velocity (upperCircle i) s = Complex.I from deriv_chartAt_snd _ s]
  simpa using im_ne_zero_of_exp_eq (congrArg Prod.fst h).symm

/-- The meridian and the finger cross transversally. -/
theorem transverse_lower_finger {i j : Fin (1 + 1 - 1)} {s t : Circle} :
    ((starRingEnd ℂ) (velocity (lowerCircle i) s) * velocity (finger j) t).im ≠ 0 := by
  rw [velocity_finger, show velocity (lowerCircle i) s = 1 from deriv_chartAt_fst _ s]
  simp

/-- The meridian and its finger cross transversally. -/
theorem transverse_lower_finger' {i j : Fin (1 + 1 - 1)} {s t : Circle}
    (h : lowerCircle i s = finger' j t) :
    ((starRingEnd ℂ) (velocity (lowerCircle i) s) * velocity (finger' j) t).im ≠ 0 := by
  rw [velocity_finger', show velocity (lowerCircle i) s = 1 from deriv_chartAt_fst _ s]
  simpa using im_ne_zero_of_exp_eq (congrArg Prod.snd h).symm

/-- The longitude and the finger of the meridian cross transversally. -/
theorem transverse_upper_finger' {i j : Fin (1 + 1 - 1)} {s t : Circle} :
    ((starRingEnd ℂ) (velocity (upperCircle i) s) * velocity (finger' j) t).im ≠ 0 := by
  rw [velocity_finger', show velocity (upperCircle i) s = Complex.I from deriv_chartAt_snd _ s]
  simp

/-- No point lies on the meridian, the longitude and the finger. -/
theorem no_triple_point (i j l : Fin (1 + 1 - 1)) :
    range (lowerCircle i) ∩ range (upperCircle j) ∩ range (finger l) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro q ⟨⟨⟨a, rfl⟩, ⟨b, hb⟩⟩, ⟨t, ht⟩⟩
  obtain rfl : t = Circle.exp π := congrArg Prod.snd ht
  refine im_ne_zero_of_exp_eq (u := Circle.exp π) ((congrArg Prod.fst ht).trans ?_) ?_
  · exact (congrArg Prod.fst hb).symm
  · simp [Circle.coe_exp]

/-- No point lies on the meridian, the longitude and the finger of the meridian. -/
theorem no_triple_point' (i j l : Fin (1 + 1 - 1)) :
    range (lowerCircle i) ∩ range (upperCircle j) ∩ range (finger' l) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro q ⟨⟨⟨a, rfl⟩, ⟨b, hb⟩⟩, ⟨t, ht⟩⟩
  obtain rfl : a = Circle.exp π := (congrArg Prod.fst hb).symm
  obtain rfl : t = Circle.exp π := congrArg Prod.fst ht
  refine im_ne_zero_of_exp_eq (u := Circle.exp π) (congrArg Prod.snd ht) ?_
  simp [Circle.coe_exp]

/-! ### Complements -/

/-- The torus without the meridian and the longitude is connected. -/
theorem isPreconnected_compl_standard :
    IsPreconnected (univ \ (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle) :
      Set AngleTorus) := by
  have heq : (univ \ (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle) :
      Set AngleTorus) = ({Circle.exp π}ᶜ : Set Circle) ×ˢ ({Circle.exp π}ᶜ : Set Circle) := by
    ext q
    exact ⟨fun h => ⟨fun e => h.2 (Or.inr (mem_longitude.2 e)),
      fun e => h.2 (Or.inl (mem_meridian.2 e))⟩,
      fun h => ⟨trivial, fun e => e.elim (fun e => h.2 (mem_meridian.1 e))
        fun e => h.1 (mem_longitude.1 e)⟩⟩
  rw [heq]
  exact (isPreconnected_circle_compl _).prod (isPreconnected_circle_compl _)

/-- The twist keeps the meridian. -/
theorem circleSet_torusTwist_lower :
    torusTwist '' Manifold3.circleSet lowerCircle = Manifold3.circleSet lowerCircle := by
  ext q
  rw [torusTwist.image_eq_preimage_symm, mem_preimage]
  exact (mem_meridian (c := Circle.exp π) (q := torusTwist.symm q)).trans
    (mem_meridian (c := Circle.exp π) (q := q)).symm

/-- The exchanged twist keeps the longitude. -/
theorem circleSet_torusTwist'_upper :
    torusTwist' '' Manifold3.circleSet upperCircle = Manifold3.circleSet upperCircle := by
  ext q
  rw [torusTwist'.image_eq_preimage_symm, mem_preimage]
  exact (mem_longitude (c := Circle.exp π) (q := torusTwist'.symm q)).trans
    (mem_longitude (c := Circle.exp π) (q := q)).symm

/-- The twist carries the longitude to the finger. -/
theorem circleSet_torusTwist_upper :
    torusTwist '' Manifold3.circleSet upperCircle = Manifold3.circleSet finger := by
  rw [funext finger_eq, Manifold3.circleSet_comp]

/-- The exchanged twist carries the meridian to its finger. -/
theorem circleSet_torusTwist'_lower :
    torusTwist' '' Manifold3.circleSet lowerCircle = Manifold3.circleSet finger' := by
  rw [funext finger'_eq, Manifold3.circleSet_comp]

/-- The torus without the meridian and the finger is connected. -/
theorem isPreconnected_compl_finger :
    IsPreconnected (univ \ (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet finger) :
      Set AngleTorus) := by
  have h := isPreconnected_compl_standard.image torusTwist torusTwist.continuous.continuousOn
  rwa [image_sdiff torusTwist.injective, image_union, circleSet_torusTwist_lower,
    circleSet_torusTwist_upper, image_univ_of_surjective torusTwist.surjective] at h

/-- The torus without the finger of the meridian and the longitude is connected. -/
theorem isPreconnected_compl_finger' :
    IsPreconnected (univ \ (Manifold3.circleSet finger' ∪ Manifold3.circleSet upperCircle) :
      Set AngleTorus) := by
  have h := isPreconnected_compl_standard.image torusTwist' torusTwist'.continuous.continuousOn
  rwa [image_sdiff torusTwist'.injective, image_union, circleSet_torusTwist'_upper,
    circleSet_torusTwist'_lower, image_univ_of_surjective torusTwist'.surjective] at h

/-- The complement of a coordinate circle is dense. -/
theorem dense_compl_circle (c : Circle) :
    Dense (Manifold3.circleSet (meridianCurve c))ᶜ ∧
      Dense (Manifold3.circleSet (longitudeCurve c))ᶜ := by
  have hd : Dense ({c}ᶜ : Set Circle) := by
    intro u
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1
      ((Circle.exp.continuous.continuousAt (x := (u : ℂ).arg)).preimage_mem_nhds
        (by rw [Circle.exp_arg]; exact hU))
    by_cases hu : u = c
    · set δ := min (ε / 2) 1 with hδ
      have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
      refine ⟨Circle.exp ((u : ℂ).arg + δ), hεU ?_, fun h => ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      · rw [mem_singleton_iff, Circle.exp_add, Circle.exp_arg, hu, mul_eq_left,
          Circle.exp_eq_one] at h
        obtain ⟨n, hn⟩ := h
        have h1 : δ ≤ 1 := min_le_right _ _
        have h3 := Real.pi_gt_three
        have hn0 : (0 : ℝ) < n := by nlinarith
        have hn1 : (n : ℝ) < 1 := by nlinarith
        norm_cast at hn0 hn1
        omega
    · exact ⟨u, mem_of_mem_nhds hU, hu⟩
  constructor
  · have h := hd.preimage (isOpenMap_snd (X := Circle) (Y := Circle))
    exact h.mono fun (q : AngleTorus) (hq : q.2 ≠ c) hm => hq (mem_meridian.1 hm)
  · have h := hd.preimage (isOpenMap_fst (X := Circle) (Y := Circle))
    exact h.mono fun (q : AngleTorus) (hq : q.1 ≠ c) hm => hq (mem_longitude.1 hm)

/-! ### Admissibility -/

/-- The shift of the picture of two bigons onto the longitude and its finger. -/
def fingerShift : AngleTorus ≃ₜ AngleTorus where
  toFun q := AngleTorus.mk (Circle.exp π * q.1) (q.2 * (Circle.exp (π / 2))⁻¹)
  invFun q := AngleTorus.mk ((Circle.exp π)⁻¹ * q.1) (q.2 * Circle.exp (π / 2))
  left_inv q := Prod.ext (inv_mul_cancel_left _ q.1) (inv_mul_cancel_right q.2 _)
  right_inv q := Prod.ext (mul_inv_cancel_left _ q.1) (mul_inv_cancel_right q.2 _)
  continuous_toFun := AngleTorus.continuous_mk (continuous_const.mul AngleTorus.continuous_fst)
    (AngleTorus.continuous_snd.mul continuous_const)
  continuous_invFun := AngleTorus.continuous_mk (continuous_const.mul AngleTorus.continuous_fst)
    (AngleTorus.continuous_snd.mul continuous_const)

/-- The shift with the two circles exchanged. -/
def fingerFlip : AngleTorus ≃ₜ AngleTorus where
  toFun q := AngleTorus.mk (Circle.exp π * (Circle.exp (q.2 : ℂ).im * q.1⁻¹))
    (q.2 * (Circle.exp (π / 2))⁻¹)
  invFun q := AngleTorus.mk (Circle.exp ((q.2 * Circle.exp (π / 2) : Circle) : ℂ).im *
      ((Circle.exp π)⁻¹ * q.1)⁻¹) (q.2 * Circle.exp (π / 2))
  left_inv q := by
    refine Prod.ext ?_ (inv_mul_cancel_right q.2 _)
    show Circle.exp ((q.2 * (Circle.exp (π / 2))⁻¹ * Circle.exp (π / 2) : Circle) : ℂ).im *
      ((Circle.exp π)⁻¹ * (Circle.exp π * (Circle.exp (q.2 : ℂ).im * q.1⁻¹)))⁻¹ = q.1
    rw [inv_mul_cancel_right, inv_mul_cancel_left, mul_inv_rev, inv_inv, mul_comm q.1,
      mul_inv_cancel_left]
  right_inv q := by
    refine Prod.ext ?_ (mul_inv_cancel_right q.2 _)
    show Circle.exp π * (Circle.exp ((q.2 * Circle.exp (π / 2) : Circle) : ℂ).im *
      (Circle.exp ((q.2 * Circle.exp (π / 2) : Circle) : ℂ).im *
        ((Circle.exp π)⁻¹ * q.1)⁻¹)⁻¹) = q.1
    rw [mul_inv_rev, inv_inv, mul_comm _ (Circle.exp ((q.2 * Circle.exp (π / 2) : Circle) : ℂ).im)⁻¹,
      mul_inv_cancel_left, mul_inv_cancel_left]
  continuous_toFun := AngleTorus.continuous_mk (continuous_const.mul ((Circle.exp.continuous.comp
    (Complex.continuous_im.comp (continuous_subtype_val.comp AngleTorus.continuous_snd))).mul
      AngleTorus.continuous_fst.inv)) (AngleTorus.continuous_snd.mul continuous_const)
  continuous_invFun := AngleTorus.continuous_mk ((Circle.exp.continuous.comp
    (Complex.continuous_im.comp (continuous_subtype_val.comp
      (AngleTorus.continuous_snd.mul continuous_const)))).mul
      (continuous_const.mul AngleTorus.continuous_fst).inv)
    (AngleTorus.continuous_snd.mul continuous_const)

/-- Turning back by a right angle exchanges sine and cosine. -/
theorem re_mul_inv_exp_half_pi (u : Circle) :
    ((u * (Circle.exp (π / 2))⁻¹ : Circle) : ℂ).re = (u : ℂ).im := by
  rw [← Circle.exp_neg, Circle.coe_mul, Circle.coe_exp]
  simp [Complex.exp_re, Complex.exp_im]

/-- The shift carries the sine curve to the finger. -/
theorem fingerShift_upper (i : Fin (1 + 1 - 1)) (u : Circle) :
    fingerShift (TorusBigon.upperCurve i u) = finger i (u * (Circle.exp (π / 2))⁻¹) := by
  refine Prod.ext ?_ rfl
  show Circle.exp π * Circle.exp (u : ℂ).im = Circle.exp (fingerHeight 1 _)
  rw [fingerHeight, one_mul, re_mul_inv_exp_half_pi, Circle.exp_add]

/-- The flip carries the straight circle to the finger. -/
theorem fingerFlip_lower (i : Fin (1 + 1 - 1)) (u : Circle) :
    fingerFlip (TorusBigon.lowerCurve i u) = finger i (u * (Circle.exp (π / 2))⁻¹) := by
  refine Prod.ext ?_ rfl
  show Circle.exp π * (Circle.exp (u : ℂ).im * (1 : Circle)⁻¹) = Circle.exp (fingerHeight 1 _)
  rw [fingerHeight, one_mul, re_mul_inv_exp_half_pi, Circle.exp_add, inv_one, mul_one]

/-- The longitude and its finger, in either order, are admissible for the point outside their
bigons. -/
theorem isAdmissibleDiagram_finger :
    Manifold3.IsAdmissibleDiagram univ upperCircle finger {point} ∧
      Manifold3.IsAdmissibleDiagram univ finger upperCircle {point} := by
  have hback : ∀ {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus} (h : AngleTorus ≃ₜ AngleTorus),
      h TorusBigon.basepoint = point →
      (∀ i u, h (TorusBigon.lowerCurve i u) = γ i (u * (Circle.exp (π / 2))⁻¹)) →
      (∀ i u, h (TorusBigon.upperCurve i u) = δ i (u * (Circle.exp (π / 2))⁻¹)) →
      Manifold3.IsAdmissibleDiagram univ γ δ {point} := by
    intro γ δ h hb hl hu
    have hset : ∀ {c d : Fin (1 + 1 - 1) → Circle → AngleTorus},
        (∀ i u, h (c i u) = d i (u * (Circle.exp (π / 2))⁻¹)) →
          Manifold3.circleSet (fun i => h ∘ c i) = Manifold3.circleSet d := fun {c d} hcd => by
      refine iUnion_congr fun i => ?_
      ext q
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨_, (hcd i u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u * Circle.exp (π / 2), (hcd i _).trans (congrArg (d i) (mul_inv_cancel_right u _))⟩
    have key := (Manifold3.isAdmissibleDiagram_image_iff (S := univ)
      (b := {TorusBigon.basepoint}) h.isEmbedding).2 TorusBigon.isAdmissibleDiagram
    rw [image_univ_of_surjective h.surjective, image_singleton, hb] at key
    intro φ hφ h0
    rw [← hset hl, ← hset hu] at hφ h0 ⊢
    exact key φ hφ h0
  have hb : ∀ u : Circle, u = (Circle.exp (π / 2))⁻¹ → u = Circle.exp (-(π / 2)) := fun u hu =>
    hu.trans (Circle.exp_neg _).symm
  refine ⟨hback fingerShift ?_ (fun i u => ?_) fingerShift_upper,
    hback fingerFlip ?_ fingerFlip_lower fun i u => ?_⟩
  · refine Prod.ext ?_ (hb _ (one_mul _))
    show Circle.exp π * Circle.exp π = 1
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  · exact Prod.ext (mul_one _) rfl
  · refine Prod.ext ?_ (hb _ (one_mul _))
    show Circle.exp π * (Circle.exp ((1 : Circle) : ℂ).im * (Circle.exp π)⁻¹) = 1
    simp
  · refine Prod.ext ?_ rfl
    show Circle.exp π * (Circle.exp (u : ℂ).im * (Circle.exp (u : ℂ).im)⁻¹) = Circle.exp π
    rw [mul_inv_cancel, mul_one]

/-- The meridian and its finger, in either order, are admissible for the exchanged point. -/
theorem isAdmissibleDiagram_finger' :
    Manifold3.IsAdmissibleDiagram univ lowerCircle finger' {swap point} ∧
      Manifold3.IsAdmissibleDiagram univ finger' lowerCircle {swap point} := by
  have h : ∀ {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus},
      Manifold3.IsAdmissibleDiagram univ γ δ {point} →
      Manifold3.IsAdmissibleDiagram univ (fun i => swap ∘ γ i) (fun i => swap ∘ δ i)
        {swap point} := by
    intro γ δ h
    have := (Manifold3.isAdmissibleDiagram_image_iff (S := univ) (b := {point})
      swap.toHomeomorph.isEmbedding).2 h
    rw [image_univ_of_surjective swap.toHomeomorph.surjective, image_singleton] at this
    exact this
  exact ⟨h isAdmissibleDiagram_finger.1, h isAdmissibleDiagram_finger.2⟩

/-! ### The twists of the sphere -/

/-- The angle of the twist: `√2 t` where `|t| ≤ 4 / 5` and zero above `9 / 10`. -/
def twistAngle (t : ℝ) : ℝ := √2 * t * Real.smoothTransition (9 - 10 * t)

/-- The angle is smooth. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  (contDiff_const.mul contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The point of four-space with its first two coordinates turned by the angle `θ`. -/
def turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2, x 3]

/-- Turning keeps the norm. -/
theorem norm_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖turn θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [turn, Fin.sum_univ_four]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Turning by an angle and by the opposite one. -/
theorem turn_neg_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : turn (-θ) (turn θ x) = x := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i <;> simp [turn]
  · linear_combination x 0 * h
  · linear_combination x 1 * h

/-- The map of the sphere that turns a point by an angle depending on its third coordinate. -/
def turnMap (θ : ℝ → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨turn (θ ((x : EuclideanSpace ℝ (Fin 4)) 2)) x, by
    rw [mem_sphere_zero_iff_norm, norm_turn]; exact mem_sphere_zero_iff_norm.1 x.2⟩

/-- It is smooth. -/
theorem contMDiff_turnMap {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (turnMap θ) := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have ha : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => θ (x 2) := hθ.comp (hc 2)
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => turn (θ (x 2)) x := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [turn]
    · exact (ha.cos.mul (hc 0)).sub (ha.sin.mul (hc 1))
    · exact (ha.sin.mul (hc 0)).add (ha.cos.mul (hc 1))
    · exact hc 2
    · exact hc 3
  have h' : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        turn (θ ((x : EuclideanSpace ℝ (Fin 4)) 2)) x :=
    h.contMDiff.comp contMDiff_coe_sphere
  exact h'.codRestrict_sphere fun x => (turnMap θ x).2

/-- The turns by opposite angles undo each other. -/
theorem turnMap_neg_turnMap (θ : ℝ → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    turnMap (fun t => -θ t) (turnMap θ x) = x := by
  refine Subtype.ext ?_
  have h2 : turn (θ ((x : EuclideanSpace ℝ (Fin 4)) 2)) x 2 = (x : EuclideanSpace ℝ (Fin 4)) 2 := by
    simp [turn]
  simp only [turnMap, h2]
  exact turn_neg_turn _ _

/-- The opposite angle is smooth. -/
theorem contDiff_neg_twistAngle : ContDiff ℝ ∞ fun t => -twistAngle t :=
  contDiff_twistAngle.neg

/-- The turn by the angle of the twist, as a bijection. -/
def twistEquiv : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := turnMap twistAngle
  invFun := turnMap fun t => -twistAngle t
  left_inv := turnMap_neg_turnMap twistAngle
  right_inv x := by
    have h := turnMap_neg_turnMap (fun t => -twistAngle t) x
    rwa [show (fun t => - -twistAngle t) = twistAngle from funext fun t => neg_neg _] at h

/-- The turn is smooth with its inverse. -/
theorem contMDiff_twistEquiv :
    ContMDiff (𝓡 3) (𝓡 3) ∞ twistEquiv ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ twistEquiv.symm := by
  rw [show ⇑twistEquiv = turnMap twistAngle from rfl,
    show ⇑twistEquiv.symm = turnMap fun t => -twistAngle t from rfl]
  exact ⟨contMDiff_turnMap contDiff_twistAngle, contMDiff_turnMap contDiff_neg_twistAngle⟩

/-- The twist of the three-sphere. -/
def sphereTwist : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := twistEquiv
  contMDiff_toFun := contMDiff_twistEquiv.1
  contMDiff_invFun := contMDiff_twistEquiv.2

/-- The twist on a point. -/
theorem sphereTwist_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereTwist x : EuclideanSpace ℝ (Fin 4)) =
      turn (twistAngle ((x : EuclideanSpace ℝ (Fin 4)) 2)) x :=
  rfl

/-- The twist with the two pairs of coordinates exchanged. -/
def sphereTwist' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  let s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv Manifold.swapPairs
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  (s.trans sphereTwist).trans s

/-- The exchanged twist in coordinates. -/
theorem coe_sphereTwist' (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereTwist' x : EuclideanSpace ℝ (Fin 4)) = Manifold.swapPairs
      (sphereTwist (Manifold.sphereEquiv Manifold.swapPairs x) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  rfl

/-- The square of the norm of the first pair of coordinates, and that of the second, are kept by
both twists. -/
theorem sq_add_sq_sphereTwist (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((sphereTwist x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (sphereTwist x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ∧
    (sphereTwist x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (sphereTwist x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 =
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) ∧
    (sphereTwist' x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (sphereTwist' x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ∧
    (sphereTwist' x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (sphereTwist' x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 =
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change turn _ _ 0 ^ 2 + turn _ _ 1 ^ 2 = _
    simp [turn]
    linear_combination ((x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
        Real.sin_sq_add_cos_sq (twistAngle ((x : EuclideanSpace ℝ (Fin 4)) 2))
  · rfl
  · simp [coe_sphereTwist', Manifold.swapPairs_apply, sphereTwist_apply, turn]
  · simp [coe_sphereTwist', Manifold.swapPairs_apply, sphereTwist_apply, turn]
    linear_combination ((x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) *
        Real.sin_sq_add_cos_sq (twistAngle ((x : EuclideanSpace ℝ (Fin 4)) 0))

/-- A twist that fixes all points near one point preserves the orientation. -/
theorem preserves_of_eventuallyEq_id
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : ⇑Φ =ᶠ[𝓝 x₀] id) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  have h₀ : (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) Φ x₀ :=
    ((Manifold.sphereOrientation 3).preservesAt_id x₀).congr_of_eventuallyEq h.symm
  intro x
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => Φ.isLocalDiffeomorph y) (mem_univ x₀) (mem_univ x)

/-- The twist preserves the orientation. -/
theorem preserves_sphereTwist :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) sphereTwist := by
  refine preserves_of_eventuallyEq_id _ (x₀ := ⟨EuclideanSpace.single 2 1, by simp⟩) ?_
  have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp continuous_subtype_val
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
    (show (9 / 10 : ℝ) < (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2 by simp; norm_num))]
    with y hy
  refine Subtype.ext ?_
  have h0 : twistAngle ((y : EuclideanSpace ℝ (Fin 4)) 2) = 0 := by
    rw [twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  show turn (twistAngle ((y : EuclideanSpace ℝ (Fin 4)) 2)) y = y
  rw [h0]
  ext i
  fin_cases i <;> simp [turn]

/-- The exchanged twist preserves the orientation. -/
theorem preserves_sphereTwist' :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) sphereTwist' := by
  refine preserves_of_eventuallyEq_id _ (x₀ := ⟨EuclideanSpace.single 0 1, by simp⟩) ?_
  have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_subtype_val
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
    (show (9 / 10 : ℝ) < (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 by simp; norm_num))]
    with y hy
  refine Subtype.ext ?_
  have h0 : twistAngle ((y : EuclideanSpace ℝ (Fin 4)) 0) = 0 := by
    rw [twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  rw [coe_sphereTwist']
  ext i
  fin_cases i <;> simp [Manifold.swapPairs_apply, sphereTwist_apply, turn, h0]

/-- The angle of the twist at the height of a point of the Clifford torus. -/
theorem twistAngle_re (v : Circle) : twistAngle ((v : ℂ).re / √2) = (v : ℂ).re := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hle : (v : ℂ).re / √2 ≤ 4 / 5 := by
    rw [div_le_iff₀ h2]
    nlinarith [(Complex.re_le_norm _).trans_eq (Circle.norm_coe v), Real.sq_sqrt zero_le_two,
      Real.sqrt_nonneg 2]
  rw [twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one,
    mul_div_cancel₀ _ h2.ne']

end FloerAnalysis.CliffordFinger
