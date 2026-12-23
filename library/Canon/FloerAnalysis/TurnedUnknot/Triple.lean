/-
The Heegaard triple of the zero-framed unknot, made admissible by a finger.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknot
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Map
import Canon.FloerAnalysis.TurnedUnknot.Diagrams

/-!
# The triple of the zero-framed unknot

On the torus of two angles the meridian `y = π`, the longitude `x = π` and the finger
`y = π + cos x` are a triple of surgery on one component.  The regions between the meridian and the
finger show that no triply periodic domain has only one sign.

## Main results

* `FloerAnalysis.TurnedUnknot.isTwoHandleTriple`
* `FloerAnalysis.TurnedUnknot.eq_zero_of_isTriplyPeriodicDomain`
-/

open scoped Manifold ContDiff Real Topology
open Set Filter
open HeegaardFloer TorusSphereMaps FloerTheory.CliffordMoves
open FloerAnalysis.TorusCircles FloerAnalysis.CliffordFinger
open FloerTheory.FingerTriangle (eq_of_exp_eq)

noncomputable section

namespace FloerAnalysis.TurnedUnknot

/-- The basepoint is off the longitude. -/
theorem swap_point_fst_ne : (swap point).1 ≠ Circle.exp π := fun h => by
  have h' : Circle.exp (-(π / 2)) = Circle.exp π := h
  have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos]) h'
  linarith [Real.pi_pos]

/-- The three circles are a triple of surgery on one component. -/
theorem isTwoHandleTriple : IsTwoHandleTriple finger' upperCircle lowerCircle (swap point) 1 := by
  have hsign : ∀ {v w : ℂ}, ((starRingEnd ℂ) v * w).im ≠ 0 →
      ((SignType.sign ((starRingEnd ℂ) v * w).im : SignType) : ℤ) ≠ 0 := fun h => by
    rcases lt_or_gt_of_ne h with h | h
    · rw [sign_neg h]; decide
    · rw [sign_pos h]; decide
  have hsymm : ∀ {v w : ℂ}, ((starRingEnd ℂ) v * w).im ≠ 0 → ((starRingEnd ℂ) w * v).im ≠ 0 :=
    fun {v w} h h' => h (by
      rw [show ((starRingEnd ℂ) v * w).im = -((starRingEnd ℂ) w * v).im by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring, h', neg_zero])
  have hd : ∀ g : Fin (1 + 1 - 1) → Circle → AngleTorus,
      Pairwise (Function.onFun Disjoint (range ∘ g)) := fun g i j h =>
    absurd (Subsingleton.elim (α := Fin 1) i j) h
  refine ⟨⟨Surface.isOfType_torus, ⟨isSmoothEmbedding_finger', hd _, isPreconnected_compl_fingers.2,
    point_notMem_finger.2⟩, ⟨TorusCircles.isSmoothEmbedding_longitudeCurve _, hd _, ?_, ?_⟩,
    ⟨TorusCircles.isSmoothEmbedding_meridianCurve _, hd _, ?_, swap_point_notMem_lowerCircle⟩,
    fun i j s t _ => hsign (hsymm transverse_upper_finger'),
    fun i j s t h => hsign (hsymm (transverse_lower_finger' h.symm)),
    fun i j s t _ => hsign (hsymm (TorusCircles.velocity_cross _ _ j i t s)), ?_⟩, 1, Finset.univ,
    rfl, fun i j hj => absurd (Subsingleton.elim (α := Fin 1) _ _) hj, fun i _ => ?_,
    fun i hi => absurd (Finset.mem_univ i) hi⟩
  · exact isPreconnected_of_forall (swap point) fun p hp => ⟨_, connectedComponentIn_subset _ _,
      TorusCircles.mem_compl_longitude swap_point_fst_ne fun h => hp (mem_longitude.2 h),
      mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
  · exact fun h => swap_point_fst_ne (mem_longitude.1 h)
  · exact isPreconnected_of_forall (swap point) fun p hp => ⟨_, connectedComponentIn_subset _ _,
      TorusCircles.mem_compl_meridian (fun h => swap_point_notMem_lowerCircle (mem_meridian.2 h))
        fun h => hp (mem_meridian.2 h),
      mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩
  · refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    obtain ⟨i, h1⟩ := mem_iUnion.1 h1
    obtain ⟨j, h2⟩ := mem_iUnion.1 h2
    obtain ⟨l, h3⟩ := mem_iUnion.1 h3
    exact (no_triple_point' l j i).le ⟨⟨h3, h2⟩, h1⟩
  · refine ncard_eq_one.2 ⟨AngleTorus.mk (Circle.exp π) (Circle.exp π), Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      exact Prod.ext rfl (congrArg Prod.snd hv).symm
    · rintro _ rfl
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-! ### Triply periodic domains -/

/-- Points off the three circles, by their angles. -/
theorem proj_mem_offTriple {x y : ℝ} (hx : x ∈ Ioo (-π) π) (h1 : Circle.exp y ≠ Circle.exp π)
    (h2 : Circle.exp y ≠ Circle.exp (π + Real.cos x)) :
    AngleTorus.proj ⟨x, y⟩ ∈ offTriple finger' lowerCircle upperCircle := by
  rintro ((h | h) | h)
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    obtain rfl : u = Circle.exp x := congrArg Prod.fst hu
    refine h2 ((congrArg Prod.snd hu).symm.trans ?_)
    show Circle.exp (fingerHeight 1 _) = _
    rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · exact h1 (mem_meridian.1 h)
  · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
      (mem_longitude.1 h)
    exact hx.2.ne this

section Domain

variable {P : AngleTorus → ℤ} {ja jb jc : Fin (1 + 1 - 1) → ℤ}
  (h : HasPeriodicBoundary finger' lowerCircle upperCircle (swap point) P ja jb jc)

include h

/-- A function on the regions is constant between two graphs that do not meet the circles. -/
theorem eq_of_between {I : Set ℝ} (hI : IsPreconnected I) (hIπ : I ⊆ Ioo (-π) π) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x ∈ I, f x < g x)
    (hoff : ∀ x ∈ I, ∀ y ∈ Ioo (f x) (g x), Circle.exp y ≠ Circle.exp π ∧
      Circle.exp y ≠ Circle.exp (π + Real.cos x))
    {x y x' y' : ℝ} (hx : x ∈ I) (hy : y ∈ Ioo (f x) (g x)) (hx' : x' ∈ I)
    (hy' : y' ∈ Ioo (f x') (g x')) :
    P (AngleTorus.proj ⟨x', y'⟩) = P (AngleTorus.proj ⟨x, y⟩) := by
  let F : ℝ × ℝ → AngleTorus := fun p =>
    AngleTorus.mk (Circle.exp p.1) (Circle.exp ((1 - p.2) * f p.1 + p.2 * g p.1))
  have hF : Continuous F := AngleTorus.continuous_mk (by fun_prop) (by fun_prop)
  have key : ∀ {a b : ℝ}, a ∈ I → b ∈ Ioo (f a) (g a) →
      AngleTorus.proj ⟨a, b⟩ ∈ F '' (I ×ˢ Ioo 0 1) := fun {a b} ha hb => by
    have hd : 0 < g a - f a := by linarith [hb.1, hb.2]
    refine ⟨(a, (b - f a) / (g a - f a)), ⟨ha, div_pos (by linarith [hb.1]) hd,
      (div_lt_one hd).2 (by linarith [hb.2])⟩, Prod.ext rfl (congrArg Circle.exp ?_)⟩
    show (1 - _ / _) * _ + _ / _ * _ = b
    linear_combination div_mul_cancel₀ (b - f a) hd.ne'
  refine h.1 _ (proj_mem_offTriple (hIπ hx) (hoff x hx y hy).1 (hoff x hx y hy).2) _
    (((hI.prod isPreconnected_Ioo).image F hF.continuousOn).subset_connectedComponentIn (key hx hy)
      ?_ (key hx' hy'))
  rintro _ ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩
  have hlt : f a < g a := hfg a ha
  have hmem : (1 - s) * f a + s * g a ∈ Ioo (f a) (g a) := by
    constructor <;> nlinarith [hs.1, hs.2]
  exact proj_mem_offTriple (hIπ ha) (hoff a ha _ hmem).1 (hoff a ha _ hmem).2

/-- Outside the regions between the meridian and the finger the domain vanishes. -/
theorem outer_eq_zero {x y : ℝ} (hx : x ∈ Ioo (-π) π)
    (hy : y ∈ Ioo (π + max 0 (Real.cos x)) (3 * π + min 0 (Real.cos x))) :
    P (AngleTorus.proj ⟨x, y⟩) = 0 := by
  have hπ := Real.pi_gt_three
  have hz : AngleTorus.proj ⟨-(π / 2), 2 * π⟩ = swap point :=
    Prod.ext rfl Circle.exp_two_pi
  refine (eq_of_between h isPreconnected_Ioo subset_rfl (f := fun x => π + max 0 (Real.cos x))
    (g := fun x => 3 * π + min 0 (Real.cos x)) (by fun_prop) (by fun_prop) (fun a _ => ?_)
    (fun a _ b hb => ?_) (x := -(π / 2)) (y := 2 * π) ⟨by linarith, by linarith⟩ ?_ hx hy).trans
    (hz ▸ h.2.1)
  · have h1 := Real.neg_one_le_cos a
    have h2 := Real.cos_le_one a
    have h3 : max 0 (Real.cos a) ≤ 1 := max_le zero_le_one h2
    have h4 : -1 ≤ min 0 (Real.cos a) := le_min (by norm_num) h1
    linarith
  · have h1 := Real.neg_one_le_cos a
    have h2 := Real.cos_le_one a
    have h3 := hb.1
    have h4 := hb.2
    have h5 : 0 ≤ max 0 (Real.cos a) := le_max_left _ _
    have h6 : Real.cos a ≤ max 0 (Real.cos a) := le_max_right _ _
    have h7 : min 0 (Real.cos a) ≤ 0 := min_le_left _ _
    have h8 : min 0 (Real.cos a) ≤ Real.cos a := min_le_right _ _
    constructor <;> intro e
    · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith) e
      linarith
    · by_cases hlt : |b - (π + Real.cos a)| < 2 * π
      · have := eq_of_exp_eq hlt e
        linarith
      · rw [not_lt, le_abs] at hlt
        rcases hlt with hlt | hlt <;> linarith
  · simp only [Real.cos_neg, Real.cos_pi_div_two, max_self, min_self]
    constructor <;> linarith

omit h in
/-- The cosine moves less than a small step along the normal of the finger. -/
theorem abs_cos_sub_lt {x r : ℝ} (hr : 0 < r) (hc : Real.cos x ≠ 0) :
    |Real.cos (x + r * Real.sin x) - Real.cos x| < r ∧
      |Real.cos (x - r * Real.sin x) - Real.cos x| < r := by
  have hs : |r * Real.sin x| < r := by
    rw [abs_mul, abs_of_pos hr]
    have h1 : |Real.sin x| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [Real.sin_sq_add_cos_sq x, sq_pos_of_ne_zero hc]
    nlinarith
  constructor
  · refine (Real.abs_cos_sub_cos_le _ _).trans_lt ?_
    rwa [add_sub_cancel_left]
  · refine (Real.abs_cos_sub_cos_le _ _).trans_lt ?_
    rwa [sub_sub_cancel_left, abs_neg]

/-- The jump of the domain along the finger. -/
theorem eventually_jump {x : ℝ} (hx : x ∈ Ioo (-π) π) (hc : Real.cos x ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, P (AngleTorus.proj ⟨x + r * Real.sin x, π + Real.cos x + r⟩) -
      P (AngleTorus.proj ⟨x - r * Real.sin x, π + Real.cos x - r⟩) = ja 0 := by
  have hπ := Real.pi_gt_three
  have hp : finger' 0 (Circle.exp x) =
      AngleTorus.mk (Circle.exp x) (Circle.exp (π + Real.cos x)) := by
    refine Prod.ext rfl ?_
    show Circle.exp (fingerHeight 1 _) = _
    rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rfl
  have hoff : finger' 0 (Circle.exp x) ∉ otherCircles finger'
      (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle) 0 := by
    rw [show otherCircles finger' _ 0 = _ from FramedUnknot.otherCircles_fin_one finger' _ 0, hp]
    rintro (e | e)
    · have h1 := Real.neg_one_le_cos x
      have h2 := Real.cos_le_one x
      have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith) (mem_meridian.1 e)
      exact hc (by linarith)
    · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
        (mem_longitude.1 e)
      exact hx.2.ne this
  have hv : velocity (finger' 0) (Circle.exp x) = 1 + ((-Real.sin x : ℝ) : ℂ) * Complex.I := by
    rw [velocity_finger', Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have key : ∀ w : ℂ, (chartAt ℂ (finger' 0 (Circle.exp x))).symm
      (chartAt ℂ (finger' 0 (Circle.exp x)) (finger' 0 (Circle.exp x)) + w) =
      AngleTorus.proj ⟨x + w.re, π + Real.cos x + w.im⟩ := fun w => by
    have h0 : chartAt ℂ (finger' 0 (Circle.exp x)) (finger' 0 (Circle.exp x)) = 0 := by
      refine (AngleTorus.chart_apply _ _).trans ?_
      simp [AngleTorus.angleChart_apply]
    rw [h0, zero_add]
    refine (AngleTorus.chart_symm_apply _ _).trans ?_
    rw [hp]
    exact Prod.ext (Circle.exp_add _ _).symm (Circle.exp_add _ _).symm
  filter_upwards [h.2.2.1 0 _ hoff] with r hr
  rw [sub_eq_add_neg (chartAt ℂ _ _), key, key, hv] at hr
  have e1 : ∀ t : ℝ, ((r : ℂ) * (Complex.I * (1 + ((-t : ℝ) : ℂ) * Complex.I))).re = r * t ∧
      ((r : ℂ) * (Complex.I * (1 + ((-t : ℝ) : ℂ) * Complex.I))).im = r := fun t => by simp
  rwa [Complex.neg_re, Complex.neg_im, (e1 _).1, (e1 _).2, ← sub_eq_add_neg, ← sub_eq_add_neg] at hr

/-- The value of the domain between the meridian and the finger where the finger is higher. -/
theorem eq_neg_of_mem_upper {x y : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2))
    (hy : y ∈ Ioo π (π + Real.cos x)) : P (AngleTorus.proj ⟨x, y⟩) = -ja 0 := by
  have hπ := Real.pi_gt_three
  have hc := Real.cos_pos_of_mem_Ioo hx
  have hsub : Ioo (-(π / 2)) (π / 2) ⊆ Ioo (-π) π :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hcont : Tendsto (fun r : ℝ => x - r * Real.sin x) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have : Continuous fun r : ℝ => x - r * Real.sin x := by fun_prop
      simpa using this.tendsto 0)
  have hcont' : Tendsto (fun r : ℝ => x + r * Real.sin x) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have : Continuous fun r : ℝ => x + r * Real.sin x := by fun_prop
      simpa using this.tendsto 0)
  obtain ⟨r, hj, hr0, hr1, h1, h2⟩ := ((eventually_jump h (hsub hx) hc.ne').and
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (lt_min hc one_pos))).and
        ((hcont.eventually (isOpen_Ioo.mem_nhds hx)).and
          (hcont'.eventually (isOpen_Ioo.mem_nhds (hsub hx))))))).exists
  obtain ⟨ha, hb⟩ := abs_cos_sub_lt hr0 hc.ne'
  rw [abs_lt] at ha hb
  have hr2 := hr1.trans_le (min_le_left _ _)
  have hr3 := hr1.trans_le (min_le_right _ _)
  rw [outer_eq_zero h h2 ⟨?_, ?_⟩, eq_of_between h isPreconnected_Ioo hsub (f := fun _ => π)
    (g := fun a => π + Real.cos a) (by fun_prop) (by fun_prop) (fun a ha => ?_)
    (fun a ha b hb => ?_) hx hy h1 ⟨by linarith, by linarith⟩] at hj
  · linarith
  · exact lt_add_of_pos_right _ (Real.cos_pos_of_mem_Ioo ha)
  · have h3 := Real.cos_le_one a
    constructor <;> intro e
    · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]) e
      exact hb.1.ne' this
    · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]) e
      exact hb.2.ne this
  · have : max 0 (Real.cos (x + r * Real.sin x)) < Real.cos x + r :=
      max_lt (by linarith) (by linarith)
    linarith
  · have h3 := Real.cos_le_one x
    have : -1 ≤ min 0 (Real.cos (x + r * Real.sin x)) :=
      le_min (by norm_num) (Real.neg_one_le_cos _)
    linarith

/-- Its value where the finger is lower. -/
theorem eq_of_mem_lower {I : Set ℝ} (hI : IsPreconnected I) (hIo : IsOpen I) (hIπ : I ⊆ Ioo (-π) π)
    (hcos : ∀ x ∈ I, Real.cos x < 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ Ioo (π + Real.cos x) π) :
    P (AngleTorus.proj ⟨x, y⟩) = ja 0 := by
  have hπ := Real.pi_gt_three
  have hc := hcos x hx
  have hcont : Tendsto (fun r : ℝ => x - r * Real.sin x) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have : Continuous fun r : ℝ => x - r * Real.sin x := by fun_prop
      simpa using this.tendsto 0)
  have hcont' : Tendsto (fun r : ℝ => x + r * Real.sin x) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      have : Continuous fun r : ℝ => x + r * Real.sin x := by fun_prop
      simpa using this.tendsto 0)
  obtain ⟨r, hj, hr0, hr1, h1, h2⟩ := ((eventually_jump h (hIπ hx) hc.ne).and
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (lt_min (neg_pos.2 hc) one_pos))).and
        ((hcont.eventually (isOpen_Ioo.mem_nhds (hIπ hx))).and
          (hcont'.eventually (hIo.mem_nhds hx)))))).exists
  obtain ⟨ha, hb⟩ := abs_cos_sub_lt hr0 hc.ne
  rw [abs_lt] at ha hb
  have hr2 := hr1.trans_le (min_le_left _ _)
  have hr3 := hr1.trans_le (min_le_right _ _)
  have e : AngleTorus.proj ⟨x - r * Real.sin x, π + Real.cos x - r⟩ =
      AngleTorus.proj ⟨x - r * Real.sin x, 3 * π + Real.cos x - r⟩ := Prod.ext rfl (by
    show Circle.exp _ = Circle.exp _
    exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩)
  rw [e, outer_eq_zero h h1 ⟨?_, ?_⟩, eq_of_between h hI hIπ (f := fun a => π + Real.cos a)
    (g := fun _ => π) (by fun_prop) (by fun_prop) (fun a ha => ?_) (fun a ha b hb => ?_) hx hy h2
    ⟨by linarith, by linarith⟩, sub_zero] at hj
  · exact hj
  · linarith [hcos a ha]
  · have h3 := Real.neg_one_le_cos a
    constructor <;> intro e
    · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]) e
      exact hb.2.ne this
    · have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]) e
      exact hb.1.ne' this
  · have h3 := Real.neg_one_le_cos x
    have : max 0 (Real.cos (x - r * Real.sin x)) ≤ 1 := max_le zero_le_one (Real.cos_le_one _)
    linarith
  · have : Real.cos x - r < min 0 (Real.cos (x - r * Real.sin x)) :=
      lt_min (by linarith) (by linarith)
    linarith

end Domain

/-- No triply periodic domain has only one sign. -/
theorem eq_zero_of_isTriplyPeriodicDomain {P : AngleTorus → ℤ}
    (hP : IsTriplyPeriodicDomain finger' lowerCircle upperCircle (swap point) P)
    (h0 : ∀ p ∈ offTriple finger' lowerCircle upperCircle, 0 ≤ P p) :
    ∀ p ∈ offTriple finger' lowerCircle upperCircle, P p = 0 := by
  obtain ⟨ja, jb, jc, h⟩ := hP
  have hπ := Real.pi_gt_three
  have hl : ∀ x ∈ Ioo (π / 2) π, Real.cos x < 0 := fun x hx =>
    Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2])
  have hr : ∀ x ∈ Ioo (-π) (-(π / 2)), Real.cos x < 0 := fun x hx => by
    rw [← Real.cos_neg]
    exact hl _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hIl : Ioo (π / 2) π ⊆ Ioo (-π) π := Ioo_subset_Ioo_left (by linarith)
  have hIr : Ioo (-π) (-(π / 2)) ⊆ Ioo (-π) π := Ioo_subset_Ioo_right (by linarith)
  have hoff : ∀ {x y : ℝ}, x ∈ Ioo (-π) π → |y - π| < 2 * π → |y - (π + Real.cos x)| < 2 * π →
      y ≠ π → y ≠ π + Real.cos x →
      AngleTorus.proj ⟨x, y⟩ ∈ offTriple finger' lowerCircle upperCircle :=
    fun hx h1 h2 h3 h4 => proj_mem_offTriple hx (fun e => h3 (eq_of_exp_eq h1 e))
      fun e => h4 (eq_of_exp_eq h2 e)
  have hja : ja 0 = 0 := by
    have h1 := h0 _ (hoff (x := 0) (y := π + 1 / 2) ⟨by linarith, by linarith⟩
      (by rw [abs_lt]; constructor <;> linarith)
      (by rw [Real.cos_zero, abs_lt]; constructor <;> linarith) (by linarith)
      (by rw [Real.cos_zero]; linarith))
    rw [eq_neg_of_mem_upper h ⟨by linarith, by linarith⟩
      ⟨by linarith, by rw [Real.cos_zero]; linarith⟩] at h1
    have hc := hl (3 * π / 4) ⟨by linarith, by linarith⟩
    have hc' := Real.neg_one_le_cos (3 * π / 4)
    have h2 := h0 _ (hoff (x := 3 * π / 4) (y := π + Real.cos (3 * π / 4) / 2)
      ⟨by linarith, by linarith⟩ (by rw [abs_lt]; constructor <;> linarith)
      (by rw [abs_lt]; constructor <;> linarith) (by linarith) (by linarith))
    rw [eq_of_mem_lower h isPreconnected_Ioo isOpen_Ioo hIl hl ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩] at h2
    omega
  have hrep : ∀ (u : Circle) (a : ℝ), ∃ θ ∈ Ico a (a + 2 * π), Circle.exp θ = u := fun u a =>
    ⟨toIcoMod Real.two_pi_pos a (Complex.arg u), toIcoMod_mem_Ico _ _ _, by
      rw [toIcoMod, ← Circle.exp_arg u, Circle.exp_eq_exp]
      exact ⟨-toIcoDiv Real.two_pi_pos a (Complex.arg (u : ℂ)), by simp [sub_eq_add_neg]⟩⟩
  intro p hp
  obtain ⟨x, ⟨hx1, hx2⟩, hxp⟩ := hrep p.1 (-π)
  obtain ⟨y, ⟨hy1, hy2⟩, hyp⟩ := hrep p.2 π
  have hpe : p = AngleTorus.proj ⟨x, y⟩ := Prod.ext hxp.symm hyp.symm
  have hx : x ∈ Ioo (-π) π := ⟨lt_of_le_of_ne hx1 fun e => hp (Or.inr (mem_longitude.2 (by
    rw [← hxp, ← e]
    exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩))), by linarith⟩
  have hyπ : π < y := lt_of_le_of_ne hy1 fun e => hp (Or.inl (Or.inr (mem_meridian.2 (by
    rw [← hyp, ← e]))))
  have hfin : Circle.exp y ≠ Circle.exp (π + Real.cos x) := fun e => hp (Or.inl (Or.inl
    (mem_iUnion.2 ⟨0, p.1, Prod.ext rfl (by
      show Circle.exp (fingerHeight 1 _) = p.2
      rw [fingerHeight, one_mul, ← hxp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← e, hyp])⟩)))
  have h1 := Real.neg_one_le_cos x
  have h2 := Real.cos_le_one x
  rw [hpe]
  rcases lt_trichotomy (Real.cos x) 0 with hc | hc | hc
  · by_cases hlt : y < 3 * π + Real.cos x
    · exact outer_eq_zero h hx ⟨by rw [max_eq_left hc.le]; linarith,
        by rw [min_eq_right hc.le]; exact hlt⟩
    · have hne : y ≠ 3 * π + Real.cos x := fun e => hfin (by
        rw [e]
        exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
      have hlt' : 3 * π + Real.cos x < y := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
      have e : AngleTorus.proj ⟨x, y⟩ = AngleTorus.proj ⟨x, y - 2 * π⟩ := Prod.ext rfl
        (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
      have hy : y - 2 * π ∈ Ioo (π + Real.cos x) π := ⟨by linarith, by linarith⟩
      rw [e, ← hja]
      rcases le_total 0 x with h3 | h3
      · refine eq_of_mem_lower h isPreconnected_Ioo isOpen_Ioo hIl hl ⟨?_, hx.2⟩ hy
        by_contra h4
        exact hc.not_ge (Real.cos_nonneg_of_mem_Icc ⟨by linarith, not_lt.1 h4⟩)
      · refine eq_of_mem_lower h isPreconnected_Ioo isOpen_Ioo hIr hr ⟨hx.1, ?_⟩ hy
        by_contra h4
        exact hc.not_ge (Real.cos_nonneg_of_mem_Icc ⟨not_lt.1 h4, by linarith⟩)
  · exact outer_eq_zero h hx ⟨by rw [hc, max_self]; linarith, by rw [hc, min_self]; linarith⟩
  · by_cases hlt : π + Real.cos x < y
    · exact outer_eq_zero h hx ⟨by rw [max_eq_right hc.le]; exact hlt,
        by rw [min_eq_left hc.le]; linarith⟩
    · have hlt' : y < π + Real.cos x := lt_of_le_of_ne (not_lt.1 hlt) fun e => hfin (by rw [e])
      rw [eq_neg_of_mem_upper h ⟨?_, ?_⟩ ⟨hyπ, hlt'⟩, hja, neg_zero]
      · by_contra h4
        exact hc.not_ge (by
          rw [← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [not_lt.1 h4])
            (by linarith [hx.1]))
      · by_contra h4
        exact hc.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h4) (by linarith [hx.2]))

end FloerAnalysis.TurnedUnknot

end
