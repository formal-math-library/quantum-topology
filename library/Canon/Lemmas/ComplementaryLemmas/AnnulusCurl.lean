/-
An arc in the annulus that crosses itself once.
-/
import Canon.Lemmas.ComplementaryLemmas.SquareFan
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.Stated.AnnulusPunctures
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An arc in the annulus that crosses itself once

A small model for tests of notions on the diagrams of tangles. The surface is the annulus
`S¹ × [0,1]` with two edges on its outer circle, round the points `i` and `-i`. The arc starts at
`i`, runs three quarters of a turn round the hole on each side of its middle and ends at `-i`. Its
height increases all the way.

## Main definitions

* `ComplementaryLemmas.AnnulusCurl.tangle`: the tangle over this arc, with vertical framing.
-/

open Set unitInterval Real
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.AnnulusCurl

open AnnulusPunctures

/-- The angle of the point `t` of the arc; `v` moves the arc to the side. -/
def angle (t v : ℝ) : ℝ := (t - 1 / 2) * (3 * π - v)

/-- The distance of the point `t` of the arc from the inner circle; `v` moves the arc aside. -/
def radius (t v : ℝ) : ℝ := 1 - t * (1 - t) * (2 - v)

theorem mem_Icc (u : I) : (u : ℝ) - 1 / 2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
  ⟨by linarith [u.2.1], by linarith [u.2.2]⟩

theorem radius_mem (t u : I) : radius t (u - 1 / 2) ∈ Icc (0 : ℝ) 1 := by
  have h1 := mem_Icc u
  have h2 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg t.2.1 (by linarith [t.2.2])
  have h3 : (t : ℝ) * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  constructor
  · unfold radius
    nlinarith [h1.1, h1.2]
  · unfold radius
    nlinarith [h1.1, h1.2]

theorem height_mem (s t : I) : (t : ℝ) - 1 / 2 + (s - 1 / 2) / 4 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [s.2.1, t.2.1], by linarith [s.2.2, t.2.2]⟩

/-- The thickened arc. -/
def arc : C(I × I × I, Ann × Icc (-1 : ℝ) 1) where
  toFun x := ((Circle.exp (angle x.2.1 (x.2.2 - 1 / 2)), ⟨radius x.2.1 (x.2.2 - 1 / 2),
    radius_mem x.2.1 x.2.2⟩), ⟨x.2.1 - 1 / 2 + (x.1 - 1 / 2) / 4,
      Ioo_subset_Icc_self (height_mem x.1 x.2.1)⟩)
  continuous_toFun := by
    unfold angle radius
    fun_prop

/-- In the universal cover of the annulus the strip round the arc does not meet itself. -/
theorem eq_of_angle_eq {t u t' u' : I} (h : angle t (u - 1 / 2) = angle t' (u' - 1 / 2))
    (h' : radius t (u - 1 / 2) = radius t' (u' - 1 / 2)) : t = t' ∧ u = u' := by
  wlog hu : (u : ℝ) ≤ u' generalizing t u t' u'
  · exact (this h.symm h'.symm (le_of_not_ge hu)).imp Eq.symm Eq.symm
  have hv := mem_Icc u
  have hv' := mem_Icc u'
  have hπ := pi_gt_three
  unfold angle at h
  unfold radius at h'
  rcases hu.eq_or_lt with hu | hu
  · rw [hu] at h
    have ht := mul_right_cancel₀ (by linarith [hv'.2] : 3 * π - ((u' : ℝ) - 1 / 2) ≠ 0) h
    exact ⟨Subtype.ext (by linarith), Subtype.ext hu⟩
  exfalso
  generalize hp : 3 * π - ((u : ℝ) - 1 / 2) = p at h
  generalize hp' : 3 * π - ((u' : ℝ) - 1 / 2) = p' at h
  have h0 : 0 < p' := by linarith [hv'.2]
  have h1 : p' ^ 2 < p ^ 2 := by nlinarith
  have h2 : ((t : ℝ) - 1 / 2) ^ 2 * p ^ 2 = ((t' : ℝ) - 1 / 2) ^ 2 * p' ^ 2 := by
    rw [← mul_pow, ← mul_pow, h]
  have h3 : (1 / 4 - ((t : ℝ) - 1 / 2) ^ 2) * (2 - ((u : ℝ) - 1 / 2)) =
      (1 / 4 - ((t' : ℝ) - 1 / 2) ^ 2) * (2 - ((u' : ℝ) - 1 / 2)) := by
    linear_combination -h'
  have h4 : ((t' : ℝ) - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [t'.2.1, t'.2.2]
  have h5 : 0 ≤ ((t' : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
  generalize ((t' : ℝ) - 1 / 2) ^ 2 = b at *
  generalize ((t : ℝ) - 1 / 2) ^ 2 = a at *
  have h6 : a ≤ b := by
    by_contra hab
    nlinarith
  have h7 : b = 1 / 4 := by nlinarith [hv.1, hv.2]
  have h8 : a = 1 / 4 := by
    rw [h7, sub_self, zero_mul] at h3
    rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith [hv.2]
  rw [h7, h8] at h2
  linarith

theorem arc_injective : Function.Injective arc := by
  rintro ⟨s, t, u⟩ ⟨s', t', u'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h3, h4⟩ := Prod.mk.inj h1
  have h5 : (t : ℝ) - 1 / 2 + (s - 1 / 2) / 4 = t' - 1 / 2 + (s' - 1 / 2) / 4 :=
    congrArg Subtype.val h2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
  have hm0 : m = 0 := by
    have hv := mem_Icc u
    have hv' := mem_Icc u'
    have ht := mem_Icc t
    have ht' := mem_Icc t'
    have hπ := pi_gt_three
    unfold angle at hm
    have h6 : (t : ℝ) - t' ≤ 1 / 4 := by linarith [s.2.1, s'.2.2]
    have h7 : -(1 / 4) ≤ (t : ℝ) - t' := by linarith [s.2.2, s'.2.1]
    have h8 : |((t : ℝ) - 1 / 2) * (u - 1 / 2)| ≤ 1 / 4 := by
      rw [abs_mul]
      nlinarith [abs_le.2 ht, abs_le.2 hv, abs_nonneg ((t : ℝ) - 1 / 2),
        abs_nonneg ((u : ℝ) - 1 / 2)]
    have h9 : |((t' : ℝ) - 1 / 2) * (u' - 1 / 2)| ≤ 1 / 4 := by
      rw [abs_mul]
      nlinarith [abs_le.2 ht', abs_le.2 hv', abs_nonneg ((t' : ℝ) - 1 / 2),
        abs_nonneg ((u' : ℝ) - 1 / 2)]
    have h10 := abs_le.1 h8
    have h11 := abs_le.1 h9
    have hm1 : (m : ℝ) * (2 * π) < 2 * π := by nlinarith
    have hm2 : -(2 * π) < (m : ℝ) * (2 * π) := by nlinarith
    have hm3 : (m : ℝ) < 1 := by nlinarith
    have hm4 : (-1 : ℝ) < m := by nlinarith
    have hm3 : m < 1 := by exact_mod_cast hm3
    have hm4 : -1 < m := by exact_mod_cast hm4
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  obtain ⟨rfl, rfl⟩ := eq_of_angle_eq hm (congrArg Subtype.val h4)
  obtain rfl : s = s' := Subtype.ext (by linarith)
  rfl

/-- The arc starts at the point `i` of the outer circle and ends at `-i`. -/
theorem arc_end (e : Bool) (s : I) :
    (arc (s, cond e 1 0, ⟨1 / 2, by norm_num, by norm_num⟩)).1 =
      edgeMap (!e) ⟨1 / 2, by norm_num, by norm_num⟩ := by
  have hx : xc ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by norm_num [xc]
  refine Prod.ext (circle_ext ?_ ?_) (Subtype.ext ?_)
  · rw [edgeMap_re, hx, mul_zero]
    cases e
    · change (Circle.exp (angle ((0 : I) : ℝ) (1 / 2 - 1 / 2)) : ℂ).re = 0
      rw [show angle ((0 : I) : ℝ) (1 / 2 - 1 / 2) = π / 2 - 2 * π by simp [angle]; ring,
        Circle.exp_sub_two_pi, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_pi_div_two]
    · change (Circle.exp (angle ((1 : I) : ℝ) (1 / 2 - 1 / 2)) : ℂ).re = 0
      rw [show angle ((1 : I) : ℝ) (1 / 2 - 1 / 2) = -(π / 2) + 2 * π by simp [angle]; ring,
        Circle.exp_add_two_pi, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_neg,
        cos_pi_div_two]
  · rw [edgeMap_im, hx]
    cases e
    · change (Circle.exp (angle ((0 : I) : ℝ) (1 / 2 - 1 / 2)) : ℂ).im = _
      rw [show angle ((0 : I) : ℝ) (1 / 2 - 1 / 2) = π / 2 - 2 * π by simp [angle]; ring,
        Circle.exp_sub_two_pi, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi_div_two]
      simp [sgn]
    · change (Circle.exp (angle ((1 : I) : ℝ) (1 / 2 - 1 / 2)) : ℂ).im = _
      rw [show angle ((1 : I) : ℝ) (1 / 2 - 1 / 2) = -(π / 2) + 2 * π by simp [angle]; ring,
        Circle.exp_add_two_pi, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_neg,
        sin_pi_div_two]
      simp [sgn]
  · change radius (cond e 1 0 : I) (1 / 2 - 1 / 2) = 1
    cases e <;> simp [radius]

/-- The tangle over the arc, with vertical framing. -/
def tangle : annulus.Tangle where
  link := FramedLink.empty _
  κ := Unit
  arc _ := arc
  injective p q h := Prod.ext rfl (arc_injective h)
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem _ y h0 h1 := by
    have h0 : (0 : ℝ) < y.2.1 := h0
    have h1 : (y.2.1 : ℝ) < 1 := h1
    have h2 := mem_Icc y.2.2
    have h3 : 0 < (y.2.1 : ℝ) * (1 - y.2.1) := mul_pos h0 (by linarith)
    have h4 : (y.2.1 : ℝ) * (1 - y.2.1) ≤ 1 / 4 := by nlinarith [sq_nonneg ((y.2.1 : ℝ) - 1 / 2)]
    rw [ModelWithCorners.interior_prod]
    refine ⟨?_, Icc_isInteriorPoint_interior (height_mem y.1 y.2.1)⟩
    rw [ModelWithCorners.interior_prod]
    refine ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior ⟨?_, ?_⟩⟩
    · change 0 < radius y.2.1 (y.2.2 - 1 / 2)
      unfold radius
      nlinarith [h2.1, h2.2]
    · change radius y.2.1 (y.2.2 - 1 / 2) < 1
      unfold radius
      nlinarith [h2.1, h2.2]
  end_mem _ e s := ⟨⟨!e, _, (arc_end e s).symm⟩, abs_lt.2 (height_mem s _)⟩
  end_vertical _ _ _ := rfl
  end_up _ e s t h := by
    have h : (s : ℝ) < t := h
    change ((cond e 1 0 : I) : ℝ) - 1 / 2 + (s - 1 / 2) / 4 <
      (cond e 1 0 : I) - 1 / 2 + (t - 1 / 2) / 4
    linarith
  heights_ne a e a' e' b hne h h' s s' hs := by
    have hs : ((cond e 1 0 : I) : ℝ) - 1 / 2 + (FramedLink.band s - 1 / 2) / 4 =
        (cond e' 1 0 : I) - 1 / 2 + (FramedLink.band s' - 1 / 2) / 4 := congrArg Subtype.val hs
    have h1 := (FramedLink.band s).2
    have h2 := (FramedLink.band s').2
    cases e <;> cases e'
    · exact hne rfl
    · simp only [cond_false, cond_true, Set.Icc.coe_zero, Set.Icc.coe_one] at hs
      linarith [h1.1, h1.2, h2.1, h2.2]
    · simp only [cond_false, cond_true, Set.Icc.coe_zero, Set.Icc.coe_one] at hs
      linarith [h1.1, h1.2, h2.1, h2.2]
    · exact hne rfl

/-- The differential of the map from angles to points of the circle. -/
def dexp (x : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp x

/-- The velocity of the angle `x` on the circle, in the model space. -/
def spin (x : ℝ) : EuclideanSpace ℝ (Fin 1) := dexp x 1

theorem spin_ne_zero (x : ℝ) : spin x ≠ 0 := fun h =>
  Manifold.mfderiv_circleExp_ne_zero x (ContinuousLinearMap.ext_ring h)

theorem spin_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) : spin x = spin y := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  have h1 : Circle.exp ∘ (fun z : ℝ => z + m * (2 * π)) = Circle.exp :=
    funext fun z => Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have h2 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun z : ℝ => z + m * (2 * π)) y (.id ℝ ℝ) :=
    ((hasFDerivAt_id y).add_const _).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ) (𝓡 1) Circle.exp (y + m * (2 * π))
      (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (y + m * (2 * π))) :=
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h4 := (h3.comp y h2).mfderiv
  rw [h1] at h4
  exact (congrArg (fun L => L (1 : ℝ)) h4).symm

/-- The shadow of the core of the arc. -/
def shadow (t : I) : Ann := (Circle.exp (angle t 0), ⟨radius t 0, by
  have := radius_mem t ⟨1 / 2, by norm_num, by norm_num⟩
  simpa using this⟩)

theorem fst_arc (s t : I) :
    (arc (s, t, ⟨1 / 2, by norm_num, by norm_num⟩)).1 = shadow t :=
  Prod.ext (congrArg (fun v => Circle.exp (angle t v)) (sub_self _))
    (Subtype.ext (congrArg (radius t) (sub_self _)))

theorem contDiff_angle : ContDiff ℝ ∞ fun t => angle t 0 := by
  unfold angle
  fun_prop

theorem contDiff_radius : ContDiff ℝ ∞ fun t => radius t 0 := by
  unfold radius
  fun_prop

theorem contMDiff_shadow : ContMDiff (𝓡∂ 1) annModel ∞ shadow :=
  (contMDiff_circleExp.comp (contDiff_angle.contMDiff.comp contMDiff_subtypeVal_Icc)).prodMk
    (SquareFan.contMDiff_of_eq contDiff_radius fun _ => rfl)

/-- The tangent line of the shadow of the arc. -/
theorem range_mfderiv_shadow (t : I) : (mfderiv (𝓡∂ 1) annModel shadow t).range =
    Submodule.span ℝ {((3 * π) • spin (angle t 0),
      (2 * (2 * t - 1) : ℝ) • SquareFan.unit (shadow t).2)} := by
  have h1 : HasDerivAt (fun t => angle t 0) (3 * π) t :=
    (((hasDerivAt_id (t : ℝ)).sub_const (1 / 2)).mul_const (3 * π - 0)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => radius t 0) (2 * (2 * t - 1)) t := by
    have := (((hasDerivAt_id (t : ℝ)).mul ((hasDerivAt_id (t : ℝ)).const_sub 1)).mul_const
      (2 - 0)).const_sub 1
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have h3 : HasMFDerivAt (𝓡∂ 1) (𝓡 1) (fun t : I => Circle.exp (angle t 0)) t
      ((dexp (angle t 0)).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (3 * π)).comp (SquareFan.dval t))) :=
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t
      (h1.hasFDerivAt.hasMFDerivAt.comp t
        ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero t).hasMFDerivAt)
  have h4 : mfderiv (𝓡∂ 1) annModel shadow t = ((dexp (angle t 0)).comp
      ((ContinuousLinearMap.toSpanSingleton ℝ (3 * π)).comp (SquareFan.dval t))).prod
        (SquareFan.dmap (fun t => (shadow t).2) t) :=
    (mfderiv_prodMk h3.mdifferentiableAt ((SquareFan.contMDiff_of_eq contDiff_radius
      fun _ => rfl).mdifferentiable (by simp) t)).trans (by rw [h3.mfderiv]; rfl)
  have h6 : dexp (angle t 0) (3 * π) = (3 * π) • spin (angle t 0) := by
    rw [spin, ← map_smul, smul_eq_mul, mul_one]
  have h5 := SquareFan.range_eq_span (SquareFan.unit_ne_zero t) (((dexp (angle t 0)).comp
    ((ContinuousLinearMap.toSpanSingleton ℝ (3 * π)).comp (SquareFan.dval t))).prod
      (SquareFan.dmap (fun t => (shadow t).2) t))
  rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, SquareFan.dval_unit,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, h6,
    SquareFan.dmap_unit (f := fun t => (shadow t).2) contDiff_radius (fun _ => rfl) t,
    h2.deriv] at h5
  exact h4 ▸ h5

/-- The arc crosses itself once: at the times `1/6` and `5/6`. -/
theorem eq_or_of_shadow_eq {t t' : I} (h : shadow t = shadow t') :
    t = t' ∨ ((t : ℝ) = 1 / 6 ∧ (t' : ℝ) = 5 / 6) ∨ ((t : ℝ) = 5 / 6 ∧ (t' : ℝ) = 1 / 6) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  have h1 : radius t 0 = radius t' 0 := congrArg (fun p : Ann => (p.2 : ℝ)) h
  unfold angle at hm
  unfold radius at h1
  have h2 : ((t : ℝ) - t') * (1 - t - t') = 0 := by linear_combination -h1 / 2
  rcases mul_eq_zero.1 h2 with h2 | h2
  · exact Or.inl (Subtype.ext (by linarith))
  have h3 : 3 * ((t : ℝ) - t') = 2 * m := by
    have h4 : π * (3 * ((t : ℝ) - t')) = π * (2 * m) := by linear_combination hm
    exact mul_left_cancel₀ pi_ne_zero h4
  have h4 : (m : ℝ) < 2 := by linarith [t.2.2, t'.2.1]
  have h5 : (-2 : ℝ) < m := by linarith [t.2.1, t'.2.2]
  have h4 : m < 2 := by exact_mod_cast h4
  have h5 : -2 < m := by exact_mod_cast h5
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> push_cast at h3 <;> linarith
  · exact Or.inl (Subtype.ext (by push_cast at h3; linarith))
  · refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> push_cast at h3 <;> linarith

theorem shadow_eq : shadow ⟨1 / 6, by norm_num, by norm_num⟩ =
    shadow ⟨5 / 6, by norm_num, by norm_num⟩ := by
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨-1, ?_⟩) (Subtype.ext ?_)
  · change angle (1 / 6) 0 = angle (5 / 6) 0 + _
    unfold angle
    push_cast
    ring
  · change radius (1 / 6) 0 = radius (5 / 6) 0
    norm_num [radius]

/-- At its double point the arc crosses itself over the interior, transversally. -/
theorem crossing {t t' : I} (hne : t ≠ t') (h : shadow t = shadow t') :
    shadow t ∈ annModel.interior Ann ∧ Disjoint (mfderiv (𝓡∂ 1) annModel shadow t).range
      (mfderiv (𝓡∂ 1) annModel shadow t').range := by
  have h1 := (eq_or_of_shadow_eq h).resolve_left hne
  refine ⟨?_, ?_⟩
  · rw [ModelWithCorners.interior_prod]
    refine ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior ?_⟩
    change 0 < radius t 0 ∧ radius t 0 < 1
    rcases h1 with h1 | h1 <;> rw [h1.1] <;> norm_num [radius]
  · have h2 := SquareFan.disjoint_span (spin_ne_zero (angle t 0))
      (SquareFan.unit_ne_zero (shadow t).2) (a := 3 * π) (b := 2 * (2 * t - 1)) (c := 3 * π)
      (d := 2 * (2 * t' - 1)) (by
        rcases h1 with h1 | h1 <;> rw [h1.1, h1.2] <;> intro h0 <;> linarith [pi_pos])
    have h3 := range_mfderiv_shadow t'
    rw [← h, ← spin_eq (congrArg Prod.fst h)] at h3
    exact (Disjoint.mono (range_mfderiv_shadow t).le h3.le h2 :)

end ComplementaryLemmas.AnnulusCurl
