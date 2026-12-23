/-
Coordinates about an arc with both ends on one face of the cube.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Coordinates about an arc

Space about the arc over the centre of the square is read as the parameter along the arc, the
first coordinate across it and the direction at right angles to both, with the orientation.  Near
the two ends these coordinates are affine.

## Main definitions

* `DGGPR.Spanning.arcPoint`, `DGGPR.Spanning.arcEnd`.

## Main results

* `DGGPR.Spanning.exists_arcCoord`, `DGGPR.Spanning.arcPoint_arcEnd`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter RibbonGraphB

noncomputable section

namespace DGGPR.Spanning

/-- The arc over the centre of the square with both ends on the face `top`. -/
abbrev centreArc (top : Bool) : ℝ → ℝ × ℝ × ℝ :=
  arc top 0 (1 / 2, 1 / 2)

/-- The point at the parameter `q.1` along the arc and the coordinates `q.2` across it. -/
def arcPoint (top : Bool) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + q.2.1, (centreArc top q.1).2.1 + q.2.2 * (deriv (centreArc top) q.1).2.2,
    (centreArc top q.1).2.2 - q.2.2 * (deriv (centreArc top) q.1).2.1)

theorem centreArc_fst (top : Bool) (s : ℝ) : (centreArc top s).1 = 1 / 2 := by
  simp [centreArc, arc]

theorem arcPoint_line (top : Bool) (s : ℝ) (a : ℝ) :
    arcPoint top (s, a, 0) = centreArc top s + (a, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [arcPoint, centreArc_fst]

theorem contDiff_arcPoint (top : Bool) : ContDiff ℝ ∞ (arcPoint top) := by
  have h := contDiff_arc top 0 ((1 / 2, 1 / 2) : ℝ × ℝ)
  have hd : ContDiff ℝ ∞ (deriv (centreArc top)) := (contDiff_infty_iff_deriv.1 h).2
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.snd
  exact (contDiff_const.add contDiff_snd.fst).prodMk
    (((h.snd.fst).comp hs |>.add (hb.mul ((hd.snd.snd).comp hs))).prodMk
      (((h.snd.snd).comp hs).sub (hb.mul ((hd.snd.fst).comp hs))))

/-- On the arc the differential is the frame of the arc with the first coordinate direction. -/
theorem det3_fderiv_arcPoint (top : Bool) (s : ℝ) :
    0 < det3 (fderiv ℝ (arcPoint top) (s, 0, 0) (1, 0, 0))
      (fderiv ℝ (arcPoint top) (s, 0, 0) (0, 1, 0))
      (fderiv ℝ (arcPoint top) (s, 0, 0) (0, 0, 1)) := by
  set T := deriv (centreArc top) s with hT
  have hd : DifferentiableAt ℝ (arcPoint top) (s, 0, 0) :=
    ((contDiff_arcPoint top).differentiable (by simp)) _
  have along : ∀ {γ : ℝ → ℝ × ℝ × ℝ} {v w : ℝ × ℝ × ℝ} {t : ℝ}, γ t = (s, 0, 0) →
      HasDerivAt γ v t → HasDerivAt (arcPoint top ∘ γ) w t →
      fderiv ℝ (arcPoint top) (s, 0, 0) v = w := fun {γ v w t} h0 hγ hw => by
    have h : HasFDerivAt (arcPoint top) (fderiv ℝ (arcPoint top) (s, 0, 0)) (γ t) := by
      rw [h0]
      exact hd.hasFDerivAt
    exact (h.comp_hasDerivAt t hγ).unique hw
  have e1 : fderiv ℝ (arcPoint top) (s, 0, 0) (1, 0, 0) = T := by
    refine along (γ := fun t => (t, 0, 0)) rfl
      ((hasDerivAt_id s).prodMk ((hasDerivAt_const s 0).prodMk (hasDerivAt_const s 0))) ?_
    rw [show arcPoint top ∘ (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) = centreArc top from
      funext fun t => (arcPoint_line top t 0).trans (by simp)]
    exact ((contDiff_arc top 0 _).differentiable (by simp) s).hasDerivAt
  have e2 : fderiv ℝ (arcPoint top) (s, 0, 0) (0, 1, 0) = (1, 0, 0) :=
    along (γ := fun t => (s, t, 0)) (t := 0) rfl
      ((hasDerivAt_const 0 s).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)))
      (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).prodMk
        (by
          simp only [zero_mul, add_zero, sub_zero]
          exact hasDerivAt_const _ _))
  have e3 : fderiv ℝ (arcPoint top) (s, 0, 0) (0, 0, 1) = (0, T.2.2, -T.2.1) :=
    along (γ := fun t => (s, 0, t)) (t := 0) rfl
      ((hasDerivAt_const 0 s).prodMk ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)))
      (show HasDerivAt (fun x : ℝ => ((1 / 2 : ℝ) + 0, (centreArc top s).2.1 + x * T.2.2,
          (centreArc top s).2.2 - x * T.2.1)) (0, T.2.2, -T.2.1) 0 from
        (hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) + 0)).prodMk
          (((((hasDerivAt_id (0 : ℝ)).mul_const T.2.2).const_add _).congr_deriv (one_mul _)).prodMk
            ((((hasDerivAt_id (0 : ℝ)).mul_const T.2.1).const_sub _).congr_deriv
              (show -(1 * T.2.1) = -T.2.1 by rw [one_mul]))))
  have hT1 : T.1 = 0 := by rw [hT, (hasDerivAt_arc top 0 _ s).deriv]; simp
  have hne : T ≠ 0 :=
    (linearIndependent_deriv_arc_arcFraming top 0 (1 / 2, 1 / 2) (v := (1, 0))
      (by simp) s).ne_zero 0
  rw [e1, e2, e3]
  simp only [det3, hT1]
  have h2 : T.2.1 ≠ 0 ∨ T.2.2 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hne (Prod.ext hT1 (Prod.ext h.1 h.2))
  rcases h2 with h2 | h2 <;>
    nlinarith [mul_self_pos.2 h2, mul_self_nonneg T.2.1, mul_self_nonneg T.2.2]

/-- Space about the arc is read back by orientation preserving coordinates. -/
theorem exists_arcCoord (top : Bool) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      IsOpen U ∧ (∀ s ∈ Icc (0 : ℝ) 1, (s, 0, 0) ∈ U) ∧ IsOpen (arcPoint top '' U) ∧
      ContDiffOn ℝ ∞ κ (arcPoint top '' U) ∧ (∀ q ∈ U, κ (arcPoint top q) = q) ∧
      ∀ y ∈ arcPoint top '' U,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) κ y := by
  set P := arcPoint top
  have hs := contDiff_arcPoint top
  set D : ℝ × ℝ × ℝ → ℝ := fun q => det3 (fderiv ℝ P q (1, 0, 0)) (fderiv ℝ P q (0, 1, 0))
    (fderiv ℝ P q (0, 0, 1))
  have hD : Continuous D := by
    have hv : ∀ v, Continuous fun q => fderiv ℝ P q v := fun v =>
      (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    have := hv (1, 0, 0)
    have := hv (0, 1, 0)
    have := hv (0, 0, 1)
    show Continuous fun q => det3 _ _ _
    unfold det3
    fun_prop
  have hbij : ∀ q, 0 < D q → Bijective (fderiv ℝ P q) := fun q hq => by
    have hi := injective_of_det3_pos (fderiv ℝ P q) hq
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  set A := (fun s : ℝ => ((s, 0, 0) : ℝ × ℝ × ℝ)) '' Icc 0 1
  have hA : IsCompact A := isCompact_Icc.image (by fun_prop)
  have hinjA : InjOn P A := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ e
    have e' := (arcPoint_line top s 0).symm.trans (e.trans (arcPoint_line top s' 0))
    rw [arc_injOn top 0 _ hs hs' (add_right_cancel e')]
  have hloc : ∀ x ∈ A, ∃ u ∈ 𝓝 x, InjOn P u := by
    rintro _ ⟨s, -, rfl⟩
    let f' := (LinearEquiv.ofBijective (fderiv ℝ P (s, 0, 0) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      (hbij _ (det3_fderiv_arcPoint top s))).toContinuousLinearEquiv
    have hf' : HasFDerivAt P (f' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (s, 0, 0) :=
      ((hs.differentiable (by simp)) _).hasFDerivAt
    have h := (hs.contDiffAt.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
    exact ⟨_, h, fun x hx y hy e => hx.symm.trans ((congrArg _ e).trans hy)⟩
  obtain ⟨U₁, hU₁, hAU₁, hinj⟩ := hinjA.exists_isOpen_superset hA
    (fun x _ => hs.continuous.continuousAt) hloc
  set U := U₁ ∩ D ⁻¹' Ioi 0
  have hU : IsOpen U := hU₁.inter (isOpen_Ioi.preimage hD)
  obtain ⟨hopen, hκ⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hU hs.contDiffOn
    (hinj.mono inter_subset_left) fun x hx => hbij x hx.2
  have hleft : ∀ q ∈ U, invFunOn P U (P q) = q := fun q hq =>
    (hinj.mono inter_subset_left).leftInvOn_invFunOn hq
  refine ⟨U, invFunOn P U, hU, fun s hs' => ⟨hAU₁ (mem_image_of_mem _ hs'),
    det3_fderiv_arcPoint top s⟩, hopen, hκ, hleft, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := P) (ψ := invFunOn P U) (w := q)
    (preservesAt_space_of_det3_pos hq.2) ?_
    ((hκ.contDiffAt (hopen.mem_nhds (mem_image_of_mem _ hq))).differentiableAt
      (by simp)).mdifferentiableAt
    (hs.differentiable (by simp) q).mdifferentiableAt
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
    (Manifold.Orientation.preservesAt_id _ q) ?_
  filter_upwards [hU.mem_nhds hq] with x hx
  exact (hleft x hx).symm

/-- The coordinates of a point near an end of the arc: `e` picks the end, `w` is the distance
from the face. -/
def arcEnd (top e : Bool) (w a y : ℝ) : ℝ × ℝ × ℝ :=
  (if e then 1 - w else w, a, if e then outward top * y else -(outward top * y))

/-- The height in the square of an end of the arc. -/
def endHeight (e : Bool) : ℝ :=
  if e then 3 / 4 else 1 / 4

/-- Near the ends the coordinates are affine. -/
theorem arcPoint_arcEnd (top e : Bool) {w : ℝ} (hw : w < 1 / 3) (a y : ℝ) :
    arcPoint top (arcEnd top e w a y) =
      (1 / 2 + a, endHeight e + y, level top - outward top * w) := by
  have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
  cases e
  · have hev : centreArc top =ᶠ[𝓝 w]
        fun s => (1 / 2, 1 / 4, level top - outward top * s) := by
      filter_upwards [eventually_lt_nhds hw] with s hs
      rw [centreArc, arc, smoothStep_of_le (by norm_num) hs.le, arcHeight_of_le hs.le]
      simp
      norm_num
    have hd : deriv (centreArc top) w = (0, 0, -outward top) := by
      rw [hev.deriv_eq]
      exact ((hasDerivAt_const w _).prodMk ((hasDerivAt_const w _).prodMk
        (((hasDerivAt_id w).const_mul (outward top)).const_sub _))).deriv.trans (by simp)
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [arcPoint, arcEnd, endHeight, Bool.false_eq_true, if_false, hev.self_of_nhds, hd]
      linear_combination y * ho
    · simp [arcPoint, arcEnd, hev.self_of_nhds, hd]
  · have h' : 2 / 3 < 1 - w := by linarith
    have hev : centreArc top =ᶠ[𝓝 (1 - w)]
        fun s => (1 / 2, 3 / 4, level top - outward top * (1 - s)) := by
      filter_upwards [eventually_gt_nhds h'] with s hs
      rw [centreArc, arc, smoothStep_of_ge (by norm_num) hs.le, arcHeight_of_ge hs.le]
      simp
      norm_num
    have hd : deriv (centreArc top) (1 - w) = (0, 0, outward top) := by
      rw [hev.deriv_eq]
      exact ((hasDerivAt_const (1 - w) _).prodMk ((hasDerivAt_const (1 - w) _).prodMk
        ((((hasDerivAt_id (1 - w)).const_sub 1).const_mul (outward top)).const_sub _))).deriv.trans
          (by simp)
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [arcPoint, arcEnd, endHeight, if_true, hev.self_of_nhds, hd]
      linear_combination y * ho
    · simp [arcPoint, arcEnd, hev.self_of_nhds, hd]

end DGGPR.Spanning

end
