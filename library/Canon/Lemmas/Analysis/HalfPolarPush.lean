/-
Twists of the half plane which fix its boundary line.
-/
import Canon.Lemmas.Analysis.HalfPolar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Twists of the half plane which fix the boundary line

A twist towards the slope `0` moves the boundary line into the half plane. It is cut off at the
slopes `m` with `1 - m ^ 2` at most a positive width, which may tend to `0` with the norm. The
result is a diffeomorphism of the half plane without the origin which is the identity on the line
and the twist on every germ that keeps twice the width away from the line.

## Main definitions and results

* `HalfPolar.pushSlope`, `HalfPolar.push`: the map of the slopes and of the plane;
* `HalfPolar.det_fderiv_push_pos`: it preserves the orientation;
* `HalfPolar.exists_push_eq`, `HalfPolar.injOn_push`: it is a bijection of the half plane;
* `HalfPolar.exists_width`: a smooth width below a given positive continuous bound.
-/

open Set Real Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace HalfPolar

/-- The slope `m` moved by the part `a` of the way to `0`, cut off within the width `w` of
`±1`. -/
def pushSlope (a w m : ℝ) : ℝ := m * (1 - a * smoothTransition ((1 - m ^ 2) / w - 1))

/-- The point of the plane with its slope moved by amounts and widths which depend on the norm. -/
def push (a w : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  point ‖z‖ (pushSlope (a ‖z‖) (w ‖z‖) (slope z))

section Slope

variable {a w m : ℝ}

theorem pushSlope_zero (w m : ℝ) : pushSlope 0 w m = m := by simp [pushSlope]

theorem pushSlope_of_le (hw : 0 < w) (h : 1 - m ^ 2 ≤ w) : pushSlope a w m = m := by
  have h' : (1 - m ^ 2) / w - 1 ≤ 0 := sub_nonpos.2 ((div_le_one hw).2 h)
  simp [pushSlope, smoothTransition.zero_of_nonpos h']

theorem pushSlope_of_two_mul_le (hw : 0 < w) (h : 2 * w ≤ 1 - m ^ 2) :
    pushSlope a w m = (1 - a) * m := by
  have h' : 1 ≤ (1 - m ^ 2) / w - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hw]
    linarith
  rw [pushSlope, smoothTransition.one_of_one_le h']
  ring

theorem abs_pushSlope_le (ha : a ∈ Icc (0 : ℝ) 1) : |pushSlope a w m| ≤ |m| := by
  have h₁ := smoothTransition.nonneg ((1 - m ^ 2) / w - 1)
  have h₂ := smoothTransition.le_one ((1 - m ^ 2) / w - 1)
  rw [pushSlope, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg m) (abs_le.2 ⟨?_, ?_⟩)
  · nlinarith [ha.1, ha.2]
  · nlinarith [mul_nonneg ha.1 h₁]

theorem exists_hasDerivAt_pushSlope (ha : a ∈ Ico (0 : ℝ) 1) (hw : 0 < w) (m : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (pushSlope a w) d m := by
  set x := (1 - m ^ 2) / w - 1 with hx
  have h1 : HasDerivAt (fun y : ℝ => (1 - y ^ 2) / w - 1) (-(2 * m) / w) m := by
    simpa using ((((hasDerivAt_id' m).fun_pow 2).const_sub 1).div_const w).sub_const 1
  have h2 : HasDerivAt smoothTransition (deriv smoothTransition x) x :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have h3 := (hasDerivAt_id' m).fun_mul (((h2.comp m h1).const_mul a).const_sub 1)
  refine ⟨_, ?_, h3⟩
  have hd : 0 ≤ deriv smoothTransition x := smoothTransition.monotone.deriv_nonneg
  have hs := smoothTransition.le_one x
  have hs' := smoothTransition.nonneg x
  have e : 0 ≤ m * -(a * (deriv smoothTransition x * (-(2 * m) / w))) := by
    have : m * -(a * (deriv smoothTransition x * (-(2 * m) / w))) =
        a * deriv smoothTransition x * (2 / w) * m ^ 2 := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg (mul_nonneg ha.1 hd) (by positivity)) (sq_nonneg m)
  simp only [Function.comp_apply, ← hx, one_mul]
  nlinarith [mul_le_of_le_one_right ha.1 hs, ha.2]

theorem strictMono_pushSlope (ha : a ∈ Ico (0 : ℝ) 1) (hw : 0 < w) :
    StrictMono (pushSlope a w) :=
  strictMono_of_deriv_pos fun m => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_pushSlope ha hw m
    rwa [h.deriv]

theorem exists_pushSlope_eq (ha : a ∈ Ico (0 : ℝ) 1) (hw : 0 < w) {y : ℝ} (hy : |y| ≤ 1) :
    ∃ m, |m| ≤ 1 ∧ pushSlope a w m = y := by
  have hc : Continuous (pushSlope a w) :=
    continuous_iff_continuousAt.2 fun m =>
      (exists_hasDerivAt_pushSlope ha hw m).choose_spec.2.continuousAt
  obtain ⟨m, hm, e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show y ∈ Icc (pushSlope a w (-1)) (pushSlope a w 1) by
      rw [pushSlope_of_le hw (by norm_num; exact hw.le),
        pushSlope_of_le hw (by norm_num; exact hw.le)]
      exact abs_le.1 hy)
  exact ⟨m, abs_le.2 hm, e⟩

end Slope

section Plane

variable {a w : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2)}

theorem norm_push (a w : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ‖push a w z‖ = ‖z‖ :=
  norm_point (norm_nonneg z) _

@[simp] theorem push_zero (a w : ℝ → ℝ) : push a w 0 = 0 := by
  ext i
  fin_cases i <;> simp [push, point]

theorem push_mem_domain (hz : z ∈ domain) : push a w z ∈ domain :=
  point_mem_domain (norm_pos_iff.2 (ne_zero hz)) _

theorem slope_push (hz : z ∈ domain) :
    slope (push a w z) = pushSlope (a ‖z‖) (w ‖z‖) (slope z) :=
  slope_point (norm_pos_iff.2 (ne_zero hz)) _

theorem push_of_eq_zero (hz : z ∈ domain) (h : a ‖z‖ = 0) : push a w z = z := by
  simp [push, h, pushSlope_zero, point_norm_slope hz]

theorem push_eq_twist (hw : 0 < w ‖z‖) (h : 2 * w ‖z‖ ≤ 1 - slope z ^ 2) :
    push a w z = twist 0 a z := by
  simp [push, twist, pushSlope_of_two_mul_le hw h]

/-- The boundary line stays. -/
theorem push_of_apply_zero_eq_zero (hw : 0 < w ‖z‖) (h : z 0 = 0) : push a w z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact push_zero a w
  have hsq := norm_sq z
  rw [h, zero_pow two_ne_zero, zero_add] at hsq
  have hs : slope z ^ 2 = 1 := by
    rw [slope, h, zero_add, div_pow, hsq, div_self]
    exact fun e => hz (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hsq.trans e)))
  rw [push, pushSlope_of_le hw (by rw [hs, sub_self]; exact hw.le),
    point_norm_slope (mem_domain h.ge hz)]

theorem push_apply_zero_nonneg (ha : a ‖z‖ ∈ Icc (0 : ℝ) 1) (h : 0 ≤ z 0) :
    0 ≤ push a w z 0 :=
  point_apply_zero_nonneg (norm_nonneg z) ((abs_pushSlope_le ha).trans (abs_slope_le h))

theorem push_apply_zero_pos (ha : a ‖z‖ ∈ Icc (0 : ℝ) 1) (h : 0 < z 0) : 0 < push a w z 0 :=
  point_apply_zero_pos (norm_pos_iff.2 fun e => by simp [e] at h)
    ((abs_pushSlope_le ha).trans_lt (abs_slope_lt h))

/-- The half plane is carried injectively into itself. -/
theorem injOn_push (ha : ∀ r, a r ∈ Ico (0 : ℝ) 1) (hw : ∀ r, 0 < r → 0 < w r) :
    InjOn (push a w) {z | 0 ≤ z 0} := fun z hz z' hz' e => by
  have hn : ‖z‖ = ‖z'‖ := by rw [← norm_push a w z, e, norm_push]
  rcases eq_or_ne z 0 with rfl | h0
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  have h0' : z' ≠ 0 := fun h => h0 (norm_eq_zero.1 (hn.trans (by rw [h, norm_zero])))
  have hd := mem_domain hz h0
  have hd' := mem_domain hz' h0'
  have hs := congrArg slope e
  rw [slope_push hd, slope_push hd', ← hn] at hs
  rw [← point_norm_slope hd, ← point_norm_slope hd', ← hn,
    (strictMono_pushSlope (ha _) (hw _ (norm_pos_iff.2 h0))).injective hs]

/-- The half plane is carried onto itself. -/
theorem exists_push_eq (ha : ∀ r, a r ∈ Ico (0 : ℝ) 1) (hw : ∀ r, 0 < r → 0 < w r)
    (hz : 0 ≤ z 0) : ∃ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 ∧ push a w y = z := by
  rcases eq_or_ne z 0 with rfl | h0
  · exact ⟨0, le_rfl, push_zero a w⟩
  have hr : 0 < ‖z‖ := norm_pos_iff.2 h0
  obtain ⟨m, hm, e⟩ := exists_pushSlope_eq (ha ‖z‖) (hw _ hr) (abs_slope_le hz)
  refine ⟨point ‖z‖ m, point_apply_zero_nonneg hr.le hm, ?_⟩
  rw [push, norm_point hr.le, slope_point hr, e, point_norm_slope (mem_domain hz h0)]

end Plane

section Smooth

variable {A : ℝ × ℝ → ℝ} {w : ℝ → ℝ}

/-- The map of the norm and the slope smoothly depends on the parameter. -/
theorem contDiffOn_pushSlope (hA : ContDiff ℝ ∞ A) (hw : ContDiffOn ℝ ∞ w (Ioi 0))
    (hw0 : ∀ r, 0 < r → 0 < w r) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => pushSlope (A (x.1, x.2.1)) (w x.2.1) x.2.2)
      {x | 0 < x.2.1} := by
  have hwc : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => w x.2.1) {x | 0 < x.2.1} :=
    hw.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun x hx => hx
  have hm : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.2.2) {x | 0 < x.2.1} :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hAc : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => A (x.1, x.2.1)) {x | 0 < x.2.1} :=
    (hA.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).contDiffOn
  exact hm.mul (contDiffOn_const.sub (hAc.mul (smoothTransition.contDiff.comp_contDiffOn
    (((contDiffOn_const.sub (hm.pow 2)).div hwc fun x hx => (hw0 _ hx).ne').sub
      contDiffOn_const))))

/-- The pushed points depend smoothly on the point and the parameter. -/
theorem contDiffOn_push (hA : ContDiff ℝ ∞ A) (hw : ContDiffOn ℝ ∞ w (Ioi 0))
    (hw0 : ∀ r, 0 < r → 0 < w r) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => push (fun r => A (p.1, r)) w p.2)
      (univ ×ˢ domain) := by
  have hn : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ‖p.2‖) (univ ×ˢ domain) :=
    fun p hp => ((contDiffAt_norm ℝ (ne_zero hp.2)).comp p contDiffAt_snd).contDiffWithinAt
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => slope p.2) (univ ×ˢ domain) :=
    contDiffOn_slope.comp contDiff_snd.contDiffOn fun p hp => hp.2
  exact contDiff_point.comp_contDiffOn (hn.prodMk ((contDiffOn_pushSlope hA hw hw0).comp
    (contDiff_fst.contDiffOn.prodMk (hn.prodMk hs)) fun p hp => norm_pos_iff.2 (ne_zero hp.2)))

/-- The differential of a push is injective. -/
theorem injective_fderiv_push (hA : ContDiff ℝ ∞ A) (hA1 : ∀ x, A x ∈ Ico (0 : ℝ) 1)
    (hw : ContDiffOn ℝ ∞ w (Ioi 0)) (hw0 : ∀ r, 0 < r → 0 < w r) (u : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ domain) :
    Function.Injective (fderiv ℝ (push (fun r => A (u, r)) w) z) := by
  set P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun x => point x.1 x.2 with hP
  set Q : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun y => (‖y‖, slope y) with hQ
  set H : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, pushSlope (A (u, x.1)) (w x.1) x.2) with hH
  set x := Q z with hx
  have hx1 : 0 < x.1 := norm_pos_iff.2 (ne_zero hz)
  have hO : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have dP : ∀ y, HasFDerivAt P (fderiv ℝ P y) y := fun y =>
    (contDiff_point.differentiable (by simp) y).hasFDerivAt
  have dQ : ∀ y ∈ domain, HasFDerivAt Q (fderiv ℝ Q y) y := fun y hy =>
    (((contDiffAt_norm ℝ (n := ∞) (ne_zero hy)).prodMk (contDiffOn_slope.contDiffAt
      (isOpen_domain.mem_nhds hy))).differentiableAt (by simp)).hasFDerivAt
  have hHc : ContDiffOn ℝ ∞ H {x | 0 < x.1} := contDiff_fst.contDiffOn.prodMk
    ((contDiffOn_pushSlope hA hw hw0).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => hy)
  have dH : HasFDerivAt H (fderiv ℝ H x) x :=
    ((hHc.contDiffAt (hO.mem_nhds hx1)).differentiableAt (by simp)).hasFDerivAt
  have hPQ : ∀ y ∈ domain, P (Q y) = y := fun y hy => point_norm_slope hy
  have hQP : ∀ y : ℝ × ℝ, 0 < y.1 → P y ∈ domain ∧ Q (P y) = y := fun y hy =>
    ⟨point_mem_domain hy _, Prod.ext (norm_point hy.le _) (slope_point hy _)⟩
  have e1 : (fderiv ℝ P x).comp (fderiv ℝ Q z) = ContinuousLinearMap.id ℝ _ :=
    ((dP x).comp z (dQ z hz)).unique ((hasFDerivAt_id z).congr_of_eventuallyEq (f₁ := P ∘ Q)
      (eventually_of_mem (isOpen_domain.mem_nhds hz) hPQ))
  have e2 : ∀ y : ℝ × ℝ, 0 < y.1 →
      (fderiv ℝ Q (P y)).comp (fderiv ℝ P y) = ContinuousLinearMap.id ℝ _ := fun y hy =>
    ((dQ _ (hQP y hy).1).comp y (dP y)).unique ((hasFDerivAt_id y).congr_of_eventuallyEq
      (eventually_of_mem (hO.mem_nhds hy) fun y' hy' => (hQP y' hy').2))
  have hinjQ : Function.Injective (fderiv ℝ Q z) :=
    Function.LeftInverse.injective (g := fderiv ℝ P x) fun v => DFunLike.congr_fun e1 v
  have hinjP : Function.Injective (fderiv ℝ P (H x)) :=
    Function.LeftInverse.injective (g := fderiv ℝ Q (P (H x))) fun v =>
      DFunLike.congr_fun (e2 (H x) hx1) v
  have hinjH : Function.Injective (fderiv ℝ H x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hfst : (fderiv ℝ H x v).1 = v.1 := by
      have := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x dH).unique
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x))
      exact DFunLike.congr_fun this v
    have hv1 : v.1 = 0 := by rw [← hfst, hv]; rfl
    obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_pushSlope (hA1 (u, x.1)) (hw0 _ hx1) x.2
    have hline : HasDerivAt (fun t => H (x.1, t)) (fderiv ℝ H x (0, 1)) x.2 :=
      dH.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
    have he := hline.unique (HasDerivAt.prodMk (hasDerivAt_const x.2 x.1) hder)
    have hv' : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [hv1]) (by simp)
    rw [hv', map_smul, he] at hv
    have h2 := congrArg Prod.snd hv
    simp [hd.ne'] at h2
    exact Prod.ext hv1 h2
  have hpush : push (fun r => A (u, r)) w = P ∘ H ∘ Q := rfl
  rw [hpush, ((dP (H x)).comp z (dH.comp z (dQ z hz))).fderiv]
  exact hinjP.comp (hinjH.comp hinjQ)

/-- A push preserves the orientation. -/
theorem det_fderiv_push_pos (hA : ContDiff ℝ ∞ A) (hA1 : ∀ x, A x ∈ Ico (0 : ℝ) 1)
    (hA0 : ∀ r, A (0, r) = 0) (hw : ContDiffOn ℝ ∞ w (Ioi 0)) (hw0 : ∀ r, 0 < r → 0 < w r)
    (u : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ domain) :
    0 < (fderiv ℝ (push (fun r => A (u, r)) w) z).det := by
  set F : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p => push (fun r => A (p.1, r)) w p.2
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ domain) := contDiffOn_push hA hw hw0
  have hO : IsOpen (univ ×ˢ domain : Set (ℝ × EuclideanSpace ℝ (Fin 2))) :=
    isOpen_univ.prod isOpen_domain
  set D : ℝ → ℝ := fun t => (fderiv ℝ (push (fun r => A (t, r)) w) z).det with hD
  have hDc : Continuous D := by
    have e : ∀ t, fderiv ℝ (push (fun r => A (t, r)) w) z =
        (fderiv ℝ F (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ _) := fun t =>
      ((((hF.contDiffAt (hO.mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt
        (by simp)).hasFDerivAt).comp z (hasFDerivAt_prodMk_right t z)).fderiv
    have hc : Continuous fun t => fderiv ℝ F (t, z) :=
      (hF.continuousOn_fderiv_of_isOpen hO (by simp)).comp_continuous
        (continuous_id.prodMk continuous_const) fun t => ⟨mem_univ t, hz⟩
    exact ContinuousLinearMap.continuous_det.comp
      ((hc.clm_comp continuous_const).congr fun t => (e t).symm)
  have hne : ∀ t, D t ≠ 0 := fun t h => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
    exact hv0 (injective_fderiv_push hA hA1 hw hw0 t hz (hv.trans (map_zero _).symm))
  have h0 : D 0 = 1 := by
    have e : push (fun r => A (0, r)) w =ᶠ[𝓝 z] id :=
      eventually_of_mem (isOpen_domain.mem_nhds hz) fun y hy => push_of_eq_zero hy (hA0 _)
    simp [hD, e.fderiv_eq, ContinuousLinearMap.det]
  refine lt_of_not_ge fun h => ?_
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := u) (b := 0) hDc.continuousOn
    (mem_uIcc_of_le h (h0.symm ▸ zero_le_one))
  exact hne t ht

end Smooth

/-- Below a positive continuous bound on `Ioc 0 ρ` there is a smooth positive width. -/
theorem exists_width {c : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn c (Ioc 0 ρ))
    (hpos : ∀ r ∈ Ioc 0 ρ, 0 < c r) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ ∞ w (Ioi 0) ∧ (∀ r, 0 < r → 0 < w r) ∧
      ∀ r ∈ Ioc 0 ρ, w r ≤ c r := by
  have hmem : ∀ s, min (exp s) ρ ∈ Ioc 0 ρ := fun s =>
    ⟨lt_min (exp_pos s) hρ, min_le_right _ _⟩
  have hg : Continuous fun s => c (min (exp s) ρ) :=
    hc.comp_continuous (continuous_exp.min continuous_const) hmem
  obtain ⟨g, hg'⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ) (n := ⊤)
    (t := fun s => Ioc 0 (c (min (exp s) ρ))) (fun s => convex_Ioc _ _) fun s => by
      refine ⟨c (min (exp s) ρ) / 2, ?_⟩
      have h := hpos _ (hmem s)
      filter_upwards [hg.continuousAt.eventually_const_lt (half_lt_self h)] with t ht
      exact ⟨half_pos h, ht.le⟩
  refine ⟨fun r => g (log r), ?_, fun r _ => (hg' _).1, fun r hr => ?_⟩
  · exact (contMDiff_iff_contDiff.1 g.contMDiff).comp_contDiffOn
      (contDiffOn_log.mono fun r hr => (ne_of_gt hr : r ≠ 0))
  · simpa [exp_log hr.1, min_eq_left hr.2] using (hg' (log r)).2

end HalfPolar

end
