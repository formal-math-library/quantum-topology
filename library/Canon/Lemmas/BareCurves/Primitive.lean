/-
The Poincaré lemma for two-forms relative to a submanifold, with bounds.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.BareCurves.Retraction
import Canon.Lemmas.Geometry.Conifold.ChartForms

/-!
# The relative Poincaré lemma for two-forms

Let `g` be a retraction of a convex open set onto a piece of a submanifold on which a closed
two-form vanishes.  The integral of the form over the segments from `g x` to `x` is a primitive of
the form that vanishes at the points of the submanifold, also on vectors that are not tangent to it.
With bounds on the form, on its derivative and on the submanifold the primitive is Lipschitz, with a
constant that depends only on the bounds.

## Main definitions

* `BareCurves.segmentIntegrand β g`: the integrand, for a field `β` of bilinear maps.

## Main results

* `BareCurves.fderiv_integral_segmentIntegrand`: the homotopy formula.
* `BareCurves.exists_primitive_eq_zero`: the relative Poincaré lemma.
-/

open ConifoldTransition MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace BareCurves

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The integrand of the primitive of `β` along the segments from `g x` to `x`. -/
def segmentIntegrand (β : V → V →L[ℝ] V →L[ℝ] ℝ) (g : V → V) (z : V × ℝ) : V →L[ℝ] ℝ :=
  (β ((1 - z.2) • g z.1 + z.2 • z.1) (z.1 - g z.1)).comp
    ((1 - z.2) • fderiv ℝ g z.1 + z.2 • ContinuousLinearMap.id ℝ V)

variable {β : V → V →L[ℝ] V →L[ℝ] ℝ} {g : V → V} {O U : Set V}

/-- The segments stay in the domain of the form. -/
theorem mem_segment (hO : Convex ℝ O) (hUO : U ⊆ O) (hgO : MapsTo g U O) {x : V} (hx : x ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • g x + t • x ∈ O :=
  hO (hgO hx) (hUO hx) (sub_nonneg.2 ht.2) ht.1 (by ring)

/-- The integrand is smooth. -/
theorem contDiffOn_segmentIntegrand (hO : Convex ℝ O) (hβ : ContDiffOn ℝ ∞ β O) (hU : IsOpen U)
    (hUO : U ⊆ O) (hg : ContDiffOn ℝ ∞ g U) (hgO : MapsTo g U O) :
    ContDiffOn ℝ ∞ (segmentIntegrand β g) (U ×ˢ Icc (0 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : V × ℝ => g z.1) (U ×ˢ Icc (0 : ℝ) 1) :=
    hg.comp contDiffOn_fst fun z hz => hz.1
  have h2 : ContDiffOn ℝ ∞ (fun z : V × ℝ => fderiv ℝ g z.1) (U ×ˢ Icc (0 : ℝ) 1) :=
    (hg.fderiv_of_isOpen hU (by simp)).comp contDiffOn_fst fun z hz => hz.1
  have h3 : ContDiff ℝ ∞ fun z : V × ℝ => 1 - z.2 := by fun_prop
  refine ContDiffOn.clm_comp (ContDiffOn.clm_apply (hβ.comp ((h3.contDiffOn.smul h1).add
    (contDiff_snd.smul contDiff_fst).contDiffOn) fun z hz => mem_segment hO hUO hgO hz.1 hz.2)
      (contDiffOn_fst.sub h1)) ((h3.contDiffOn.smul h2).add
        (contDiff_snd.smul contDiff_const).contDiffOn)

/-- The derivative of the integrand. -/
theorem exists_hasFDerivAt_segmentIntegrand (hO : IsOpen O) (hβ : ContDiffOn ℝ ∞ β O)
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {x : V} (hx : x ∈ U) {t : ℝ}
    (hm : (1 - t) • g x + t • x ∈ O) : ∃ L : V →L[ℝ] V →L[ℝ] ℝ,
      HasFDerivAt (fun y => segmentIntegrand β g (y, t)) L x ∧ ∀ v v', L v v' =
        fderiv ℝ β ((1 - t) • g x + t • x) ((1 - t) • fderiv ℝ g x v + t • v) (x - g x)
          ((1 - t) • fderiv ℝ g x v' + t • v') +
        β ((1 - t) • g x + t • x) (v - fderiv ℝ g x v) ((1 - t) • fderiv ℝ g x v' + t • v') +
        β ((1 - t) • g x + t • x) (x - g x) ((1 - t) • fderiv ℝ (fderiv ℝ g) x v v') := by
  have h1 := ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (((hg.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h3 := ((hβ.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun y => (1 - t) • g y + t • y)
      ((1 - t) • fderiv ℝ g x + t • ContinuousLinearMap.id ℝ V) x :=
    (h1.const_smul (1 - t)).add ((hasFDerivAt_id x).const_smul t)
  have h5 : HasFDerivAt (fun y => (1 - t) • fderiv ℝ g y + t • ContinuousLinearMap.id ℝ V)
      ((1 - t) • fderiv ℝ (fderiv ℝ g) x) x := (h2.const_smul (1 - t)).add_const _
  refine ⟨_, ((h3.comp x h4).clm_apply ((hasFDerivAt_id x).sub h1)).clm_comp h5, fun v v' => ?_⟩
  simp
  ring

/-- The alternation of the derivative of the integrand is the time derivative of the form pulled
back. -/
theorem hasDerivAt_segmentForm (hO : IsOpen O) (hβ : ContDiffOn ℝ ∞ β O)
    (hs : ∀ y ∈ O, ∀ a b, β y b a = -β y a b)
    (hs' : ∀ y ∈ O, ∀ a b c, fderiv ℝ β y a c b = -fderiv ℝ β y a b c)
    (hc : ∀ y ∈ O, ∀ a b c, fderiv ℝ β y a b c + fderiv ℝ β y b c a + fderiv ℝ β y c a b = 0)
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {x : V} (hx : x ∈ U) {t : ℝ}
    (hm : (1 - t) • g x + t • x ∈ O) (v v' : V) :
    HasDerivAt (fun t : ℝ => β ((1 - t) • g x + t • x)
        ((1 - t) • fderiv ℝ g x v + t • v) ((1 - t) • fderiv ℝ g x v' + t • v'))
      (fderiv ℝ (fun y => segmentIntegrand β g (y, t)) x v v' -
        fderiv ℝ (fun y => segmentIntegrand β g (y, t)) x v' v) t := by
  have h1 : ∀ a b : V, HasDerivAt (fun t : ℝ => (1 - t) • a + t • b) (b - a) t := fun a b => by
    refine ((((hasDerivAt_id t).const_sub 1).smul_const a).add
      ((hasDerivAt_id t).smul_const b)).congr_deriv ?_
    module
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_segmentIntegrand hO hβ hU hg hx hm
  refine ((((((hβ.contDiffAt (hO.mem_nhds hm)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t (h1 (g x) x)).clm_apply
      (h1 (fderiv ℝ g x v) v)).clm_apply (h1 (fderiv ℝ g x v') v'))).congr_deriv ?_
  have h2 := ((hg.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt minSmoothness_two_le).eq v v'
  have h3 := hc _ hm (x - g x) ((1 - t) • fderiv ℝ g x v + t • v)
    ((1 - t) • fderiv ℝ g x v' + t • v')
  rw [hs' _ hm _ (x - g x)] at h3
  rw [hL.fderiv, hLv, hLv, h2, hs _ hm _ (v' - fderiv ℝ g x v')]
  simp only [add_apply, Function.comp_apply]
  linarith

/-- **The homotopy formula.**  The exterior derivative of the integral is the difference of the form
and its pull-back by `g`. -/
theorem fderiv_integral_segmentIntegrand (hO : IsOpen O) (hOc : Convex ℝ O)
    (hβ : ContDiffOn ℝ ∞ β O)
    (hs : ∀ y ∈ O, ∀ a b, β y b a = -β y a b)
    (hs' : ∀ y ∈ O, ∀ a b c, fderiv ℝ β y a c b = -fderiv ℝ β y a b c)
    (hc : ∀ y ∈ O, ∀ a b c, fderiv ℝ β y a b c + fderiv ℝ β y b c a + fderiv ℝ β y c a b = 0)
    (hU : IsOpen U) (hUc : Convex ℝ U) (hUO : U ⊆ O) (hg : ContDiffOn ℝ ∞ g U)
    (hgO : MapsTo g U O) {x : V} (hx : x ∈ U) (v v' : V) :
    fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, segmentIntegrand β g (y, t)) x v v' -
      fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, segmentIntegrand β g (y, t)) x v' v =
        β x v v' - β (g x) (fderiv ℝ g x v) (fderiv ℝ g x v') := by
  have hW := contDiffOn_segmentIntegrand hOc hβ hU hUO hg hgO
  have hκ := (ConvexPrimitive.hasFDerivWithinAt_integral hUc hU.uniqueDiffOn
    (hW.of_le (by simp)) hx).hasFDerivAt (hU.mem_nhds hx)
  set F : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun t => (fderivWithin ℝ (segmentIntegrand β g)
    (U ×ˢ Icc 0 1) (x, t)).comp (ContinuousLinearMap.inl ℝ V ℝ)
  have hFi : IntervalIntegrable F volume 0 1 :=
    ((((hW.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderivWithin
      (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)) le_rfl).comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      fun t ht => ⟨hx, ht⟩).clm_comp continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, F t = fderiv ℝ (fun y => segmentIntegrand β g (y, t)) x :=
    fun t ht => ((HasFDerivWithinAt.comp (g := segmentIntegrand β g) x
      ((hW.differentiableOn (by simp)) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
      (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt fun y hy =>
        show (y, t) ∈ U ×ˢ Icc (0 : ℝ) 1 from ⟨hy, ht⟩).hasFDerivAt (hU.mem_nhds hx)).fderiv.symm
  have hi : ∀ a b : V, IntervalIntegrable (fun t => F t a b) volume 0 1 := fun a b =>
    ⟨(hFi.1.apply_continuousLinearMap a).apply_continuousLinearMap b,
      (hFi.2.apply_continuousLinearMap a).apply_continuousLinearMap b⟩
  have hev : ∀ a b : V, (∫ t in (0 : ℝ)..1, F t) a b = ∫ t in (0 : ℝ)..1, F t a b := fun a b =>
    (((ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) a)).intervalIntegral_comp_comm hFi).symm
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => β ((1 - t) • g x + t • x)
      ((1 - t) • fderiv ℝ g x v + t • v) ((1 - t) • fderiv ℝ g x v' + t • v'))
        (F t v v' - F t v' v) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    rw [hF t ht]
    exact hasDerivAt_segmentForm hO hβ hs hs' hc hU hg hx (mem_segment hOc hUO hgO hx ht) v v'
  rw [hκ.fderiv, hev, hev, ← intervalIntegral.integral_sub (hi v v') (hi v' v),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hi v v').sub (hi v' v))]
  simp

/-- The integrand is Lipschitz. -/
theorem norm_segmentIntegrand_sub_le (hO : Convex ℝ O) (hUO : U ⊆ O) (hgO : MapsTo g U O) {c : ℝ}
    (hc : 1 ≤ c) (hβ : ∀ y ∈ O, ‖β y‖ ≤ c)
    (hβ' : ∀ y ∈ O, ∀ y' ∈ O, ‖β y - β y'‖ ≤ c * ‖y - y'‖) (hg0 : ∀ x ∈ U, ‖x - g x‖ ≤ c)
    (hg : ∀ x ∈ U, ∀ x' ∈ U, ‖g x - g x'‖ ≤ c * ‖x - x'‖) (hg1 : ∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ c)
    (hg2 : ∀ x ∈ U, ∀ x' ∈ U, ‖fderiv ℝ g x - fderiv ℝ g x'‖ ≤ c * ‖x - x'‖) {x x' : V}
    (hx : x ∈ U) (hx' : x' ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖segmentIntegrand β g (x, t) - segmentIntegrand β g (x', t)‖ ≤ 4 * c ^ 4 * ‖x - x'‖ := by
  have hc0 : 0 < c := by linarith
  have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  -- convex combinations keep the bounds
  have hcv : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a a' : W} {d : ℝ}, ‖a‖ ≤ d →
      ‖a'‖ ≤ d → ‖(1 - t) • a + t • a'‖ ≤ d := fun {W} _ _ {a a' d} ha ha' => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left ha ht1, mul_le_mul_of_nonneg_left ha' ht.1]
  set H : V → V := fun x => (1 - t) • g x + t • x
  set D : V → V →L[ℝ] V := fun x => (1 - t) • fderiv ℝ g x + t • ContinuousLinearMap.id ℝ V
  have hxx : ‖x - x'‖ ≤ c * ‖x - x'‖ := le_mul_of_one_le_left (norm_nonneg _) hc
  have hH : ‖H x - H x'‖ ≤ c * ‖x - x'‖ := by
    rw [show H x - H x' = (1 - t) • (g x - g x') + t • (x - x') by simp only [H]; module]
    exact hcv (hg x hx x' hx') hxx
  have hD : ‖D x‖ ≤ c := hcv (hg1 x hx) (ContinuousLinearMap.norm_id_le.trans hc)
  have hD' : ‖D x - D x'‖ ≤ c * ‖x - x'‖ := by
    rw [show D x - D x' = (1 - t) • (fderiv ℝ g x - fderiv ℝ g x') + t • 0 by
      simp only [D]; module]
    exact hcv (hg2 x hx x' hx') (by rw [norm_zero]; positivity)
  have hu : ‖(x - g x) - (x' - g x')‖ ≤ 2 * c * ‖x - x'‖ := by
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith [hg x hx x' hx']
  have hm := mem_segment hO hUO hgO hx ht
  have hm' := mem_segment hO hUO hgO hx' ht
  have h1 : segmentIntegrand β g (x, t) - segmentIntegrand β g (x', t) =
      ((β (H x) - β (H x')) (x - g x)).comp (D x) +
        (β (H x') ((x - g x) - (x' - g x'))).comp (D x) +
          (β (H x') (x' - g x')).comp (D x - D x') := ContinuousLinearMap.ext fun v => by
    simp [segmentIntegrand, H, D]
    ring
  rw [h1]
  calc _ ≤ c * (c * ‖x - x'‖) * c * c + c * (2 * c * ‖x - x'‖) * c + c * c * (c * ‖x - x'‖) := by
        refine (norm_add₃_le ..).trans (add_le_add_three ?_ ?_ ?_)
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          exacts [(hβ' _ hm _ hm').trans (by gcongr), hg0 x hx]
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hβ _ hm')
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          exacts [hβ _ hm', hg0 x' hx']
    _ = (c ^ 4 + 3 * c ^ 3) * ‖x - x'‖ := by ring
    _ ≤ 4 * c ^ 4 * ‖x - x'‖ := by
        gcongr
        linarith [pow_le_pow_right₀ hc (show 3 ≤ 4 by norm_num)]

variable (V) in
/-- **Relative Poincaré lemma.**  A closed two-form has, near a point of a submanifold on which it
vanishes, a primitive that vanishes at the points of the submanifold, with bounds.  For `m = 0` the
submanifold is a point. -/
theorem exists_primitive_eq_zero (m : ℕ) (B : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r > 0, ∃ r' > 0, ∃ C,
    ∀ (τ : V → V [⋀^Fin 2]→L[ℝ] ℝ) (G : EuclideanSpace ℝ (Fin m) → V)
      (P : V →L[ℝ] EuclideanSpace ℝ (Fin m)),
    ContDiffOn ℝ ∞ τ (ball (G 0) r₀) →
    (∀ x ∈ ball (G 0) r₀, extDeriv τ x = 0 ∧ ‖τ x‖ ≤ B ∧ ‖fderiv ℝ τ x‖ ≤ B) →
    ContDiffOn ℝ ∞ G (ball 0 1) →
    (∀ y ∈ ball 0 1, ‖fderiv ℝ G y‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ B) →
    (∀ v, P (fderiv ℝ G 0 v) = v) → ‖P‖ ≤ B →
    (∀ y ∈ ball 0 1, ∀ v v', τ (G y) ![fderiv ℝ G y v, fderiv ℝ G y v'] = 0) →
    ∃ κ : V → V →L[ℝ] ℝ, ContDiffOn ℝ ∞ κ (ball (G 0) r) ∧
      (∀ x ∈ ball (G 0) r, ∀ v v', τ x ![v, v'] = fderiv ℝ κ x v v' - fderiv ℝ κ x v' v) ∧
      (∀ x ∈ ball (G 0) r, ∀ x' ∈ ball (G 0) r, ‖κ x - κ x'‖ ≤ C * ‖x - x'‖) ∧
      ∀ y ∈ ball 0 r', G y ∈ ball (G 0) r → κ (G y) = 0 := by
  set b : ℝ := |B| + 1
  have hb : 1 ≤ b := by simp [b]
  have hBb : B ≤ b := (le_abs_self B).trans (by simp [b])
  have hb0 : 0 < b := by linarith
  set c : ℝ := 12 * b ^ 5 with hcd
  have hb5 : b ≤ b ^ 5 := le_self_pow₀ hb (by norm_num)
  have hc : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  set r : ℝ := min (8 * b ^ 3)⁻¹ (r₀ / c)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (inv_le_one_of_one_le₀ (by
    linarith [one_le_pow₀ hb (n := 3)]))
  have hrc : c * r ≤ r₀ := by
    have := min_le_right (8 * b ^ 3)⁻¹ (r₀ / c)
    rwa [le_div_iff₀ hc0, mul_comm] at this
  refine ⟨r, hr, (2 * b ^ 2)⁻¹, by positivity, 4 * (2 * c) ^ 4,
    fun τ G P hτ hτb hG hGb hP hPb hv => ?_⟩
  obtain ⟨g, hg, hg1, hg2, hgG, hfix⟩ := exists_retraction hb hG
    (fun y hy => ⟨(hGb y hy).1.trans hBb, (hGb y hy).2.trans hBb⟩) hP (hPb.trans hBb)
  have hUR : ball (G 0) r ⊆ ball (G 0) (8 * b ^ 3)⁻¹ := ball_subset_ball (min_le_left _ _)
  set U := ball (G 0) r
  set O := ball (G 0) r₀
  have hUO : U ⊆ O := ball_subset_ball ((le_mul_of_one_le_left hr.le hc).trans hrc)
  have h0U : G 0 ∈ U := mem_ball_self hr
  have hg0 : g (G 0) = G 0 := hfix 0 (mem_ball_self (by positivity)) (hUR h0U)
  have hgU := hg.mono hUR
  have hg1' : ∀ x ∈ U, ‖fderiv ℝ g x‖ ≤ c := fun x hx => hg1 x (hUR hx)
  have hg2' : ∀ x ∈ U, ∀ x' ∈ U, ‖fderiv ℝ g x - fderiv ℝ g x'‖ ≤ c * ‖x - x'‖ :=
    fun x hx x' hx' => hg2 x (hUR hx) x' (hUR hx')
  have hgl : ∀ x ∈ U, ∀ x' ∈ U, ‖g x - g x'‖ ≤ c * ‖x - x'‖ := fun x hx x' hx' =>
    (convex_ball (G 0) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hgU.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      hg1' hx' hx
  have hgc : ∀ x ∈ U, ‖g x - G 0‖ < c * r := fun x hx => by
    have := hgl x hx _ h0U
    rw [hg0] at this
    exact this.trans_lt (by gcongr; exact mem_ball_iff_norm.1 hx)
  have hgO : MapsTo g U O := fun x hx => mem_ball_iff_norm.2 ((hgc x hx).trans_le hrc)
  -- the form as a field of bilinear maps
  set Q := pullbackBilinear (ContinuousLinearMap.id ℝ V)
  have hQ : ∀ (η : V [⋀^Fin 2]→L[ℝ] ℝ) v w, Q η v w = η ![v, w] := fun η v w =>
    pullbackBilinear_apply _ η v w
  have hQn : ∀ η, ‖Q η‖ ≤ ‖η‖ := fun η =>
    ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun v w => by
      rw [hQ]
      simpa [Fin.prod_univ_two, mul_assoc] using η.le_opNorm ![v, w]
  have hd : ∀ y ∈ O, DifferentiableAt ℝ τ y := fun y hy =>
    (hτ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have hβ : ContDiffOn ℝ ∞ (fun y => Q (τ y)) O := Q.contDiff.comp_contDiffOn hτ
  have hβ' : ∀ y ∈ O, ∀ a, fderiv ℝ (fun y => Q (τ y)) y a = Q (fderiv ℝ τ y a) := fun y hy a =>
    DFunLike.congr_fun (Q.hasFDerivAt.comp y (hd y hy).hasFDerivAt).fderiv a
  have hs : ∀ η a b, Q η b a = -Q η a b := pullbackBilinear_antisymm _
  have hcl : ∀ y ∈ O, ∀ a b c, fderiv ℝ (fun y => Q (τ y)) y a b c +
      fderiv ℝ (fun y => Q (τ y)) y b c a + fderiv ℝ (fun y => Q (τ y)) y c a b = 0 :=
    fun y hy a b c => by
    rw [← ContinuousLinearMap.extDeriv_toTwoForm ((hβ.contDiffAt
      (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)) (fun y u v => hs _ u v),
      Manifold.extDeriv_self]
    simp only [Q, toTwoForm_pullbackBilinear]
    exact DFunLike.congr_fun (hτb y hy).1 ![a, b, c]
  have hUc : Convex ℝ U := convex_ball _ _
  have hOc : Convex ℝ O := convex_ball _ _
  have hW := contDiffOn_segmentIntegrand hOc hβ isOpen_ball hUO hgU hgO
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, segmentIntegrand (fun y => Q (τ y)) g (x, t),
    ConvexPrimitive.contDiffOn_parametric_integral hUc isOpen_ball.uniqueDiffOn hW,
    fun x hx v v' => ?_, fun x hx x' hx' => ?_, fun y hy hGy => ?_⟩
  · rw [fderiv_integral_segmentIntegrand isOpen_ball hOc hβ (fun y _ => hs _)
      (fun y hy a b c => by rw [hβ' y hy, hs]) hcl isOpen_ball hUc hUO hgU hgO hx, hQ]
    obtain ⟨y, hy, hxy, hyv⟩ := hgG x (hUR hx)
    obtain ⟨w, hw⟩ := hyv v
    obtain ⟨w', hw'⟩ := hyv v'
    rw [hxy, hw, hw', hQ, hv y hy, sub_zero]
  · have hi : ∀ x ∈ U, IntervalIntegrable (fun t => segmentIntegrand (fun y => Q (τ y)) g (x, t))
        volume 0 1 := fun x hx => (hW.continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      fun t ht => ⟨hx, ht⟩).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_sub (hi x hx) (hi x' hx')]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * (2 * c) ^ 4 * ‖x - x'‖)
      fun t ht => ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    refine norm_segmentIntegrand_sub_le hOc hUO hgO (by linarith) (fun y hy => ?_)
      (fun y hy y' hy' => ?_) (fun x hx => ?_) (fun x hx x' hx' => (hgl x hx x' hx').trans ?_)
      (fun x hx => (hg1' x hx).trans ?_) (fun x hx x' hx' => (hg2' x hx x' hx').trans ?_) hx hx'
      (Ioc_subset_Icc_self ht)
    · exact (hQn _).trans ((hτb y hy).2.1.trans (by linarith))
    · rw [← map_sub]
      refine (hQn _).trans ((hOc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd
        (fun z hz => (hτb z hz).2.2) hy' hy).trans ?_)
      gcongr
      linarith
    · rw [← sub_sub_sub_cancel_right _ _ (G 0)]
      refine (norm_sub_le _ _).trans ?_
      linarith [hgc x hx, mem_ball_iff_norm.1 hx, mul_le_of_le_one_right hc0.le hr1]
    · gcongr
      linarith
    · linarith
    · gcongr
      linarith
  · simp [segmentIntegrand, hfix y hy (hUR hGy)]

end BareCurves
