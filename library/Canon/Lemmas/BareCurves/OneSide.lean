/-
A maximum principle for holomorphic curves near a real subspace.
-/
import Canon.Lemmas.BareCurves.HolomorphicFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Holomorphic curves on one side of a hypersurface

Let `g` be a holomorphic curve in a ball of `ℂ³`, for an almost complex structure near the standard
one, which is real along its boundary.  The function `|Im x|² - Im x₁` is subharmonic along `g` and
zero along the boundary, so it is not positive, unless `g` is constant.  The proof is Stokes'
theorem for the one-form `κ · dg` with `κ = - φ(h) dh ∘ J`, where `h` is this function and `φ` is a
smooth function that is positive exactly on the positive numbers.

## Main result

* `BareCurves.eq_of_im_lt`
-/

open Complex Filter Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The sum of the squares of the imaginary parts, as a bilinear form. -/
private def imForm : ℂ × (Fin 2 → ℂ) →L[ℝ] ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ :=
  (imCLM ∘L .fst ℝ ℂ (Fin 2 → ℂ)).smulRight (imCLM ∘L .fst ℝ ℂ (Fin 2 → ℂ)) +
    ∑ j, (imCLM ∘L .proj j ∘L .snd ℝ ℂ (Fin 2 → ℂ)).smulRight
      (imCLM ∘L .proj j ∘L .snd ℝ ℂ (Fin 2 → ℂ))

private theorem imForm_apply (x y : ℂ × (Fin 2 → ℂ)) :
    imForm x y = x.1.im * y.1.im + ∑ j, (x.2 j).im * (y.2 j).im := by
  simp [imForm]

/-- The derivative of the function `|Im x|² - Im x₁`. -/
private def heightDeriv (x : ℂ × (Fin 2 → ℂ)) : ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ :=
  (2 : ℝ) • imForm x - imCLM ∘L .fst ℝ ℂ (Fin 2 → ℂ)

private theorem hasFDerivAt_height (x : ℂ × (Fin 2 → ℂ)) :
    HasFDerivAt (fun x => imForm x x - x.1.im) (heightDeriv x) x := by
  refine ((imForm.hasFDerivAt.clm_apply (hasFDerivAt_id x)).sub
    (imCLM ∘L .fst ℝ ℂ (Fin 2 → ℂ)).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [heightDeriv, imForm_apply, Fin.sum_univ_two]
  ring

private theorem abs_im_le (x : ℂ × (Fin 2 → ℂ)) : |x.1.im| ≤ ‖x‖ ∧ ∀ j, |(x.2 j).im| ≤ ‖x‖ :=
  ⟨(abs_im_le_norm _).trans (norm_fst_le x), fun j =>
    (abs_im_le_norm _).trans ((norm_le_pi_norm _ j).trans (norm_snd_le x))⟩

private theorem abs_heightDeriv_le {x : ℂ × (Fin 2 → ℂ)} (hx : ‖x‖ ≤ 1) (v : ℂ × (Fin 2 → ℂ)) :
    |heightDeriv x v| ≤ 7 * ‖v‖ := by
  have h {a b : ℝ} (ha : |a| ≤ ‖x‖) (hb : |b| ≤ ‖v‖) : |a * b| ≤ ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_mul (ha.trans hx) hb (abs_nonneg b) zero_le_one).trans_eq (one_mul _)
  have h0 := abs_le.1 (abs_im_le v).1
  have h1 := abs_le.1 (h (abs_im_le x).1 (abs_im_le v).1)
  have h2 := abs_le.1 (h ((abs_im_le x).2 0) ((abs_im_le v).2 0))
  have h3 := abs_le.1 (h ((abs_im_le x).2 1) ((abs_im_le v).2 1))
  have h4 : heightDeriv x v = 2 * (x.1.im * v.1.im + ((x.2 0).im * (v.2 0).im +
      (x.2 1).im * (v.2 1).im)) - v.1.im := by
    simp [heightDeriv, imForm_apply]
  rw [h4, abs_le]
  constructor <;> linarith

private theorem sq_norm_le {z w : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hw : ‖w - I * z‖ ≤ r / 100) :
    ‖z‖ ^ 2 ≤ z.im ^ 2 + w.im ^ 2 + r ^ 2 / 50 := by
  have h1 := abs_le.1 ((abs_re_le_norm z).trans hz)
  have h2 := (abs_im_le_norm _).trans hw
  have h3 : w.im = z.re + (w - I * z).im := by simp
  set δ := (w - I * z).im
  rw [← normSq_eq_norm_sq, normSq_apply, h3]
  have h4 : |z.re * δ| ≤ r * (r / 100) := by
    rw [abs_mul]
    exact mul_le_mul ((abs_re_le_norm z).trans hz) h2 (abs_nonneg δ) ((norm_nonneg z).trans hz)
  nlinarith [(abs_le.1 h4).1, sq_nonneg δ]

private theorem sq_norm_le_imForm {a b : ℂ × (Fin 2 → ℂ)} (h : ‖b - I • a‖ ≤ 1 / 100 * ‖a‖) :
    49 / 50 * ‖a‖ ^ 2 ≤ imForm a a + imForm b b := by
  rw [one_div_mul_eq_div] at h
  have h1 := sq_norm_le (norm_fst_le a) ((norm_fst_le (b - I • a)).trans h)
  have h2 (j) := sq_norm_le ((norm_le_pi_norm _ j).trans (norm_snd_le a))
    ((norm_le_pi_norm _ j).trans ((norm_snd_le (b - I • a)).trans h))
  have h3 : imForm a a + imForm b b = a.1.im ^ 2 + b.1.im ^ 2 + ((a.2 0).im ^ 2 + (b.2 0).im ^ 2 +
      ((a.2 1).im ^ 2 + (b.2 1).im ^ 2)) := by
    simp only [imForm_apply, Fin.sum_univ_two]
    ring
  have h4 := sq_nonneg a.1.im
  have h5 := sq_nonneg b.1.im
  have h6 (j) := sq_nonneg (a.2 j).im
  have h7 (j) := sq_nonneg (b.2 j).im
  have h8 : ‖a‖ ≤ √(imForm a a + imForm b b + ‖a‖ ^ 2 / 50) := by
    refine norm_prod_le_iff.2 ⟨Real.le_sqrt_of_sq_le ?_,
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => Real.le_sqrt_of_sq_le ?_⟩
    · linarith [h6 0, h6 1, h7 0, h7 1]
    · fin_cases j
      · exact (h2 0).trans (by linarith [h6 1, h7 1])
      · exact (h2 1).trans (by linarith [h6 0, h7 0])
  have h9 := pow_le_pow_left₀ (norm_nonneg a) h8 2
  rw [Real.sq_sqrt (by linarith [h6 0, h6 1, h7 0, h7 1, sq_nonneg ‖a‖])] at h9
  linarith

/-- The primitive of a form that is not negative along holomorphic curves. -/
private def primitive (J : ℂ × (Fin 2 → ℂ) → ℂ × (Fin 2 → ℂ) →L[ℝ] ℂ × (Fin 2 → ℂ))
    (x : ℂ × (Fin 2 → ℂ)) : ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ :=
  -expNegInvGlue (imForm x x - x.1.im) • (heightDeriv x ∘L J x)

variable {J : ℂ × (Fin 2 → ℂ) → ℂ × (Fin 2 → ℂ) →L[ℝ] ℂ × (Fin 2 → ℂ)}

private theorem le_fderiv_primitive (hJ : ContDiffOn ℝ ∞ J (ball 0 1))
    (hJ2 : ∀ x ∈ ball 0 1, ∀ v, J x (J x v) = -v)
    (hJi : ∀ x ∈ ball 0 1, ∀ v, ‖J x v - I • v‖ ≤ 1 / 100 * ‖v‖)
    (hJL : LipschitzOnWith (1 / 100) J (ball 0 1)) {x : ℂ × (Fin 2 → ℂ)} (hx : x ∈ ball 0 1)
    (a : ℂ × (Fin 2 → ℂ)) : expNegInvGlue (imForm x x - x.1.im) * ‖a‖ ^ 2 ≤
      fderiv ℝ (primitive J) x a (J x a) - fderiv ℝ (primitive J) x (J x a) a := by
  have h1 := ((hJ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt heightDeriv ((2 : ℝ) • imForm) x :=
    (imForm.hasFDerivAt.const_smul (2 : ℝ)).sub_const _
  have h3 := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp)
    (imForm x x - x.1.im)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_height x)
  have h4 : fderiv ℝ (primitive J) x = _ := (h3.neg.smul (h2.clm_comp h1)).fderiv
  have h5 (v w : ℂ × (Fin 2 → ℂ)) : fderiv ℝ (primitive J) x v w =
      -(deriv expNegInvGlue (imForm x x - x.1.im) * heightDeriv x v * heightDeriv x (J x w)) -
        expNegInvGlue (imForm x x - x.1.im) *
          (heightDeriv x (fderiv ℝ J x v w) + 2 * imForm v (J x w)) := by
    rw [h4]
    simp
    ring
  set b := J x a
  have h6 : 49 / 50 * ‖a‖ ^ 2 ≤ imForm a a + imForm b b := sq_norm_le_imForm (hJi x hx a)
  have h7 : ‖fderiv ℝ J x‖ ≤ 1 / 100 := h1.le_of_lipschitzOn (isOpen_ball.mem_nhds hx) hJL
  have h8 : ‖b‖ ≤ 101 / 100 * ‖a‖ := by
    have h9 := norm_le_norm_add_norm_sub' b (I • a)
    rw [norm_smul, norm_I, one_mul] at h9
    linarith [hJi x hx a]
  have h9 {v w : ℂ × (Fin 2 → ℂ)} (h : ‖v‖ * ‖w‖ ≤ 101 / 100 * ‖a‖ ^ 2) :
      |heightDeriv x (fderiv ℝ J x v w)| ≤ 1 / 10 * ‖a‖ ^ 2 := by
    refine (abs_heightDeriv_le (mem_ball_zero_iff.1 hx).le _).trans ?_
    have h10 : ‖fderiv ℝ J x v w‖ ≤ 1 / 100 * (‖v‖ * ‖w‖) := by
      rw [← mul_assoc]
      exact ((fderiv ℝ J x v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
        (((fderiv ℝ J x).le_opNorm v).trans (mul_le_mul_of_nonneg_right h7 (norm_nonneg v)))
        (norm_nonneg w))
    linarith [sq_nonneg ‖a‖]
  have h10 := mul_le_mul_of_nonneg_left h8 (norm_nonneg a)
  have h11 := (abs_le.1 (h9 (v := a) (w := b) (by linarith))).2
  have h12 := (abs_le.1 (h9 (v := b) (w := a) (by linarith))).1
  have h13 : 0 ≤ deriv expNegInvGlue (imForm x x - x.1.im) := expNegInvGlue.monotone.deriv_nonneg
  rw [h5, h5, hJ2 x hx, map_neg, map_neg]
  have h14 := mul_nonneg h13
    (add_nonneg (sq_nonneg (heightDeriv x a)) (sq_nonneg (heightDeriv x b)))
  have h15 := mul_le_mul_of_nonneg_left (show ‖a‖ ^ 2 ≤ 2 * (imForm a a + imForm b b) -
    heightDeriv x (fderiv ℝ J x a b) + heightDeriv x (fderiv ℝ J x b a) by
      linarith [sq_nonneg ‖a‖])
    (expNegInvGlue.nonneg (imForm x x - x.1.im))
  linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- **A maximum principle.**  Let `g` be a holomorphic curve that is real along the boundary, and
let the function `|Im g|² - Im g₁` be positive at no point outside a compact set.  Then `g` is
constant on the component of every point where this function is positive. -/
theorem eq_of_im_lt [CompactSpace S] {O K : Set S} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {g : S → ℂ × (Fin 2 → ℂ)} (hg : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞ g O)
    (hJ : ContDiffOn ℝ ∞ J (ball 0 1)) (hJ2 : ∀ x ∈ ball 0 1, ∀ v, J x (J x v) = -v)
    (hJi : ∀ x ∈ ball 0 1, ∀ v, ‖J x v - I • v‖ ≤ 1 / 100 * ‖v‖)
    (hJL : LipschitzOnWith (1 / 100) J (ball 0 1)) (hm : MapsTo g O (ball 0 1))
    (he : ∀ p ∈ O, partialDeriv g 0 p = J (g p) (partialDeriv g 1 p))
    (hb : ∀ p ∈ O, p ∈ (𝓡∂ 2).boundary S → star (g p) = g p)
    (h0 : ∀ p ∈ O, p ∉ K → (g p).1.im ^ 2 + ∑ j, ((g p).2 j).im ^ 2 ≤ (g p).1.im)
    {p : S} (hp : p ∈ O) (h : (g p).1.im < (g p).1.im ^ 2 + ∑ j, ((g p).2 j).im ^ 2) :
    ∀ q ∈ connectedComponent p, q ∈ O ∧ g q = g p := by
  have hI (x : ℂ × (Fin 2 → ℂ)) : x.1.im ^ 2 + ∑ j, (x.2 j).im ^ 2 = imForm x x := by
    simp only [imForm_apply, sq]
  simp only [hI] at h h0
  have hgd (q) (hq : q ∈ O) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) g q :=
    (hg.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)
  have h1 : ContDiff ℝ ∞ fun x : ℂ × (Fin 2 → ℂ) => -expNegInvGlue (imForm x x - x.1.im) :=
    (expNegInvGlue.contDiff.comp ((imForm.contDiff.clm_apply contDiff_id).sub
      (imCLM ∘L .fst ℝ ℂ (Fin 2 → ℂ)).contDiff)).neg
  have hP : ContDiffOn ℝ ∞ (primitive J) (ball 0 1) := h1.contDiffOn.smul
    (((imForm.contDiff.const_smul (2 : ℝ)).sub contDiff_const).contDiffOn.clm_comp hJ)
  set κ : S → ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ := O.indicator fun q => primitive J (g q)
  have hκ0 (q) (hq : q ∉ K) : κ q = 0 := by
    by_cases hqO : q ∈ O
    · simp only [κ, indicator_of_mem hqO, primitive,
        expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (h0 q hqO hq)), neg_zero, zero_smul]
    · exact indicator_of_notMem hqO _
  have hκK (q) (hq : q ∉ K) : κ =ᶠ[𝓝 q] fun _ => 0 :=
    (hK.isClosed.isOpen_compl.eventually_mem hq).mono hκ0
  have hκO (q) (hq : q ∈ O) : κ =ᶠ[𝓝 q] fun q => primitive J (g q) :=
    eqOn_indicator.eventuallyEq_of_mem (hO.mem_nhds hq)
  obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2) (n := ⊤)
    hO.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKO)
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞ fun q => χ q • g q := fun q => by
    by_cases hq : q ∈ O
    · exact χ.contMDiff.contMDiffAt.smul (hg.contMDiffAt (hO.mem_nhds hq))
    · exact (contMDiffAt_const (c := 0)).congr_of_eventuallyEq
        ((eventually_nhdsSet_iff_forall.1 h1 q hq).mono fun x hx => by simp [hx])
  have hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ) ∞ κ := fun q => by
    by_cases hq : q ∈ K
    · exact ((hP.contDiffAt (isOpen_ball.mem_nhds (hm (hKO hq)))).contMDiffAt.comp q
        (hg.contMDiffAt (hO.mem_nhds (hKO hq)))).congr_of_eventuallyEq (hκO q (hKO hq))
    · exact contMDiffAt_const.congr_of_eventuallyEq (hκK q hq)
  have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f f' : S → V} {q : S}
      (h : f =ᶠ[𝓝 q] f') (j : Fin 2) : partialDeriv f j q = partialDeriv f' j q :=
    congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] V => T _) h.mfderiv_eq
  have hκd (q) (hq : q ∈ K) (j : Fin 2) : partialDeriv κ j q =
      fderiv ℝ (primitive J) (g q) (partialDeriv g j q) := (hd (hκO q (hKO hq)) j).trans
    (partialDeriv_comp_fderiv ((hP.contDiffAt (isOpen_ball.mem_nhds (hm (hKO hq)))).differentiableAt
      (by simp)) (hgd q (hKO hq)) j)
  have hfd (q) (hq : q ∈ K) (j : Fin 2) : partialDeriv (fun q => χ q • g q) j q =
      partialDeriv g j q :=
    hd ((eventually_nhdsSet_iff_forall.1 h2 q hq).mono fun x hx => by simp [hx]) j
  have h3 (q) (hq : q ∈ K) := le_fderiv_primitive hJ hJ2 hJi hJL (hm (hKO hq)) (partialDeriv g 1 q)
  -- the derivative of `g` is zero where the function is positive
  have h4 (q) (hq : q ∈ K) : expNegInvGlue (imForm (g q) (g q) - (g q).1.im) *
      ‖partialDeriv g 1 q‖ ^ 2 ≤ 0 := by
    have h5 := wedge_eq_zero_of_nonneg hf hκ (fun x hx => ?_) (fun x => ?_) q
    · rw [hκd q hq, hκd q hq, hfd q hq, hfd q hq, he q (hKO hq)] at h5
      exact (h3 q hq).trans_eq (sub_eq_zero.2 h5)
    · by_cases hxO : x ∈ O
      · have h6 := hb x hxO hx
        have h7 (z : ℂ) (hz : star z = z) : z.im = 0 := conj_eq_iff_im.1 hz
        have h8 : imForm (g x) (g x) - (g x).1.im = 0 := by
          simp [imForm_apply, h7 _ (congrArg Prod.fst h6),
            fun j => h7 _ (congrFun (congrArg Prod.snd h6) j)]
        simp only [κ, indicator_of_mem hxO, primitive, h8, expNegInvGlue.zero, neg_zero, zero_smul,
          zero_apply]
      · rw [hκ0 x fun hx => hxO (hKO hx), zero_apply]
    · by_cases hx : x ∈ K
      · rw [hκd x hx, hκd x hx, hfd x hx, hfd x hx, he x (hKO hx)]
        exact (mul_nonneg (expNegInvGlue.nonneg _) (sq_nonneg _)).trans (h3 x hx)
      · have h6 (j : Fin 2) : partialDeriv κ j x = 0 := by
          rw [hd (hκK x hx) j]
          exact DFunLike.congr_fun mfderiv_const _
        simp [h6]
  set W := O ∩ g ⁻¹' {x | x.1.im < imForm x x}
  have hW : IsOpen W :=
    hg.continuousOn.isOpen_inter_preimage hO (isOpen_lt (by fun_prop) (by fun_prop))
  have hWK : W ⊆ K := fun q hq => by_contra fun h => (h0 q hq.1 h).not_gt hq.2
  have h5 (q) (hq : q ∈ W) : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) g q = 0 := by
    have h6 : partialDeriv g 1 q = 0 := norm_eq_zero.1 (sq_nonpos_iff _ |>.1
      (nonpos_of_mul_nonpos_right (h4 q (hWK hq)) (expNegInvGlue.pos_of_pos (sub_pos.2 hq.2))))
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    fin_cases i
    · exact (he q hq.1).trans ((congrArg _ h6).trans (map_zero _))
    · exact h6
  have h6 : IsClopen (K ∩ g ⁻¹' {g p}) := by
    refine ⟨(hg.continuousOn.mono hKO).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton,
      isOpen_iff_eventually.2 fun q hq => ?_⟩
    have hqW : q ∈ W := ⟨hKO hq.1, by rw [mem_preimage, show g q = g p from hq.2]; exact h⟩
    filter_upwards [eventually_eq_of_mfderiv_eq_zero hW (fun y hy => hgd y hy.1) h5 hqW,
      hW.mem_nhds hqW] with x hx hxW
    exact ⟨hWK hxW, hx.trans hq.2⟩
  exact fun q hq => (h6.connectedComponent_subset ⟨hWK ⟨hp, h⟩, rfl⟩ hq).imp_left fun h => hKO h

end BareCurves
