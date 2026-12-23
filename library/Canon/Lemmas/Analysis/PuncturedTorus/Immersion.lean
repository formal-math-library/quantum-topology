/-
The periodic immersion of the punctured space.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Line
import Canon.Lemmas.Analysis.PuncturedTorus.Squeeze
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The immersion of the punctured torus

In every positive dimension Euclidean space without the half-integral lattice has a bounded
periodic immersion into itself which is the identity near the origin.

## Main results

* `PuncturedTorus.exists_periodic_immersion`.
-/

open Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace PuncturedTorus

variable {m n : ℕ}

theorem puncDist_pos_of_norm_lt [NeZero n] {x : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ < 1 / 2) :
    0 < puncDist x := by
  refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
  have h0 : x 0 = (⌊x 0⌋ : ℝ) + 1 / 2 := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y 0) e
  have hlt : |x 0| < 1 / 2 := (PiLp.norm_apply_le x 0).trans_lt h
  have hf : ⌊x 0⌋ = 0 ∨ ⌊x 0⌋ = -1 := by
    rw [abs_lt] at hlt
    rcases lt_or_ge (x 0) 0 with h' | h'
    · exact Or.inr (Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    · exact Or.inl (Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
  rcases hf with hf | hf <;> rw [hf] at h0 <;> rw [h0] at hlt <;> norm_num at hlt

/-- A bounded periodic immersion, not yet normalised at the origin. -/
theorem exists_bounded_periodic_immersion (m : ℕ) :
    ∃ q : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)), ∃ R : ℝ,
      (∀ x k, q (x + intVec k) = q x) ∧
        ∀ x, 0 < puncDist x → IsImmersiveAt q x ∧ ‖q x‖ ≤ R := by
  obtain ⟨g, r₀, hg⟩ := exists_isProductImmersion m
  set r := max r₀ 0 with hr
  have hr2 : r < 1 / 2 := max_lt hg.radius_lt (by norm_num)
  have hr0 : 0 ≤ r := le_max_right _ _
  set d := (1 / 2 - r) / 4 with hd'
  have hd : 0 < d := by rw [hd']; linarith
  have hrd : (r + d) + 2 * d < 1 / 2 := by rw [hd']; linarith
  set f := fun x => (g (x, 0)).1 with hf
  have hper : ∀ x k, f (x + intVec k) = f x := fun x k => by simp only [hf, hg.periodic]
  have hfi : ∀ x, r < puncDist x → IsImmersiveAt f x := by
    intro x hx
    have hι : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
        IsImmersiveAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) => (y, (0 : ℝ))) z := fun z =>
      isImmersiveAt_of_leftInverse (l := Prod.fst) (contDiff_id.prodMk contDiff_const)
        differentiableAt_fst (Eventually.of_forall fun y => rfl)
    have he : ∀ᶠ y in 𝓝 x, (f y, (0 : ℝ)) = g (y, 0) :=
      ((continuous_puncDist.continuousAt.eventually_const_lt
        ((le_max_left r₀ 0).trans_lt hx))).mono fun y hy =>
          (hg.product y 0 hy (by norm_num)).symm
    have hF : IsImmersiveAt (fun y => (f y, (0 : ℝ))) x :=
      ((hg.immersive x 0 (by norm_num)).comp
        (g := fun y : EuclideanSpace ℝ (Fin (m + 1)) => (y, (0 : ℝ))) (hι x)).congr he
    have hfd : DifferentiableAt ℝ f x :=
      DifferentiableAt.comp (g := Prod.fst) (f := fun y => (f y, (0 : ℝ))) x differentiableAt_fst hF.differentiableAt
    refine ⟨hF.1.mono fun y hy => ContDiffAt.comp (g := Prod.fst)
      (f := fun y => (f y, (0 : ℝ))) y contDiffAt_fst hy,
      fun u v huv => hF.2 ?_⟩
    rw [(hfd.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) x)).fderiv]
    simp [huv]
  have hK : IsCompact ({y : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, y i ∈ Icc (0 : ℝ) 1} ∩
      {y | r + d ≤ puncDist y}) :=
    isCompact_unitCube.inter_right (isClosed_le continuous_const continuous_puncDist)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := f) fun y hy =>
    (hfi y (by linarith [show r + d ≤ puncDist y from hy.2])).contDiffAt.continuousAt
      |>.continuousWithinAt
  refine ⟨f ∘ squeeze (r + d) d, R, fun x k => ?_, fun x hx => ?_⟩
  · simp only [Function.comp, squeeze_add_intVec, hper]
  · have h := le_puncDist_squeeze hd (by linarith) hrd hx
    refine ⟨(hfi _ (by linarith)).comp (isImmersiveAt_squeeze hd (by linarith) hrd hx), ?_⟩
    obtain ⟨y, k, hy, e⟩ := exists_sub_intVec_mem (squeeze (r + d) d x)
    rw [e, puncDist_add_intVec] at h
    rw [Function.comp_apply, e, hper]
    exact hR y ⟨hy, h⟩

/-- A map near the identity to first order is straightened near the origin. -/
private theorem exists_straighten {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {q : E → E} (h : IsImmersiveAt q 0) (h0 : q 0 = 0)
    (h1 : fderiv ℝ q 0 = ContinuousLinearMap.id ℝ E) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ p : E → E, ∃ ρ, 0 < ρ ∧ 2 * ρ < δ₀ ∧ (∀ y ∈ ball (0 : E) ρ, p y = y) ∧
      (∀ y, 2 * ρ ≤ ‖y‖ → p y = q y) ∧ (∀ y, ‖p y‖ ≤ ‖q y‖ + 2 * ρ) ∧
        ∀ y, ‖y‖ ≤ 2 * ρ → IsImmersiveAt p y := by
  let B : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hB : ContDiff ℝ ∞ (B : E → ℝ) := B.contDiff
  obtain ⟨C, hC⟩ := (hB.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (B.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set ε : ℝ := 1 / (4 * (C + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ q y ∧
      ‖fderiv ℝ q y - ContinuousLinearMap.id ℝ E‖ < ε := by
    refine h.1.and ?_
    have hc : ContinuousAt (fun y => ‖fderiv ℝ q y - ContinuousLinearMap.id ℝ E‖) 0 :=
      ((h.contDiffAt.continuousAt_fderiv (by simp)).sub continuousAt_const).norm
    refine hc.eventually_lt_const ?_
    show ‖fderiv ℝ q 0 - ContinuousLinearMap.id ℝ E‖ < ε
    rw [h1, sub_self, norm_zero]
    exact hεpos
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  set ρ := min δ₀ δ₁ / 8 with hρ
  have hmin : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  have hρ0 : 0 < ρ := by positivity
  have hρd : 4 * ρ < δ₀ ∧ 4 * ρ < δ₁ := by
    constructor <;> rw [hρ] <;> linarith [min_le_left δ₀ δ₁, min_le_right δ₀ δ₁]
  have hsmall : ∀ y ∈ ball (0 : E) (4 * ρ), ContDiffAt ℝ ∞ q y ∧
      ‖fderiv ℝ q y - ContinuousLinearMap.id ℝ E‖ < ε := fun y hy =>
    hball ((mem_ball.1 hy).trans hρd.2)
  set u : E → ℝ := fun y => B (ρ⁻¹ • y) with hu
  set e : E → E := fun y => q y - y with he
  set p : E → E := fun y => y + (1 - u y) • e y with hp
  have hu1 : ∀ y, ‖y‖ < ρ → u y = 1 := fun y hy => B.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le,
      inv_mul_le_iff₀ hρ0]
    simpa [B] using hy.le
  have hu0 : ∀ y, 2 * ρ ≤ ‖y‖ → u y = 0 := fun y hy => B.zero_of_le_dist <| by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le,
      le_inv_mul_iff₀ hρ0]
    simpa [B, mul_comm] using hy
  refine ⟨p, ρ, hρ0, by linarith [hρd.1], fun y hy => ?_, fun y hy => ?_, fun y => ?_,
    fun y hy => ?_⟩
  · simp [hp, hu1 y (mem_ball_zero_iff.1 hy)]
  · simp [hp, he, hu0 y hy]
  · rcases lt_or_ge ‖y‖ (2 * ρ) with hy | hy
    · have hmem : u y ∈ Icc (0 : ℝ) 1 := ⟨B.nonneg, B.le_one⟩
      have e2 : p y = u y • y + (1 - u y) • q y := by simp only [hp, he]; module
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hmem.1,
        Real.norm_of_nonneg (sub_nonneg.2 hmem.2)]
      nlinarith [norm_nonneg y, norm_nonneg (q y), hmem.1, hmem.2]
    · simp [hp, he, hu0 y hy, hρ0.le]
  have hyb : y ∈ ball (0 : E) (4 * ρ) := mem_ball_zero_iff.2 (by linarith)
  have hud : ContDiff ℝ ∞ u := hB.comp (contDiff_id.const_smul ρ⁻¹)
  refine ⟨?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hyb] with z hz
    exact contDiffAt_id.add
      ((contDiffAt_const.sub hud.contDiffAt).smul ((hsmall z hz).1.sub contDiffAt_id))
  have heD : ∀ z ∈ ball (0 : E) (4 * ρ),
      HasFDerivAt e (fderiv ℝ q z - ContinuousLinearMap.id ℝ E) z := fun z hz =>
    ((hsmall z hz).1.differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id z)
  have hey : ‖e y‖ ≤ ε * (2 * ρ) := by
    have h2 := (convex_ball (0 : E) (4 * ρ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (heD z hz).hasFDerivWithinAt) (fun z hz => (hsmall z hz).2.le)
      (mem_ball_self (by positivity)) hyb
    simp only [he, h0, sub_zero] at h2 ⊢
    exact h2.trans (mul_le_mul_of_nonneg_left hy hεpos.le)
  have huD : ‖fderiv ℝ u y‖ ≤ C * ρ⁻¹ := by
    have h3 : HasFDerivAt u ((fderiv ℝ (B : E → ℝ) (ρ⁻¹ • y)).comp
        (ρ⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
      ((hB.differentiable (by simp)) _).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul ρ⁻¹)
    rw [h3.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
    exact mul_le_of_le_one_right (inv_nonneg.2 hρ0.le) ContinuousLinearMap.norm_id_le
  have hD : HasFDerivAt p (ContinuousLinearMap.id ℝ E +
      ((1 - u y) • (fderiv ℝ q y - ContinuousLinearMap.id ℝ E) +
        (-fderiv ℝ u y).smulRight (e y))) y :=
    (hasFDerivAt_id y).add
      ((((hud.differentiable (by simp)) y).hasFDerivAt.const_sub 1).smul (heD y hyb))
  rw [hD.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply] at hv
  have hv' : ‖v‖ ≤ 3 / 4 * ‖v‖ := by
    have h4 : ‖(1 - u y) • (fderiv ℝ q y - ContinuousLinearMap.id ℝ E) v‖ ≤ ε * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 B.le_one)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [B.nonneg (x := ρ⁻¹ • y)])).trans ?_
      exact (fderiv ℝ q y - ContinuousLinearMap.id ℝ E).le_of_opNorm_le (hsmall y hyb).2.le v
    have h5 : ‖(-fderiv ℝ u y v) • e y‖ ≤ 2 * C * ε * ‖v‖ := by
      rw [norm_smul, norm_neg]
      refine (mul_le_mul ((fderiv ℝ u y).le_of_opNorm_le huD v) hey (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h6 : ε + 2 * C * ε ≤ 3 / 4 := by
      rw [hε, ← one_add_mul, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    calc ‖v‖ = ‖-((1 - u y) • (fderiv ℝ q y - ContinuousLinearMap.id ℝ E) v +
            (-fderiv ℝ u y v) • e y)‖ := by rw [← eq_neg_of_add_eq_zero_left hv]
      _ ≤ ε * ‖v‖ + 2 * C * ε * ‖v‖ := by
          rw [norm_neg]; exact (norm_add_le _ _).trans (add_le_add h4 h5)
      _ ≤ 3 / 4 * ‖v‖ := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right h6 (norm_nonneg v)
  exact norm_le_zero_iff.1 (by linarith)

/-- **The periodic immersion**: bounded, and the identity near the origin. -/
theorem exists_periodic_immersion (m : ℕ) :
    ∃ q : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)), ∃ ρ R : ℝ,
      0 < ρ ∧ ρ < 1 / 2 ∧ (∀ x k, q (x + intVec k) = q x) ∧
        (∀ x, 0 < puncDist x → IsImmersiveAt q x ∧ ‖q x‖ ≤ R) ∧
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ, q x = x := by
  obtain ⟨q₁, R₁, hper₁, hq₁⟩ := exists_bounded_periodic_immersion m
  have h0 : 0 < puncDist (0 : EuclideanSpace ℝ (Fin (m + 1))) := puncDist_pos_of_norm_lt (by simp)
  have hbij : Function.Bijective (fderiv ℝ q₁ 0) :=
    ⟨(hq₁ 0 h0).1.2, LinearMap.surjective_of_injective
      (f := (fderiv ℝ q₁ 0).toLinearMap) (hq₁ 0 h0).1.2⟩
  set L : (EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ] (EuclideanSpace ℝ (Fin (m + 1))) :=
    (LinearEquiv.ofBijective (fderiv ℝ q₁ 0).toLinearMap hbij).toContinuousLinearEquiv with hL
  have hL' : (L : (EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m + 1)))) = fderiv ℝ q₁ 0 := rfl
  set q₂ : (EuclideanSpace ℝ (Fin (m + 1))) → (EuclideanSpace ℝ (Fin (m + 1))) := fun x => L.symm (q₁ x - q₁ 0) with hq₂
  have himm : ∀ x, 0 < puncDist x → IsImmersiveAt q₂ x := fun x hx =>
    (isImmersiveAt_of_linear (L.symm : (EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m + 1)))) L.symm.injective).comp
      (g := fun x => q₁ x - q₁ 0) ((isImmersiveAt_of_leftInverse (g := fun y : (EuclideanSpace ℝ (Fin (m + 1))) => y - q₁ 0)
        (l := fun y => y + q₁ 0) (contDiff_id.sub contDiff_const)
        (differentiableAt_id.add_const _) (Eventually.of_forall fun y => by simp)).comp
        (hq₁ x hx).1)
  have hper : ∀ x k, q₂ (x + intVec k) = q₂ x := fun x k => by simp only [hq₂, hper₁]
  have hd : fderiv ℝ q₂ 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    have h : HasFDerivAt q₂ ((L.symm : (EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m + 1)))).comp (fderiv ℝ q₁ 0)) 0 :=
      (L.symm : (EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m + 1)))).hasFDerivAt.comp 0
        ((hq₁ 0 h0).1.differentiableAt.hasFDerivAt.sub_const (q₁ 0))
    rw [h.fderiv, ← hL']
    exact L.coe_symm_comp_coe
  obtain ⟨p, ρ, hρ, hρ4, hone, hout, hbd, hin⟩ := exists_straighten (himm 0 h0)
    (by simp [hq₂]) hd (δ₀ := 1 / 4) (by norm_num)
  set z : (EuclideanSpace ℝ (Fin (m + 1))) → (EuclideanSpace ℝ (Fin (m + 1))) := fun x => x - intVec fun i => round (x i) with hz
  have hzi : ∀ x i, z x i = x i - (round (x i) : ℝ) := fun x i => rfl
  have hzc : Continuous fun x => ‖z x‖ := by
    have he : (fun x => ‖z x‖) = fun x : (EuclideanSpace ℝ (Fin (m + 1))) => Real.sqrt (∑ i, |x i - round (x i)| ^ 2) :=
      funext fun x => by simp only [EuclideanSpace.norm_eq, hzi, Real.norm_eq_abs]
    rw [he]
    exact Real.continuous_sqrt.comp <| continuous_finsetSum _ fun i _ =>
      (continuous_abs_sub_round.comp (EuclideanSpace.proj i).continuous).pow 2
  have hzper : ∀ x k, z (x + intVec k) = z x := fun x k => by
    ext i
    simp [hzi, round_add_intCast]
  have hq₂z : ∀ x, q₂ (z x) = q₂ x := fun x => by
    rw [← hper (z x) fun i => round (x i)]
    simp [hz]
  refine ⟨p ∘ z, ρ, (‖(L.symm : (EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m + 1))))‖ * (R₁ + ‖q₁ 0‖)) + 1, hρ, by linarith,
    fun x k => by simp only [Function.comp, hzper], fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rcases lt_or_ge (2 * ρ) ‖z x‖ with h | h
    · refine (himm x hx).congr ?_
      filter_upwards [hzc.continuousAt.eventually_const_lt h] with y hy
      rw [Function.comp_apply, hout _ hy.le, hq₂z]
    · refine ((hin (z x) h).comp (g := fun y => y - intVec fun i => round (x i))
        (isImmersiveAt_of_leftInverse (l := fun y => y + intVec fun i => round (x i))
          (contDiff_id.sub contDiff_const) (differentiableAt_id.add_const _)
          (Eventually.of_forall fun y => by simp))).congr ?_
      have hnear : ∀ᶠ y in 𝓝 x, ∀ i, |y i - (round (x i) : ℝ)| < 1 / 2 :=
        eventually_all.2 fun i =>
          ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs).continuousAt
            ).eventually_lt_const <| lt_of_le_of_lt (PiLp.norm_apply_le (z x) i) (by linarith)
      filter_upwards [hnear] with y hy
      have hk : (fun i => round (y i)) = fun i => round (x i) := funext fun i => by
        rw [round_eq, Int.floor_eq_iff]
        have := abs_lt.1 (hy i)
        constructor <;> linarith
      simp only [Function.comp, hz, hk]
  · refine (hbd (z x)).trans (add_le_add ?_ (by linarith))
    rw [hq₂z]
    refine ((L.symm : (EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (EuclideanSpace ℝ (Fin (m + 1)))).le_opNorm _).trans ?_
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hq₁ x hx).2 le_rfl)
  · have hx' : ‖x‖ < ρ := mem_ball_zero_iff.1 hx
    have hzx : z x = x := by
      ext i
      have hi : |x i| < 1 / 2 := ((PiLp.norm_apply_le x i).trans_lt hx').trans (by linarith)
      have : round (x i) = 0 := by
        rw [round_eq, Int.floor_eq_iff]
        rw [abs_lt] at hi
        constructor <;> push_cast <;> linarith
      simp [hzi, this]
    rw [Function.comp_apply, hzx, hone x hx]

end PuncturedTorus

end
