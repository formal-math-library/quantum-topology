/-
The critical points of a normal birth near the origin.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthLimit

/-!
# A normal birth has no other critical points nearby

Near a birth in normal coordinates, at a point `y` and a time `t` with `|t| ^ 3` small against
the weighted norm `u ^ 6 + v ^ 4 + w ^ 4` of `y`, the member has no critical point: rescaled it is
close to the cubic at time zero, away from the origin.  And the blends near the models have no
critical points far out in a given ball.

## Main definitions

* `BordismPresentation.weightNorm`: the weighted norm.

## Main results

* `BordismPresentation.exists_forall_fderiv_ne_zero`: no critical point for relatively small
  times.
* `BordismPresentation.eventually_forall_fderiv_blend_ne_zero`: no critical point of the blends
  far out.
-/

open scoped ContDiff Topology
open Set Filter Function Metric Canon Canon.BirthJet Canon.BirthModel

noncomputable section

namespace BordismPresentation

/-- The norm of weight twelve for the scalings of a birth. -/
def weightNorm (y : Space) : ℝ := y 0 ^ 6 + y 1 ^ 4 + y 2 ^ 4

/-- The weighted norm is continuous. -/
theorem continuous_weightNorm : Continuous weightNorm := by
  unfold weightNorm
  fun_prop

/-- The weighted norm is nowhere negative. -/
theorem weightNorm_nonneg (y : Space) : 0 ≤ weightNorm y := by
  unfold weightNorm
  positivity

/-- The weighted norm vanishes at the origin only. -/
theorem weightNorm_pos {y : Space} (hy : y ≠ 0) : 0 < weightNorm y := by
  refine (weightNorm_nonneg y).lt_of_ne fun h => hy ?_
  have h0 : 0 ≤ y 0 ^ 6 := by positivity
  have h1 : 0 ≤ y 1 ^ 4 := by positivity
  have h2 : 0 ≤ y 2 ^ 4 := by positivity
  simp only [weightNorm] at h
  have e0 := (pow_eq_zero_iff (n := 6) (by norm_num)).1 (show y 0 ^ 6 = 0 by linarith)
  have e1 := (pow_eq_zero_iff (n := 4) (by norm_num)).1 (show y 1 ^ 4 = 0 by linarith)
  have e2 := (pow_eq_zero_iff (n := 4) (by norm_num)).1 (show y 2 ^ 4 = 0 by linarith)
  ext i
  fin_cases i <;> simp [e0, e1, e2]

/-- The scalings multiply the weighted norm by the twelfth power. -/
theorem weightNorm_scale (d : ℝ) (p : Space) :
    weightNorm (scale d p) = d ^ 12 * weightNorm p := by
  simp [weightNorm, weight]
  ring

/-- A point far from the origin has a large weighted norm. -/
theorem le_weightNorm {R : ℝ} (hR : 2 ≤ R) {p : Space} (hp : R ≤ ‖p‖) :
    R / 2 ≤ weightNorm p := by
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h1 : (R / 2) ^ 2 + (R / 2) ^ 2 + (R / 2) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    nlinarith
  have h6 : ∀ x : ℝ, (R / 2) ^ 2 ≤ x ^ 2 → R / 2 ≤ x ^ 6 := fun x hx => by
    have : (1 : ℝ) ≤ (R / 2) ^ 2 := one_le_pow₀ (by linarith)
    calc R / 2 ≤ (R / 2) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      _ ≤ x ^ 2 := hx
      _ ≤ (x ^ 2) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
      _ = x ^ 6 := by ring
  have h4 : ∀ x : ℝ, (R / 2) ^ 2 ≤ x ^ 2 → R / 2 ≤ x ^ 4 := fun x hx => by
    have : (1 : ℝ) ≤ (R / 2) ^ 2 := one_le_pow₀ (by linarith)
    calc R / 2 ≤ (R / 2) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      _ ≤ x ^ 2 := hx
      _ ≤ (x ^ 2) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      _ = x ^ 4 := by ring
  have p0 : 0 ≤ p 0 ^ 6 := by positivity
  have p1 : 0 ≤ p 1 ^ 4 := by positivity
  have p2 : 0 ≤ p 2 ^ 4 := by positivity
  unfold weightNorm
  by_cases c0 : (R / 2) ^ 2 ≤ p 0 ^ 2
  · linarith [h6 _ c0]
  by_cases c1 : (R / 2) ^ 2 ≤ p 1 ^ 2
  · linarith [h4 _ c1]
  have c2 : (R / 2) ^ 2 ≤ p 2 ^ 2 := by linarith [not_le.1 c0, not_le.1 c1]
  linarith [h4 _ c2]

/-- The points of weighted norm one form a compact set. -/
theorem isCompact_weightNorm_eq_one : IsCompact {p : Space | weightNorm p = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq continuous_weightNorm continuous_const)
    ((isBounded_closedBall (x := (0 : Space)) (r := 4)).subset fun p hp => ?_)
  rw [mem_closedBall_zero_iff]
  by_contra h
  have := le_weightNorm (by norm_num) (not_le.1 h).le
  rw [show weightNorm p = 1 from hp] at this
  linarith

variable {h : ℝ × Space → ℝ} {T : Set Space} {s s' : ℝ}

/-- Near a normal birth, a member has no critical point at a point whose weighted norm is not
small against the cube of its time. -/
theorem exists_forall_fderiv_ne_zero (hh : IsNormalBirth h T s s') (hs : s ^ 2 = 1)
    (hs' : s' ^ 2 = 1) :
    ∃ ρ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (t : ℝ) (y : Space), y ≠ 0 → weightNorm y < r →
      |t| ^ 3 ≤ ρ * weightNorm y → y ∈ T ∧ fderiv ℝ (fun w => h (t, w)) y ≠ 0 := by
  set K := ({0} : Set ℝ) ×ˢ {p : Space | weightNorm p = 1}
  let S : Set (ℝ × ℝ × Space) :=
    {x | scale x.1 x.2.2 ∈ T ∧ fderiv ℝ (rescaled h x.1 x.2.1) x.2.2 ≠ 0}
  have hS : S ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝ˢ K := by
    refine (isCompact_singleton.prod isCompact_weightNorm_eq_one).mem_prod_nhdsSet_of_forall
      fun y hy => ?_
    obtain ⟨τ, p⟩ := y
    obtain ⟨hτ, hp⟩ := hy
    obtain rfl : τ = 0 := hτ
    have hne : cubicD s s' 0 p ≠ 0 := fun h0 => by
      have e0 := DFunLike.congr_fun h0 (basisVector 0)
      have e1 := DFunLike.congr_fun h0 (basisVector 1)
      have e2 := DFunLike.congr_fun h0 (basisVector 2)
      have hs0 : s ≠ 0 := by rintro rfl; simp at hs
      have hs0' : s' ≠ 0 := by rintro rfl; simp at hs'
      simp [cubicD, hs0, hs0'] at e0 e1 e2
      have : weightNorm p = 1 := hp
      simp [weightNorm, e0, e1, e2] at this
    exact (hh.eventually_mem 0 p).and ((hh.tendsto_fderiv 0 p).eventually_ne hne)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hS
  rw [isCompact_singleton.nhdsSet_prod_eq isCompact_weightNorm_eq_one, nhdsSet_singleton] at hB
  obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := mem_prod_iff.1 hB
  obtain ⟨σ, hσ, hσB⟩ := Metric.mem_nhds_iff.1 hB₁
  obtain ⟨ε, hε, hεA⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hA
  refine ⟨(σ / 2) ^ 3, by positivity, ε ^ 12, pow_pos hε 12, fun t y hy hyr hty => ?_⟩
  have hN := weightNorm_pos hy
  set D := weightNorm y ^ ((12 : ℕ) : ℝ)⁻¹
  have hD : 0 < D := Real.rpow_pos_of_pos hN _
  have hD12 : D ^ 12 = weightNorm y := Real.rpow_inv_natCast_pow hN.le (by norm_num)
  have hDε : D < ε := lt_of_pow_lt_pow_left₀ 12 hε.le (hD12.trans_lt hyr)
  set p := scale D⁻¹ y
  have hyp : scale D p = y := by ext i; simp [p, hD.ne']
  have hp1 : weightNorm p = 1 := by
    rw [show p = scale D⁻¹ y from rfl, weightNorm_scale, inv_pow, hD12, inv_mul_cancel₀ hN.ne']
  have hτ : |t / D ^ 4| < σ := by
    have h3 : |t / D ^ 4| ^ 3 ≤ (σ / 2) ^ 3 := by
      rw [abs_div, div_pow, abs_of_pos (pow_pos hD 4), ← pow_mul, show 4 * 3 = 12 from rfl, hD12,
        div_le_iff₀ hN]
      exact hty
    exact (le_of_pow_le_pow_left₀ three_ne_zero (by linarith) h3).trans_lt (by linarith)
  have hmem : (D, t / D ^ 4, p) ∈ S := hAB (mk_mem_prod (hεA ⟨hD, hDε⟩) (hB₁₂ (mk_mem_prod
    (hσB (mem_ball_zero_iff.2 (by rwa [Real.norm_eq_abs]))) (subset_of_mem_nhdsSet hB₂ hp1))))
  obtain ⟨hT, hne⟩ := hmem
  rw [hyp] at hT
  refine ⟨hT, fun h0 => hne ?_⟩
  show fderiv ℝ (rescaled h D (t / D ^ 4)) p = 0
  rw [(hh.hasFDerivAt_rescaled (by rw [hyp]; exact hT)).fderiv, hyp,
    mul_div_cancel₀ t (pow_ne_zero 4 hD.ne'), ← (hh.hasFDerivAt_slice hT hh.smooth).fderiv, h0]
  simp

/-- For small scales the blends near models have no critical point in a given ball outside the
ball of radius `256`. -/
theorem eventually_forall_fderiv_blend_ne_zero (hh : IsNormalBirth h T s s') (hs : s ^ 2 = 1)
    (hs' : s' ^ 2 = 1) {Q : Set (ℝ × ℝ × ℝ)} (hQ : IsCompact Q) (hQm : ∀ q ∈ Q, IsModel s s' q)
    (R : ℝ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ q ∈ Q, ∀ p ∈ closedBall (0 : Space) R, 256 ≤ ‖p‖ →
      fderiv ℝ (blend s s' q.1 q.2.1 (rescaled h d q.2.2)) p ≠ 0 := by
  set K := Q ×ˢ (closedBall (0 : Space) R ∩ {p | 256 ≤ ‖p‖})
  let S : Set (ℝ × (ℝ × ℝ × ℝ) × Space) :=
    {x | fderiv ℝ (blend s s' x.2.1.1 x.2.1.2.1 (rescaled h x.1 x.2.1.2.2)) x.2.2 ≠ 0}
  suffices hS : S ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝ˢ K by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hS
    refine eventually_of_mem hA fun d hd q hq p hp hp' => ?_
    have hm : (q, p) ∈ K := mk_mem_prod hq (mem_inter hp hp')
    have hmS : (d, q, p) ∈ S := hAB (mk_mem_prod hd (subset_of_mem_nhdsSet hB hm))
    exact hmS
  refine (hQ.prod ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm))).mem_prod_nhdsSet_of_forall fun y hy => ?_
  obtain ⟨⟨μ, ν, τ⟩, p⟩ := y
  set l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (((μ, ν, τ), p) : (ℝ × ℝ × ℝ) × Space)
  have hmap : Tendsto (fun x : ℝ × (ℝ × ℝ × ℝ) × Space => (x.1, x.2.1.2.2, x.2.2)) l
      (smallScale τ p) :=
    tendsto_fst.prodMk (((by fun_prop : Continuous fun y : (ℝ × ℝ × ℝ) × Space =>
      (y.1.2.2, y.2)).tendsto ((μ, ν, τ), p)).comp tendsto_snd)
  have hμν : Tendsto (fun x : ℝ × (ℝ × ℝ × ℝ) × Space => (x.2.1.1, x.2.1.2.1, x.2.2)) l
      (𝓝 (μ, ν, p)) :=
    (((by fun_prop : Continuous fun y : (ℝ × ℝ × ℝ) × Space =>
      (y.1.1, y.1.2.1, y.2)).tendsto ((μ, ν, τ), p)).comp tendsto_snd)
  have hreg := ((hQm _ hy.1).regular hs hs' p).resolve_right fun h => not_le.2 h.1 hy.2.2
  have hc : Continuous fun w : (ℝ × ℝ × Space) × ℝ × (Space →L[ℝ] ℝ) =>
      blendD s s' w.1.1 w.1.2.1 w.1.2.2 w.2 := by
    have h1 := contDiff_blendCutoff.continuous
    have h3 := (contDiff_flat s s').continuous
    have h4 := contDiff_blendCutoff.continuous_fderiv (by simp)
    have h5 := contDiff_birthBump.continuous_fderiv (by simp)
    unfold blendD cubicD
    fun_prop
  have hlim := (hc.tendsto ((μ, ν, p), cubic s s' τ p, cubicD s s' τ p)).comp
    (hμν.prodMk_nhds (((hh.tendsto_rescaled τ p).comp hmap).prodMk_nhds
      ((hh.tendsto_fderiv τ p).comp hmap)))
  rw [(hasFDerivAt_blend (hasFDerivAt_cubic s s' τ p)).fderiv] at hreg
  filter_upwards [hlim.eventually (eventually_ne_nhds hreg),
    hmap.eventually (hh.eventually_mem τ p)]
    with x hx hxT
  show fderiv ℝ _ _ ≠ 0
  rw [(hasFDerivAt_blend (hh.hasFDerivAt_rescaled hxT).differentiableAt.hasFDerivAt).fderiv]
  exact hx

end BordismPresentation
