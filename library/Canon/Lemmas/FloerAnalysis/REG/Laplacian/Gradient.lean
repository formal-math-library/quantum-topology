import Canon.Lemmas.FloerAnalysis.REG.Laplacian.Barrier
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The interior gradient estimate for the Laplacian

The derivative at the centre of a square is bounded by the supremum of the map over the radius
plus the radius times the supremum of the Laplacian.  The proof applies the linear barrier to the
odd part of the map in each of the two coordinates.
-/

open Filter Set Metric
open scoped Topology

namespace FloerAnalysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative in `s` at the centre of a square of a real function whose values and
Laplacian are bounded there. -/
theorem abs_dirDeriv_le_of_planeLaplacian_le {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    {ρ M N : ℝ} (hρ : 0 < ρ) (hU : IsOpen U) (hball : closedBall z ρ ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hM : ∀ w ∈ closedBall z ρ, |f w| ≤ M)
    (hN : ∀ w ∈ closedBall z ρ, |planeLaplacian f w| ≤ N) :
    |dirDeriv (1, 0) f z| ≤ 2 * M / ρ + N * ρ / 2 := by
  set L : ℝ := 2 * M / ρ + N * ρ / 2 with hL
  set R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hR
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_closedBall_self hρ.le))
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN z (mem_closedBall_self hρ.le))
  have hmem : ∀ x t : ℝ, |x| ≤ ρ → |t| ≤ ρ → (z.1 + x, z.2 + t) ∈ closedBall z ρ := by
    intro x t hx ht
    simp [mem_closedBall, Prod.dist_eq, hx, ht]
  set g : ℝ × ℝ → ℝ := fun q => (f (z.1 + q.1, q.2) - f (z.1 - q.1, q.2)) / 2 with hg
  have hin : ∀ q ∈ Icc 0 ρ ×ˢ Icc (z.2 - ρ) (z.2 + ρ),
      (z.1 + q.1, q.2) ∈ closedBall z ρ ∧ (z.1 - q.1, q.2) ∈ closedBall z ρ := by
    rintro ⟨x, t⟩ ⟨⟨hx₀, hx₁⟩, ht₁, ht₂⟩
    constructor
    · simpa using hmem x (t - z.2) (abs_le.2 ⟨by linarith, hx₁⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)
    · simpa [sub_eq_add_neg] using hmem (-x) (t - z.2) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)
  have hsm : ∀ w ∈ closedBall z ρ, ContDiffAt ℝ 2 f w := fun w hw =>
    hf.contDiffAt (hU.mem_nhds (hball hw))
  have hg2 : ∀ q ∈ Icc 0 ρ ×ˢ Icc (z.2 - ρ) (z.2 + ρ), ContDiffAt ℝ 2 g q := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := hin q hq
    have a₁ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (z.1 + q.1, q.2)) q := by fun_prop
    have a₂ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (z.1 - q.1, q.2)) q := by fun_prop
    exact (((hsm _ h₁).comp q a₁).sub ((hsm _ h₂).comp q a₂)).div_const 2
  have hlap : ∀ q ∈ Icc 0 ρ ×ˢ Icc (z.2 - ρ) (z.2 + ρ), |planeLaplacian g q| ≤ N := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := hin q hq
    have c₁ : ((z.1, 0) : ℝ × ℝ) + ContinuousLinearMap.id ℝ (ℝ × ℝ) q = (z.1 + q.1, q.2) := by
      ext <;> simp
    have c₂ : ((z.1, 0) : ℝ × ℝ) + R q = (z.1 - q.1, q.2) := by
      ext <;> simp [hR]
      ring
    have k₁ : planeLaplacian (fun q : ℝ × ℝ => f (z.1 + q.1, q.2)) q =
        planeLaplacian f (z.1 + q.1, q.2) := by
      have e : (fun q : ℝ × ℝ => f (z.1 + q.1, q.2)) =
          fun q => f ((z.1, 0) + ContinuousLinearMap.id ℝ (ℝ × ℝ) q) := by
        funext q
        congr 1
        ext <;> simp
      rw [e]
      simp only [planeLaplacian,
        dirDeriv_dirDeriv_comp_affine _ (z.1, 0) _ (c₁.symm ▸ hsm _ h₁), c₁]
      simp
    have k₂ : planeLaplacian (fun q : ℝ × ℝ => f (z.1 - q.1, q.2)) q =
        planeLaplacian f (z.1 - q.1, q.2) := by
      have e : (fun q : ℝ × ℝ => f (z.1 - q.1, q.2)) = fun q => f ((z.1, 0) + R q) := by
        funext q
        congr 1
        ext <;> simp [hR]
        ring
      rw [e]
      simp only [planeLaplacian, dirDeriv_dirDeriv_comp_affine _ (z.1, 0) _ (c₂.symm ▸ hsm _ h₂),
        c₂]
      have r₁ : R (1, 0) = -(1, 0) := by ext <;> simp [hR]
      have r₂ : R (0, 1) = (0, 1) := by ext <;> simp [hR]
      rw [r₁, r₂]
      congr 1
      have e' : dirDeriv (-(1, 0)) f = fun q => -dirDeriv (1, 0) f q := by
        funext q
        simp [dirDeriv, ← map_neg]
      rw [e', dirDeriv_neg]
      simp only [dirDeriv, map_neg, neg_neg]
    have a₁ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f (z.1 + q.1, q.2)) q :=
      (hsm _ h₁).comp q (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (z.1 + q.1, q.2)) q)
    have a₂ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f (z.1 - q.1, q.2)) q :=
      (hsm _ h₂).comp q (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (z.1 - q.1, q.2)) q)
    have eg : g = fun q => (1 / 2 : ℝ) * f (z.1 + q.1, q.2) + (-1 / 2) * f (z.1 - q.1, q.2) := by
      funext q
      simp only [hg]
      ring
    rw [eg, planeLaplacian_add (contDiffAt_const.mul a₁) (contDiffAt_const.mul a₂),
      planeLaplacian_const_mul _ a₁, planeLaplacian_const_mul _ a₂, k₁, k₂]
    obtain ⟨b₁, b₂⟩ := abs_le.1 (hN _ h₁)
    obtain ⟨b₃, b₄⟩ := abs_le.1 (hN _ h₂)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hgM : ∀ q ∈ Icc 0 ρ ×ˢ Icc (z.2 - ρ) (z.2 + ρ), |g q| ≤ M := by
    intro q hq
    obtain ⟨b₁, b₂⟩ := abs_le.1 (hM _ (hin q hq).1)
    obtain ⟨b₃, b₄⟩ := abs_le.1 (hM _ (hin q hq).2)
    exact abs_le.2 ⟨by simp only [hg]; linarith, by simp only [hg]; linarith⟩
  have hbound : ∀ x ∈ Icc 0 ρ, |g (x, z.2)| ≤ L * x := by
    intro x hx
    have hsub : Ioo 0 ρ ×ˢ Ioo (z.2 - ρ) (z.2 + ρ) ⊆ Icc 0 ρ ×ˢ Icc (z.2 - ρ) (z.2 + ρ) :=
      prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hcont : ContinuousOn g (Icc 0 ρ ×ˢ Icc (z.2 - ρ) (z.2 + ρ)) := fun q hq =>
      (hg2 q hq).continuousAt.continuousWithinAt
    have hdiff : ContDiffOn ℝ 2 g (Ioo 0 ρ ×ˢ Ioo (z.2 - ρ) (z.2 + ρ)) := fun q hq =>
      (hg2 q (hsub hq)).contDiffWithinAt
    have hbot : ∀ t ∈ Icc (z.2 - ρ) (z.2 + ρ), g (0, t) = 0 := fun t _ => by simp [hg]
    refine abs_le.2 ⟨?_, le_mul_of_planeLaplacian_ge hρ hM0 hN0 hcont hdiff
      (fun q hq => (abs_le.1 (hlap q (hsub hq))).1) (fun t ht => (hbot t ht).le)
      (fun q hq => (abs_le.1 (hgM q hq)).2) hx⟩
    have := le_mul_of_planeLaplacian_ge (f := fun q => -g q) hρ hM0 hN0 hcont.neg hdiff.neg
      (fun q hq => by rw [planeLaplacian_neg]; linarith [(abs_le.1 (hlap q (hsub hq))).2])
      (fun t ht => by simp [hbot t ht])
      (fun q hq => by linarith [(abs_le.1 (hgM q hq)).1]) hx
    rw [← hL] at this
    linarith
  -- differentiate the odd part at the centre
  have hd : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hsm z (mem_closedBall_self hρ.le)).differentiableAt (by norm_num)).hasFDerivAt
  have hl₁ : HasDerivAt (fun x : ℝ => f (z.1 + x, z.2)) (dirDeriv (1, 0) f z) 0 := by
    have h : HasFDerivAt f (fderiv ℝ f z) (z.1 + (0 : ℝ), z.2) := by simpa using hd
    exact h.comp_hasDerivAt (f := fun x : ℝ => (z.1 + x, z.2)) 0
      (HasDerivAt.prodMk ((hasDerivAt_id' (0 : ℝ)).const_add z.1) (hasDerivAt_const 0 z.2))
  have hl₂ : HasDerivAt (fun x : ℝ => f (z.1 - x, z.2)) (-dirDeriv (1, 0) f z) 0 := by
    have h : HasFDerivAt f (fderiv ℝ f z) (z.1 - (0 : ℝ), z.2) := by simpa using hd
    have h' := h.comp_hasDerivAt (f := fun x : ℝ => (z.1 - x, z.2)) 0
      (HasDerivAt.prodMk ((hasDerivAt_id' (0 : ℝ)).const_sub z.1) (hasDerivAt_const 0 z.2))
    refine h'.congr_deriv ?_
    simp only [dirDeriv]
    rw [← map_neg]
    simp
  have hgl : HasDerivAt (fun x : ℝ => g (x, z.2)) (dirDeriv (1, 0) f z) 0 := by
    exact HasDerivAt.congr_deriv ((hl₁.sub hl₂).div_const 2) (by ring)
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hgl).mono_left
    (nhdsWithin_mono _ (fun x hx => ne_of_gt hx : Ioi (0 : ℝ) ⊆ {0}ᶜ))
  refine le_of_tendsto hslope.abs ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with x hx
  have h := hbound x ⟨hx.1.le, hx.2.le⟩
  have h0 : g ((0 : ℝ), z.2) = 0 := by simp [hg]
  rw [zero_add, h0, sub_zero, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hx.1, inv_mul_le_iff₀ hx.1]
  linarith

/-- The derivative at the centre of a square of a map whose values and Laplacian are bounded
there. -/
theorem norm_fderiv_le_of_planeLaplacian_le {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    {ρ M N : ℝ} (hρ : 0 < ρ) (hU : IsOpen U) (hball : closedBall z ρ ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hM : ∀ w ∈ closedBall z ρ, ‖f w‖ ≤ M)
    (hN : ∀ w ∈ closedBall z ρ, ‖planeLaplacian f w‖ ≤ N) :
    ‖fderiv ℝ f z‖ ≤ 4 * M / ρ + N * ρ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (mem_closedBall_self hρ.le))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN z (mem_closedBall_self hρ.le))
  have hsm : ∀ w ∈ closedBall z ρ, ContDiffAt ℝ 2 f w := fun w hw =>
    hf.contDiffAt (hU.mem_nhds (hball hw))
  set S : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) with hS
  have hSS : ∀ q, S (S q) = q := fun q => by ext <;> simp [hS]
  have hSball : ∀ w ∈ closedBall (S z) ρ, S w ∈ closedBall z ρ := fun w hw => by
    simp [mem_closedBall, Prod.dist_eq, hS] at hw ⊢
    exact hw.symm
  have hz := hsm z (mem_closedBall_self hρ.le)
  -- both partial derivatives, read by a functional of norm at most one
  have key : ∀ ℓ : StrongDual ℝ F, ‖ℓ‖ ≤ 1 →
      |ℓ (fderiv ℝ f z (1, 0))| ≤ 2 * M / ρ + N * ρ / 2 ∧
        |ℓ (fderiv ℝ f z (0, 1))| ≤ 2 * M / ρ + N * ρ / 2 := by
    intro ℓ hℓ
    have hb : ∀ x : F, |ℓ x| ≤ ‖x‖ := fun x =>
      (ℓ.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hℓ)
    have hℓf : ContDiffOn ℝ 2 (fun w => ℓ (f w)) U := ℓ.contDiff.comp_contDiffOn hf
    have hlap : ∀ w ∈ closedBall z ρ, |planeLaplacian (fun w => ℓ (f w)) w| ≤ N := fun w hw => by
      rw [planeLaplacian_clm ℓ (hsm w hw)]
      exact (hb _).trans (hN w hw)
    refine ⟨?_, ?_⟩
    · have := abs_dirDeriv_le_of_planeLaplacian_le hρ hU hball hℓf
        (fun w hw => (hb _).trans (hM w hw)) hlap
      rwa [dirDeriv_clm ℓ (hz.differentiableAt (by norm_num))] at this
    · have hsm' : ∀ w ∈ closedBall (S z) ρ, ContDiffAt ℝ 2 (fun x => ℓ (f x)) (0 + S w) :=
        fun w hw => by simpa using hℓf.contDiffAt (hU.mem_nhds (hball (hSball w hw)))
      have := abs_dirDeriv_le_of_planeLaplacian_le (f := fun w => ℓ (f (0 + S w)))
        (U := (fun w => 0 + S w) ⁻¹' U) (z := S z) hρ (hU.preimage (by fun_prop))
        (fun w hw => by simpa using hball (hSball w hw))
        (hℓf.comp (contDiff_const.add S.contDiff).contDiffOn fun w hw => hw)
        (fun w hw => by simpa using (hb _).trans (hM _ (hSball w hw)))
        (fun w hw => by
          simp only [planeLaplacian, dirDeriv_dirDeriv_comp_affine S 0 _ (hsm' w hw)]
          have e₁ : S (1, 0) = (0, 1) := by ext <;> simp [hS]
          have e₂ : S (0, 1) = (1, 0) := by ext <;> simp [hS]
          rw [e₁, e₂, zero_add, add_comm]
          exact hlap _ (hSball w hw))
      have hd : HasFDerivAt (fun w => ℓ (f (0 + S w))) (ℓ.comp ((fderiv ℝ f z).comp S)) (S z) := by
        have h : HasFDerivAt f (fderiv ℝ f z) (0 + S (S z)) := by
          simpa [hSS] using (hz.differentiableAt (by norm_num)).hasFDerivAt
        exact ℓ.hasFDerivAt.comp (S z) (h.comp (S z) (S.hasFDerivAt.const_add 0))
      rw [dirDeriv, hd.fderiv] at this
      simpa [hS] using this
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨ℓ, hℓ, hv⟩ := exists_dual_vector'' ℝ (fderiv ℝ f z v)
  obtain ⟨h₁, h₂⟩ := key ℓ hℓ
  have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have hval : ‖fderiv ℝ f z v‖ =
      v.1 * ℓ (fderiv ℝ f z (1, 0)) + v.2 * ℓ (fderiv ℝ f z (0, 1)) := by
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hv
    conv_lhs => rw [← hv, hv']
    simp only [map_add, map_smul, smul_eq_mul]
  have g₁ : |v.1| ≤ ‖v‖ := norm_fst_le v
  have g₂ : |v.2| ≤ ‖v‖ := norm_snd_le v
  rw [hval]
  refine (le_abs_self _).trans ((abs_add_le _ _).trans ?_)
  simp only [abs_mul]
  calc |v.1| * |ℓ (fderiv ℝ f z (1, 0))| + |v.2| * |ℓ (fderiv ℝ f z (0, 1))|
      ≤ ‖v‖ * (2 * M / ρ + N * ρ / 2) + ‖v‖ * (2 * M / ρ + N * ρ / 2) := by gcongr
    _ = (4 * M / ρ + N * ρ) * ‖v‖ := by ring

end FloerAnalysis
