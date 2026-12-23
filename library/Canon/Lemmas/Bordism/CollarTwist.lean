/-
Differentials of the twist of a collar.
-/
import Canon.Lemmas.Bordism.CollarGerm

/-!
# Differentials of the twist of a collar

The twist of a collar by a function with nonzero derivative has injective differentials.
-/

open Set Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The map of the half line induced by a function with nonzero derivative has injective
differential. -/
theorem injective_mfderiv_halfLineMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) {p : EuclideanHalfSpace 1} (hp : deriv φ (halfLineCoord p) ≠ 0) :
    Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfLineMap φ) p) := by
  have h₁ := (hasMFDerivAt_halfLineCoord (halfLineMap φ p)).comp p
    ((contMDiff_halfLineMap hφ h0).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := ((hφ.differentiable (by simp) _).hasDerivAt.hasFDerivAt).hasMFDerivAt.comp p
    (hasMFDerivAt_halfLineCoord p)
  rw [show halfLineCoord ∘ halfLineMap φ = φ ∘ halfLineCoord from
    funext fun t => halfLineCoord_map (h0 _ (halfLineCoord_nonneg t))] at h₁
  have he := hasMFDerivAt_unique h₁ h₂
  refine (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 1)) hv =>
    PiLp.ext fun i => ?_
  have hv' := congrArg (fun D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => D v) he
  have hv0 : v 0 * deriv φ (halfLineCoord p) = 0 :=
    hv'.symm.trans ((congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) hv).trans (map_zero _))
  rw [Subsingleton.elim i 0]
  exact (mul_eq_zero.1 hv0).resolve_right hp

section Twist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [CompactSpace N] [ChartedSpace G N]
  {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W} {φ : ℝ → ℝ} {R : ℝ}

/-- The twist of a collar by a function with nonzero derivative has injective differentials. -/
theorem injective_mfderiv_collarTwist (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hinj : Injective c) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hR : ∀ t, R ≤ t → φ t = t) (hd : ∀ t, deriv φ t ≠ 0) (w : W) :
    Injective (mfderiv I I (collarTwist c φ) w) := by
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    have hμ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLineMap φ) q.1 :=
      (contMDiff_halfLineMap hφ h0).mdifferentiableAt (by simp)
    have hcd : ∀ p, MDifferentiableAt ((𝓡∂ 1).prod J) I c p := fun p =>
      (hc p).mdifferentiableAt (by simp)
    have h := mfderiv_comp q
      ((contMDiff_collarTwist hc hinj hφ h0 hR).mdifferentiableAt (by simp)) (hcd q)
    rw [show collarTwist c φ ∘ c = c ∘ Prod.map (halfLineMap φ) id from
      funext (collarTwist_apply hinj φ), mfderiv_comp q (hcd _)
        (hμ.prodMap mdifferentiableAt_id), mfderiv_prodMap hμ mdifferentiableAt_id,
      mfderiv_id] at h
    refine Injective.of_comp_right (g := mfderiv ((𝓡∂ 1).prod J) I c q) ?_
      ((hc q).mfderivToContinuousLinearEquiv (by simp)).surjective
    rw [← ContinuousLinearMap.coe_comp, ← h]
    exact ((hc _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      ((injective_mfderiv_halfLineMap hφ h0 (hd _)).prodMap injective_id)
  · have hid : collarTwist c φ =ᶠ[𝓝 w] id := by
      filter_upwards [(isClosed_image_halfLineCoord_le hc.contMDiff.continuous
        R).isOpen_compl.mem_nhds fun ⟨q, _, h⟩ => hw ⟨q, h⟩] with y hy
      exact collarTwist_of_notMem_image hinj hR hy
    rw [hid.mfderiv_eq, mfderiv_id]
    exact injective_id

end Twist

end Manifold

end
