/-
Near each time the field of a path of frames and gradients is that of interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.CoefficientPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovedFamily

/-!
# Interpolating data near a time

A smooth path of frames through the first one, with gradients of two smooth paths of
perturbations, one of them of another frame, is near each time one of interpolating data: cut
the time off into `[0, 1]` and take the two paths as one path of the sum of the families.

## Main results

* `FarTopology.InstantonClosed.exists_local_homotopy`: the data.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {P' : PerturbationFamily e'}

/-- **Interpolating data near a time**: translated by `m - 1/2`, their frames and field are the
given ones at the times within `1/4` of `m`. -/
theorem exists_local_homotopy {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F) {s₀ : ℝ}
    (hs₀ : F s₀ = e) {η : ℝ → P.Element} {η' : ℝ → P'.Element} (hη : ContDiff ℝ ∞ η)
    (hη' : ContDiff ℝ ∞ η') {G : ℝ → Form M → Form M}
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B +
      matForm (cofactorField e' e) (P'.gradient (η' t) (matForm (e.transition e') B))) (m : ℝ) :
    ∃ H : Homotopy (sumFamily P (movedFamily e P')) (sumFamily P (movedFamily e P')).zero
        (sumFamily P (movedFamily e P')) (sumFamily P (movedFamily e P')).zero,
      ∀ t, |t - m| ≤ 1 / 4 → ∀ B, IsConnection B →
        componentsField e F G t B = continuationField H (t - m + 1 / 2) B := by
  set χ : ℝ → ℝ := fun s =>
    Real.smoothTransition (8 * s - 1) * Real.smoothTransition (7 - 8 * s)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hχ0 : ∀ s, s ≤ 0 ∨ 1 ≤ s → χ s = 0 := fun s hs => by
    rcases hs with h | h
    · simp [χ, Real.smoothTransition.zero_of_nonpos (show 8 * s - 1 ≤ 0 by linarith)]
    · simp [χ, Real.smoothTransition.zero_of_nonpos (show 7 - 8 * s ≤ 0 by linarith)]
  set γ : ℝ → ℝ := fun s => s₀ + χ s * (m + s - 1 / 2 - s₀)
  have hγ : ContDiff ℝ ∞ γ :=
    contDiff_const.add (hχ.mul (((contDiff_const.add contDiff_id).sub contDiff_const).sub
      contDiff_const))
  let H₀ : Homotopy (sumFamily P (movedFamily e P')) (sumFamily P (movedFamily e P')).zero
      (sumFamily P (movedFamily e P')) (sumFamily P (movedFamily e P')).zero :=
    { frame := fun s => F (γ s)
      coeff := fun _ _ => 0
      frame_left := fun s hs => by simp [γ, hχ0 s (Or.inl hs), hs₀]
      frame_right := fun s hs => by simp [γ, hχ0 s (Or.inr hs), hs₀]
      smooth_frame := fun a b =>
        (hF.smooth a b).comp ((hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      smooth_coeff := fun _ => contDiff_const
      coeff_support := fun _ _ => rfl
      coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩ }
  set c := fun s => χ s • sumElement (η (γ s)) (movedElement e (η' (γ s)))
  have hc : ContDiff ℝ ∞ c := hχ.smul (contDiff_sumElement (hη.comp hγ) (hη'.comp hγ))
  have hsupp : ∀ s, s ∉ Icc (0 : ℝ) 1 → c s = 0 := fun s hs => by
    simp only [mem_Icc, not_and_or, not_le] at hs
    simp [c, hχ0 s (hs.imp le_of_lt le_of_lt)]
  refine ⟨addPath H₀ c hc hsupp, fun t ht B hB => ?_⟩
  rw [abs_le] at ht
  have h1 : χ (t - m + 1 / 2) = 1 := by
    simp only [χ]
    rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (by linarith [ht.2]), one_mul]
  have hγt : γ (t - m + 1 / 2) = t := by
    simp only [γ, h1]
    ring
  have hframe : (addPath H₀ c hc hsupp).frame (t - m + 1 / 2) = F t := congrArg F hγt
  have hgrad : (addPath H₀ c hc hsupp).baseGradient (t - m + 1 / 2) B = G t B := by
    rw [baseGradient_addPath H₀ c hc hsupp _ hB, hG t B hB,
      ← gradient_movedElement e (η' t) hB, ← gradient_sumElement _ _ hB]
    simp only [c, h1, one_smul, hγt]
    rw [add_eq_right]
    funext a x
    simp [Homotopy.baseGradient, H₀, gradient_zero_element, matForm]
  rw [← componentsField_homotopy]
  simp only [componentsField, symmMatrix, hframe, hgrad]

end FarTopology.InstantonClosed

end
