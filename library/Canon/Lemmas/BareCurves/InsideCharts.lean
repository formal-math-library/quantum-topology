/-
Smoothness and signs in the oriented coordinates of the interior of a manifold.
-/
import Canon.Lemmas.BareCurves.Hits
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.DiscTheoremBalls

/-!
# Maps in the oriented coordinates of the interior

## Main results

* `BareCurves.IsInsideAtlas.smoothAt`: smooth maps of the manifold are smooth in the coordinates.
* `BareCurves.IsInsideAtlas.jacobianSign_eq`: the sign of the Jacobian determinant says whether the
  orientation is preserved.
-/

open Manifold Set SignedZeros
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
  [IsManifold (𝓡∂ n) ∞ W] {o : Manifold.Orientation (𝓡∂ n) W} {κ}

/-- Smooth maps of the manifold are smooth in the coordinates of the interior. -/
theorem IsInsideAtlas.smoothAt (hκ : IsInsideAtlas o κ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : W → F} {x : (𝓡∂ n).interior W}
    (hψ : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, F) ∞ ψ x) : SmoothAt κ (fun x => ψ x) x := by
  have hx := (κ x).map_source (hκ.isOrientedAtlas.mem_source x)
  have h1 : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, F) ∞ ψ ((κ x).symm (κ x x)) := by
    rwa [(κ x).left_inv (hκ.isOrientedAtlas.mem_source x)]
  exact (h1.comp (κ x x)
    ((hκ.contMDiffOn x).contMDiffAt ((κ x).open_target.mem_nhds hx))).contDiffAt

/-- The sign of the Jacobian determinant of a map that keeps or reverses the orientation. -/
theorem IsInsideAtlas.jacobianSign_eq (hκ : IsInsideAtlas o κ) {ψ : W → EuclideanSpace ℝ (Fin n)}
    {x : (𝓡∂ n).interior W} (hψ : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ψ x) :
    (o.PreservesAt (Manifold.Orientation.euclidean n) ψ x →
      jacobianSign κ (fun x => ψ x) x = 1) ∧
    (o.PreservesAt (-Manifold.Orientation.euclidean n) ψ x →
      jacobianSign κ (fun x => ψ x) x = -1) := by
  have hx := (κ x).map_source (hκ.isOrientedAtlas.mem_source x)
  have h0 : (((κ x).symm (κ x x) : (𝓡∂ n).interior W) : W) = x := by
    rw [(κ x).left_inv (hκ.isOrientedAtlas.mem_source x)]
  have h1 := ((hκ.contMDiffOn x).contMDiffAt
    ((κ x).open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 (o' : Manifold.Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)))
      (ho : o.PreservesAt o' ψ x) :
      (Manifold.Orientation.euclidean n).PreservesAt o' (ψ ∘ fun y => ((κ x).symm y : W)) (κ x x) :=
    Manifold.Orientation.PreservesAt.comp (by rwa [h0]) (hκ.preservesAt x _ hx)
      (by rw [h0]; exact hψ.mdifferentiableAt (by simp)) h1
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · have h3 := Manifold.Orientation.det_pos_of_preservesAt_euclidean (h2 _ ho)
    exact congrArg (fun s : SignType => (s : ℤ)) (sign_pos h3)
  · have h3 := h2 _ ho
    have h4 : (fderiv ℝ (ψ ∘ fun y => ((κ x).symm y : W)) (κ x x)).det < 0 := by
      by_contra! h5
      have h6 : (fderiv ℝ (ψ ∘ fun y => ((κ x).symm y : W)) (κ x x)).det ≠ 0 := fun h7 => by
        have h8 := h3.bijective_mfderiv
        rw [mfderiv_eq_fderiv] at h8
        exact LinearMap.det_eq_zero_iff_ker_ne_bot.1 h7 (LinearMap.ker_eq_bot.2 h8.injective)
      exact (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (h5.lt_of_ne h6.symm)).not_neg h3
    exact congrArg (fun s : SignType => (s : ℤ)) (sign_neg h4)

end BareCurves
