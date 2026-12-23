/-
An orientation-preserving homeomorphism of the sphere has a fixed point.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.Lemmas.Checks.SurfaceInvolution.Antipode
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Fixed points on the sphere

A self-map of the sphere without fixed points is pushed along great circles to the antipodal map,
which reverses the orientation of the two-sphere. So an orientation-preserving homeomorphism of a
closed surface of genus zero has a fixed point.

## Main results

* `Checks.SurfaceInvolution.homotopic_neg_of_forall_ne`
* `Checks.SurfaceInvolution.nonempty_fixedPoints_of_genus_zero`
-/

open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.SurfaceInvolution

/-- A self-map of the unit sphere without fixed points is homotopic to the antipodal map. -/
theorem homotopic_neg_of_forall_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) (hf : ∀ x, f x ≠ x) :
    f.Homotopic ⟨fun x => -x, continuous_neg⟩ := by
  have hv : ∀ p : I × sphere (0 : E) 1,
      (1 - (p.1 : ℝ)) • (f p.2 : E) - (p.1 : ℝ) • (p.2 : E) ≠ 0 := fun ⟨t, x⟩ h => by
    have h1 : ‖(f x : E)‖ = 1 := norm_eq_of_mem_sphere _
    have h2 : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere _
    have h3 := congrArg norm (sub_eq_zero.1 h)
    simp only [norm_smul, h1, h2, Real.norm_eq_abs, mul_one, abs_of_nonneg t.2.1,
      abs_of_nonneg (sub_nonneg.2 t.2.2)] at h3
    have h4 : (t : ℝ) = 1 / 2 := by linarith
    refine hf x (Subtype.ext (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) ?_))
    have h5 := sub_eq_zero.1 h
    simp only [h4] at h5
    norm_num at h5 ⊢
    exact h5
  have hc : Continuous fun p : I × sphere (0 : E) 1 =>
      (1 - (p.1 : ℝ)) • (f p.2 : E) - (p.1 : ℝ) • (p.2 : E) := by fun_prop
  refine ⟨⟨⟨fun p => ⟨‖(1 - (p.1 : ℝ)) • (f p.2 : E) - (p.1 : ℝ) • (p.2 : E)‖⁻¹ •
    ((1 - (p.1 : ℝ)) • (f p.2 : E) - (p.1 : ℝ) • (p.2 : E)), ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (hv p))
  · exact ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hv p)).smul hc).subtype_mk _
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

/-- An orientation-preserving homeomorphism of the two-sphere has a fixed point. -/
theorem nonempty_fixedPoints_sphere
    {o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1}
    (hf : o.HomeomorphPreserves o f) : (fixedPoints f).Nonempty := by
  by_contra hne
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  exact not_homeomorphPreserves_neg o (hf.of_homotopic le_rfl
    (homotopic_neg_of_forall_ne (f : C(sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)) fun x hx => hne ⟨x, hx⟩))

/-- **An orientation-preserving homeomorphism of a closed surface of genus zero has a fixed
point.** -/
theorem nonempty_fixedPoints_of_genus_zero {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    (hS : Surface.IsOfType S 0 0 0) {o : Manifold.Orientation (𝓡 2) S} {f : S ≃ₜ S}
    (hf : o.HomeomorphPreserves o f) : (fixedPoints f).Nonempty := by
  have := hS.connectedSpace
  obtain ⟨e⟩ := (Surface.isOfType_iff_nonempty_homeomorph (Surface.isOfType_of_homeomorph_standard
    (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))).1 hS
  obtain ⟨o', he⟩ : ∃ o' : Manifold.Orientation (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1), o.HomeomorphPreserves o' e :=
    (o.homeomorphPreserves_or_neg (Manifold.sphereOrientation 2) e).elim (⟨_, ·⟩) (⟨_, ·⟩)
  have hτ := hf.trans_of_isInteriorPoint he fun _ _ => BoundarylessManifold.isInteriorPoint
  have he' := he.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨x, hx⟩ := nonempty_fixedPoints_sphere
    (he'.trans_of_isInteriorPoint hτ fun _ _ => BoundarylessManifold.isInteriorPoint)
  exact ⟨e.symm x, (e.symm_apply_eq.2 (Eq.symm hx)).symm⟩

end Checks.SurfaceInvolution
