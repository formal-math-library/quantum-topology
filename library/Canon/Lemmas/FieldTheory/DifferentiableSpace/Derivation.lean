/-
Derivations of smooth functions are derivatives along curves.
-/
import Canon.Lemmas.Manifold.SmoothCurve
import Canon.Lemmas.Manifold.SuperPoint.Coordinates
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations and curves

The value at a point of a derivation of the smooth functions on a Hausdorff manifold without
boundary is the derivative along a smooth curve through this point.

## Main result

* `Manifold.exists_curve_of_derivation`
-/

open scoped ContDiff Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Derivations are derivatives along curves**: at every point a derivation of the smooth
functions is the derivative along a smooth curve. -/
theorem exists_curve_of_derivation (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) (p : M) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ γ 0 = p ∧
      ∀ h : C^∞⟮I, M; ℝ⟯, D h p = deriv (fun t => h (γ t)) 0 := by
  classical
  obtain ⟨Y, P, hY, hP, hPY, hPf⟩ := SuperPoint.exists_coords I p (Module.finBasis ℝ E)
  let φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : M => ℝ) p).comp ContMDiffMap.coeFnAlgHom
  set v : E := ∑ i, D (Y i) p • Module.finBasis ℝ E i
  obtain ⟨γ, hγ, rfl, hd⟩ := exists_contMDiff_curve (I := I) p v
  refine ⟨γ, hγ, rfl, fun h => ?_⟩
  let m : E →L[ℝ] ℝ := mvfderiv I h (γ 0)
  have h1 : HasFDerivAt (fun t => h (γ t)) (m.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) 0 :=
    ((h.contMDiff.mdifferentiable (by simp) (γ 0)).hasMFDerivAt.comp 0 hd).hasFDerivAt
  have h2 : D h (γ 0) = ∑ i, D (Y i) (γ 0) * P i h (γ 0) :=
    SuperPoint.derivation_chain_rule (ε := AlgHom.id ℝ ℝ) (N := 1) (φ := φ)
      ((pow_one _).trans LinearMap.ker_id) (fun _ => rfl) hY
      (D := φ.toLinearMap.comp D.toLinearMap) (fun f g => by
        show D (f * g) (γ 0) = D f (γ 0) * g (γ 0) + f (γ 0) * D g (γ 0)
        rw [D.leibniz]
        show f (γ 0) * D g (γ 0) + g (γ 0) * D f (γ 0) = _
        ring) (fun _ _ => .all _ _) P hP hPY h
  rw [h1.hasDerivAt.deriv, h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul, v, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have h3 := (hPf h).self_of_nhds i
  rw [tangentCoordChange_self (mem_extChartAt_source _)] at h3
  exact h3.symm

end Manifold
