/-
Normalised kernels on a closed manifold and the integrals of products of closed forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualKernel
import Canon.Lemmas.Manifold.BoundaryKernel.ClosedPeriods

/-!
# The sign of the kernel of the residual fields

On a closed manifold a form on the pairs of distinct points whose integrals over small spheres of
first points tend to `1` has a multiple of `crossForm α β` as its differential only if that multiple
reproduces the integrals of products of closed forms.

* `BVBFV.PolarisedManifold.wedgeIntegral_comm`: the product in the other order.
* `BVBFV.PolarisedManifold.mul_sum_wedgeIntegral_eq`: the integrals.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.PolarisedManifold

variable {n : ℕ} (P : PolarisedManifold n)

/-- The integral of the product of two forms in the other order. -/
theorem wedgeIntegral_comm {p q : ℕ} (h : p + q = n + 1)
    (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    P.wedgeIntegral α β = (-1) ^ (p * q) * P.wedgeIntegral β α := by
  rw [wedgeIntegral, wedgeForms_comm, integral_smul_form _ _ _ (by simp; omega), integral_castForm]
  rfl

variable [IsEmpty P.N] {r : Fin (n + 2) → ℕ}

/-- **The sign of the kernel of the residual fields.** -/
theorem mul_sum_wedgeIntegral_eq (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) (c : ℝ)
    {η : (z : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin n]→L[ℝ] ℝ}
    (hη : ∀ x₀ : P.M × P.M,
      ContDiffOn ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀ η)
        ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).target ∩
          (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).symm ⁻¹' {x | x.1 ≠ x.2}))
    (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 → ∀ w,
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z w = c * crossForm α β z w)
    (hone : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y → Tendsto (fun r : ℝ =>
      frameSign (P.orientation.toFun y) (fun i =>
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (n + 1)))) *
      integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            ((extChartAt (𝓡∂ (n + 1)) y).symm (extChartAt (𝓡∂ (n + 1)) y y +
              r • (u : EuclideanSpace ℝ (Fin (n + 1)))), y)) η)) (𝓝[>] 0) (𝓝 1))
    (p : Fin (n + 2)) (θ : P.closedB (n + 1 - p)) (φ : P.closedA p) :
    c * ∑ k, P.wedgeIntegral θ.1.1 (α p k).1.1 * P.wedgeIntegral (β p k).1.1 φ.1.1 =
      P.wedgeIntegral θ.1.1 φ.1.1 := by
  have hint : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y := fun y =>
    ((𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint y).resolve_right fun h => by
      obtain ⟨z, -⟩ := (P.isBoundary.2.2.1.symm.le h : y ∈ range P.incl)
      exact isEmptyElim z
  obtain ⟨hs, hd⟩ := crossForm_smooth_closed α β
  have hik : n + 1 - (p : ℕ) + p = n + 1 := by omega
  have h := BoundaryKernel.pairing_differential_eq_neg P.isBoundary P.smooth_incl
    (contDiffWithinAt_of_forall_contDiffOn hη)
    (D := c • crossForm α β)
    ((smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1)).smul_mem c hs)
    (by rw [Manifold.extDeriv_smul, hd, smul_zero])
    (fun z hz => ContinuousAlternatingMap.ext fun w => hdη z hz w)
    (fun y => hone y (hint y)) hik θ.1.2.1 (LinearMap.mem_ker.1 θ.2) φ.1.2.1
    (LinearMap.mem_ker.1 φ.2)
  rw [pairing_smul_left _ (by simp; omega), smul_eq_mul,
    P.pairing_crossForm_eq_sum α β hik θ.1.2.1 φ.1.2.1 p rfl] at h
  exact neg_injective ((mul_neg _ _).symm.trans h)

end BVBFV.PolarisedManifold
