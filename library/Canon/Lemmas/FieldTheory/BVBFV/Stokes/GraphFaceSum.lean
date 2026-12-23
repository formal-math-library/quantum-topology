/-
The differential of the integrand of a graph as a sum of faces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphPointFactors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StrataSum

/-!
# The faces of a graph

For gauge data with the properties Stokes' formula uses, the integral over configurations of the
differential of the integrand of a graph is the sum over the strata of the integrals of the faces
of its factors, the cutoff weights having their limits at the single strata.

* `BVBFV.configurationIntegral_differentialIntegrand_eq_sum_stratumFace`: the formula.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}
  {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- The products of a weight with the differential and of its differential with the factors
cancel under the integral. -/
theorem configurationIntegral_graph_weight_stokes (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ)
    (hdeg : slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 =
      k * (n + 1) + boundaryCount G l * n)
    (φ : PointFunction k (boundaryCount G l) P.M P.N) (hφ : φ.IsSmooth (n := n))
    (hφ0 : ∀ z ∈ tsupport fun z : (Fin k → P.M) × (Fin (boundaryCount G l) → P.N) =>
        φ.eval G.incl z.1 z.2,
      Injective z.1 ∧ (n = 0 → Injective z.2) ∧ ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (z.1 v)) :
    configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        (φ.eval G.incl x y : ℂ) * (graphDifferentialValue Γ x y w : ℂ)) +
      configurationIntegral P.orientation P.boundaryOrientation
        (covectorProduct G (graphPointFactors Γ) φ) = 0 := by
  obtain ⟨-, h⟩ := configurationIntegral_graphPointFactors_stokes hG hΓ hφ hφ0 hdeg
  rw [← configurationIntegral_add
    (IsConfigurationIntegrable.mul_continuous
      (isConfigurationIntegrable_graphDifferentialValue hG hΓ)
      (PointFunction.continuous_eval (n := n) (hG.incl_eq ▸ P.smooth_incl.continuous) hφ))
    (by simpa using (PointFunction.isConfigurationIntegrable_covector hG.incl_eq hG.smooth_eta hφ
        (graphPointFactors Γ) (isRegular_graphPointFactors hG hΓ) 1))]
  refine Eq.trans ?_ h
  exact congrArg _ (funext fun x => funext fun y => funext fun w => add_comm _ _)

/-- **The differential of the integrand of a graph is the sum of its faces.** -/
theorem configurationIntegral_differentialIntegrand_eq_sum_stratumFace
    (hG : IsStokesGaugeData P G) (hΓ : IsGraph V G τ l Γ)
    (hdeg : slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 =
      k * (n + 1) + boundaryCount G l * n)
    {Q : Stratum k (boundaryCount G l) → PointFunction k (boundaryCount G l) P.M P.N}
    (hQ : ∀ T, (Q T).IsSmooth (n := n))
    (hQ0 : ∀ T x y, 0 ≤ (Q T).eval G.incl x y ∧
      ((Q T).eval G.incl x y = 0 ↔ (x, y) ∈ Stratum.locus P T))
    (hlim : ∀ T (f : (Fin k → P.M) × (Fin (boundaryCount G l) → P.N) → ℝ), Continuous f →
      (∀ z ∈ Stratum.locus P T, z ∉ Stratum.genericLocus P T → f =ᶠ[𝓝 z] 0) →
      Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
          (f (x, y) : ℂ) *
            covectorProduct G (graphPointFactors Γ) ((Q T).comp (faceCutoff ε)) x y w)
        (𝓝[>] 0) (𝓝 (-stratumFace G (graphPointFactors Γ) T f)))
    (hface : ∀ T, IsStratumFaceIntegrable G (graphPointFactors Γ) T) :
    configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
      (((graphSign Γ * ((configurationDimension n k (boundaryCount G l) : ℤ) +
          (G.variables ι).listDegree l).negOnePow : ℤˣ) : ℤ) : ℂ) *
        ∑ T : Stratum k (boundaryCount G l),
          stratumFace G (graphPointFactors Γ) T fun _ => 1 := by
  have hsum := configurationIntegral_eq_sum_stratumFace hG.incl_eq hG.smooth_eta
    (isRegular_graphPointFactors hG hΓ) (isConfigurationIntegrable_graphDifferentialValue hG hΓ)
    (configurationIntegral_graph_weight_stokes hG hΓ hdeg) hQ hQ0 hlim hface
  rw [← hsum, show differentialIntegrand Γ = _ from
    funext fun x => funext fun y => funext fun w => differentialIntegrand_eq Γ x y w]
  exact Supplements.configurationIntegral_const_mul _ _

end BVBFV
