/-
Stokes' formula for the integrand of a graph, without further hypotheses.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryCutoffLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterWeight
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.CutoffLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorCutoffLocal
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StratumIntegrable

/-!
# The faces of the graphs of gauge data

Every stratum has a weight whose cutoff concentrates on its face, and every face is integrable.
So for gauge data with the properties Stokes' formula uses the integral of the differential of the
integrand of a graph is the sum of the values of its strata.

* `BVBFV.exists_stratumWeight`: the weight of a stratum.
* `BVBFV.configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue`: the formula.
-/

open Filter Function Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
  {S : List (PointFactor n k m P.M P.N)}

/-- **The weight of a stratum**: the differential of its cutoff against the product tends to minus
the face for every weight vanishing near the points where the cluster is not alone. -/
theorem exists_stratumWeight (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hS : ∀ j ∈ S, j.IsRegular) (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n)
    (T : Stratum k m) :
    ∃ Q : PointFunction k m P.M P.N, Q.IsSmooth (n := n) ∧
      (∀ x y, 0 ≤ Q.eval G.incl x y ∧ (Q.eval G.incl x y = 0 ↔ (x, y) ∈ Stratum.locus P T)) ∧
      ∀ f : (Fin k → P.M) × (Fin m → P.N) → ℝ, Continuous f →
        (∀ z ∈ Stratum.locus P T, z ∉ Stratum.genericLocus P T → f =ᶠ[𝓝 z] 0) →
        Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
            (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w)
          (𝓝[>] 0) (𝓝 (-stratumFace G S T f)) := by
  have hface : IsStratumFaceIntegrable G S T := isStratumFaceIntegrable hincl heta hS T
  rcases T with T | T
  · obtain ⟨Q, hQ, hQ0, hQL, hloc⟩ :=
      exists_boundaryClusterWeight P T.bulk T.side
    have hQ0' : ∀ x y, 0 ≤ Q.eval G.incl x y ∧
        (Q.eval G.incl x y = 0 ↔ (x, y) ∈ Stratum.locus P (Sum.inl T : Stratum k m)) :=
      fun x y => hincl ▸ ⟨hQ0 x y, hQL x y⟩
    refine ⟨Q, hQ, hQ0', fun f hf hvan => tendsto_cutoff_stratum hincl heta hS hQ hQ0' hface
      (fun z hz => tendsto_boundaryCutoff_local hincl heta hS hdeg hQ hz (hloc z.1 z.2 hz.1) hface)
      hf hvan⟩
  · obtain ⟨Q, hQ, hQ0, hQL, hloc⟩ :=
      exists_interiorClusterWeight (m := m) P T.points
    have hQ0' : ∀ x y, 0 ≤ Q.eval G.incl x y ∧
        (Q.eval G.incl x y = 0 ↔ (x, y) ∈ Stratum.locus P (Sum.inr T : Stratum k m)) :=
      fun x y => hincl ▸ ⟨hQ0 x y, hQL x y⟩
    refine ⟨Q, hQ, hQ0', fun f hf hvan => tendsto_cutoff_stratum hincl heta hS hQ hQ0' hface
      (fun z hz => tendsto_interiorCutoff_local hincl heta hS hdeg hQ hz (hloc z.1 z.2 hz.1) hface)
      hf hvan⟩

variable {ι : Type} {V : Interaction n P.M ι} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point}
  {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- **Stokes' formula for a graph**: the integral of the differential of its integrand is the sum
of the values of its strata. -/
theorem configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue
    (hG : IsStokesGaugeData P G) (hΓ : IsGraph V G τ l Γ)
    (hdeg : slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 =
      k * (n + 1) + boundaryCount G l * n) :
    configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
      ∑ T : Stratum k (boundaryCount G l), graphFaceValue Γ T := by
  have hS := isRegular_graphPointFactors hG hΓ
  have hd : ((graphPointFactors Γ).map PointFactor.degree).sum + 1 =
      k * (n + 1) + boundaryCount G l * n := by rwa [sum_degree_graphPointFactors]
  choose Q hQ hQ0 hlim using
    fun T => exists_stratumWeight hG.incl_eq hG.smooth_eta hS hd T
  simp only [graphFaceValue, ← Finset.mul_sum]
  exact configurationIntegral_differentialIntegrand_eq_sum_stratumFace hG hΓ hdeg hQ hQ0 hlim
    fun T => isStratumFaceIntegrable hG.incl_eq hG.smooth_eta hS T

end BVBFV
