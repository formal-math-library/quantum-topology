/-
Small functions whose graphs over a holomorphic curve are complex surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCriterion
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Carried

/-!
# Complex graphs and solutions

A surface near a holomorphic curve is the graph of a small function.  Its tangent planes are complex
for a given structure if and only if the function solves the equation of that structure, and the
surface is immersed.  A surface that is carried to a holomorphic curve has complex tangent planes.

## Main results

* `FarFloer.Taubes.IsCarried.hasComplexPlanes`
* `EmbeddedContact.exists_forall_isTermSolution_iff`
-/

universe u

open Complex EmbeddedContact Filter Function Manifold3 Set
open FarFloer.Taubes Topology
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {v w : Parametrisation M} {φ : w.Domain → v.Domain}

theorem IsCarried.image_eq (h : IsCarried w v φ) (hφ : BijOn φ w.interior v.interior) :
    v.image = w.image := by
  rw [Parametrisation.image, Parametrisation.image, ← hφ.image_eq, image_image]
  exact image_congr fun z hz => h.map_apply z hz

/-- **The tangent planes of a reparametrised curve** are complex. -/
theorem IsCarried.hasComplexPlanes [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    [T1Space w.Domain] (h : IsCarried w v φ) (hv : v.IsTamedCurve α X)
    (hw : ∀ z ∈ w.interior, Injective (curveDeriv w z)) : HasComplexPlanes X w := fun z hz b => by
  obtain ⟨-, hT2, -, -, hvs, hvX, -⟩ := hv
  have hz' : z ∈ immersedPart w := ⟨hz, hw z hz⟩
  obtain ⟨a, ha⟩ := h.surjective_mfderiv hvs hz'
    (I * (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) b)
  refine ⟨a, ?_⟩
  rw [h.curveDeriv_eq hvs hz', h.curveDeriv_eq hvs hz', ha, ← h.map_apply z hz]
  exact (hvX _ (h.mapsTo hz) _).symm

end FarFloer.Taubes

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **The functions whose graphs are complex** are the solutions of the equation. -/
theorem exists_forall_isTermSolution_iff (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ (X : M → ℝ × Space →L[ℝ] ℝ × Space) (f : v.Domain → ℂ), (∀ x w, X x (X x w) = -w) →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior → (∀ z ∈ v.interior, ‖fieldJet Y f z‖ ≤ r) →
        (HasComplexPlanes X (moved E v (frameSection α J v e f ())) ↔
          IsTermSolution v Y (graphTerm α J X E v e Y) f) ∧
        ∀ z ∈ v.interior, Injective (curveDeriv (moved E v (frameSection α J v e f ())) z) := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_hasComplexPlanes_iff hα hn hJ hE hv
  obtain ⟨r₂, hr₂, h2⟩ := exists_forall_injective_curveDeriv hα hn hJ hE hv
  filter_upwards [Ioo_mem_nhdsGT hr₁, Ioo_mem_nhdsGT hr₂] with r h3 h4 X f hX hf hfr
  have h5 (z) (hz : z ∈ v.interior) : ‖f z‖ ≤ r := (norm_fst_le (fieldJet Y f z)).trans (hfr z hz)
  exact ⟨(h1 X hX f hf fun z hz => (h5 z hz).trans_lt h3.2).trans ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩,
    h2 f hf fun z hz => (h5 z hz).trans_lt h4.2⟩

end EmbeddedContact
