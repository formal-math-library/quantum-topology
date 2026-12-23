/-
Holomorphic maps in the coordinates near the cylinder over a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Maps in fibred charts

A fibred chart is a local diffeomorphism. It takes maps of the plane that are holomorphic in the
coordinates to holomorphic maps.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.isLocalDiffeomorphAt`
* `EmbeddedContact.Ends.IsFibredChart.map_nhds_eq`: a fibred chart is a local homeomorphism.
* `EmbeddedContact.Ends.IsFibredChart.pairDeriv_comp`: the chain rule.
* `EmbeddedContact.Ends.IsFibredChart.isHolomorphicMap`: holomorphic maps in the coordinates.
-/

open Complex Function Set FarFloer.Taubes
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

namespace IsFibredChart

/-- A fibred chart is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (h : IsFibredChart α X σ C K Φ) {p : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun _ => h.contMDiff.contMDiffAt) ?_
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p = chartDeriv Φ p :=
    ((h.contMDiff.fst.mdifferentiable (by simp) p).mfderiv_prod
      (h.contMDiff.snd.mdifferentiable (by simp) p)).trans (by rw [mfderiv_eq_fderiv]; rfl)
  rw [h1]
  exact ⟨h.injective_chartDeriv p hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (chartDeriv Φ p).toLinearMap) (by simp [Complex.finrank_real_complex])).1
      (h.injective_chartDeriv p hp)⟩

/-- **Fibred charts are local homeomorphisms.** -/
theorem map_nhds_eq (h : IsFibredChart α X σ C K Φ) {p : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) :
    Filter.map Φ (𝓝 p) = 𝓝 (Φ p) :=
  (h.isLocalDiffeomorphAt hp).map_nhds_eq'

/-- **The chain rule** for a map of the plane in the coordinates. -/
theorem pairDeriv_comp (h : IsFibredChart α X σ C K Φ) {f : ℂ → ℝ × ℝ × ℂ} {ζ : ℂ}
    (hf : DifferentiableAt ℝ f ζ) (v : ℂ) :
    pairDeriv (fun z => Φ (f z)) ζ v = chartDeriv Φ (f ζ) (fderiv ℝ f ζ v) := by
  refine Prod.ext ?_ ?_
  · have h1 : DifferentiableAt ℝ (fun p => (Φ p).1) (f ζ) :=
      (h.contMDiff.fst.contDiff.differentiable (by simp)) _
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (Φ (f z)).1) ζ =
        (fderiv ℝ (fun p => (Φ p).1) (f ζ)).comp (fderiv ℝ f ζ) :=
      mfderiv_eq_fderiv.trans (fderiv_comp ζ h1 hf)
    exact DFunLike.congr_fun h2 v
  · have h2 := mfderiv_comp ζ (h.contMDiff.snd.mdifferentiable (by simp) (f ζ))
      hf.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h2
    exact DFunLike.congr_fun h2 v

/-- **Holomorphic maps** in the coordinates are holomorphic. -/
theorem isHolomorphicMap (h : IsFibredChart α X σ C K Φ) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℝ × ℝ × ℂ} (hf : ContDiffOn ℝ ∞ f U) (h1 : ∀ z ∈ U, ‖(f z).2.2‖ < 1)
    (hJ : ∀ z ∈ U, fderiv ℝ f z I = K (f z).2 (fderiv ℝ f z 1)) :
    IsHolomorphicMap X U fun z => Φ (f z) := by
  refine ⟨h.contMDiff.comp_contMDiffOn hf.contMDiffOn, fun z hz v => ?_⟩
  have h2 (v : ℂ) : curveDeriv (planeMap ∅ fun z => Φ (f z)) z v =
      chartDeriv Φ (f z) (fderiv ℝ f z v) :=
    h.pairDeriv_comp ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) v
  have h3 : fderiv ℝ f z (I * v) = K (f z).2 (fderiv ℝ f z v) := by
    have h4 (w : ℂ) : fderiv ℝ f z w = w.re • fderiv ℝ f z 1 + w.im • fderiv ℝ f z I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [re_add_im]
    rw [h4 (I * v), h4 v, map_add, map_smul, map_smul, ← hJ z hz, hJ z hz, h.apply_apply]
    simp
    abel
  rw [h2, h2, h3]
  exact DFunLike.congr_fun (h.chartDeriv_comp (f z) (h1 z hz)) (fderiv ℝ f z v)

end IsFibredChart

end EmbeddedContact.Ends
