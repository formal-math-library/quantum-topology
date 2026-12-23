/-
A disoriented surface cut open along its seams, inside its orientation double cover.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CoverFrame
import Canon.Lemmas.Checks.NeatPiece.Charts
import Canon.Lemmas.Manifold.OrientationCover.Smooth

/-!
# Cutting a disoriented surface in its double cover

If the seams of a disoriented surface cross its boundary, the points of the orientation double cover
which carry the orientation of their region, together with those over the seams, form a neat piece.
This is the surface cut open along its seams.

## Main definitions

* `Khovanov.DisorientedManifold.IsNeat`: the seams cross the boundary.
* `Khovanov.DisorientedManifold.IsNeat.piece`: the surface cut open.
-/

open Set Filter Topology Module Manifold Function Checks
open scoped Manifold ContDiff

noncomputable section

namespace Khovanov.DisorientedManifold

open TwistedIBundle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] (d : DisorientedManifold (𝓡∂ 2) X)

/-- The seams cross the boundary: at a boundary point of a seam some vector of the fringe is tangent
to the boundary. -/
def IsNeat : Prop :=
  ∀ x (h : x ∈ d.seam), ∃ v : EuclideanSpace ℝ (Fin 2), v ∈ d.fringe x h ∧
    ((𝓡∂ 2).IsBoundaryPoint x → v 0 = 0)

variable {d}

/-- A function that defines the seams is neat. -/
theorem IsNeat.isNeatAt (hd : d.IsNeat) {x : X} (h : x ∈ d.seam) {φ : X → ℝ}
    (hφ : d.fringe x h = {v | @LT.lt ℝ _ 0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x v)}) : IsNeatAt φ x := by
  obtain ⟨v, hv, hv0⟩ := hd x h
  rw [hφ] at hv
  exact ⟨v, hv0, @ne_of_gt ℝ _ _ _ hv⟩

end Khovanov.DisorientedManifold

namespace Manifold

open TwistedIBundle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- A function on the orientation double cover which comes from a neat function is neat. -/
theorem IsNeatAt.comp_proj {φ : X → ℝ} {ξ : Cover (𝓡∂ 2) X} (h : IsNeatAt φ (Cover.proj ξ))
    (hφ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) φ (Cover.proj ξ)) :
    IsNeatAt (fun η : Cover (𝓡∂ 2) X => φ (Cover.proj η)) ξ := by
  obtain ⟨v, hv, hvφ⟩ := h
  refine ⟨v, fun hb => hv ((Cover.isLocalDiffeomorph_proj (n := ∞) ξ).isBoundaryPoint_iff
    (by simp) |>.1 hb), ?_⟩
  have h1 := mfderiv_comp ξ hφ ((Cover.contMDiff_proj (n := 1) ξ).mdifferentiableAt one_ne_zero)
  have h2 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun η : Cover (𝓡∂ 2) X => φ (Cover.proj η)) ξ :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ (Cover.proj ξ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h1).trans
      (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ (Cover.proj ξ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
          (Cover.mfderiv_proj ξ)))
  rwa [h2]

end Manifold

namespace Khovanov.DisorientedManifold

open TwistedIBundle

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {d : DisorientedManifold (𝓡∂ 2) X}

/-- **The surface cut open along its seams**: near a point over a seam the chart has, up to its
sign, a function that defines the seam as second coordinate. -/
theorem IsNeat.exists_chart (hd : d.IsNeat) {ξ₀ : Cover (𝓡∂ 2) X} (h : Cover.proj ξ₀ ∈ d.seam) :
    ∃ U ∈ 𝓝 (Cover.proj ξ₀), ∃ φ : X → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ U ∧
      (∀ x ∈ U, φ x = 0 ↔ x ∈ d.seam) ∧ (∀ x ∈ U, ∀ hx : x ∈ d.seam,
        d.fringe x hx = {v | @LT.lt ℝ _ 0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x v)}) ∧
      ∃ (t : Bool) (c : NeatChart d.cutSet), ξ₀ ∈ c.source ∧ (∀ ξ ∈ c.source, Cover.proj ξ ∈ U) ∧
        ∀ ξ ∈ c.source, c.coord ξ 1 = if t then φ (Cover.proj ξ) else -φ (Cover.proj ξ) := by
  obtain ⟨U, hU, φ, hφ, hz, hfr, t, ht⟩ := exists_side h
  refine ⟨U, hU, φ, hφ, hz, hfr, t, ?_⟩
  let ψ : X → ℝ := fun x => if t then φ x else -φ x
  have hψ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ U := by
    cases t
    · exact hφ.neg
    · exact hφ
  have hφd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) φ (Cover.proj ξ₀) :=
    (hφ.contMDiffAt hU).mdifferentiableAt (by simp)
  have hn : IsNeatAt ψ (Cover.proj ξ₀) := by
    obtain ⟨v, hv, hvφ⟩ := hd.isNeatAt h (hfr _ (mem_of_mem_nhds hU) h)
    cases t
    · refine ⟨v, hv, ?_⟩
      have h1 := hφd.hasMFDerivAt.neg.mfderiv
      intro h2
      refine hvφ (neg_eq_zero.1 ((DFunLike.congr_fun h1 v).symm.trans h2))
    · exact ⟨v, hv, hvφ⟩
  obtain ⟨c, hc, hcO, hcψ⟩ := NeatChart.exists_of_isNeatAt (K := d.cutSet)
    (hn.comp_proj ((hψ.contMDiffAt hU).mdifferentiableAt (by simp)))
    (inter_mem (Cover.continuous_proj.continuousAt.preimage_mem_nhds hU) ht)
    (hψ.comp Cover.contMDiff_proj.contMDiffOn fun ξ hξ => hξ.1) fun ξ hξ => hξ.2
  exact ⟨c, hc, fun ξ hξ => (hcO hξ).1, hcψ⟩

/-- **The surface cut open along its seams**, as a neat piece of the orientation double cover. -/
def IsNeat.piece (hd : d.IsNeat) : NeatPiece (Cover (𝓡∂ 2) X) where
  carrier := d.cutSet
  isClosed_carrier := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ξ hξ => by
    have h : Cover.proj ξ ∉ d.seam := fun h => hξ (mem_cutSet_of_mem_seam h)
    exact (eventually_mem_cutSet_iff h).mono fun η hη hη' => hξ (hη.1 hη'))
  exists_chart ξ hξ := by
    by_cases h : Cover.proj ξ ∈ d.seam
    · obtain ⟨-, -, -, -, -, -, -, c, hc, -⟩ := hd.exists_chart h
      exact ⟨c, hc⟩
    · exact NeatChart.exists_of_mem_nhds ((eventually_mem_cutSet_iff h).mono fun η hη => hη.2 hξ)

end Khovanov.DisorientedManifold
