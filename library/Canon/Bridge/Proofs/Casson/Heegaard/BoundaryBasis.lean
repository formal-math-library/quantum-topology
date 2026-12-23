/-
Bases of the punctured surface of a disc chart.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingBoundary
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingDiscChart
import Canon.Bridge.Proofs.Casson.Heegaard.PuncturedSurface

/-!
# Bases of the punctured surface of a disc chart

A basis with the sense of a boundary moves to the surface less the disc of a disc chart, off any
given point, and there the word of the surface represents the boundary loop.

## Main results

* `Bridge.HasBoundaryBasis.exists_puncturedSurface`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate unitInterval
open Path.Homotopic.Quotient (mk)
open FundamentalGroup (RepresentsLoop fromPath fundamentalGroupMulEquivOfPath)
open Casson.IsCassonOrientation (puncturedSurface boundaryLoop IsDiscChart)
open Canon.SurfaceWord (orientableWord)
open Canon.CassonHeegaard (IsSideChart sideOrientation torusBase torusChart farTorus diagonalArc)

namespace Bridge

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ}

variable [T2Space M] [ConnectedSpace M]

/-- A basis with the sense of a boundary moves to a disc chart off a given point of the
surface. -/
theorem HasBoundaryBasis.exists_puncturedSurface (hs : Canon.IsHeegaardSplitting g H₁ H₂)
    {z : ↥(H₁ ∩ H₂)} {v : Fin g × Fin 2 → FundamentalGroup ↥(H₁ ∩ H₂) z}
    (hv : HasBoundaryBasis o H₁ H₂ v) (x₀ : M) (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (θ : FreeGroup (Fin g × Fin 2) ≃*
        FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)
      (C : Path z ⟨x₀, hx₀⟩),
      IsDiscChart o H₁ H₂ ψ ∧ (∀ u, (ℓ u : M) = boundaryLoop ψ u) ∧
      RepresentsLoop (θ (orientableWord g)) ℓ ∧
      ∀ j, FundamentalGroup.map
          (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
            C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (θ (FreeGroup.of j)) =
        fundamentalGroupMulEquivOfPath C (v j) := by
  obtain ⟨φ, h, x, θ, c, hR, hgen⟩ := hv
  -- a point of the surface other than the given one
  obtain ⟨w, hw⟩ : ∃ w : ↥(H₁ ∩ H₂), (w : M) ≠ x₀ := by
    by_cases h₀ : (h.plane 0 : M) = x₀
    · exact ⟨h.plane 1, fun h₁ => zero_ne_one
        (h.isOpenEmbedding_plane.injective (Subtype.ext (h₀.trans h₁.symm)))⟩
    · exact ⟨_, h₀⟩
  obtain ⟨φ₁, k, hk0⟩ := Canon.CassonHeegaard.exists_isSideChart o.toOther hs w.2
  obtain ⟨φ₂, hφ₂, hrange, -, -⟩ := Canon.CassonHeegaard.exists_isSideChart_of_isPositiveAt
    k.isOpenEmbedding_plane (k.isPositiveAt_plane hs 0) isOpen_compl_singleton
    (show (k.plane 0 : M) ∈ ({x₀}ᶜ : Set M) by
      rw [coe_plane_zero, hk0]; exact hw)
  obtain ⟨ψ, hd, heq⟩ := exists_isDiscChart_eqOn_of_isSideChart hφ₂
  have hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ := by
    refine ⟨hx₀, ?_⟩
    rintro ⟨u, ⟨hu, -⟩, hux⟩
    exact hrange ⟨u, rfl⟩ ((heq u hu.ge).symm.trans hux)
  have h' := isSideChart_of_isDiscChart hd
  obtain ⟨ℓ, hℓ⟩ := exists_boundaryLoop h'
  obtain ⟨x', E, τ, hE, -, hEb⟩ := exists_slide hs h h' (y := boundaryPlane h 0)
    (y' := boundaryPlane h' 0) (by simp [boundaryPlane]) (by simp [boundaryPlane]) rfl rfl x
  have := (pathConnectedSpace_compl hs o (boundaryPlane h' 0)).1
  let q : Path x' (puncturedToCompl h' ⟨x₀, hψ⟩) := PathConnectedSpace.somePath _ _
  let B := MulEquiv.ofBijective _ (bijective_map_puncturedToCompl h' ⟨x₀, hψ⟩)
  set val : C(({boundaryPlane h' 0}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  set θ' := ((θ.trans E).trans (fundamentalGroupMulEquivOfPath q)).trans B.symm
  have hθ' : ∀ u, FundamentalGroup.map (puncturedToCompl h') ⟨x₀, hψ⟩ (θ' u) =
      fundamentalGroupMulEquivOfPath q (E (θ u)) := fun u => B.apply_symm_apply _
  refine ⟨ψ, hψ, ℓ, θ', (c.trans τ).trans (q.map val.continuous), hd, hℓ, ?_, fun j => ?_⟩
  · refine (representsLoop_puncturedToCompl_iff h' hs ℓ hℓ).1 ?_
    rw [hθ', FundamentalGroup.representsLoop_mulEquivOfPath_iff]
    exact hEb _ hR
  · refine (Canon.fundamentalGroup_map_comp val (puncturedToCompl h') _).trans ?_
    rw [hθ', Canon.map_equivOfPath, hE, hgen]
    exact ((Canon.equivOfPath_trans _ _ _).trans
      (congrArg _ (Canon.equivOfPath_trans _ _ _))).symm

end Bridge
