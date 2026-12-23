/-
Every compact surface with boundary and negative Euler characteristic has a hyperbolic structure.
-/
import Canon.Lemmas.Checks.Surface.Triangulable
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Interior
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates

/-!
# Hyperbolic structures of surfaces with boundary

The interior of a compact surface with boundary, of negative Euler characteristic, has complete
hyperbolic metrics of finite area: those with given lambda lengths of an ideal triangulation.

## Main results

* `FurtherNotions.exists_isHyperbolicHolonomy_of_boundary`
-/

open scoped MatrixGroups UpperHalfPlane
open Topology Surface

namespace FurtherNotions

/-- A surface with punctures and negative Euler characteristic has a complete metric of finite
area. -/
theorem exists_isFiniteAreaUniformization {X : Type*} [TopologicalSpace X] {g n : ℕ}
    (hX : IsOfType X g 0 n) (hn : 0 < n) (hgn : 2 < 2 * g + n) :
    ∃ p : ℍ → X, Teichmuller.IsFiniteAreaUniformization p := by
  obtain ⟨ι, hι⟩ := hX.exists_isPuncturedSurface
  obtain ⟨F, E, ⟨T⟩⟩ := (Checks.Triangulable.nonempty_idealTriangulation_iff hX).2
    ⟨hn, by omega⟩
  obtain ⟨-, -, -, Φ, -⟩ := Teichmuller.exists_homeomorph_lambdaLength hι T
  obtain ⟨x⟩ : Nonempty (Teichmuller.DecoratedSpace ι) := ⟨Φ.symm fun _ => ⟨1, one_pos⟩⟩
  obtain ⟨⟨p, hp⟩, -⟩ := Quot.exists_rep x.forget
  exact ⟨p, hp⟩

/-- **Every compact surface with boundary and negative Euler characteristic has a hyperbolic
structure**, its holes shrunk to punctures. -/
theorem exists_isHyperbolicHolonomy_of_boundary {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (hS : IsOfType S g n 0) (hn : 0 < n) (hgn : 2 < 2 * g + n) (x₀ : S) :
    ∃ ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ), IsHyperbolicHolonomy ρ₀ := by
  have hint : IsOfType ↥(TopManifold.boundary 2 S)ᶜ g 0 n := by
    have h := hS.setOf_isPlanarAt
    rw [add_zero] at h
    refine h.of_homeomorph (Homeomorph.setCongr ?_)
    rw [hS.topManifold_boundary_eq_setOf_not_isPlanarAt]
    exact Set.ext fun s => not_not.symm
  obtain ⟨p, hp⟩ := exists_isFiniteAreaUniformization hint hn hgn
  have := hS.compactSpace
  have := hS.connectedSpace
  have := hS.isTopologicalManifold.pathConnectedSpace
  exact exists_isHyperbolicHolonomy_of_isFiniteAreaUniformization hS.isTopologicalManifold x₀ hp

end FurtherNotions
