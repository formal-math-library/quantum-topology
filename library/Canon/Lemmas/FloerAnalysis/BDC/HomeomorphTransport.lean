/-
Hat Heegaard Floer homology of nice diagrams is carried by homeomorphisms.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerAnalysis.BDC.CoverUnique
import Canon.Lemmas.HeegaardFloer.CellCodeTransport
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# Homeomorphisms and hat homology of nice diagrams

A nice diagram of a space is carried by a homeomorphism to a nice diagram with the same code.
With the uniqueness of the branched double cover, the hat homology of one double cover branched
along a link is that of every other.

## Main results

* `FloerAnalysis.BDC.isHatHomology_of_homeomorph`;
* `FloerAnalysis.BDC.isHatHomology_of_isDoubleBranchedCover`.
-/

open scoped Manifold
open Manifold3 HeegaardFloer Function Metric

namespace FloerAnalysis.BDC

variable {X Y V : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [AddCommGroup V] [Module (ZMod 2) V]

/-- Homeomorphic spaces have the same hat homologies of nice diagrams. -/
theorem isHatHomology_of_homeomorph (e : X ≃ₜ Y) (h : IsHatHomology X V) : IsHatHomology Y V := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hd, hc, hf, ha, hV⟩ := h
  refine ⟨g, e '' H₁, e '' H₂, fun i => e ∘ a i, fun i => e ∘ b i, e w, m, edge, circ, P,
    hd.image e, ?_, hf, ha, hV⟩
  rw [← Set.image_inter e.injective]
  exact hc.image e.isEmbedding

/-- All double covers branched along one link have the same hat homologies of nice diagrams. -/
theorem isHatHomology_of_isDoubleBranchedCover {k : ℕ} (hk : 1 ≤ k)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    {p : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {q : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : IsDoubleBranchedCover p L.carrier) (hq : IsDoubleBranchedCover q L.carrier)
    (h : IsHatHomology X V) : IsHatHomology Y V := by
  obtain ⟨φ, -⟩ := exists_homeomorph_of_isDoubleBranchedCover_link hk L hp hq
  exact isHatHomology_of_homeomorph φ h

end FloerAnalysis.BDC
