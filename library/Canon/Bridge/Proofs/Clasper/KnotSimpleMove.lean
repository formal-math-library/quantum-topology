/-
Simple `C_k`-moves of links of space carried to the 3-sphere.
-/
import Canon.Bridge.Proofs.Clasper.KnotVEquivalence
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.SphereEdge

/-!
# Simple `C_k`-moves in space and in the 3-sphere

The inverse stereographic projection carries a simple strict tree clasper of a link of space to
one of its image, and a map realising surgery on it to one that is the identity at the pole.  So
it carries simple `C_k`-moves to simple `C_k`-moves.

## Main results

* `Clasper.Link.IsSimpleCMove.toSphere`: simple moves in space give simple moves in the 3-sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Function

namespace Clasper

namespace Link

variable {P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
  {P : Fin 0 × Bool → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {c : ℕ}

/-- A simple `C_k`-move of closed links of space gives one of their images in the 3-sphere. -/
theorem IsSimpleCMove.toSphere {k : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c}
    (h : (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P₀ c).IsSimpleCMove
      (Manifold.Orientation.euclidean 3) k (ofLink L')) :
    (ofLink L.toSphere : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P c).IsSimpleCMove
      (Manifold.sphereOrientation 3) k (ofLink L'.toSphere) := by
  obtain ⟨T, γ₁, hT, hS, hs, hk, ⟨f, hf, -, hfc⟩, he⟩ := h
  have hj := Knot.contMDiff_stereoInv
  have hinj := Knot.stereoInv_injective
  have hint : ∀ x, Knot.stereoInv x ∈ (𝓡 3).interior (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    fun x => by rw [ModelWithCorners.interior_eq_univ]; trivial
  have hγ : ∀ x, Knot.stereoInv x ∈
      (ofLink L.toSphere : Link (𝓡 3) _ P c).carrier ↔
        x ∈ (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P₀ c).carrier := by
    intro x
    simp only [carrier_eq_toLink_carrier, toLink_ofLink, Knot.Link.mem_carrier,
      Knot.Link.toSphere_apply, hinj.eq_iff]
  have hor : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
      Knot.stereoInv := Knot.preserves_stereoInv
  refine ⟨T.map (Manifold.sphereOrientation 3) _ Knot.stereoInv hj hinj hor hint hγ,
    ofLink γ₁.toLink.toSphere, hT.map hj hinj hor hint hγ
      Knot.isOpenEmbedding_stereoInv.isEmbedding, hS.map hj hinj hor hint hγ,
    hs.map hj hinj hor hint hγ, hk,
    ⟨_, hf.map hj hinj hor hint hγ, fun i => i.elim0, fun j s => ?_⟩, ?_⟩
  · rw [show (ofLink γ₁.toLink.toSphere : Link (𝓡 3) _ P c).toFun j s =
        Knot.stereoInv (γ₁.toFun j s) from rfl, hfc j s]
    exact (hinj.extend_apply (Knot.stereoInv ∘ f) id (L j s)).symm
  · exact equivalent_of_isotopicB_sphere
      (Knot.Link.isotopic_toSphere_iff.2 (Equivalent.isotopic_toLink he))

end Link

end Clasper
