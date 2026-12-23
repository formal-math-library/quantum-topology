/-
The torus diagram of a grid is a placed diagram of the link.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareFrame
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# The torus diagram of a grid of a link

The torus diagram of a grid presentation of a link in the three-sphere, with the pairs along the
columns, is a placed diagram of the link.  Every component has at least two pairs.

## Main results

* `ComparisonTheorems.HatHomology.exists_isPlacedFor_gridColumns`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

open Canon FloerAnalysis FloerAnalysis.Link
open _root_.Grid (Diagram)

variable {l n : ℕ} {G : Diagram n}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- **The grid of a link on the torus.**  The torus diagram of a grid presentation of a link is
placed for the link, with at least two pairs of basepoints on every component. -/
theorem exists_isPlacedFor_gridColumns (hn : n ≠ 0) (hG : G.Presents L) :
    ∃ comp : Fin n → Fin l, (∀ c, ∃ i j, i ≠ j ∧ comp i = c ∧ comp j = c) ∧
      ∃ (U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (e : (gridColumns G hn).D.Surface → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (gridColumns G hn).IsPlacedFor (M := ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (Manifold.sphereOrientation 3).toOther⟩) L comp U e := by
  obtain ⟨start, hG⟩ := Diagram.presents_iff_exists_presentsAt.1 hG
  let c : G.Component ≃ Fin l := (Equiv.ofBijective _ hG.bijective).symm
  have hc (i) : c (G.comp (start i)) = i := Equiv.ofBijective_symm_apply_apply _ hG.bijective i
  obtain ⟨N, ι, -, h⟩ := exists_squareFrame
    (M := ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (Manifold.sphereOrientation 3).toOther⟩)
    (Diffeomorph.refl (𝓡 3) _ ∞) (by
      rw [Manifold.Orientation.ofOther_toOther]
      exact Manifold.Orientation.preserves_diffeomorph_refl _)
  obtain ⟨K, hK, hP⟩ := h G hn start c hc
  obtain ⟨ψ, hψ, h0, h1⟩ := (hK.isotopic hG).exists_diffeomorph_family_sphere
  have hL : (K.mapDiffeo (Diffeomorph.refl (𝓡 3) _ ∞)).mapDiffeo (ψ 1) = L := Knot.Link.ext h1
  refine ⟨_, fun i => ⟨G.O (start i), G.O (G.next (start i)),
    fun e => G.next_ne _ (G.O.injective e).symm, ?_, ?_⟩, _, _, hL ▸ hP.mapDiffeo (ψ 1)
      (MOV.isOrientationPreserving_of_family hψ fun x => by rw [h0]; rfl)⟩
  · rw [Equiv.symm_apply_apply, hc]
  · rw [Equiv.symm_apply_apply, G.comp_next, hc]

end ComparisonTheorems.HatHomology
