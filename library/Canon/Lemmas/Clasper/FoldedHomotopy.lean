/-
The maps that fold a disk-leaf over a line satisfy all conditions on a homotopy of claspers but one.
-/
import Canon.Clasper.RelativeHomotopy
import Canon.Lemmas.Clasper.FoldedTwist

/-!
# Which conditions on a homotopy the folding of a disk-leaf satisfies

The maps `foldedTwist t` lead from the edge between two disk-leaves to the edge with a half-twist in
its band.  At every time the image of a disk-leaf crosses the periodic lines transversely in one
point.

## Main results

* `ComplementaryLemmas.Clasper.foldedTwist_spec`: all conditions on a homotopy with respect to the periodic
  lines hold, with the images of the disk-leaves in place of the maps of the disk-leaves.
-/

open _root_.Clasper _root_.Clasper.TreeClasper Set
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Clasper

/-- The maps `foldedTwist t` satisfy all conditions on a homotopy with respect to the periodic lines
from the edge between two disk-leaves to the edge with a half-twist in its band, if the condition on
the crossing of a disk-leaf is put on the image of the disk-leaf in place of its map. -/
theorem foldedTwist_spec :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun p : ℝ × (ℝ × ℂ) => foldedTwist p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ periodicEdge.carrier) ∧
      (∀ x ∈ periodicEdge.carrier, foldedTwist 0 x = x) ∧
      (periodicEdge.toBoxedClasper.IsCarriedOnto twistedEdge.toBoxedClasper (foldedTwist 1) ∧
        ∃ g : ℝ × ℂ → ℝ × ℂ, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ g twistedEdge.carrier ∧
          ∀ x ∈ periodicEdge.carrier, g (foldedTwist 1 x) = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ d, ∃ x ∈ periodicEdge.toBoxedClasper.diskLeafInterior d,
        foldedTwist t '' periodicEdge.diskLeaf d ∩ periodicLines = {foldedTwist t x} ∧
          CrossesTransverselyAt (I := 𝓘(ℝ, ℝ × ℂ)) (foldedTwist t '' periodicEdge.diskLeaf d)
            periodicLines (foldedTwist t x)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ d d' : Fin 2, d ≠ d' →
        Disjoint (foldedTwist t '' periodicEdge.diskLeaf d ∩ periodicLines)
          (foldedTwist t '' periodicEdge.diskLeaf d' ∩ periodicLines) := by
  refine ⟨contMDiff_foldedTwist.contMDiffOn, fun x _ => foldedTwist_zero x, ?_,
    fun t _ d => exists_crossing_foldedTwist t d, fun t _ d d' hne => ?_⟩
  · rw [foldedTwist_one]
    exact ⟨periodicEdge.toGraphClasper.carriedOnto_map
      (contDiff_turnMap contDiff_edgeTwistAngle).contMDiff (injective_turnMap _)
      (preserves_turnMap contDiff_edgeTwistAngle) twistMap_mem_interior twistMap_mem_periodicLines,
      turnMap fun x => -edgeTwistAngle x,
      (contDiff_turnMap contDiff_edgeTwistAngle.neg).contMDiff.contMDiffOn,
      fun x _ => turnMap_neg_turnMap _ x⟩
  · have key : ∀ y, y ∈ foldedTwist t '' periodicEdge.diskLeaf (0 : Fin 2) →
        y ∈ foldedTwist t '' periodicEdge.diskLeaf (1 : Fin 2) → False := by
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h'⟩
      have h1 := re_diskLeaf_periodicEdge.1 z hz
      have h2 := re_diskLeaf_periodicEdge.2 z' hz'
      have h3 : (foldedTwist t z').2.re = (foldedTwist t z).2.re := by rw [h']
      change z'.2.re = z.2.re at h3
      linarith
    have htwo : ∀ d : Fin 2, d = 0 ∨ d = 1 := by decide
    refine disjoint_left.2 fun y hy hy' => ?_
    rcases htwo d with rfl | rfl <;> rcases htwo d' with rfl | rfl
    · exact hne rfl
    · exact key y hy.1 hy'.1
    · exact key y hy'.1 hy.1
    · exact hne rfl

end ComplementaryLemmas.Clasper
