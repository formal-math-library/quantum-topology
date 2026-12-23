/-
The disc as a bordism between closed framed 1-manifolds.
-/
import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.HigherFusion.GappedBoundary.EmptyEndsLevel

/-!
# The disc as a 1-morphism of the bordisms of dimensions one to three

The disc that fills the bounding circle starts and ends, in the first direction, at empty
manifolds, so that it is a 1-morphism of the symmetric monoidal 2-category of bordisms of
dimensions one to three, from the empty 1-manifold to the bounding circle.

## Main definitions

* `HigherFusion.boundingDiscLoop`: that 1-morphism.
-/

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section
namespace HigherFusion
universe u

/-- The multi-index `(1, 0)` of the 1-morphisms of the bordisms of dimensions one to three. -/
abbrev loopArrowLevel : Fin 2 → SimplexCategory :=
  (consFunctor 1).obj (⦋1⦌, zeroIndex 1)

/-- The multi-index of the disc, read as `(1, k)` for `k = (1, 0)`. -/
def discLevelHom : (consFunctor 2).obj (⦋1⦌, loopArrowLevel) ⟶ discLevel
  | ⟨0, _⟩ => 𝟙 ⦋1⦌
  | ⟨1, _⟩ => 𝟙 ⦋1⦌
  | ⟨2, _⟩ => 𝟙 ⦋0⦌

/-- The disc, as a vertex of the level `(1, k)` for `k = (1, 0)`. -/
def discVertex : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj
    (op ((consFunctor 2).obj (⦋1⦌, loopArrowLevel)))) _⦋0⦌ :=
  (((PBordFrGamma 3 3).obj (1 : ℕ)).map discLevelHom.op).app (op ⦋0⦌) boundingDisc

/-- The disc has empty ends in the first direction. -/
theorem hasEmptyEndsAt_discVertex : HasEmptyEndsAt discVertex := by
  intro j
  funext β
  obtain rfl : β = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨⟨hz, -⟩, hbox⟩
  obtain ⟨x, u, hx, -, rfl⟩ := (mem_graphInf_planarStrSimplex _ _ _ _ z).1 hz
  obtain ⟨-, h1, h2⟩ :=
    abs_lt_of_circleHeight_lt_one (hx.1 ▸ (mem_boxFamily_discIntervals hx.2).2.1.2)
  have h := hbox 0
  fin_cases j
  · exact absurd (show x.2.1 0 < 1 / 4 from h.2) (by linarith)
  · exact absurd (show 3 / 4 < x.2.1 0 from h.1) (by linarith)

/-- The disc that fills the bounding circle, as a 1-morphism from the empty 1-manifold to `S¹_b`
of the symmetric monoidal 2-category of 3-framed bordisms of dimensions one to three.

See more: freed-teleman-gapped-boundary-3d p.6
See more: dsps-dualizable-tensor-categories p.73
Convention: it is the bordism boundingDisc with the paths that slide the intervals of its empty ends to the unit intervals; its source is the empty 1-manifold over the intervals of the disc, equivalent to the unit. -/
def boundingDiscLoop : (((framedBordLoop.{u}).obj (1 : ℕ)).curry _⦋1⦌).Obj :=
  loopCellOfEmptyEnds discVertex hasEmptyEndsAt_discVertex

end HigherFusion
