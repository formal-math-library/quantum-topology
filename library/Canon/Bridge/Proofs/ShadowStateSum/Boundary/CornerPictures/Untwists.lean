/-
Untwistings at all fingers of the blocks of a shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowFigure
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeBands
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeJoints

/-!
# Untwistings of the blocks

An untwisting is fixed at every finger of every block, the halves exchanged exactly at the finger
`1` of a cross, the node kept where nothing is twisted.  The finger of a block towards the root of
its vertex is never twisted.

## Main definitions

* `Canon.ShadowRow.RowUntwist`: untwistings at all fingers.

## Main results

* `Canon.ShadowRow.fingerTwist_upFinger`: towards the root nothing is twisted.
-/

open Geometry Geometry.SimplicialComplex
open Canon Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

/-- Towards the root nothing is twisted. -/
theorem fingerTwist_upFinger {ξ : RowBlock ε F} {k : Fin 5} (h : upFinger ε F ξ = some k) :
    fingerTwist ε F ξ k = id := by
  cases ξ with
  | pairCore v => simp [upFinger] at h
  | trueCore v part =>
    fin_cases part <;> simp_all [upFinger, fingerTwist, blockShape, RowShape.twist]
  | step g j =>
    simp only [upFinger, Option.some.injEq] at h
    subst h
    simp only [fingerTwist, blockShape, innerFinger]
    split <;> simp_all [RowShape.twist]
  | sector s i => simp [fingerTwist, blockShape, RowShape.twist]
  | disc v i => simp [fingerTwist, blockShape, RowShape.twist]

variable [Nonempty (Triangle T)]

/-- Untwistings at all fingers of all blocks, with the turns at the two ends of each band adding up
to its half turns.  Without a twist the node stays. -/
structure RowUntwist where
  /-- The half turns of the slots. -/
  turns : RowBlock ε F → Fin 5 → Fin 4 → ℤ
  /-- The maps of the nodes. -/
  g : RowBlock ε F → Fin 5 → ℝ × ℝ → ℝ × ℝ
  /-- The isotopies. -/
  H : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ
  /-- Their inverses. -/
  H' : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ
  isUntwist : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, IsUntwist (fingerTwist ε F ξ k)
    (planarSlots ε F ξ k) (fingerPerm ε F ξ k) (isCrossFinger ε F ξ k) (turns ξ k) (g ξ k)
    (H ξ k) (H' ξ k)
  eq_id : ∀ ξ k, fingerTwist ε F ξ k = id → fingerPerm ε F ξ k = 1 → g ξ k = id
  turns_add : ∀ ξ (j : BlockBand ε F ξ),
    turns ξ ((planarPattern ε F ξ).endAt j false).1 ((planarPattern ε F ξ).endAt j false).2 +
      turns ξ ((planarPattern ε F ξ).endAt j true).1 ((planarPattern ε F ξ).endAt j true).2 =
      (blockShape ε F ξ).halves j

end Canon.ShadowRow

end
