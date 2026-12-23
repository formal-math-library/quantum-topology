/-
Marked surfaces whose marked points are dual to the ends: the setting of the bridge.
-/
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra

/-!
# Dual sets of end points

The marked points of the two models are dual: each boundary edge of the punctured surface on a
circle with a marked point holds exactly one point of `B`.  A tangle is pinned when all its ends
lie over `B`.

## Main definitions

* `Skein.MarkedBridge.IsDual`: duality of the marked points and of `B`.
* `Skein.MarkedBridge.EndsOver`, `Skein.MarkedBridge.IsPinnedStep`: pinned tangles and their
  isotopies.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable (S : Canon.MarkedSurface) (B : Set S.carrier)

/-- The points of `B` lie on the boundary away from the marked points, one on each boundary edge
of a circle with marked points. -/
structure IsDual : Prop where
  boundaryMarked : S.BoundaryMarked
  finite : B.Finite
  subset : B ⊆ S.boundary \ S.marked
  exists_marked : ∀ b ∈ B, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary b
  existsUnique : ∀ x ∈ S.boundary \ S.marked,
    (∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) →
      ∃! b, b ∈ B ∧ b ∈ connectedComponentIn (S.boundary \ S.marked) x

/-- Two points of `B` on one edge are equal. -/
theorem IsDual.eq_of_edge {S : Canon.MarkedSurface} {B : Set S.carrier} (hB : IsDual S B) {x y :
    S.punctured}
    (hx : (x : S.carrier) ∈ B) (hy : (y : S.carrier) ∈ B) (h : SameBoundaryEdge x y) :
    x = y := by
  have hval : (Subtype.val : S.punctured → S.carrier) '' (𝓡∂ 2).boundary S.punctured ⊆
      S.boundary \ S.marked := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hz, z.2⟩
  have hxb : x ∈ (𝓡∂ 2).boundary S.punctured :=
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hB.subset hx).1
  have hy' : (y : S.carrier) ∈ connectedComponentIn (S.boundary \ S.marked) (x : S.carrier) :=
    (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hxb, rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans hval) ⟨y, h, rfl⟩
  refine Subtype.ext ((hB.existsUnique x (hB.subset hx) (hB.exists_marked x hx)).unique
    ⟨hx, mem_connectedComponentIn (hB.subset hx)⟩ ⟨hy, hy'⟩)

/-- All ends of the tangle lie over `B`. -/
def EndsOver (α : StatedTangle S.punctured) : Prop :=
  ∀ p : α.End, ((α.endPoint p).proj.1 : S.carrier) ∈ B

/-- A step of isotopy of stated tangles in which the ends stay over `B`. -/
def IsPinnedStep (α β : StatedTangle S.punctured) : Prop :=
  ∃ (e : Fin α.numArcs ≃ Fin β.numArcs) (r : Fin α.numArcs → Bool)
    (e' : Fin α.numLoops ≃ Fin β.numLoops) (r' : Fin α.numLoops → Bool)
    (Φ : Fin α.numLoops → ℝ × ℝ → FramedPoint S.punctured)
    (Ψ : Fin α.numArcs → ℝ × ℝ → FramedPoint S.punctured),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i)) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (univ ×ˢ Icc 0 1)) ∧
    (∀ s, IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t)) ∧
    (∀ s i b, ((Ψ i (s, endTime b)).proj.1 : S.carrier) ∈ B) ∧
    (∀ i t, Φ i (0, t) = α.loop i t) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = α.arc i t) ∧
    (∀ i t, Φ i (1, t) = β.loop (e' i) (if r' i then -t else t)) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = β.arc (e i) (if r i then 1 - t else t)) ∧
    ∀ i b, β.state (e i, xor (r i) b) = α.state (i, b)

end Skein.MarkedBridge
