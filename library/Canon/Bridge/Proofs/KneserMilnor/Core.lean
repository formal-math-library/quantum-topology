/-
Kneser's bound on the non-planar parts of a compact three-manifold.
-/
import Canon.Bridge.Proofs.KneserMilnor.Bound
import Canon.Bridge.Proofs.KneserMilnor.Count.Final
import Canon.Bridge.Proofs.KneserMilnor.Finiteness
import Canon.Bridge.Proofs.KneserMilnor.SurgeryStep

/-!
# The non-planar parts are boundedly many

Cuts along discs keep the good pieces of a system of spheres and systems in normal position have
boundedly many of them, so in a mesh the good pieces, and in a compact three-manifold the
non-planar parts, are bounded in number.

* `KneserMilnor.exists_bound_nonplanarParts`
-/

open Set Geometry
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

universe u

/-- In a compact topological three-manifold the non-planar parts are bounded in number. -/
theorem exists_bound_nonplanarParts (M : Type u) [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ B : ℕ, ∀ n, HasNonplanarParts M n → n ≤ B := by
  refine exists_bound_hasNonplanarParts (fun {N} _ _ _ _ _ {k} {K} {φ} hK => ?_) M hM
  obtain ⟨B, hB⟩ := exists_bound_goodPieces hK
  exact exists_bound_goodPieces_of hK (handleCut_step K φ)
    ⟨B, fun h hh hin ht hd hn => hB h ⟨hK, hh, hin, ht, hd, hn⟩⟩

end KneserMilnor
