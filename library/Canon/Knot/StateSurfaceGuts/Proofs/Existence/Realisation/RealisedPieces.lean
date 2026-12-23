/-
The components of the realisation are interval bundles and solid tori.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.RealisedBundles
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.RealisedTori

/-!
# The pieces of the realisation are fibred

Along a component of the realisation the cells have one number of edges.  With two edges it is an
interval bundle piece, and with three or more a Seifert fibred piece.

## Main results

* `SkeinStructure.Guts.DiscSystem.isPiece_realisation`: every component is a piece of one of the
  two kinds.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **The components of the realisation are interval bundle or Seifert fibred pieces.** -/
theorem isPiece_realisation (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) {M : Mating D} {W : WallFamily M} (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1))
    {x : X} (hx : x ∈ D.realisation B.block) :
    Manifold3.IsIntervalBundlePiece P (connectedComponentIn (D.realisation B.block) x) ∨
      Manifold3.IsSeifertPiece P (connectedComponentIn (D.realisation B.block) x) := by
  rw [← iUnion_piece B.block, mem_iUnion] at hx
  obtain ⟨a, ha⟩ := hx
  rcases (two_le_pieceCard hD a).eq_or_lt with h | h
  · exact Or.inl (isIntervalBundlePiece_component hX hD B h.symm ha)
  · exact Or.inr (isSeifertPiece_component hX hP hD B hfr h ha)

end SkeinStructure.Guts.DiscSystem

end
