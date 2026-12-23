/-
A normal fibred submanifold that realises the chords.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Assembly
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Blocks
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Matings
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.RealisedPieces
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.WallFamilies

/-!
# Realisation of the chords

In a prime disc system with two sides at every edge the sections of the cells, thickened by the
slabs, and the blocks between the walls of a mating form a fibred submanifold in normal position
that realises the greatest set of chords closed under partners.  At a facial chord with several
partners on one side it holds the gap.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_isNormalFibred_realises`: the submanifold exists.
-/

open Set Metric Topology

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **A normal fibred submanifold realises the chords**, and holds the gaps of their facial
chords with several partners. -/
theorem exists_isNormalFibred_realises (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) :
    ∃ C₀, D.IsNormalFibred C₀ ∧ Realises D C₀ ∧
      ∀ c ∈ D.chords, (∃ b, ¬ (DiscSystem.partners c b).Subsingleton) →
        (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc → ∀ z,
        D.slab c.disc (z, 0) ∈ C₀ → D.meetingEdges C₀ c.disc z = {c.fst, c.snd} →
        range (D.gapArc c.disc c.fst) ⊆
          connectedComponentIn (D.middleTrace C₀ c.disc) z := by
  obtain ⟨M⟩ := nonempty_mating hX hP hD h2
  obtain ⟨W⟩ := nonempty_wallFamily hX hD M
  obtain ⟨B⟩ := nonempty_blocks hX hP hD h2 W
  exact ⟨_, isNormalFibred_realisation hX hP hD B fun x hx =>
    isPiece_realisation hX hP hD B (frontier_realisation hX hD B) hx⟩

end SkeinStructure.Guts.DiscSystem

end
