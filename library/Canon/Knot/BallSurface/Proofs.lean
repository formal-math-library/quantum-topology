/-
Proof that Khovanov homology separates a topologically isotopic pair of surfaces in the ball.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ChosenDiagrams
import Canon.Knot.BallSurface.Statements
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.DiscSeparation
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwoDiscs

/-!
# A topologically isotopic pair of surfaces told apart by Khovanov homology

The knot of Hayden and Sundberg bounds two ribbon discs that are topologically isotopic rel boundary
and have different Khovanov maps.

## Main results

* `Knot.exists_ballSurface_pair_homologyMap_ne_proved`.
-/

noncomputable section

open CategoryTheory BarNatan
open FurtherProofs.HaydenSundberg
open scoped Manifold

attribute [local instance 1100] chartedSpaceSelf

namespace Knot

/-- Khovanov cobordism maps separate a topologically isotopic pair of surfaces.

Route: the surfaces are the two ribbon discs of the source
(`FurtherProofs.DiscPair.exists_isDiscPair`).  As there, their maps are told apart by one cycle,
whose class only one of them carries to zero
(`FurtherProofs.HaydenSundberg.exists_cobordisms_of_isDiscPair`).  Departure: the topological
isotopy of the discs does not come from the theorem of Conway and Powell but from two compressions
of one sheet and a flat Whitney move
(`FurtherProofs.HaydenSundberg.topologicallyIsotopicRelBoundary_of_isBandDisc`).  Invariance of
the maps up to sign under isotopy and change of diagrams, which the source cites, is in
`FurtherProofs.HaydenSundberg.homologyMap_ne_of_isLastingCycle`. -/
theorem exists_ballSurface_pair_homologyMap_ne_proved :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (E : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
      (C C' : LinkCobordism L E) (g g' : ℕ),
      IsProperBallSurface L.toSphere C.orientedBallSurface.1 g ∧
      IsProperBallSurface L.toSphere C'.orientedBallSurface.1 g' ∧
      TopologicallyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
      Nonempty (ClarkMorrisonWalker.DiagramChoice L) ∧
      Nonempty (ClarkMorrisonWalker.DiagramChoice E) ∧
      ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
        (D : ClarkMorrisonWalker.DiagramChoice L) (D₀ : ClarkMorrisonWalker.DiagramChoice E),
        (∃ m, ClarkMorrisonWalker.IsPresentedBy D D₀ C m) ∧
        (∃ m', ClarkMorrisonWalker.IsPresentedBy D D₀ C' m') ∧
        ∀ m m', ClarkMorrisonWalker.IsPresentedBy D D₀ C m →
          ClarkMorrisonWalker.IsPresentedBy D D₀ C' m' →
          (∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
            m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
          ∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
            -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  obtain ⟨K, B, B', hB⟩ := FurtherProofs.DiscPair.exists_isDiscPair
  obtain ⟨J, E, D, D', rfl, rfl, hD, hD', -, hsep⟩ := exists_cobordisms_of_isDiscPair hB
  obtain ⟨F, -, h0, h1⟩ := hB
  exact ⟨J, E, D, D', 0, 0, hD, hD', topologicallyIsotopicRelBoundary_of_isBandDisc h0 h1,
    ClarkMorrisonWalker.nonempty_diagramChoice J, ClarkMorrisonWalker.nonempty_diagramChoice E,
    fun so P P₀ => ⟨P.exists_presentingMovie P₀ D, P.exists_presentingMovie P₀ D', hsep so P P₀⟩⟩

end Knot

end
