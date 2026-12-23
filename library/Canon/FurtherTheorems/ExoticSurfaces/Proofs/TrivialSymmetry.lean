/-
Surfaces in the ball that no smooth isotopy of the ball carries onto each other.
-/
import Canon.Knot.BallSurface.Proofs.ExoticSurfaces
import Canon.FurtherTheorems.ExoticSurfaces.Statements

/-!
# Exotic surfaces bounded by knots with trivial symmetry group: proof

The knots are those of `Knot.exists_exotic_ballSurfaces_of_genus_proved`, obtained from one knot by
many turns along rings.

## Main results

* `FurtherTheorems.ExoticSurfaces.exists_infinite_asymmetric_knots_ballSurfaces_not_smoothlyIsotopic_proved`
-/

noncomputable section

open CategoryTheory BarNatan Knot ClarkMorrisonWalker
open scoped Manifold

-- The statements are elaborated with this charted space on the model space; imports add another.
attribute [local instance 1100] chartedSpaceSelf

namespace FurtherTheorems.ExoticSurfaces

/-- Exotic surfaces bounded by knots with trivial symmetry group.

Route: as for `Knot.exists_exotic_ballSurfaces_of_genus_proved`, which has all the clauses. The
knots are not the examples of the source, whose symmetry groups were found by computer: here a knot
with two ribbon discs is twisted along rings, and large numbers of turns leave no symmetry and give
infinitely many knots (`FurtherProofs.HaydenSundberg.exists_twists`). The topological isotopy of
the discs does not rest on the theorem of Conway and Powell but on a flat Whitney move
(`FurtherProofs.HaydenSundberg.topologicallyIsotopicRelBoundary_of_isBandDisc`). That a smooth
isotopy of the ball, restricted to the boundary, would be a symmetry of the knot and so keep the
maps up to sign is `FurtherProofs.HaydenSundberg.not_smoothlyIsotopic_of_homologyMap`. -/
theorem exists_infinite_asymmetric_knots_ballSurfaces_not_smoothlyIsotopic_proved (g : ℕ) :
    ∃ L : ℕ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Pairwise (fun a b => ¬ (L a).toSphere.UnorientedEquivalent (L b).toSphere) ∧
      ∀ k, HasTrivialSymmetryGroup (L k).toSphere ∧
        ∃ (E : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (C C' : LinkCobordism (L k) E),
          IsProperBallSurface (L k).toSphere C.orientedBallSurface.1 g ∧
          IsProperBallSurface (L k).toSphere C'.orientedBallSurface.1 g ∧
          TopologicallyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          ¬ SmoothlyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          ¬ SmoothlyIsotopicInBall C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          Nonempty (DiagramChoice (L k)) ∧ Nonempty (DiagramChoice E) ∧
          ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
            (D : DiagramChoice (L k)) (D₀ : DiagramChoice E),
            (∃ m, IsPresentedBy D D₀ C m) ∧ (∃ m', IsPresentedBy D D₀ C' m') ∧
            ∀ m m', IsPresentedBy D D₀ C m → IsPresentedBy D D₀ C' m' →
              (∃ i : ℤ,
                m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
                  m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
              ∃ i : ℤ,
                m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
                  -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i :=
  exists_exotic_ballSurfaces_of_genus_proved g

end FurtherTheorems.ExoticSurfaces

end
