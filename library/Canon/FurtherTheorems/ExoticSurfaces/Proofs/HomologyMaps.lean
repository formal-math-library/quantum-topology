/-
Surfaces in the ball with different maps on Khovanov homology, for infinitely many knots.
-/
import Canon.Knot.BallSurface.Proofs.ExoticSurfaces
import Canon.FurtherTheorems.ExoticSurfaces.Statements

/-!
# Exotic surfaces of every genus for infinitely many knots: proof

The knots found for the case of trivial symmetry groups serve here as well.
-/

noncomputable section

open CategoryTheory BarNatan Knot ClarkMorrisonWalker
open scoped Manifold

-- The statements are elaborated with this charted space on the model space; imports add another.
attribute [local instance 1100] chartedSpaceSelf

namespace FurtherTheorems.ExoticSurfaces

/-- Exotic surfaces of every genus for infinitely many knots.

Route: the knots and surfaces are those of `Knot.exists_exotic_ballSurfaces_of_genus_proved`, not
the examples of the source.  A knot with two ribbon discs, which are topologically isotopic and have
maps that differ by more than a sign, is twisted along rings; the surfaces of genus `g` are the
discs, continued by a cobordism that reaches a multiple of every class in the homology of that
knot. -/
theorem exists_infinite_knots_ballSurfaces_homologyMap_ne_proved (g : ℕ) :
    ∃ L : ℕ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Pairwise (fun a b => ¬ (L a).toSphere.UnorientedEquivalent (L b).toSphere) ∧
      ∀ k, ∃ (E : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (C C' : LinkCobordism (L k) E),
        IsProperBallSurface (L k).toSphere C.orientedBallSurface.1 g ∧
        IsProperBallSurface (L k).toSphere C'.orientedBallSurface.1 g ∧
        TopologicallyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
        ¬ SmoothlyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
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
                -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  obtain ⟨L, hL, h⟩ := exists_exotic_ballSurfaces_of_genus_proved g
  refine ⟨L, hL, fun k => ?_⟩
  obtain ⟨-, E, C, C', hC, hC', ht, hs, -, h⟩ := h k
  exact ⟨E, C, C', hC, hC', ht, hs, h⟩

end FurtherTheorems.ExoticSurfaces

end
