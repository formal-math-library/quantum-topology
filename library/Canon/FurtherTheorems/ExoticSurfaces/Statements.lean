import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieHomology
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Knot.BallSurface

/-!
# Exotically knotted surfaces of every genus in the four-ball: statements

The two halves of the theorem of Hayden and Sundberg: infinitely many knots bound pairs of surfaces
of a given genus that are topologically isotopic rel boundary and are told apart by their maps on
Khovanov homology; and the knots can be taken with trivial symmetry group, so that no smooth isotopy
of the ball at all carries one surface onto the other.
-/

open CategoryTheory BarNatan Knot ClarkMorrisonWalker
open scoped Manifold

namespace FurtherTheorems.ExoticSurfaces

/-- **Exotic surfaces of every genus for infinitely many knots.**  For every `g` there are
infinitely many knots of the 3-sphere each of which bounds two surfaces of genus `g` in the ball
that are topologically isotopic rel boundary and whose maps from the Khovanov homology of the knot
to that of the empty link, over the integers, are neither equal nor opposite; so the surfaces are
not smoothly isotopic rel boundary.  With a ball removed from the interior a surface is a cobordism
from the knot to the empty link, and its map is that of any movie that presents this cobordism
between diagrams of the knot and of the empty link.

Convention: infinitely many knots means pairwise non-isotopic as unoriented knots of the sphere; the knots avoid the pole, the removed ball is concentric of radius `1 / 2` and each surface is given by its cobordism in `ℝ³ × [0, 1]`; homomorphisms are compared in all homological degrees at once, and `so` orders the states of each diagram.

Catalogue: qt-thm-w-part-hayden-sundberg-exotic-surfaces-1 -/
theorem exists_infinite_knots_ballSurfaces_homologyMap_ne (g : ℕ) :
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
                -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i :=
  sorry

/-- **Exotic surfaces bounded by knots with trivial symmetry group.**  For every `g` there are
infinitely many knots of the 3-sphere with trivial symmetry group each of which bounds two surfaces
of genus `g` in the ball that are topologically isotopic rel boundary and whose maps from the
Khovanov homology of the knot to that of the empty link are neither equal nor opposite.  These
surfaces are not smoothly isotopic rel boundary, and as the symmetry group is trivial no smooth
ambient isotopy of the ball, even one that moves the boundary sphere, carries one onto the other.

Convention: infinitely many knots means pairwise non-isotopic as unoriented knots of the sphere; the knots avoid the pole, the removed ball is concentric of radius `1 / 2` and each surface is given by its cobordism in `ℝ³ × [0, 1]`; homomorphisms are compared in all homological degrees at once, and `so` orders the states of each diagram.

Catalogue: qt-thm-w-part-hayden-sundberg-exotic-surfaces-2 -/
theorem exists_infinite_asymmetric_knots_ballSurfaces_not_smoothlyIsotopic (g : ℕ) :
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
  sorry

end FurtherTheorems.ExoticSurfaces
