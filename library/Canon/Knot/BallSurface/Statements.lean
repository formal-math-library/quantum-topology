/-
Exotically knotted surfaces in the four-ball: statements.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieHomology
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Knot.BallSurface
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Knot.RibbonKnot
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Exotically knotted surfaces in the four-ball

The theorems of Hayden and Sundberg: the two ribbon discs of their knot `J` are topologically
isotopic rel boundary, and Khovanov homology tells apart surfaces that are topologically isotopic
rel boundary.
-/

open CategoryTheory BarNatan
open scoped Manifold
open Metric

namespace Knot

/-- **Topological isotopy rel boundary of the discs `D` and `D'`.**  For the knot `J` of Hayden
and Sundberg and the two discs `D`, `D'` of their band moves: they exist, as two different ribbon
discs; they are discs smoothly and properly embedded in the ball with boundary `J`, with
complements of infinite cyclic fundamental group; and `D` and `D'` are topologically isotopic rel
boundary.

Catalogue: qt-thm-w-pairs-of-surfaces-in-the-4-ball-with-one-boundar
First proved or stated (we believe): Hayden (2021), Corks, covers, and complex curves; Conway, Powell (2019), Characterisation of homotopy ribbon discs [used by Hayden].
See more: hayden-sundberg-khovanov-homology-exotic p.15
Convention: `J`, `D`, `D'` are those of `Knot.HaydenSundberg.IsDiscPair`, read off the source's link code and band moves; `D`, `D'` are any discs of their classes up to isotopy rel boundary in the shell, some of them ribbon; one ribbon pair differs as sets of points, which claims nothing on smooth isotopy. -/
theorem topologicallyIsotopicRelBoundary_of_isDiscPair :
    (∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : Set (EuclideanSpace ℝ (Fin 4))),
      HaydenSundberg.IsDiscPair K D D' ∧ IsRibbonDisc K D ∧ IsRibbonDisc K D' ∧ D ≠ D') ∧
    ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : Set (EuclideanSpace ℝ (Fin 4))),
      HaydenSundberg.IsDiscPair K D D' →
      IsProperBallSurface K D 0 ∧ IsProperBallSurface K D' 0 ∧
      (∃ x : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ D),
        Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ)) ∧
      (∃ x : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ D'),
        Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ)) ∧
      TopologicallyIsotopicRelBoundary D D' :=
  sorry

/-- **Khovanov cobordism maps separate a topologically isotopic pair of surfaces.**  There are an
oriented knot and two oriented surfaces in the ball bounded by it that are topologically isotopic
rel boundary and whose maps to the Khovanov homology of the empty link, over the integers, are
neither equal nor opposite.  With a ball removed from the interior each surface is a cobordism
from the knot to the empty link, and its map is that of any movie that presents this cobordism
between diagrams of the knot and of the empty link.

Catalogue: qt-thm-w-khovanov-cobordism-maps-separate-a-topologically
First proved or stated (we believe): Hayden, Sundberg (2021), Khovanov homology and exotic surfaces in the 4-ball.
See more: hayden-sundberg-khovanov-homology-exotic p.4
Convention: the knot avoids the pole of the sphere, the removed ball is concentric of radius `1 / 2` and each surface is given by its cobordism in `ℝ³ × [0, 1]`; homomorphisms are compared in all homological degrees at once, and `so` orders the states of each diagram. -/
theorem exists_ballSurface_pair_homologyMap_ne :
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
            -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i :=
  sorry

/-- **Khovanov maps obstruct smooth isotopy of surfaces in the ball.**  For every genus `g` there
are infinitely many knot types, each with trivial symmetry group, each bounding two oriented
surfaces of genus `g` in the ball that are topologically isotopic rel boundary, have Khovanov
maps to the homology of the empty link that differ by more than a sign, and so are not smoothly
isotopic rel boundary; since the symmetry group is trivial, no smooth isotopy of the ball at all
carries one surface onto the other.

Catalogue: qt-thm-w-khovanov-maps-obstruct-smooth-isotopy-of-surface
First proved or stated (we believe): Hayden, Sundberg (2021), Khovanov homology and exotic surfaces in the 4-ball.
See more: hayden-sundberg-khovanov-homology-exotic p.4
Convention: infinitely many knots means pairwise non-isotopic as unoriented knots of the sphere; the knots avoid the pole, the removed ball is concentric of radius `1 / 2` and each surface is given by its cobordism in `ℝ³ × [0, 1]`. -/
theorem exists_exotic_ballSurfaces_of_genus (g : ℕ) :
    ∃ L : ℕ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Pairwise (fun a b => ¬ (L a).toSphere.UnorientedEquivalent (L b).toSphere) ∧
      ∀ k, HasTrivialSymmetryGroup (L k).toSphere ∧
        ∃ (E : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (C C' : LinkCobordism (L k) E),
          IsProperBallSurface (L k).toSphere C.orientedBallSurface.1 g ∧
          IsProperBallSurface (L k).toSphere C'.orientedBallSurface.1 g ∧
          TopologicallyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          ¬ SmoothlyIsotopicRelBoundary C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          ¬ SmoothlyIsotopicInBall C.orientedBallSurface.1 C'.orientedBallSurface.1 ∧
          Nonempty (ClarkMorrisonWalker.DiagramChoice (L k)) ∧
          Nonempty (ClarkMorrisonWalker.DiagramChoice E) ∧
          ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
            (D : ClarkMorrisonWalker.DiagramChoice (L k))
            (D₀ : ClarkMorrisonWalker.DiagramChoice E),
            (∃ m, ClarkMorrisonWalker.IsPresentedBy D D₀ C m) ∧
            (∃ m', ClarkMorrisonWalker.IsPresentedBy D D₀ C' m') ∧
            ∀ m m', ClarkMorrisonWalker.IsPresentedBy D D₀ C m →
              ClarkMorrisonWalker.IsPresentedBy D D₀ C' m' →
              (∃ i : ℤ,
                m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
                  m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
              ∃ i : ℤ,
                m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
                  -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i :=
  sorry

end Knot
