/-
Invariance of the grid τ-invariant (statement).
-/
import Canon.Grid.Tau
import Canon.Grid.Link

/-!
# Invariance of the grid τ-invariant: statement

* `Grid.Diagram.tau_eq_of_presents`: two grid diagrams of isotopic oriented knots have the same
  `τ`-invariant.
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- Invariance of the grid `τ`-invariant.  Let `G` and `G'` be grid diagrams presenting the
oriented knots `K` and `K'` in the 3-sphere.  If `K` and `K'` are isotopic as oriented knots,
then `τ(G) = τ(G')`, where `τ` of a grid diagram is minus the largest Alexander grading of a
bihomogeneous element of its minus grid homology over the field with two elements that is not
`U`-torsion.  Hence `τ(G)` depends only on the isotopy class of the knot.

Catalogue: qt-prop-grid-tau-is-a-knot-invariant

Convention: a knot is a link with one component, and isotopy of parametrized knots is isotopy of oriented knots; the diagrams may have different grid numbers.
First proved or stated (we believe): Manolescu, Ozsváth, Sarkar (2006), A combinatorial description of knot Floer homology [via knot Floer homology]; Manolescu, Ozsváth, Szabó, Thurston (2006), On combinatorial link Floer homology [self-contained combinatorial proof]. -/
theorem tau_eq_of_presents {n n' : ℕ}
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (G : Diagram n) (G' : Diagram n') (hG : G.Presents K) (hG' : G'.Presents K')
    (hK : K.IsotopicB K') : G.tau = G'.tau :=
  sorry

end Diagram

end Grid
