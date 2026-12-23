/-
Invariance of the grid τ-invariant (proof).
-/
import Canon.Grid.Moves.Proofs
import Canon.Grid.Tau.Statements
import Canon.Lemmas.Grid.TauMove
import Canon.Lemmas.Knot.Isotopy

/-!
# Invariance of the grid τ-invariant: proof

The statement is `Grid.Diagram.tau_eq_of_presents`: two grid diagrams of isotopic oriented knots
have the same `τ`-invariant.
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- Invariance of the grid `τ`-invariant (`Grid.Diagram.tau_eq_of_presents`).

Route: isotopic knots are equivalent (`Knot.Link.IsotopicB.equivalent`), so by Cromwell's theorem
(`Grid.Diagram.reflTransGen_move_of_presents_proved`) the two diagrams are joined by a finite
sequence of grid moves, and a grid move does not change `τ` (`Grid.Diagram.tau_eq_of_move`).
The latter is the invariance of the minus grid homology under the grid moves, read over the
field with two elements with all signs `1`.  The two diagrams of a labelled grid move, with one
marked column on every component, have isomorphic minus homologies, by an isomorphism that
respects the variables of the marked columns and the bidegrees: the relation
`Grid.Diagram.MinusHatEquiv` is invariant under the grid moves
(`Grid.Diagram.isMoveInvariant_minusHatEquiv`, `Grid.Diagram.IsMoveInvariant.of_lMove`).  The
variable of any column acts on the minus homology as the variable of the marked column of its
component (`Grid.Diagram.rename_smul_eq_rename_smul`), so such an isomorphism carries the classes
of constant Alexander grading that no power of any variable kills to classes of the same kind,
and the two diagrams have the same Alexander gradings of non-torsion classes
(`Grid.Diagram.nonTorsionDegrees`, `Grid.Diagram.MinusHatEquiv.tau_eq`); hence a labelled grid
move that starts from a diagram labelled by the numbers of its components does not change `τ`
(`Grid.Diagram.tau_eq_of_lMove`).  A cyclic permutation, a commutation and a stabilization with
the new column next to the `X` of the split row are such labelled moves
(`Grid.Diagram.tau_eq_of_isCyclicPermutation`, `Grid.Diagram.tau_eq_of_isCommutation`,
`Grid.Diagram.tau_eq_of_isStabilizationX`), and every stabilization is obtained from one next to
the `X` by commutations of columns and cyclic permutations
(`Grid.Diagram.IsStabilization.exists_isStabilizationX`,
`Grid.Diagram.tau_eq_of_isStabilization`).  Departure: the sources obtain the invariance of `τ`
from that of the bigraded module over `𝔽₂[U]`; here the invariance of the minus homology is used
move by move, in the form in which it is proved for the minus and hat versions of grid homology of
links: for diagrams with one marked column on each component and one variable for each column (the
departures of that proof from the published one are listed in its own docstring), and only the
Alexander gradings of the non-torsion classes are read off from it. -/
theorem tau_eq_of_presents_proved {n n' : ℕ}
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (G : Diagram n) (G' : Diagram n') (hG : G.Presents K) (hG' : G'.Presents K')
    (hK : K.IsotopicB K') : G.tau = G'.tau := by
  have hchain := reflTransGen_move_of_presents_proved K K' G G' hG hG' hK.equivalent
  have key : ∀ D : (k : ℕ) × Diagram k,
      Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2) ⟨n, G⟩ D →
        G.tau = D.2.tau := by
    intro D hD
    induction hD with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (tau_eq_of_move hstep)
  exact key ⟨n', G'⟩ hchain

end Diagram

end Grid
