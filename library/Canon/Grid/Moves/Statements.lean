/-
Grid presentations of links: existence, and uniqueness up to grid moves (statements).
-/
import Canon.Grid.Moves
import Canon.Grid.Link
import Canon.Knot.TameLink
import Mathlib.Logic.Relation

/-!
# Grid presentations of links: statements

* `Grid.Diagram.exists_diagram_presents`: every tame oriented link in the 3-sphere with at least
  one component has a grid presentation.
* `Grid.Diagram.reflTransGen_move_of_presents`: Cromwell's theorem, that two planar grid diagrams
  presenting the same oriented link are connected by a finite sequence of grid moves.
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- Every oriented link in the 3-sphere with at least one component has a grid presentation.  Let
`L` be a tame oriented link in the 3-sphere with `l ≥ 1` components: pairwise disjoint embedded
circles, each given by a closed curve of period `2π`, whose union is ambient isotopic to a
polygonal link.  Then there are a grid number `n ≥ 1` and a planar grid diagram `G` of grid number
`n` such that the oriented link drawn by `G` is ambient isotopic to `L`, orientations included:
`G` presents a smooth link `K` that a homeomorphism of the sphere isotopic to the identity
carries onto `L`.

Catalogue: qt-prop-every-link-has-a-grid-presentation

Convention: the oriented link drawn by `G` is any smooth link `K` with `G.Presents K`, all of which are isotopic up to the numbering of the components; the direction of the curves of `L` is its orientation.
First proved or stated (we believe): Brunn (1898), Über verknotete Kurven. -/
theorem exists_diagram_presents {l : ℕ} (hl : 1 ≤ l)
    (L : Fin l → ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : Knot.IsTameLink L) :
    ∃ (n : ℕ) (G : Diagram n)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l),
      1 ≤ n ∧ G.Presents K ∧ Knot.OrientedLinkAmbientIsotopic K.toFun L :=
  sorry

/-- Cromwell's theorem.  Let `G` and `G'` be planar grid diagrams, of grid numbers `n` and `n'`,
presenting the oriented links `K` and `K'` in the 3-sphere.  If `K` and `K'` are isotopic as
oriented links, then `G'` is obtained from `G` by a finite sequence of grid moves: there are grid
diagrams `G = G₀, G₁, …, G_k = G'`, with `k ≥ 0` and of any grid numbers, such that each `G_i`
arises from `G_(i-1)` through one cyclic permutation, commutation, stabilization or
destabilization.

Catalogue: qt-thm-cromwell-grid-moves

Convention: a finite sequence of diagrams G = G_0, …, G_k = G' (k ≥ 0, grid numbers varying) with one grid move at each step is the reflexive transitive closure of the one-move relation on pairs (grid number, diagram); links are isotopic as oriented links with unnumbered components.
First proved or stated (we believe): Cromwell (1995), Embedding knots and links in an open book I: Basic properties. -/
theorem reflTransGen_move_of_presents {l n n' : ℕ}
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Diagram n) (G' : Diagram n') (hG : G.Presents K) (hG' : G'.Presents K')
    (hK : K.Equivalent K') :
    Relation.ReflTransGen (fun D D' : (k : ℕ) × Diagram k => Move D.2 D'.2) ⟨n, G⟩ ⟨n', G'⟩ :=
  sorry

end Diagram

end Grid
