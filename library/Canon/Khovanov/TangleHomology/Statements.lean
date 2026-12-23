/-
Sutured Khovanov homology of tangles and braids: statements.
-/
import Canon.Khovanov.TangleHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.CompletePartialOrder

/-!
# Sutured Khovanov homology distinguishes braids from other tangles

Over the field with two elements a tangle isotopic to a braid has one-dimensional sutured
Khovanov homology, and by the theorem of Grigsby and Ni this property characterises braids.
-/

namespace KhovanovB

open Knot

/-- **Braids have rank-one sutured Khovanov homology.**  Let a balanced tangle on `n` strands be
isotopic to a braid.  Some tangle isotopic to it has an oriented closure with a diagram on the
annulus, and for every such diagram of every tangle isotopic to it, however oriented, the sutured
Khovanov homology `⊕ SKh^i(T; j)` is one-dimensional over `F₂`.

Catalogue: qt-thm-w-braids-have-rank-one-sutured-khovanov-homology-g

First proved or stated (we believe): Grigsby, Ni (2013), Sutured Khovanov homology distinguishes braids from other tangles.
See more: grigsby-ni-sutured-khovanov-homology p.6
Convention: as isotopies may move ends, the tangle is closed after any isotopy that matches its ends; isotopy forgets directions, so the orientation is arbitrary; SKh(T) is the sum of its parts over all homological and quantum degrees i, j. -/
theorem finrank_tangleSKh_eq_one_of_isotopic_braid {n c : ℕ} (T B : BalancedTangle n c)
    (hB : B.IsBraid) (hT : T.Isotopic B) :
    (∃ (T' : BalancedTangle n c) (A : Diagram.AnnularPD) (o : A.toPD.Orientation),
        T.Isotopic T' ∧ T'.IsOrientedClosureDiagram A o) ∧
      ∀ (T' : BalancedTangle n c) (A : Diagram.AnnularPD) (o : A.toPD.Orientation),
        T.Isotopic T' → ∀ hA : T'.IsOrientedClosureDiagram A o,
          Module.finrank (ZMod 2)
            ↥(⨆ p : ℤ × ℤ, tangleSKhPiece (ZMod 2) T' hA p.1 p.2) = 1 :=
  sorry

/-- **Grigsby–Ni: a tangle with rank-one sutured Khovanov homology is a braid.**  An oriented
balanced tangle with boundary `(P × {0}) ∪ (P × {1})`, `|P| = n`, that enters at the bottom and
leaves at the top has an oriented closure with a diagram on the annulus, and if for such a diagram
the sutured Khovanov homology `⊕ SKh^i(T; j)` is one-dimensional over `F₂`, then the tangle is
isotopic to a braid by an isotopy of `D × I` fixing its boundary pointwise.

Catalogue: qt-thm-w-grigsbyni-a-tangle-with-rank-one-sutured-khovano

First proved or stated (we believe): Grigsby, Ni (2013), Sutured Khovanov homology distinguishes braids from other tangles.
See more: glw-annular-khovanov-homology p.5
See more: grigsby-ni-sutured-khovanov-homology p.1
Convention: the tangle is oriented by its parametrisations, closed components either way; SKh(T) is the sum of its parts over all homological and quantum degrees i, j; the rank is asked of one diagram of the oriented closure, which is no more than asking it of all. -/
theorem exists_braid_isotopicRelBoundary_of_finrank_tangleSKh_eq_one {n c : ℕ}
    (T : BalancedTangle n c) (hT : T.IsUpwardOriented) (hP : T.HasMatchedEnds) :
    (∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), T.IsOrientedClosureDiagram A o) ∧
      ∀ (A : Diagram.AnnularPD) (o : A.toPD.Orientation) (hA : T.IsOrientedClosureDiagram A o),
        Module.finrank (ZMod 2) ↥(⨆ p : ℤ × ℤ, tangleSKhPiece (ZMod 2) T hA p.1 p.2) = 1 →
          ∃ B : BalancedTangle n c, B.IsBraid ∧ T.IsotopicRelBoundary B :=
  sorry

end KhovanovB
