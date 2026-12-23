/-
Sutured Khovanov homology detects braids among all balanced tangles: statement.
-/
import Canon.Khovanov.TangleHomology
import Mathlib.Algebra.Field.ZMod

/-!
# Sutured Khovanov homology detects braids among all balanced tangles

A balanced tangle in `D × I` may have closed components and may backtrack: an arc may have both
its ends in the bottom disc or both in the top disc.  For all of them the sutured Khovanov
homology is one-dimensional over the field with two elements exactly when the tangle is isotopic
to a braid.

* `FurtherTheorems.TangleHomology.nonempty_tangleSKh_linearEquiv_iff`: the theorem of Grigsby and Ni
  for an arbitrary balanced tangle.
-/

namespace FurtherTheorems.TangleHomology

open Knot KhovanovB

/-- **Sutured Khovanov homology distinguishes braids from other tangles** (Grigsby–Ni).  Let `T`
be any balanced tangle in `D × I` with `n` end points in each of the two end discs and with `c`
closed components; arcs that return to the disc from which they start are allowed.  Some tangle
isotopic to `T` has an oriented closure with a diagram on the annulus, so that the sutured
Khovanov homology `SKh(T) = ⊕ SKh^i(T; j)` over `F₂` is defined; and for every such diagram of
every tangle isotopic to `T`, however oriented, `SKh(T)` is isomorphic to `F₂` if and only if `T`
is isotopic to a braid.

Isotopies in which the ends of a disc turn around each other lead no further tangle to a braid:
`Knot.BalancedTangle.BalancedTangleSanity.isotopic_braid_tfae`.

Catalogue: qt-thm-w-part-sutured-khovanov-braid-detection-1

See more: grigsby-ni-sutured-khovanov-homology p.1
Convention: as isotopies may move ends, the tangle is closed after any isotopy that matches its ends; isotopy forgets directions, so the orientation is arbitrary; SKh(T) is the sum of its parts over all homological and quantum degrees i, j. -/
theorem nonempty_tangleSKh_linearEquiv_iff {n c : ℕ} (T : BalancedTangle n c) :
    (∃ (T' : BalancedTangle n c) (A : Diagram.AnnularPD) (o : A.toPD.Orientation),
        T.Isotopic T' ∧ T'.IsOrientedClosureDiagram A o) ∧
      ∀ (T' : BalancedTangle n c) (A : Diagram.AnnularPD) (o : A.toPD.Orientation),
        T.Isotopic T' → ∀ hA : T'.IsOrientedClosureDiagram A o,
          (Nonempty (↥(⨆ p : ℤ × ℤ, tangleSKhPiece (ZMod 2) T' hA p.1 p.2) ≃ₗ[ZMod 2] ZMod 2) ↔
            ∃ B : BalancedTangle n c, B.IsBraid ∧ T.Isotopic B) :=
  sorry

end FurtherTheorems.TangleHomology
