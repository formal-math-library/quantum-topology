/-
Statement: coloured complexes of tangle diagrams are invariants of framed tangles.
-/
import Canon.FurtherTheorems.FramedTangle
import Canon.FurtherTheorems.FramedTangle.Moves

/-!
# Invariants of framed tangles from the projectors

The complexes are over Bar-Natan's crossingless tangles, with any commutative ring of coefficients
and with differentials of either direction; the falling ones are those of the source, with the degrees
negated.
-/

open BarNatan

namespace FurtherTheorems.FramedTangle

/-- **The coloured complex is an invariant of framed tangles.**  Fix a colour `m ≥ 1`.  In a diagram
`T` of an oriented tangle replace every strand by `m` parallel strands and compose the `m`-th
projector into the band on every arc.  The resulting complex is an object `F(T)` of `Kom(mn)`, and
up to homotopy equivalence it is the same for any two diagrams of one framed tangle, that is, it
does not change under framed Reidemeister moves.

A strand may also be slid over or under a projector: the complex of a diagram with projectors on
some of the arcs does not change, up to homotopy equivalence, when one of them slides along its
strand past a crossing, under or over the strand that crosses it there.

Catalogue: qt-thm-w-part-categorified-jones-wenzl-3
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
Convention: tangles lie in a disk and have any ends, `2 n` of them for an `(n, n)`-tangle. -/
theorem nonempty_homotopyEquiv_colouredTangleComplex (R : Type) [CommRing R] {c : ComplexShape ℤ}
    (hc : c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ) {m : ℕ} (hm : 1 ≤ m) {s : List Bool} :
    (∃ F : OrientedTangleDiagram s → Kom R c (s.length * m),
      (∀ T, F T = ProjectorDiagram.complex R m hc ⟨T, Set.univ⟩) ∧
        ∀ T T', FramedReidemeisterEquivalent T T' →
          Nonempty (HomotopyEquiv (F T).obj (F T').obj)) ∧
    ∀ D D' : ProjectorDiagram s, D.Slide D' →
      Nonempty (HomotopyEquiv (D.complex R m hc).obj (D'.complex R m hc).obj) :=
  sorry

end FurtherTheorems.FramedTangle
