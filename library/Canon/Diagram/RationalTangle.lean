/-
Diagrams of rational tangles.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Detach
import Canon.Lemmas.Diagram.RationalTanglePlanar
import Canon.Tangle.PlanarDiagram
import Mathlib.Logic.Function.Iterate

/-!
# Diagrams of rational tangles

A tangle diagram with four ends is a code `TangleB.PD 2 2`: its bottom end points are the ends SW
and SE, its top end points are the ends NW and NE.  A continued fraction
`[aₙ, …, a₁] = aₙ + 1/(aₙ₋₁ + 1/(… + 1/a₁))` with integer entries determines such a diagram, made
of bands of crossings which are alternately horizontal and vertical.

The closures of these diagrams, and with them the diagrams of 2-bridge links, are in
`Canon/Diagram/Rational.lean`.

## Main definitions

* `Diagram.rationalTangle`: the diagram of the rational tangle of a continued fraction.
* `Diagram.fraction`: the value of a continued fraction, as a pair of integers.
-/

namespace Diagram

/-- The bottom left end of a tangle diagram with four ends. -/
abbrev endSW : Fin 2 ⊕ Fin 2 := Sum.inl 0

/-- The bottom right end of a tangle diagram with four ends. -/
abbrev endSE : Fin 2 ⊕ Fin 2 := Sum.inl 1

/-- The top left end of a tangle diagram with four ends. -/
abbrev endNW : Fin 2 ⊕ Fin 2 := Sum.inr 0

/-- The top right end of a tangle diagram with four ends. -/
abbrev endNE : Fin 2 ⊕ Fin 2 := Sum.inr 1

/-- The tangle diagram without crossings whose two arcs join the two top ends and the two bottom
ends. -/
def zeroTangle : TangleB.PD 2 2 :=
  ⟨0, Sum.map id (Sum.map Fin.rev Fin.rev),
    by rintro (⟨c, -⟩ | k | k) <;> first | exact c.elim0 | simp,
    by
      rintro (⟨c, -⟩ | k | k)
      · exact c.elim0
      · revert k; decide
      · revert k; decide,
    fun _ => false, 0, by decide⟩

/-- The tangle diagram without crossings whose two arcs join the two left ends and the two right
ends. -/
def inftyTangle : TangleB.PD 2 2 :=
  ⟨0, Sum.map id Sum.swap,
    by rintro (⟨c, -⟩ | k | k) <;> first | exact c.elim0 | simp,
    by rintro (⟨c, -⟩ | k | k) <;> first | exact c.elim0 | simp,
    fun _ => false, 0, by decide⟩

/-- A tangle diagram with one crossing more.  The new crossing is the last one.  Its four darts
are first paired among themselves by `κ`; then the end `b₁` and the dart `i₁` of the new crossing
are cut out of the pairing, so that the arc which ended at `b₁` now ends at the dart `κ i₁` and
the dart `i₁` is joined to the end `b₁`; then the same is done with the end `b₂` and the dart
`i₂`.  The strand through the darts `1` and `3` of the new crossing is on top if `pos` is true.
The hypothesis `hP` says that the new arcs are drawn in the strip. -/
def addCrossing (T : TangleB.PD 2 2) (κ : ZMod 4 → ZMod 4) (hκ : ∀ i, κ (κ i) = i)
    (hκ' : ∀ i, κ i ≠ i) (b₁ b₂ : Fin 2 ⊕ Fin 2) (i₁ i₂ : ZMod 4) (pos : Bool)
    (hP : TangleB.PD.IsPlanar
      (detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
        (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)))) : TangleB.PD 2 2 :=
  ⟨T.numCrossings + 1,
    detach (detach (extendEdge T.edge κ) (Sum.inr b₁) (Sum.inl (Fin.last _, i₁)))
      (Sum.inr b₂) (Sum.inl (Fin.last _, i₂)),
    detach_detach (detach_detach (extendEdge_extendEdge T.edge_edge hκ) _ _) _ _,
    detach_ne (detach_ne (extendEdge_ne T.edge_ne hκ') _ _) _ _,
    fun c => if h : c.val < T.numCrossings then T.oddOver ⟨c.val, h⟩ else pos,
    T.loops, hP⟩

/-- A crossing added on the right of a tangle diagram: the two right ends are twisted once about
each other.  The new crossing has its darts `0`, `1`, `2`, `3` at its top left, bottom left,
bottom right and top right corners: the arcs that ended at the top right and bottom right ends
now end at the darts `0` and `1`, and the darts `3` and `2` are joined to these two ends.  The
overcrossing strand has positive slope if `pos` is true, negative slope otherwise. -/
def hTwist (pos : Bool) (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  addCrossing T (fun i => 3 - i) (by decide) (by decide) endNE endSE 3 2 pos
    (isPlanar_detach_detach_extendEdge_right T.edge_edge T.edge_ne T.planar)

/-- A crossing added on top of a tangle diagram: the two top ends are twisted once about each
other.  The new crossing has its darts `0`, `1`, `2`, `3` at its top left, bottom left,
bottom right and top right corners: the arcs that ended at the top left and top right ends now
end at the darts `1` and `2`, and the darts `0` and `3` are joined to these two ends.  The
overcrossing strand has positive slope if `pos` is true, negative slope otherwise. -/
def vTwist (pos : Bool) (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  addCrossing T (fun i => 1 - i) (by decide) (by decide) endNW endNE 0 3 pos
    (isPlanar_detach_detach_extendEdge_top T.edge_edge T.edge_ne T.planar)

/-- The tangle diagram of a list of integers, read from the outermost band of crossings inwards.
The flag tells whether the band of the first entry is horizontal; the bands are alternately
horizontal and vertical.  After the innermost band comes the diagram without crossings: the two
arcs join the left ends and the right ends if the innermost band is vertical, the top ends and
the bottom ends if it is horizontal. -/
def rationalAux : Bool → List ℤ → TangleB.PD 2 2
  | true, [] => inftyTangle
  | false, [] => zeroTangle
  | true, a :: l => (hTwist (decide (0 < a)))^[a.natAbs] (rationalAux false l)
  | false, a :: l => (vTwist (decide (0 < a)))^[a.natAbs] (rationalAux true l)

/-- The diagram of the rational tangle `T(aₙ, …, a₁)` of the continued fraction
`[aₙ, …, a₁] = aₙ + 1/(aₙ₋₁ + 1/(… + 1/a₁))`, given as the list `[aₙ, …, a₁]`.  It has four
ends: NW at the top left, NE at the top right, SW at the bottom left and SE at the bottom right.
One starts from a diagram without crossings, whose two arcs join NW to SW and NE to SE if the
list has even length, and NW to NE and SW to SE if it has odd length.  Then, for `a₁`, `a₂`, …
in turn, one adds a band of `|aᵢ|` crossings: a vertical band, by twisting the ends NW and NE
about each other, or a horizontal band, by twisting the ends NE and SE about each other.  The
two kinds of bands alternate, and the last band, that of `aₙ`, is horizontal.  In the band of
`aᵢ` the overcrossing strands have positive slope if `aᵢ > 0` and negative slope if `aᵢ < 0`.

See more: purcell-hyperbolic-knot-theory p.208
Convention: the four ends are those of a code `TangleB.PD 2 2`: bottom end points SW, SE, top end points NW, NE; the darts 0, 1, 2, 3 of a crossing of a band sit at its NW, SW, SE, NE corners, so the strand through darts 1 and 3 has positive slope; the empty list gives the arcs NW-SW and NE-SE. -/
def rationalTangle (a : List ℤ) : TangleB.PD 2 2 := rationalAux true a

/-- The value of the continued fraction `[aₙ, …, a₁] = aₙ + 1/(aₙ₋₁ + 1/(… + 1/a₁))`, given as
the list `[aₙ, …, a₁]`, as a pair of a numerator and a denominator.  The empty continued
fraction has the value `1/0`, and `a + 1/(p/q)` is `(a p + q)/p`. -/
def fraction : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | a :: l => (a * (fraction l).1 + (fraction l).2, (fraction l).1)

end Diagram
