/-
Skein triples and Kauffman quadruples of combinatorial link diagrams.
-/
import Canon.Diagram.Resolve

/-!
# Skein triples and Kauffman quadruples of link diagrams

The skein relations of the Conway, Jones and HOMFLY-PT polynomials compare three oriented
diagrams that differ at one crossing; the relations of the Kauffman polynomial compare four
unoriented ones.

## Main definitions

* `Diagram.PD.IsSkeinTriple P M Z`: the oriented diagrams `P`, `M`, `Z` are the diagrams
  `L₊`, `L₋`, `L₀` of a skein relation.
* `Diagram.PD.IsKauffmanQuadruple D₊ D₋ D₀ D∞`: the four unoriented diagrams of the relations of
  the Kauffman polynomial.
-/

namespace Diagram

namespace PD

/-- An orientation of a diagram is also an orientation of the diagram with one crossing changed,
since the arcs and their directions are the same. -/
def Orientation.crossingChange {D : PD} (o : D.Orientation) (c : D.Crossing) :
    (D.crossingChange c).Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- A dart of `D` at the crossing `c` on the `j`-th of the circles without crossings that the
smoothing `D.resolve c b` closes up at `c`: the circle closed up by the arc of the smoothing at
the dart `(c, 0)` comes first, when there is one, and every other such circle passes through the
dart `(c, 2)`. -/
def resolveLoopDart (D : PD) (c : D.Crossing) (b : Bool) (j : ℕ) : D.Dart :=
  if j = 0 ∧ D.edge (c, 0) = D.smooth (fun _ => b) (c, 0) then (c, 0) else (c, 2)

/-- The orientation `o'` of the smoothing `D.resolve c b` is induced by the orientation `o` of
`D`: the strands have the same directions at all darts away from `c`; the components of `D`
without crossings keep their directions; and a circle that the smoothing closes up at `c` is
directed as the strand of `D` that it follows, its direction being `true` when this strand leaves
`c` at the dart `D.resolveLoopDart c b j` of the circle. -/
def Orientation.IsInduced {D : PD} (o : D.Orientation) (c : D.Crossing) (b : Bool)
    (o' : (D.resolve c b).Orientation) : Prop :=
  (∀ x, o'.out x = o.out (D.resolveDart c b x)) ∧
    (∀ (i : ℕ) (h : i < D.loops) (h' : i < (D.resolve c b).loops),
      o'.loopDir ⟨i, h'⟩ = o.loopDir ⟨i, h⟩) ∧
    ∀ (j : ℕ) (h' : D.loops + j < (D.resolve c b).loops),
      o'.loopDir ⟨D.loops + j, h'⟩ = o.out (D.resolveLoopDart c b j)

/-- Three oriented diagrams `P`, `M`, `Z` form a skein triple `(L₊, L₋, L₀)`: they are the same
outside one crossing `c` of `P`, which is positive in `P`; `M` is `P` with this crossing changed,
so that it is negative, with the same directions on all arcs; and `Z` is `P` with this crossing
replaced by the smoothing that respects the orientation, with the directions induced from `P`.

See more: cdm-vassiliev-book p.45
See more: cdm-vassiliev-book p.48
See more: ohtsuki-problems-invariants p.8
Convention: the crossings of `Z` are those of `P` other than `c`, in the same order; a circle without crossings created by the smoothing comes after those of `P`, and its direction is the value of `out` at a dart of `P` on it, `(c, 0)` or `(c, 2)`: `true` when the strand leaves `c` there. -/
def IsSkeinTriple (P M Z : Σ D : PD, D.Orientation) : Prop :=
  ∃ c : P.1.Crossing, P.1.sign P.2 c = 1 ∧
    M = ⟨P.1.crossingChange c, P.2.crossingChange c⟩ ∧
    ∃ o' : (P.1.resolve c (P.1.orientedState P.2 c)).Orientation,
      P.2.IsInduced c (P.1.orientedState P.2 c) o' ∧ Z = ⟨_, o'⟩

/-- Four unoriented diagrams `D₊`, `D₋`, `D₀`, `D∞` that are the same outside one crossing `c` of
`D₊`: `D₋` is `D₊` with this crossing changed, `D₀` is `D₊` with the crossing replaced by its
`A`-smoothing and `D∞` is `D₊` with the crossing replaced by its `B`-smoothing.

See more: ohtsuki-problems-invariants p.19
See more: przytycki-skein-modules-handbook p.39
Convention: `D₀` is the smoothing of `D₊` obtained by turning clockwise from the over strand; for a kink of positive writhe it splits off a circle. -/
def IsKauffmanQuadruple (Dp Dm D0 Dinf : PD) : Prop :=
  ∃ c : Dp.Crossing, Dm = Dp.crossingChange c ∧ D0 = Dp.resolve c false ∧
    Dinf = Dp.resolve c true

end PD

end Diagram
