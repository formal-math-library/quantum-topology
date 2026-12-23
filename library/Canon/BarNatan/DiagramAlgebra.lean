/-
Planar algebras and oriented planar algebras as one notion.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram

/-!
# Planar algebras, plain and oriented

A planar algebra attaches a set to every number of boundary points and an operation to every
planar arc diagram, from the sets of its holes to the set of its outer circle; radial diagrams
act as identities, and placing diagrams into the holes of a diagram composes the operations.  An
oriented planar algebra is the same with directed arcs: its sets are attached to strings of in
and out symbols and its operations to oriented planar arc diagrams.

Both are given here by one definition with a flag.  What a circle of a diagram carries is a
number of marked points, or, for oriented diagrams, a string of in and out symbols; the diagrams
are the planar arc diagrams of `BarNatan.PlanarArcDiagram`, or the oriented ones of
`BarNatan.OrientedPlanarArcDiagram`.

## Main definitions

* `BarNatan.PlanarAlgebraOf`: planar algebras when the flag is `false`, oriented planar algebras
  when it is `true`.
-/

namespace BarNatan

universe u

/-- What a circle of a diagram carries: the number of its marked points, or, when `oriented`
holds, the string of in and out symbols read along it, `true` standing for in. -/
def BoundaryWord : Bool → Type
  | false => ℕ
  | true => List Bool

/-- The number of marked points on a circle. -/
def BoundaryWord.points : {oriented : Bool} → BoundaryWord oriented → ℕ
  | false, k => k
  | true, s => List.length s

/-- The diagrams with `d` holes, the `i`-th of which carries `ks i`, and with `k` on the outer
circle: the planar arc diagrams, or, when `oriented` holds, the oriented planar arc diagrams. -/
def DiagramOf : (oriented : Bool) → {d : ℕ} → (Fin d → BoundaryWord oriented) →
    BoundaryWord oriented → Type
  | false, d, ks, k => PlanarArcDiagram (Fin d) ks k
  | true, d, ss, s => OrientedPlanarArcDiagram (Fin d) ss s

/-- The wiring diagram of a diagram: its arcs between marked points and the number of its closed
arcs, without regions and directions. -/
def DiagramOf.toArcDiagram : {oriented : Bool} → {d : ℕ} → {ks : Fin d → BoundaryWord oriented} →
    {k : BoundaryWord oriented} → DiagramOf oriented ks k →
    ArcDiagram (Fin d) (fun i => (ks i).points) k.points
  | false, _, _, _, D => PlanarArcDiagram.toArcDiagram D
  | true, _, _, _, D => OrientedPlanarArcDiagram.toArcDiagram D

/-- The diagram `F` is the result of placing the diagram `E i` into the `i`-th hole of `D`, for
every `i`, base point on base point; its holes are the holes of all the `E i`, numbered hole
after hole of `D`.  For oriented diagrams the directions of the arcs are kept. -/
def DiagramOf.IsSubst : {oriented : Bool} → {d : ℕ} → {ks : Fin d → BoundaryWord oriented} →
    {k : BoundaryWord oriented} → DiagramOf oriented ks k → {e : Fin d → ℕ} →
    {ls : ∀ i, Fin (e i) → BoundaryWord oriented} → (∀ i, DiagramOf oriented (ls i) (ks i)) →
    DiagramOf oriented (fun c : Fin (∑ i, e i) =>
      ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k → Prop
  | false, _, _, _, D, _, _, E, F => PlanarArcDiagram.IsSubst D E finSigmaFinEquiv F
  | true, _, _, _, D, _, _, E, F => OrientedPlanarArcDiagram.IsSubst D E finSigmaFinEquiv F

/-- A **planar algebra** on the sets `P`, and, when `oriented` holds, an **oriented planar
algebra**.  The sets `P k` are indexed by the numbers `k` of boundary points, or, in the oriented
case, by the strings of in and out symbols.  Every planar arc diagram `D`, oriented in the
oriented case, has an operation `op D`, which takes an element of `P (ks i)` for every hole `i`
of `D`, where `ks i` is what the boundary of that hole carries, and gives an element of `P k`,
where `k` is what the outer circle carries.  The radial diagrams, those with one hole whose arcs
join the `q`-th marked point of the outer circle to the `q`-th marked point of the hole, act as
identities.  The operations are associative: if `F` is the result of placing diagrams `E i` into
the holes of `D`, then the operation of `F` is the operation of `D` applied to the results of the
operations of the `E i`.

See more: bar-natan-tangles-cobordisms p.23
See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.23
Convention: one definition with a flag gives both notions of the passage, `false` the planar algebras and `true` the oriented ones, in whose strings `true` stands for in; associativity is stated for diagrams placed into all holes at once, which gives the source's form with one diagram in one hole when radial diagrams are placed into the other holes. -/
structure PlanarAlgebraOf (oriented : Bool) (P : BoundaryWord oriented → Type u) where
  /-- The operation of a diagram. -/
  op : ∀ {d : ℕ} {ks : Fin d → BoundaryWord oriented} {k : BoundaryWord oriented},
    DiagramOf oriented ks k → (∀ i, P (ks i)) → P k
  /-- The radial diagrams act as identities. -/
  op_radial : ∀ (k : BoundaryWord oriented) (D : DiagramOf oriented (fun _ : Fin 1 => k) k),
    D.toArcDiagram = ArcDiagram.radial k.points → ∀ x : P k, op D (fun _ => x) = x
  /-- Associativity: placing diagrams into the holes of a diagram composes the operations. -/
  op_subst : ∀ {d : ℕ} {ks : Fin d → BoundaryWord oriented} {k : BoundaryWord oriented}
    (D : DiagramOf oriented ks k) {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → BoundaryWord oriented}
    (E : ∀ i, DiagramOf oriented (ls i) (ks i))
    (F : DiagramOf oriented (fun c : Fin (∑ i, e i) =>
      ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k),
    D.IsSubst E F → ∀ x : ∀ i j, P (ls i j),
    op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      op D fun i => op (E i) (x i)

end BarNatan
