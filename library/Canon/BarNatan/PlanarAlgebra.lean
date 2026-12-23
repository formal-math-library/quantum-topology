/-
Planar algebras, oriented planar algebras and their morphisms.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram

/-!
# Planar algebras

A planar algebra is a family of sets `P k`, indexed by the numbers of boundary points, on which
every planar arc diagram acts: a diagram with `d` holes, carrying `ks i` marked points on its
`i`-th hole and `k` marked points on its outer circle, gives an operation from the product of the
`P (ks i)` to `P k`.  Radial diagrams act as identities, and the operations are compatible with
placing diagrams into the holes of a diagram.  In an oriented planar algebra the sets are indexed
by strings of in and out symbols and the diagrams are oriented.

## Main definitions

* `BarNatan.PlanarAlgebraB`: planar algebras.
* `BarNatan.OrientedPlanarAlgebra`: oriented planar algebras.
* `BarNatan.OrientedPlanarAlgebra.IsMorphism`: morphisms of oriented planar algebras.
* `BarNatan.PlanarAlgebraB.IsOrientedForm`: an oriented planar algebra is a given planar algebra
  regarded as an oriented one.
-/

namespace BarNatan

universe u v

/-- A planar algebra: sets `P k`, one for every number `k` of boundary points, together with an
operation `op D` for every unoriented planar arc diagram `D`, which takes an element of
`P (ks i)` for every hole `i` of `D`, where `ks i` is the number of marked points of that hole,
and gives an element of `P k`, where `k` is the number of marked points of the outer circle.  The
radial diagrams act as identities, and the operations are associative: if `F` is the diagram
obtained by placing diagrams `E i` into the holes of `D`, its holes being numbered hole after
hole of `D`, then the operation of `F` is the operation of `D` applied to the results of the
operations of the `E i`.  It is the same to ask this for one diagram placed into one hole:
`BarNatan.PlanarAlgebraB.exists_iff_oneHole`.

See more: bar-natan-tangles-cobordisms p.23
Convention: associativity is stated for diagrams placed into all holes at once, which gives the source's form with one diagram in one hole when radial diagrams are placed into the other holes. -/
structure PlanarAlgebraB (P : ℕ → Type u) where
  /-- The operation of a planar arc diagram. -/
  op : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
    PlanarArcDiagram (Fin d) ks k → (∀ i, P (ks i)) → P k
  /-- The radial diagrams act as identities. -/
  op_radial : ∀ (k : ℕ) (D : PlanarArcDiagram (Fin 1) (fun _ => k) k),
    D.toArcDiagram = ArcDiagram.radial k → ∀ x : P k, op D (fun _ => x) = x
  /-- Associativity: placing diagrams into the holes of a diagram composes the operations. -/
  op_subst : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ}
    (E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k),
    D.IsSubst E finSigmaFinEquiv F → ∀ x : ∀ i j, P (ls i j),
    op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      op D fun i => op (E i) (x i)

/-- An oriented planar algebra: sets `P s`, one for every string `s` of in and out symbols,
together with an operation `op D` for every oriented planar arc diagram `D`, which takes an
element of `P (ss i)` for every hole `i` of `D`, where `ss i` is the string read along that hole,
and gives an element of `P s`, where `s` is the string read along the outer circle.  The radial
diagrams act as identities, and the operations are associative: if `F` is the diagram obtained by
placing oriented diagrams `E i` into the holes of `D`, its holes being numbered hole after hole
of `D`, then the operation of `F` is the operation of `D` applied to the results of the
operations of the `E i`.  It is the same to ask this for one diagram placed into one hole:
`BarNatan.OrientedPlanarAlgebra.exists_iff_oneHole`.

See more: bar-natan-tangles-cobordisms p.23
Convention: `true` stands for in; associativity is stated for diagrams placed into all holes at once, which gives the source's form with one diagram in one hole when radial diagrams are placed into the other holes. -/
structure OrientedPlanarAlgebra (P : List Bool → Type u) where
  /-- The operation of an oriented planar arc diagram. -/
  op : ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool},
    OrientedPlanarArcDiagram (Fin d) ss s → (∀ i, P (ss i)) → P s
  /-- The radial diagrams act as identities. -/
  op_radial : ∀ (s : List Bool) (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s),
    D.toArcDiagram = ArcDiagram.radial s.length → ∀ x : P s, op D (fun _ => x) = x
  /-- Associativity: placing diagrams into the holes of a diagram composes the operations. -/
  op_subst : ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcDiagram (Fin d) ss s) {e : Fin d → ℕ}
    {ts : ∀ i, Fin (e i) → List Bool}
    (E : ∀ i, OrientedPlanarArcDiagram (Fin (e i)) (ts i) (ss i))
    (F : OrientedPlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s),
    D.IsSubst E finSigmaFinEquiv F → ∀ x : ∀ i j, P (ts i j),
    op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      op D fun i => op (E i) (x i)

/-- A morphism of oriented planar algebras: a family of maps `Φ s : P s → Q s` that commutes with
the operations of all oriented planar arc diagrams. The Khovanov bracket of oriented tangles is one,
by theorem `BarNatan.isMorphism_bracket`.

See more: bar-natan-tangles-cobordisms p.23 -/
def OrientedPlanarAlgebra.IsMorphism {P : List Bool → Type u} {Q : List Bool → Type v}
    (A : OrientedPlanarAlgebra P) (B : OrientedPlanarAlgebra Q) (Φ : ∀ s, P s → Q s) : Prop :=
  ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : ∀ i, P (ss i)),
    Φ s (A.op D x) = B.op D fun i => Φ (ss i) (x i)

/-- The oriented planar algebra `A'` is the planar algebra `A` **regarded as an oriented planar
algebra**: the set that `A'` attaches to a string `s` of in and out symbols is the set
`P s.length` that `A` attaches to its length, and every oriented planar arc diagram acts in `A'`
as the planar arc diagram that it becomes when the directions of its arcs are forgotten acts in
`A`. Every planar algebra has exactly one, `A.toOriented`:
`BarNatan.PlanarAlgebraB.isOrientedForm_iff_eq_toOriented`.

See more: bar-natan-tangles-cobordisms p.23
Convention: regarding a planar algebra as an oriented one is stated as a relation between a planar algebra on sets P(k) and an oriented planar algebra on the sets P(|s|), in which exactly one oriented planar algebra stands to a given planar algebra. -/
def PlanarAlgebraB.IsOrientedForm {P : ℕ → Type u} (A : PlanarAlgebraB P)
    (A' : OrientedPlanarAlgebra fun s => P s.length) : Prop :=
  ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : ∀ i, P (ss i).length),
    A'.op D x = A.op D.toPlanarArcDiagram x

end BarNatan
