/-
Hat Heegaard Floer homology over the field with two elements, computed from a nice Heegaard
diagram by the combinatorial complex of Sarkar and Wang.
-/
import Canon.Manifold3.HeegaardDiagram
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Hat Heegaard Floer homology from nice Heegaard diagrams

On a Heegaard diagram the lower and the upper circles cut the Heegaard surface into regions. When
every region away from the basepoint is a bigon or a square, the hat Heegaard Floer complex over
`ZMod 2` is combinatorial: its generators are the tuples of crossing points with one point on
every circle, and its differential counts bigons and squares.

The combinatorics of a diagram is recorded by a *cell code*:

* the crossing points are numbered by `Fin m`;
* the four ends of the two circles at a crossing `p` are the pairs `(p, 0)`, `(p, 1)`, `(p, 2)`,
  `(p, 3)`, in their cyclic order around `p`; the ends `0` and `2` lie on the lower circle, the
  ends `1` and `3` on the upper circle;
* `edge` exchanges the two ends of every arc between consecutive crossings;
* `circ (p, false)` and `circ (p, true)` are the lower and the upper circle through `p`;
* the pair `(p, j)` also stands for the corner at `p` between the ends `j` and `j + 1`, and `P` is
  the set of the corners that lie in the region of the basepoint.

## Main definitions

* `HeegaardFloer.hatHomology edge circ P`: the homology of the combinatorial complex of a code.
* `HeegaardFloer.IsCellCode`: a code is read off a pointed Heegaard diagram.
* `HeegaardFloer.IsHatHomology Y V`: the vector space `V` is the homology of the combinatorial
  complex of a nice admissible pointed Heegaard diagram of the space `Y`.
-/

open Set

namespace HeegaardFloer

variable {m g : ℕ}

/-! ### The complex of a cell code -/

/-- The next corner of a region, going around the region with the region on the left: from the
corner `(p, j)` one leaves `p` along the end `j`, follows the arc to its other end `(q, l)`, and
finds the corner `(q, l - 1)`. -/
def faceNext (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  ((edge d).1, (edge d).2 - 1)

/-- The corners of the boundary circuit through the corner `d`: the corners met from `d` by
repeated passage to the next corner.  For a region that is a disc these are all its corners. -/
def faceOf (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin m × ZMod 4) :
    Finset (Fin m × ZMod 4) :=
  (Finset.range (4 * m)).image fun n => (faceNext edge)^[n] d

/-- The faces of a code that avoid the basepoint: the boundary circuits through the corners that
are not in `P`, each as the set of its corners. -/
def faces (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)) :
    Finset (Finset (Fin m × ZMod 4)) :=
  (Finset.univ.filter fun d => d ∉ P).image (faceOf edge)

/-- A code is nice when every corner outside the region of the basepoint lies on a boundary
circuit with two corners or with four corners: the faces away from the basepoint are bigons and
squares. -/
def IsNiceCode (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)) : Prop :=
  ∀ d, d ∉ P → (faceNext edge)^[2] d = d ∨ (faceNext edge)^[4] d = d

instance (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)) :
    Decidable (IsNiceCode edge P) := by
  unfold IsNiceCode
  infer_instance

/-- The faces of a code away from the basepoint are bigons and squares: every corner outside the
region of the basepoint lies on a boundary circuit with exactly two corners or with exactly four
corners. -/
def HasBigonSquareFaces (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) : Prop :=
  ∀ d, d ∉ P → (faceOf edge d).card = 2 ∨ (faceOf edge d).card = 4

instance (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)) :
    Decidable (HasBigonSquareFaces edge P) := by
  unfold HasBigonSquareFaces
  infer_instance

/-- A generator: a set of crossing points with exactly one point on every lower circle and
exactly one point on every upper circle. -/
def IsGenerator (circ : Fin m × Bool → Fin g) (x : Finset (Fin m)) : Prop :=
  ∀ (s : Bool) (i : Fin g), (x.filter fun p => circ (p, s) = i).card = 1

instance (circ : Fin m × Bool → Fin g) (x : Finset (Fin m)) : Decidable (IsGenerator circ x) := by
  unfold IsGenerator
  infer_instance

/-- A domain from the generator `x` to the generator `y`: an integer on every corner which is
the same on all corners of a boundary circuit (the multiplicity of the region), which vanishes
on the region of the basepoint, and whose boundary along the lower circles runs from the points
of `x` to the points of `y`.  At a crossing `p` the last condition reads: the multiplicities of
the two corners that follow an upper end, minus those of the two corners that follow a lower
end, is `1` if `p` is a point of `y` only, `-1` if `p` is a point of `x` only, and `0`
otherwise. -/
def IsDomain (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4))
    (φ : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) : Prop :=
  (∀ d, φ (faceNext edge d) = φ d) ∧ (∀ d ∈ P, φ d = 0) ∧
    ∀ p, φ (p, 1) + φ (p, 3) - φ (p, 0) - φ (p, 2) =
      (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0)

/-- A code is admissible when every periodic domain without negative multiplicities vanishes.  A
periodic domain is a domain whose boundary along the lower circles has no end points; it is the
same thing as a domain from any one generator to itself, and the notion makes sense also for a
code without generators. -/
def IsAdmissibleCode (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)) :
    Prop :=
  ∀ φ : Fin m × ZMod 4 → ℤ, IsDomain edge P φ ∅ ∅ → (∀ d, 0 ≤ φ d) → ∀ d, φ d = 0

/-- One step in the search of the corners of `S` that can be reached from those of `T`: a corner
of `S` is kept when it is in `T`, when one of its two neighbours at the same crossing is in `T`,
or when it is the next corner of a corner of `T`. -/
def grow (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S T : Finset (Fin m × ZMod 4)) :
    Finset (Fin m × ZMod 4) :=
  S.filter fun d => d ∈ T ∨ (d.1, d.2 + 1) ∈ T ∨ (d.1, d.2 - 1) ∈ T ∨ ∃ e ∈ T, faceNext edge e = d

/-- The union of the closed faces whose corners make up `S` is an embedded disc:

* its Euler characteristic is one: twice the number of its crossings plus twice the number of
  its faces is two plus the number of the ends of its arcs (an arc lies in the union when one
  of the two corners beside an end of it is in `S`);
* it is a surface with boundary: no crossing has exactly two opposite corners in `S`;
* it is connected: all corners of `S` are reached from one of them through next corners and
  through neighbouring corners at a crossing (two such corners lie on faces that share an arc). -/
def IsEmbeddedDisc (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S : Finset (Fin m × ZMod 4)) :
    Prop :=
  2 * (S.image Prod.fst).card + 2 * (S.image (faceOf edge)).card =
      2 + (Finset.univ.filter fun d : Fin m × ZMod 4 => d ∈ S ∨ (d.1, d.2 - 1) ∈ S).card ∧
    (∀ p j, (p, j) ∈ S → (p, j + 2) ∈ S → (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S) ∧
    ∃ d ∈ S, (grow edge S)^[S.card] {d} = S

instance (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (S : Finset (Fin m × ZMod 4)) :
    Decidable (IsEmbeddedDisc edge S) := by
  unfold IsEmbeddedDisc
  infer_instance

/-- The number of the corners of `S` at the crossing `p`: four times the point measure at `p` of
the domain with multiplicity one on `S`. -/
def cornerCount (S : Finset (Fin m × ZMod 4)) (p : Fin m) : ℕ :=
  (Finset.univ.filter fun j : ZMod 4 => (p, j) ∈ S).card

/-- The set of corners `S`, a union of faces away from the basepoint, is an empty embedded
`2n`-gon from `x` to `y`: with multiplicity one on `S` it is a domain from `x` to `y`; its
boundary turns at exactly `2n` crossings, and at each of these it has a single corner (no
crossing has three corners of `S`); no point of `x` or of `y` lies in its interior, that is, has
its four corners in `S`; and it is an embedded disc. -/
def IsEmptyPolygon (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4))
    (n : ℕ) (S : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) : Prop :=
  IsDomain edge P (fun d => if d ∈ S then 1 else 0) x y ∧
    (Finset.univ.filter fun p => cornerCount S p = 1).card = 2 * n ∧
    (∀ p, cornerCount S p ≠ 3) ∧ (∀ p, p ∈ x ∪ y → cornerCount S p ≠ 4) ∧
    IsEmbeddedDisc edge S

instance (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4)) (n : ℕ)
    (S : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) :
    Decidable (IsEmptyPolygon edge P n S x y) := by
  unfold IsEmptyPolygon IsDomain
  infer_instance

/-- The number of empty embedded bigons and squares from `x` to `y`: the number of sets of
faces away from the basepoint whose union is an empty embedded `2`-gon or `4`-gon from `x` to
`y`. -/
def polygonCount (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4))
    (x y : Finset (Fin m)) : ℕ :=
  ((faces edge P).powerset.filter fun F =>
    IsEmptyPolygon edge P 1 (F.biUnion id) x y ∨ IsEmptyPolygon edge P 2 (F.biUnion id) x y).card

/-- The differential of the combinatorial complex of a code, on the functions from the
generators to `ZMod 2`: the coefficient of a generator `y` in the differential of a generator
`x` is the number, modulo two, of the empty embedded bigons and squares from `x` to `y`. -/
def hatDifferential (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
    (P : Finset (Fin m × ZMod 4)) :
    ({x : Finset (Fin m) // IsGenerator circ x} → ZMod 2) →ₗ[ZMod 2]
      ({x : Finset (Fin m) // IsGenerator circ x} → ZMod 2) :=
  Matrix.mulVecLin (Matrix.of fun y x : {x : Finset (Fin m) // IsGenerator circ x} =>
    (polygonCount edge P x.1 y.1 : ZMod 2))

set_option backward.inferInstanceAs.wrap false in
/-- The homology of the combinatorial complex of a code: the kernel of the differential modulo
the part of its image that lies in the kernel, which is the whole image when the differential
squares to zero. -/
def hatHomology (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
    (P : Finset (Fin m × ZMod 4)) : Type :=
  ↥(LinearMap.ker (hatDifferential edge circ P)) ⧸
    (LinearMap.range (hatDifferential edge circ P)).submoduleOf
      (LinearMap.ker (hatDifferential edge circ P))
deriving AddCommGroup, Module (ZMod 2)

/-! ### Codes of pointed Heegaard diagrams -/

/-- The open quarter of the unit disc between the directions `i ^ j` and `i ^ (j + 1)`. -/
def sector (j : ZMod 4) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ 0 < (z * (-Complex.I) ^ j.val).re ∧ 0 < (z * (-Complex.I) ^ j.val).im}

variable {Y : Type*} [TopologicalSpace Y]

/-- The `j`-th corner of a chart `c` of the surface `S`, as a subset of the surface: the image
of the `j`-th quarter of the unit disc under the inverse of the chart. -/
def cornerSet {S : Set Y} (c : OpenPartialHomeomorph S ℂ) (j : ZMod 4) : Set Y :=
  (fun z => ((c.symm z : S) : Y)) '' sector j

/-- The region of the point `y`: its connected component in the surface `S` without the set `C`
of the points of the circles.  It is empty when `y` is not a point of the surface off the
circles. -/
def region (S C : Set Y) (y : Y) : Set Y :=
  connectedComponentIn (S \ C) y

/-- The charts `c p` of the surface `S` induce one orientation of it: the discs of any two of
them are joined in `S` by a continuous family of embedded open discs.  A continuous family of
embeddings keeps the orientation, and on a connected oriented surface two embedded discs are
joined by one exactly when they induce the same orientation, so a chart and its composite with
complex conjugation are not joined. -/
def AreCoherentlyOriented {S : Set Y} (c : Fin m → OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ p q, ∃ h : ℝ → ℂ → Y,
    ContinuousOn (Function.uncurry h) (Icc (0 : ℝ) 1 ×ˢ Metric.ball (0 : ℂ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        InjOn (h t) (Metric.ball 0 1) ∧ MapsTo (h t) (Metric.ball 0 1) S) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, h 0 z = (((c p).symm z : S) : Y) ∧
        h 1 z = (((c q).symm z : S) : Y)

/-- The code `(edge, circ, P)` is read off the lower circles `a`, the upper circles `b` (each
family as one map of `g` circles) on the surface `S` with the basepoint `w`.  There are crossing
points `pt p` and charts `c p` of the surface such that:

* the points `pt p` are distinct, and they are exactly the points common to a lower circle and
  an upper circle; `pt p` lies on the lower circle `circ (p, false)` and on the upper circle
  `circ (p, true)`;
* the chart `c p` maps an open subset of the surface around `pt p` onto the open unit disc,
  `pt p` to the centre, the lower circles to the real axis and the upper circles to the
  imaginary axis, so that the circles cross there; the end `(p, j)` is the radius of direction
  `i ^ j`, and the corner `(p, j)` is the quarter of the disc between the ends `j` and `j + 1`;
* all these charts induce one orientation of the surface, so that the cyclic order of the ends
  is counterclockwise for the same orientation at every crossing;
* `edge` is an involution without fixed points, and for every end `d` there is a continuous map
  `h` of the unit square whose lower side `h t 0` is an arc of the circles which meets no
  crossing point in between, leaves `pt d.1` along the end `d` and arrives at the crossing of
  `edge d` along the end `edge d`, and whose other horizontal lines `h t s`, for `0 < s ≤ 1`,
  lie on the surface off the circles, start in the corner `d` and end in the next corner
  `faceNext edge d`: the arc, pushed off to one side, joins these two corners;
* the basepoint lies off the circles, and `P` is the set of the corners that lie in the region
  of the basepoint;
* every corner outside `P` lies in a region which is an open disc;
* every region other than that of the basepoint contains a corner. -/
def IsCellCode (S : Set Y) (a b : Fin g × Circle → Y) (w : Y)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
    (P : Finset (Fin m × ZMod 4)) : Prop :=
  ∃ (pt : Fin m → Y) (c : Fin m → OpenPartialHomeomorph S ℂ),
    (Function.Injective pt ∧ ∀ y, y ∈ range pt ↔ y ∈ range a ∧ y ∈ range b) ∧
    (∀ p, (∃ u, a (circ (p, false), u) = pt p) ∧ ∃ u, b (circ (p, true), u) = pt p) ∧
    (∀ p, (c p).target = Metric.ball 0 1 ∧ (((c p).symm 0 : S) : Y) = pt p ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ((((c p).symm z : S) : Y) ∈ range a ↔ z.im = 0) ∧
        ((((c p).symm z : S) : Y) ∈ range b ↔ z.re = 0)) ∧
    AreCoherentlyOriented c ∧
    (∀ d, edge (edge d) = d ∧ edge d ≠ d ∧ ∃ h : ℝ → ℝ → Y,
      ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
      h 0 0 = pt d.1 ∧ h 1 0 = pt (edge d).1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ range a ∪ range b ∧ h t 0 ∉ range pt) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((c d.1).symm (r * Complex.I ^ d.2.val) : S) : Y)) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((c (edge d).1).symm (r * Complex.I ^ (edge d).2.val) : S) : Y)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (c d.1) d.2 ∧
        h 1 s ∈ cornerSet (c (faceNext edge d).1) (faceNext edge d).2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ S \ (range a ∪ range b)) ∧
    (w ∈ S \ (range a ∪ range b) ∧
      ∀ d, d ∈ P ↔ cornerSet (c d.1) d.2 ⊆ region S (range a ∪ range b) w) ∧
    (∀ d, d ∉ P → ∃ y, cornerSet (c d.1) d.2 ⊆ region S (range a ∪ range b) y ∧
      Nonempty (region S (range a ∪ range b) y ≃ₜ Metric.ball (0 : ℂ) 1)) ∧
    ∀ y ∈ S \ (range a ∪ range b), w ∉ region S (range a ∪ range b) y →
      ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region S (range a ∪ range b) y

/-- The vector space `V` over the field with two elements is the hat Heegaard Floer homology
`ĤF(Y; F₂)` of the space `Y`, computed from a nice Heegaard diagram.  There are a Heegaard
diagram of `Y` of some genus `g`, with `g` lower and `g` upper attaching circles, one basepoint
`w` on its Heegaard surface off the circles, and a cell code read off them, such that:

* the code is nice: every region without the basepoint is a bigon or a square;
* the code is admissible: a periodic domain that vanishes on the region of the basepoint and
  has no negative multiplicity is zero;
* `V` is isomorphic to the homology of the complex of the code.

The code refers to one orientation of the Heegaard surface, the same at all crossings; with it
the boundary of a domain from `x` to `y` runs along the lower circles from `x` to `y`.  Both
orientations are allowed, that is, both orientations of `Y`: reversing it transposes the
differential and leaves the dimension of the homology.  As a Heegaard diagram of `Y` is asked
for, `Y` is a closed connected three-manifold, glued from two handlebodies.

The complex has for basis the generators, the sets of crossing points with exactly one point on
every lower and on every upper circle.  The coefficient of a generator `y` in the differential
of a generator `x` is the number, modulo two, of the domains from `x` to `y` with multiplicities
zero and one that vanish on the region of the basepoint and are empty embedded bigons or
squares.  The homology is the kernel of the differential modulo its image, as a vector space
without grading.

This is a relation between `Y` and `V`.  For a closed connected oriented smooth three-manifold it
agrees with the definition of `ĤF(Y; F₂)` by holomorphic disks, by the theorem
`HeegaardFloer.isHatHomology_iff_isTotalHatHomology`; in particular all nice admissible diagrams of
one manifold give isomorphic vector spaces.  The definition does not use this.

See more: sarkar-wang-algorithm-heegaard-floer p.2
See more: sarkar-wang-algorithm-heegaard-floer p.9
See more: sarkar-wang-algorithm-heegaard-floer p.5 ; sarkar-wang-algorithm-heegaard-floer p.8
Convention: relation of a space Y (closed 3-manifold by its splitting into handlebodies, false for other spaces) to V; all crossing charts share one surface orientation, either one, as reversing it transposes the differential; transversality is by charts; homology is the kernel modulo the boundaries in it. -/
def IsHatHomology (Y : Type*) [TopologicalSpace Y] [T2Space Y] (V : Type*) [AddCommGroup V]
    [Module (ZMod 2) V] : Prop :=
  ∃ (g : ℕ) (H₁ H₂ : Set Y) (a b : Fin g → Circle → Y) (w : Y) (m : ℕ)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
    (P : Finset (Fin m × ZMod 4)),
    Manifold3.IsHeegaardDiagram g H₁ H₂ a b ∧
      IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w edge circ P ∧
      HasBigonSquareFaces edge P ∧ IsAdmissibleCode edge P ∧
      Nonempty (V ≃ₗ[ZMod 2] hatHomology edge circ P)

end HeegaardFloer
