/-
The cobordisms made of disks, and the matrices that contract a circle of a cube of smoothings.
-/
import Canon.Lemmas.BarNatan.BracketHom

/-!
# Contracting a circle of a cube of smoothings

The chain maps that the proof of the invariance of the Khovanov bracket attaches to the
Reidemeister moves (Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 4.3)
are written with a few cobordisms and matrices, which this file defines.

* `BarNatan.Cobordism.disks O O'` is the cobordism from `O` to `O'` in which every circle of
  the boundary curve bounds a disk: curtains, caps, cups and saddles;
  `BarNatan.Cobordism.disksOfGenus` gives the components bounded by the loops a genus, and
  `BarNatan.Cob3l.handleSubTube` is the difference of the first Reidemeister move: a handle on
  each loop, minus the connected surface.
* `BarNatan.Cobordism.curtains O O'`, for smoothings with the same arcs, is the product
  cobordism on the arcs beside a disk on each circle.
* `BarNatan.cubeDiff` is the differential of a cube of smoothings as one matrix on the formal
  direct sum of all its vertices.
* `BarNatan.circleHomotopy` is the homotopy that contracts a circle: three vertices `bot`,
  `circ`, `top` of a cube are given, the smoothing at `circ` having a circle that the edge from
  `bot` creates and the edge to `top` merges; the homotopy caps the circle off and creates it.
* `BarNatan.circleIdent` and `BarNatan.circleIdentInv` identify the vertices that are not
  contracted with vertices of a second cube.
* `BarNatan.triangleApex`, `BarNatan.triangleCircle`, `BarNatan.triangleEdge`,
  `BarNatan.triangleIdent`, `BarNatan.triangleSign` name these vertices, the identification and
  its signs for the triangle of the third Reidemeister move.
-/

open CategoryTheory

namespace BarNatan

section Disks

variable {k : ℕ}

/-- The first of the boundary points, in their order along the boundary of the disk, on the
circle through the boundary point `i` of the closed curve made of the arcs of `O`, the arcs of
`O'` and the vertical lines. -/
def Smoothing.circleStart (O O' : Smoothing k) (i : Fin k) : Option (Fin k) :=
  (List.finRange k).find? fun j => decide (O.SameCircle O' i j)

/-- The circle through a port of the closed curve made of the arcs and loops of `O` at the
bottom, those of `O'` at the top and the vertical lines: a circle through boundary points is
named by the first of them, a loop by itself. -/
def Smoothing.circleLabel (O O' : Smoothing k) : Port O O' → Option (Fin k) ⊕ O.Loop ⊕ O'.Loop
  | Sum.inl i => Sum.inl (O.circleStart O' i)
  | Sum.inr l => Sum.inr l

/-- The two ends of an arc of `O` lie on the same circle. -/
theorem Smoothing.circleStart_pair (O O' : Smoothing k) (i : Fin k) :
    O.circleStart O' i = O.circleStart O' (O.pair i) :=
  congrArg (List.find? · (List.finRange k)) (funext fun _ => decide_eq_decide.2
    ⟨fun h => (Smoothing.sameCircle_equivalence O O').trans
      ((Smoothing.sameCircle_equivalence O O').symm (O.sameCircle_pair O' i)) h,
    fun h => (Smoothing.sameCircle_equivalence O O').trans (O.sameCircle_pair O' i) h⟩)

/-- The two ends of an arc of `O'` lie on the same circle. -/
theorem Smoothing.circleStart_pair' (O O' : Smoothing k) (i : Fin k) :
    O.circleStart O' i = O.circleStart O' (O'.pair i) :=
  congrArg (List.find? · (List.finRange k)) (funext fun _ => decide_eq_decide.2
    ⟨fun h => (Smoothing.sameCircle_equivalence O O').trans
      ((Smoothing.sameCircle_equivalence O O').symm (O.sameCircle_pair' O' i)) h,
    fun h => (Smoothing.sameCircle_equivalence O O').trans (O.sameCircle_pair' O' i) h⟩)

/-- The cobordism from `O` to `O'` in which **every circle of the boundary curve bounds a
component of its own**: a disk for each circle made of arcs of `O`, arcs of `O'` and vertical
lines, and a surface of genus `g` with one boundary circle for each loop of `O` and of `O'`.
For `g = 0` all the components are disks: a curtain over each arc that `O` and `O'` share, a
cap on each loop of `O`, a cup under each loop of `O'`, a saddle where two arcs of `O` are
reconnected to two arcs of `O'`. -/
def Cobordism.disksOfGenus (O O' : Smoothing k) (g : ℕ) : Cobordism O O' where
  rel := Setoid.ker (O.circleLabel O')
  decRel := fun x y => inferInstanceAs (Decidable (O.circleLabel O' x = O.circleLabel O' y))
  rel_pair := fun i => congrArg Sum.inl (O.circleStart_pair O' i)
  rel_pair' := fun i => congrArg Sum.inl (O.circleStart_pair' O' i)
  genus := Sum.elim (fun _ => 0) fun _ => g
  genus_congr := fun x y h => by
    rcases x with i | l <;> rcases y with j | m
    · rfl
    · exact absurd h (by simp [Smoothing.circleLabel])
    · exact absurd h (by simp [Smoothing.circleLabel])
    · rfl
  closed := 0

/-- The cobordism from `O` to `O'` made of disks, one bounded by each circle of the boundary
curve: the curve made of the arcs and loops of `O`, those of `O'` and the vertical lines. -/
abbrev Cobordism.disks (O O' : Smoothing k) : Cobordism O O' := Cobordism.disksOfGenus O O' 0

/-- Between two smoothings with the same arcs, the cobordism with a curtain over each arc and a
disk on each circle: for two smoothings without circles the product cobordism, and when one of
them has a circle that the other lacks, the product cobordism beside the disk that caps the
circle off or the disk that creates it. -/
def Cobordism.curtains (O O' : Smoothing k) (hp : O'.pair = O.pair) :
    Cobordism O O' :=
  Cobordism.ofLabel
    (Sum.map (fun i => min i (O.pair i)) id : Port O O' → Fin k ⊕ (O.Loop ⊕ O'.Loop))
    (fun i => congrArg Sum.inl
      ((congrArg (min (O.pair i)) (O.pair_pair i)).trans (min_comm _ _)).symm)
    (fun i => congrArg Sum.inl
      (show min i (O.pair i) = min (O'.pair i) (O.pair (O'.pair i)) by
        rw [hp, O.pair_pair, min_comm]))

/-- The difference of two cobordisms from `O` to `O'`: the disks bounded by the circles through
the boundary points together with a punctured torus bounded by each loop, minus the connected
surface of genus `0` bounded by the whole boundary curve.  Between a strand and a strand with a
circle it is the first term of Figure 5 of the source: the curtain with a torus attached to the
circle, minus the curtain joined to the circle by a tube. -/
noncomputable def Cob3l.handleSubTube (O O' : Smoothing k) : Cob3l.of O ⟶ Cob3l.of O' :=
  Cob3l.homMk (Cobordism.disksOfGenus O O' 1) -
    Cob3l.homMk (Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl))

end Disks

section Reduction

variable {k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The formal direct sum of the smoothings `X s` at the vertices `s` of a cube, an object of
the additive closure of `Cob3l k`. -/
noncomputable abbrev cubeSum (X : (ι → Bool) → Smoothing k) : Mat_ (Cob3l k) :=
  ⟨ι → Bool, fun s => Cob3l.of (X s)⟩

/-- The matrix of the differential of a cube with the edge maps `e`, on the formal direct sum of
all its vertices: the entry from `s` to `s'` is the signed edge map. -/
noncomputable def cubeDiff {X : (ι → Bool) → Smoothing k}
    (e : ∀ s s', Cob3l.of (X s) ⟶ Cob3l.of (X s')) (lo : LinearOrder ι) :
    cubeSum X ⟶ cubeSum X :=
  fun s s' => cubeEdge e lo s s'

/-- **The homotopy that contracts a circle** (Figure 6 of the source).  Three vertices `bot`,
`circ`, `top` of a cube of smoothings are given, joined by the edges from `bot` to `circ` and
from `circ` to `top`; in the application the smoothing at `circ` has a circle that the first
edge creates and the second one merges.  The matrix has two entries: from `circ` to `bot` the
disks that cap the circle off, and from `top` to `circ` the disks that create it, each with the
sign of the edge of the cube that it runs against. -/
noncomputable def circleHomotopy (X : (ι → Bool) → Smoothing k) (lo : LinearOrder ι)
    (bot circ top : ι → Bool) : cubeSum X ⟶ cubeSum X :=
  fun s t => if (s = circ ∧ t = bot) ∨ (s = top ∧ t = circ) then
    cubeSign lo t s • Cob3l.homMk (Cobordism.disks (X s) (X t)) else 0

/-- **The identification of the smoothings that are not contracted.**  The vertices of the
first cube other than `bot`, `circ` and `top` correspond to vertices of the second cube by `τ`;
the entry from such a vertex `a` to `τ a` is the cobordism made of disks, which is a product
cobordism when the two smoothings are the same, with the sign `ε a`; all other entries are
zero. -/
noncomputable def circleIdent (X : (ι → Bool) → Smoothing k) (X' : (ι' → Bool) → Smoothing k)
    (bot circ top : ι → Bool) (τ : (ι → Bool) → ι' → Bool) (ε : (ι → Bool) → ℤ) :
    cubeSum X ⟶ cubeSum X' :=
  fun a b => if ¬ (a = bot ∨ a = circ ∨ a = top) ∧ b = τ a then
    ε a • Cob3l.homMk (Cobordism.disks (X a) (X' b)) else 0

/-- The identification `BarNatan.circleIdent` read backwards: the entry from `τ a` to a vertex
`a` other than `bot`, `circ` and `top` is the cobordism made of disks, with the sign `ε a`. -/
noncomputable def circleIdentInv (X : (ι → Bool) → Smoothing k) (X' : (ι' → Bool) → Smoothing k)
    (bot circ top : ι → Bool) (τ : (ι → Bool) → ι' → Bool) (ε : (ι → Bool) → ℤ) :
    cubeSum X' ⟶ cubeSum X :=
  fun b a => if ¬ (a = bot ∨ a = circ ∨ a = top) ∧ b = τ a then
    ε a • Cob3l.homMk (Cobordism.disks (X' b) (X a)) else 0

end Reduction

section Triangle


/-- The crossing of a triangle of three strands at which the proof of the invariance under the
third Reidemeister move cuts the cube of smoothings in two (Figure 8 of the source): the
crossing of the two strands other than a strand that passes above both of them or below both of
them.  The crossings `0`, `1`, `2` are those of the strands `0` and `1`, `0` and `2`, `1` and
`2`, and `o c` tells which strand is over at `c`, as in `TangleDiagram.triangle`; the strand
`0` is above or below the other two when `o 0 = o 1`, and otherwise the strand `1` is. -/
def triangleApex (o : Fin 3 → Bool) : Fin 3 := if o 0 = o 1 then 2 else 1

/-- The state of a triangle of three strands whose smoothing has a circle, the triangle
itself: every crossing is smoothed so as to cut the triangle off. -/
def triangleCircle (o : Fin 3 → Bool) : Fin 3 → Bool := ![!o 0, o 1, !o 2]

/-- The two states next to the state with the circle in which the apex crossing is smoothed as
in that state: the other two crossings are both `0`-smoothed (for `b = false`) or both
`1`-smoothed (for `b = true`).  Together with the state with the circle these are the states
that the homotopy of the circle contracts. -/
def triangleEdge (o : Fin 3 → Bool) (b : Bool) : Fin 3 → Bool :=
  fun c => if c = triangleApex o then triangleCircle o c else b

/-- The exchange of the two crossings of a triangle other than the apex crossing. -/
def triangleSwap (o : Fin 3 → Bool) : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 (if o 0 = o 1 then 1 else 2)

/-- The correspondence between the states of the two sides of the third Reidemeister move that
are not contracted.  Where the apex crossing is smoothed as in the state with the circle the
remaining state corresponds to itself; where it is smoothed the other way the two sides are the
same picture with the other two crossings exchanged, and so are the states. -/
def triangleIdent (o : Fin 3 → Bool) (a : Fin 3 → Bool) : Fin 3 → Bool :=
  if a (triangleApex o) = triangleCircle o (triangleApex o) then a else a ∘ triangleSwap o

/-- The sign by which a permutation `σ` of the crossings of a cube acts on the vertex `a`: `-1`
to the number of pairs of `1`-smoothed crossings whose order `σ` reverses. -/
def reorderSign {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Bool) : ℤ :=
  (-1) ^ (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ a p.1 = true ∧ a p.2 = true ∧ σ p.2 < σ p.1).card

/-- The signs of the identification of the states of the two sides of the third Reidemeister
move.  Where the apex crossing is smoothed the other way than in the state with the circle, the
sign is that of reordering the crossings by the exchange of the two others.  On the remaining
state the sign is `-1` exactly when the apex crossing is `1`-smoothed. -/
def triangleSign (o : Fin 3 → Bool) (a : Fin 3 → Bool) : ℤ :=
  if a (triangleApex o) = triangleCircle o (triangleApex o) then
    if a (triangleApex o) then -1 else 1
  else reorderSign (triangleSwap o) a

end Triangle

end BarNatan
