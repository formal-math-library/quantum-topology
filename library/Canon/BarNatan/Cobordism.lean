/-
Smoothings with boundary and abstract cobordisms between them.
-/
import Canon.Lemmas.BarNatan.Closure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Setoid.Basic

/-!
# Smoothings and cobordisms

The objects and the morphisms of Bar-Natan's cobordism category `Cob³(B)`, for a set `B` of `k`
points on the boundary circle of a disk.

A smoothing is recorded by its combinatorial type: which boundary points are joined by an arc,
and a finite set of closed loops.  A cobordism between two smoothings `O` (bottom) and `O'` (top)
is an abstract surface, in the sense of Section 11.3 of the source: a compact oriented surface
whose boundary is the closed curve made of `O`, of `O'` and of the vertical lines over the `k`
boundary points, each circle of that curve being directed as on the boundary of a surface
embedded in the cylinder.  By the classification of surfaces such a surface is determined, up to
homeomorphism relative to the boundary, by the way the circles of that curve are distributed among
its components, by the genus of each of these components, and by the genera of the components
without boundary; this is the datum kept in `BarNatan.Cobordism`.

## Main definitions

* `BarNatan.Smoothing k`: smoothings with `k` boundary points.
* `BarNatan.Cobordism O O'`: abstract cobordisms from `O` to `O'`.
* `BarNatan.Cobordism.id`: the product cobordism `O × I`.
* `BarNatan.Cobordism.comp`: a cobordism placed atop another.
* `BarNatan.Cobordism.weight`: the Euler characteristic of a component minus half the number of
  its boundary points, which is additive under composition.
-/

namespace BarNatan

variable {k : ℕ}

/-- The arcs that join the boundary point `i` to `p i`, for `i` among `k` points numbered along a
circle, do not cross: when `j` lies between `i` and `p i`, so does `p j`. -/
def IsCrossingless (p : Fin k → Fin k) : Prop :=
  ∀ i j : Fin k, i < j → j < p i →
    p j < p i

instance IsCrossingless.instDecidable (p : Fin k → Fin k) : Decidable (IsCrossingless p) :=
  inferInstanceAs (Decidable (∀ _ _ : Fin k, _ → _ → _))

/-- A smoothing with `k` boundary points: a crossingless curve in a disk made of arcs joining the
`k` boundary points in pairs, and of closed loops.  The boundary points are numbered along the
boundary circle; `pair i` is the other end of the arc that ends at `i`, and `Loop` is the set of
closed loops.  The arcs do not cross: no end of another arc lies alone between `i` and `pair i`.

Convention: a smoothing is recorded by its arcs and the set of its loops, not by the position of the loops in the disk: in the category of un-embedded cobordisms (Section 11.3, p.51) smoothings with the same arcs and equally many loops are isomorphic.

See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.51 -/
structure Smoothing (k : ℕ) where
  /-- The other end of the arc at a boundary point. -/
  pair : Fin k → Fin k
  pair_pair : ∀ i, pair (pair i) = i
  pair_ne : ∀ i, pair i ≠ i
  noncrossing : IsCrossingless pair
  /-- The closed loops. -/
  Loop : Type
  [fintypeLoop : Fintype Loop]
  [decEqLoop : DecidableEq Loop]

instance Smoothing.instFintypeLoop (O : Smoothing k) : Fintype O.Loop := O.fintypeLoop

instance Smoothing.instDecidableEqLoop (O : Smoothing k) : DecidableEq O.Loop := O.decEqLoop

/-- The ports of a cobordism from `O` to `O'`: the `k` boundary points, each standing for the
vertical line over it, then the loops of the bottom `O` and the loops of the top `O'`. -/
abbrev Port (O O' : Smoothing k) : Type := Fin k ⊕ O.Loop ⊕ O'.Loop

/-- From the boundary point `i`, follow the arc of `O`, then the arc of `O'`. -/
def Smoothing.turn (O O' : Smoothing k) (i : Fin k) : Fin k := O'.pair (O.pair i)

/-- The boundary points `i` and `j` lie on the same circle of the closed curve made of the arcs
of `O`, the arcs of `O'` and the vertical lines: `j` is reached from `i` by following arcs of `O`
and of `O'` alternately. -/
def Smoothing.SameCircle (O O' : Smoothing k) (i j : Fin k) : Prop :=
  ∃ n : Fin k, (O.turn O')^[n] i = j ∨ O.pair ((O.turn O')^[n] i) = j

instance Smoothing.instDecidableRelSameCircle (O O' : Smoothing k) :
    DecidableRel (O.SameCircle O') :=
  fun _ _ => inferInstanceAs (Decidable (∃ _ : Fin k, _ ∨ _))

/-- The number of boundary points among the ports in `K`. -/
def pointCount {α : Type} [DecidableEq α] (K : Finset (Fin k ⊕ α)) : ℕ :=
  (Finset.univ.filter fun i : Fin k => Sum.inl i ∈ K).card

/-- The number of circles, among those of the closed curve made of `O`, `O'` and the vertical
lines, that consist of ports in `K`: the circles through the boundary points in `K`, and the loops
in `K`. -/
def circleCount (O O' : Smoothing k) (K : Finset (Port O O')) : ℕ :=
  ((Finset.univ.filter fun i : Fin k => Sum.inl i ∈ K).image
      fun i => Finset.univ.filter (O.SameCircle O' i)).card +
    (Finset.univ.filter fun l : O.Loop ⊕ O'.Loop => Sum.inr l ∈ K).card

/-- The Euler characteristic, minus half the number of boundary points, of a connected surface of
genus `g` whose boundary consists of the circles made of the ports in `K`. -/
def partWeight (O O' : Smoothing k) (g : ℕ) (K : Finset (Port O O')) : ℤ :=
  2 - 2 * g - circleCount O O' K -
    (pointCount K / 2 : ℕ)

/-- An un-embedded cobordism from the smoothing `O` to the smoothing `O'`: a cobordism whose
boundary is embedded in the cylinder over the disk, where it is the closed curve made of `O` at
the bottom, `O'` at the top and the vertical lines over the boundary points, but whose inside is
an abstract surface, compact and oriented.  Such cobordisms are taken up to homeomorphism
relative to the boundary.  The circles of the boundary curve are directed as on the boundary of
a surface embedded in the cylinder: the arcs of `O` run from their ends of even number to their
ends of odd number, the arcs of `O'` the other way.

* `rel` relates two ports that lie on the same component of the surface; the two arcs that end
  at a boundary point lie on the component of its vertical line.
* `genus x` is the genus of the component through the port `x`.
* `closed` lists the genera of the components without boundary.

Convention: cobordisms are un-embedded (Section 11.3, p.51), not embedded in the cylinder up to isotopy: the inside is an abstract compact oriented surface directing its boundary circles as an embedded surface does, up to homeomorphism fixing the boundary; components and genera are recorded.

See more: bar-natan-tangles-cobordisms p.51
See more: bar-natan-tangles-cobordisms p.10 -/
structure Cobordism (O O' : Smoothing k) where
  /-- Two ports are related when they lie on the same component. -/
  rel : Setoid (Port O O')
  [decRel : DecidableRel rel.r]
  rel_pair : ∀ i, rel.r (Sum.inl i) (Sum.inl (O.pair i))
  rel_pair' : ∀ i, rel.r (Sum.inl i) (Sum.inl (O'.pair i))
  /-- The genus of the component through a port. -/
  genus : Port O O' → ℕ
  genus_congr : ∀ x y, rel.r x y → genus x = genus y
  /-- The genera of the components without boundary. -/
  closed : Multiset ℕ

namespace Cobordism

variable {O O' O'' : Smoothing k}

instance instDecidableRelRel (C : Cobordism O O') : DecidableRel C.rel.r := C.decRel

/-- Two cobordisms with the same components, the same genera and the same closed components are
equal. -/
theorem ext' {C D : Cobordism O O'} (hr : ∀ x y, C.rel.r x y ↔ D.rel.r x y)
    (hg : ∀ x, C.genus x = D.genus x) (hc : C.closed = D.closed) : C = D := by
  obtain ⟨r, _, _, g, _, c⟩ := C
  obtain ⟨r', _, _, g', _, c'⟩ := D
  have h1 : r = r' := Setoid.ext hr
  have h2 : g = g' := funext hg
  simp only at hc
  subst h1 h2 hc
  congr

instance instDecidableEq : DecidableEq (Cobordism O O') := fun C D =>
  decidable_of_iff ((∀ x y, C.rel.r x y ↔ D.rel.r x y) ∧ (∀ x, C.genus x = D.genus x) ∧
      C.closed = D.closed)
    ⟨fun h => ext' h.1 h.2.1 h.2.2,
      fun h => by subst h; exact ⟨fun _ _ => Iff.rfl, fun _ => rfl, rfl⟩⟩

/-- The ports on the component through the port `x`. -/
def cls (C : Cobordism O O') (x : Port O O') : Finset (Port O O') :=
  Finset.univ.filter (C.rel.r x)

/-- The weight of the component through the port `x`: its Euler characteristic minus half the
number of its boundary points.  A curtain over an arc and a cylinder over a loop have weight `0`,
a disk bounded by a loop has weight `1`, a saddle has weight `-1`. -/
def weight (C : Cobordism O O') (x : Port O O') : ℤ :=
  partWeight O O' (C.genus x) (C.cls x)

/-- A chosen port on the component of the product cobordism `O × I` through a port: the vertical
line over the first end of the arc of `O` at a boundary point, and the bottom copy of a loop. -/
def idLabel (O : Smoothing k) : Port O O → Port O O
  | Sum.inl i => Sum.inl (min i (O.pair i))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inl l)

/-- The identity cobordism of a smoothing `O`, the product `O × I`: a curtain over each arc and a
cylinder over each loop.

See more: bar-natan-tangles-cobordisms p.10 -/
protected def id (O : Smoothing k) : Cobordism O O where
  rel := Setoid.ker (idLabel O)
  decRel := fun x y => inferInstanceAs (Decidable (idLabel O x = idLabel O y))
  rel_pair := fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
    (min_comm _ _)).symm
  rel_pair' := fun i => congrArg Sum.inl ((congrArg (min (O.pair i)) (O.pair_pair i)).trans
    (min_comm _ _)).symm
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The ports of two cobordisms `O → O'` and `O' → O''` placed atop each other: the boundary
points, then the loops of `O`, of `O'` and of `O''`. -/
abbrev Mid (O O' O'' : Smoothing k) : Type := Fin k ⊕ O.Loop ⊕ O'.Loop ⊕ O''.Loop

/-- A port of the lower cobordism among the ports of the stack. -/
def lowPort (O'' : Smoothing k) : Port O O' → Mid O O' O''
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr (Sum.inl l))

/-- A port of the upper cobordism among the ports of the stack. -/
def upPort (O : Smoothing k) : Port O' O'' → Mid O O' O''
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr (Sum.inr l))

/-- A port of the composite among the ports of the stack. -/
def keepPort (O' : Smoothing k) : Port O O'' → Mid O O' O''
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inr (Sum.inr l))

/-- The port of the lower cobordism that a port of the stack comes from, if any. -/
def asLow : Mid O O' O'' → Option (Port O O')
  | Sum.inl i => some (Sum.inl i)
  | Sum.inr (Sum.inl l) => some (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inl l)) => some (Sum.inr (Sum.inr l))
  | Sum.inr (Sum.inr (Sum.inr _)) => none

/-- The port of the upper cobordism that a port of the stack comes from, if any. -/
def asUp : Mid O O' O'' → Option (Port O' O'')
  | Sum.inl i => some (Sum.inl i)
  | Sum.inr (Sum.inl _) => none
  | Sum.inr (Sum.inr (Sum.inl l)) => some (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inr l)) => some (Sum.inr (Sum.inr l))

/-- Two ports of the stack of `C` and `C'` lie on the same component of `C`, or on the same
component of `C'`. -/
def glueAdj (C : Cobordism O O') (C' : Cobordism O' O'') (x y : Mid O O' O'') : Prop :=
  (∃ p ∈ asLow x, ∃ q ∈ asLow y, C.rel.r p q) ∨
    ∃ p ∈ asUp x, ∃ q ∈ asUp y, C'.rel.r p q

instance instDecidableRelGlueAdj (C : Cobordism O O') (C' : Cobordism O' O'') :
    DecidableRel (C.glueAdj C') :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Two ports of the stack of `C` and `C'` are related when they lie on the same component of the
glued surface. -/
def glue (C : Cobordism O O') (C' : Cobordism O' O'') : Setoid (Mid O O' O'') :=
  Relation.EqvGen.setoid (C.glueAdj C')

instance instDecidableRelGlue (C : Cobordism O O') (C' : Cobordism O' O'') :
    DecidableRel (C.glue C').r :=
  decEqvGen (C.glueAdj C')

/-- The ports of the stack on the component of the glued surface through `z`. -/
def glueCls (C : Cobordism O O') (C' : Cobordism O' O'') (z : Mid O O' O'') :
    Finset (Mid O O' O'') :=
  Finset.univ.filter ((C.glue C').r z)

/-- The weight of the component of the glued surface with set of ports `K`: the sum of the
weights of the components of `C` and of `C'` it is made of. -/
def glueWeight (C : Cobordism O O') (C' : Cobordism O' O'') (K : Finset (Mid O O' O'')) : ℤ :=
  (((Finset.univ.filter fun p => lowPort O'' p ∈ K).image C.cls).sum
      fun r => partWeight O O' (r.sup C.genus) r) +
    (((Finset.univ.filter fun p => upPort O p ∈ K).image C'.cls).sum
      fun r => partWeight O' O'' (r.sup C'.genus) r)

/-- The genus `g` of the component of the glued surface with set of ports `K`.  Closing the
component by a disk along each of its boundary circles gives a closed surface of Euler
characteristic `2 - 2 * g`, which is the weight of the component plus half the number of its
boundary points plus the number of its boundary circles. -/
def glueGenus (C : Cobordism O O') (C' : Cobordism O' O'') (K : Finset (Mid O O' O'')) : ℕ :=
  (1 - ((pointCount K / 2 : ℕ) + C.glueWeight C' K +
    circleCount O O'' (Finset.univ.filter fun x => keepPort O' x ∈ K)) / 2).toNat

/-- The composite of two cobordisms: `C'` placed atop `C`.  The components of the two surfaces
are glued along the arcs and the loops of the middle smoothing.  The weight of a glued component
is the sum of the weights of its pieces, which gives its genus; the glued components that meet
neither the bottom nor the top smoothing nor a vertical line become closed components.

Convention: the genus of a glued component is read off from its Euler characteristic by a formula with two halvings and a truncation at zero; these never take effect, since a component has an even number of boundary points and twice its genus is an even number that is not negative.

See more: bar-natan-tangles-cobordisms p.10 -/
def comp (C : Cobordism O O') (C' : Cobordism O' O'') : Cobordism O O'' where
  rel := Setoid.comap (keepPort O') (C.glue C')
  decRel := fun x y =>
    inferInstanceAs (Decidable ((C.glue C').r (keepPort O' x) (keepPort O' y)))
  rel_pair := fun i => Relation.EqvGen.rel _ _
    (Or.inl ⟨Sum.inl i, rfl, Sum.inl (O.pair i), rfl, C.rel_pair i⟩)
  rel_pair' := fun i => Relation.EqvGen.rel _ _
    (Or.inr ⟨Sum.inl i, rfl, Sum.inl (O''.pair i), rfl, C'.rel_pair' i⟩)
  genus := fun x => C.glueGenus C' (C.glueCls C' (keepPort O' x))
  genus_congr := fun _ _ h => congrArg (C.glueGenus C') (Finset.filter_congr fun _ _ =>
    ⟨fun hz => (C.glue C').trans ((C.glue C').symm h) hz, fun hz => (C.glue C').trans h hz⟩)
  closed := C.closed + C'.closed +
    (((Finset.univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K).val.map
      (C.glueGenus C'))

end Cobordism

end BarNatan
