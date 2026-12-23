/-
Cobordisms placed into the holes of an arc diagram.
-/
import Canon.BarNatan.Cob3
import Canon.BarNatan.PlanarSmoothing

/-!
# Planar composition of cobordisms

Cobordisms placed into the holes of an arc diagram `D` form a cobordism between the smoothings
obtained by placing their bottoms and their tops into the holes of `D`: inside the cylinder over
the output disk, the cobordisms sit in the cylinders over the holes and are joined by the curtains
over the arcs of `D`, while the cylinders over the closed arcs of `D` are added.  The gluing
extends to formal combinations of cobordisms, additively in each hole.  In a planar diagram its
class depends only on the classes of the combinations, and so it induces the operation on the
morphisms of the categories `Cob3l` of `Canon.BarNatan.MorphismOperation`.

A tangle diagram is its crossings placed into the holes of its arc diagram, and its smoothings
are smoothings of the crossings placed into these holes.  So the cobordism between two smoothings
of a tangle diagram that labels an edge of its cube is glued in the same way, from the saddle at
the crossing that changes and the product cobordisms at the other crossings.

## Main definitions

* `BarNatan.ArcDiagram.map`: the cobordism obtained by placing cobordisms into the holes of an
  arc diagram.
* `BarNatan.ArcDiagram.mapClass`: the class in `Cob3l` of the formal combination of cobordisms
  glued from formal combinations of cobordisms, additively in each hole.
* `BarNatan.crossingCob`: the cobordisms between the smoothings of a crossing, the saddle and
  the products.
* `BarNatan.TangleDiagram.cubeCob`: the cobordism between two smoothings of a tangle diagram,
  glued from saddles at the crossings where they differ and products at the others.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

namespace ArcDiagram

/-- The places of the surface obtained by placing cobordisms from `O i` to `O' i` into the holes
of the arc diagram `D`: the ports of the resulting cobordism, then the ports of the cobordisms in
the holes. -/
def MapVertex (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) : Type :=
  Port (D.smoothing O) (D.smoothing O') ⊕ Σ i, Port (O i) (O' i)

instance (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) : Fintype (D.MapVertex O O') :=
  inferInstanceAs (Fintype (Port (D.smoothing O) (D.smoothing O') ⊕ Σ i, Port (O i) (O' i)))

set_option synthInstance.maxSize 1024 in
instance (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    DecidableEq (D.MapVertex O O') :=
  inferInstanceAs (DecidableEq (Port (D.smoothing O) (D.smoothing O') ⊕ Σ i, Port (O i) (O' i)))

/-- A port of the resulting cobordism, as a place of the surface. -/
def outPort (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (x : Port (D.smoothing O) (D.smoothing O')) : D.MapVertex O O' :=
  Sum.inl x

/-- A port of the cobordism in the hole `i`, as a place of the surface. -/
def holePort (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) (i : ι)
    (p : Port (O i) (O' i)) : D.MapVertex O O' :=
  Sum.inr ⟨i, p⟩

/-- The vertical line over a marked point of the arc diagram `D`: a port of the result for a
point of the outer circle, a port of the cobordism in the hole `i` for a point of that hole. -/
def endVertex (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    ArcEnd ι ks k → D.MapVertex O O'
  | Sum.inl q => D.outPort O O' (Sum.inl q)
  | Sum.inr ⟨i, p⟩ => D.holePort O O' i (Sum.inl p)

/-- The vertical line over a marked point of the arc diagram `D` or of the outer circle of one of
the smoothings placed into its holes. -/
def seamVertex (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) → D.MapVertex O O'
  | Sum.inl x => D.endVertex O O' x
  | Sum.inr ⟨i, Sum.inl p⟩ => D.holePort O O' i (Sum.inl p)
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

/-- A closed curve of the bottom of the result, as a place of the surface. -/
def botLoop (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) (l : D.SmoothingLoop O) :
    D.MapVertex O O' :=
  D.outPort O O' (Sum.inr (Sum.inl l))

/-- A closed curve of the top of the result, as a place of the surface. -/
def topLoop (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) (l : D.SmoothingLoop O') :
    D.MapVertex O O' :=
  D.outPort O O' (Sum.inr (Sum.inr l))

variable {O O' : ∀ i, Smoothing (ks i)}

/-- Two places of the surface obtained by placing the cobordisms `C i` into the holes of `D` are
adjacent in each of the following cases.

* They are ports on the same component of one of the `C i`.
* They are the vertical lines over the two ends of an arc of `D`, which bound the curtain over
  that arc.
* They are the bottom and the top of the cylinder over a closed arc of `D`.
* The first is a loop of the bottom or of the top of the result that is a loop of one of the
  `O i` or `O' i`, and the second is that loop as a port of `C i`.
* The first is a closed curve of the bottom or of the top of the result made of arcs of `D` and
  of the smoothings in the holes, and the second is the vertical line over a marked point on that
  curve.
* They are the vertical lines over the two ends of an arc of the bottom or of the top of the
  result. -/
def mapAdj (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i)) (u v : D.MapVertex O O') :
    Prop :=
  (∃ i p p', u = D.holePort O O' i p ∧ v = D.holePort O O' i p' ∧ (C i).rel.r p p') ∨
  (∃ x, u = D.endVertex O O' x ∧ v = D.endVertex O O' (D.pair x)) ∨
  (∃ l : Fin D.loops, u = D.botLoop O O' (Sum.inl l) ∧ v = D.topLoop O O' (Sum.inl l)) ∨
  (∃ i, ∃ l : (O i).Loop, u = D.botLoop O O' (Sum.inr (Sum.inl ⟨i, l⟩)) ∧
    v = D.holePort O O' i (Sum.inr (Sum.inl l))) ∨
  (∃ i, ∃ l : (O' i).Loop, u = D.topLoop O O' (Sum.inr (Sum.inl ⟨i, l⟩)) ∧
    v = D.holePort O O' i (Sum.inr (Sum.inr l))) ∨
  (∃ γ : D.SubstLoop fun i => (O i).toArcDiagram, ∃ z, Quotient.mk _ z = γ.1 ∧
    u = D.botLoop O O' (Sum.inr (Sum.inr γ)) ∧ v = D.seamVertex O O' z) ∨
  (∃ γ : D.SubstLoop fun i => (O' i).toArcDiagram, ∃ z, Quotient.mk _ z = γ.1 ∧
    u = D.topLoop O O' (Sum.inr (Sum.inr γ)) ∧ v = D.seamVertex O O' z) ∨
  (∃ q, u = D.outPort O O' (Sum.inl q) ∧
    v = D.outPort O O' (Sum.inl ((D.smoothing O).pair q))) ∨
  ∃ q, u = D.outPort O O' (Sum.inl q) ∧ v = D.outPort O O' (Sum.inl ((D.smoothing O').pair q))

set_option synthInstance.maxSize 1024 in
instance instDecidableRelMapAdj (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i)) :
    DecidableRel (D.mapAdj C) := fun u v => by
  unfold mapAdj
  infer_instance

/-- Two places of the surface obtained by placing the cobordisms `C i` into the holes of `D` are
related when they lie on the same component of that surface. -/
def mapGlue (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i)) :
    Setoid (D.MapVertex O O') :=
  Relation.EqvGen.setoid (D.mapAdj C)

instance instDecidableRelMapGlue (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i)) :
    DecidableRel (D.mapGlue C).r :=
  decEqvGen (D.mapAdj C)

/-- The places on the component through `u` of the surface obtained by placing the cobordisms
`C i` into the holes of `D`. -/
def mapCls (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i)) (u : D.MapVertex O O') :
    Finset (D.MapVertex O O') :=
  Finset.univ.filter ((D.mapGlue C).r u)

/-- The weight of the component with set of places `K` of the surface obtained by placing the
cobordisms `C i` into the holes of `D`: the sum of the weights of the components of the `C i` it
is made of.  The curtains over the arcs of `D` and the cylinders over its closed arcs have weight
`0`. -/
def mapWeight (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (K : Finset (D.MapVertex O O')) : ℤ :=
  ∑ i, ((Finset.univ.filter fun p => D.holePort O O' i p ∈ K).image (C i).cls).sum
    fun r => partWeight (O i) (O' i) (r.sup (C i).genus) r

/-- The Euler characteristic of the closed surface obtained from the component with set of places
`K` of the surface obtained by placing the cobordisms `C i` into the holes of `D`, when each of
its boundary circles is closed by a disk: half the number of the boundary points of the
component, plus its weight, plus the number of its boundary circles. -/
def mapEuler (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (K : Finset (D.MapVertex O O')) : ℤ :=
  (pointCount (Finset.univ.filter fun x => D.outPort O O' x ∈ K) / 2 : ℕ) + D.mapWeight C K +
    circleCount (D.smoothing O) (D.smoothing O')
      (Finset.univ.filter fun x => D.outPort O O' x ∈ K)

/-- The genus `g` of the component with set of places `K` of the surface obtained by placing the
cobordisms `C i` into the holes of `D`: closing each of its boundary circles by a disk gives a
closed surface of Euler characteristic `2 - 2 * g`, so that `g` is `1` minus half of that Euler
characteristic. -/
def mapGenus (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (K : Finset (D.MapVertex O O')) : ℕ :=
  (1 - (D.mapEuler C K / 2)).toNat

/-- The cobordism obtained by placing the cobordism `C i` into the hole `i` of the arc diagram
`D`, for every `i`.  Inside the cylinder over the output disk, the `C i` sit in the cylinders
over the holes; they are joined along the vertical lines over the marked points of the holes by
the curtains over the arcs of `D`, and the cylinders over the closed arcs of `D` are added.  The
weight of a component of the resulting surface is the sum of the weights of the components of the
`C i` it contains, which gives its genus, and the components without boundary are those of the
`C i`.  This is the operation on the cobordisms themselves; `BarNatan.ArcDiagram.mapClass`
extends it to formal combinations of cobordisms.  For a planar arc diagram the formula for the
genus is exact; outside planar arc diagrams the two ends of each arc of the result lie on one
component and the formula for the genus is rounded down, negative values read as `0`. -/
def map (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i)) :
    Cobordism (D.smoothing O) (D.smoothing O') where
  rel := Setoid.comap (D.outPort O O') (D.mapGlue C)
  decRel := fun x y =>
    inferInstanceAs (Decidable ((D.mapGlue C).r (D.outPort O O' x) (D.outPort O O' y)))
  rel_pair := fun q => Relation.EqvGen.rel _ _
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨q, rfl, rfl⟩)
  rel_pair' := fun q => Relation.EqvGen.rel _ _
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨q, rfl, rfl⟩)
  genus := fun x => D.mapGenus C (D.mapCls C (D.outPort O O' x))
  genus_congr := fun _ _ h => congrArg (D.mapGenus C) (Finset.filter_congr fun _ _ =>
    ⟨fun hz => (D.mapGlue C).trans ((D.mapGlue C).symm h) hz,
      fun hz => (D.mapGlue C).trans h hz⟩)
  closed := ∑ i, (C i).closed

/-- The class in `Cob3l k` of the formal combination of cobordisms obtained by placing formal
combinations of cobordisms `x i` into the holes of the arc diagram `D`, additively in each hole:
the sum, over all choices of one cobordism from each of the `x i`, of the class of the cobordism
glued from the chosen ones by `BarNatan.ArcDiagram.map`, multiplied by the product of their
coefficients. -/
noncomputable def mapClass (D : ArcDiagram ι ks k) {O O' : ∀ i, Smoothing (ks i)}
    (x : ∀ i, Cobordism (O i) (O' i) →₀ ℤ) :
    Cob3l.of (D.smoothing O) ⟶ Cob3l.of (D.smoothing O') :=
  ∑ c ∈ Fintype.piFinset fun i => (x i).support, (∏ i, x i (c i)) • Cob3l.homMk (D.map c)

end ArcDiagram

/-- The component of a boundary point of the cobordism `crossingCob oddOver b b'`, named by a
boundary point: the first end of its arc if the two smoothings are equal, and the point `0` for
all four points otherwise. -/
def crossingLabel (oddOver b b' : Bool) :
    Port (crossingSmoothing oddOver b) (crossingSmoothing oddOver b') → Fin 4
  | Sum.inl p => if b = b' then min p ((crossingSmoothing oddOver b).pair p) else 0
  | Sum.inr (Sum.inl l) => Fin.elim0 l
  | Sum.inr (Sum.inr l) => Fin.elim0 l

/-- The cobordism between two smoothings of a crossing, inside the cylinder over a disk around
the crossing: the product cobordism, made of two curtains, from a smoothing to itself, and the
**saddle** between the two different smoothings, a single disk containing the four vertical
lines over the boundary points.

Convention: the source draws the saddle from the 0-smoothing of a crossing to its 1-smoothing; here the saddle is given in both directions, and between equal smoothings the value is the product cobordism.

See more: bar-natan-tangles-cobordisms p.8 -/
def crossingCob (oddOver b b' : Bool) :
    Cobordism (crossingSmoothing oddOver b) (crossingSmoothing oddOver b') :=
  Cobordism.ofLabel (crossingLabel oddOver b b')
    (by revert oddOver b b'; decide) (by revert oddOver b b'; decide)

namespace TangleDiagram

/-- The cobordism from the smoothing of the tangle diagram `T` in the state `s` to its smoothing
in the state `s'` that is a saddle in the cylinder over a small disk around each crossing at
which `s` and `s'` differ, and the product cobordism elsewhere.  For an edge of the cube of
states, along which one crossing changes from its `0`-smoothing to its `1`-smoothing, this is
the cobordism that labels the edge.

Convention: the source gives this cobordism for an edge of the cube; here it is defined for every ordered pair of states, with a saddle at every crossing where they differ; the diagram being planar, the genus formula of the glued surface is exact, nothing in it is rounded or cut off.

See more: bar-natan-tangles-cobordisms p.8 -/
def cubeCob (T : TangleDiagram k) (s s' : T.State) : Cobordism (T.smoothing s) (T.smoothing s') :=
  T.arcs.map fun c => crossingCob (T.oddOver c) (s c) (s' c)

end TangleDiagram

end BarNatan
