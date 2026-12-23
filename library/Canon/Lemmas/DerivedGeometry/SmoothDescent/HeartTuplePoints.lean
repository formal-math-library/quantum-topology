import Canon.DerivedGeometry.ModuleDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSystems

/-!
# Universal tuples of points of an atlas

For a family of points `u i` of `Y` a choice of universal tuples gives each labelled tuple a point
of `Y` with legs from the `u i` of its entries, and each further tuple of legs with these entries
at a point `z` a map of rings to the ring of `z`.  These are the initial points of the Čech nerve
of an atlas by affines.

## Main definitions

* `DerivedGeometry.tupleComap θ X`: legs moved along an arrow of labelled tuples.
* `DerivedGeometry.IsPairMap x y x' y' g`: `g` is the map of rings of a map of pairs of legs.
* `DerivedGeometry.TuplePoints π q u`, with the functor `TuplePoints.rings`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) {ι : Type (u + 1)} (u : ι → Y _⦋0⦌)

variable {u} in
/-- A point of the affine of `u i`, for an equal index. -/
def legCast {i j : ι} {z : Y _⦋0⦌} (h : i = j) (x : PointOver u i z) : PointOver u j z :=
  h ▸ x

variable {u} in
/-- Legs, moved along an arrow of labelled tuples. -/
def tupleComap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (b.label p) z) : ∀ p, PointOver u (a.label p) z :=
  fun p => legCast (θ.label_eq p) (X (θ.toOrderHom p))

theorem tupleComap_comp {a b c : LabelledTuple.{u} ι} (θ : a ⟶ b) (θ' : b ⟶ c) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (c.label p) z) :
    tupleComap (θ ≫ θ') X = tupleComap θ (tupleComap θ' X) := by
  funext p
  have key : ∀ {i j l : ι} (h : i = j) (h' : j = l) (x : PointOver u i z),
      legCast (h.trans h') x = legCast h' (legCast h x) := by
    rintro i _ _ rfl rfl x
    rfl
  exact key _ _ _

variable {u} in
/-- The two legs of a pair of positions. -/
def pairLegs {i j : ι} {z : Y _⦋0⦌} (x : PointOver u i z) (y : PointOver u j z) :
    ∀ p, PointOver u ((LabelledTuple.pair i j).label p) z :=
  Fin.cons x (Fin.cons y finZeroElim)

variable {u} in
/-- A pair of legs at one point, as a point of the fibre product of their affines. -/
def pairPoint {i j : ι} {z : Y _⦋0⦌} (x : PointOver u i z) (y : PointOver u j z) :
    (overlap u i j : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(z, x.1, y.1), x.2, y.2⟩

/-- The map `g` of rings is that of some map of pairs of legs. -/
def IsPairMap {i j : ι} {z z' : Y _⦋0⦌} (x : PointOver u i z) (y : PointOver u j z)
    (x' : PointOver u i z') (y' : PointOver u j z')
    (g : pointRing π q z ⟶ pointRing π q z') : Prop :=
  ∃ e : SSet.Edge (pairPoint x y) (pairPoint x' y'), pointMap π q (overlap.edge e) = g

variable {π q u} in
/-- A descent datum commutes with the maps of pairs of legs. -/
theorem ModuleDescentDatum.natural_isPairMap [Fact (leftFibrations q)]
    (D : ModuleDescentDatum π q u) {i j : ι}
    {z z' : Y _⦋0⦌} {x : PointOver u i z} {y : PointOver u j z} {x' : PointOver u i z'}
    {y' : PointOver u j z'} {g : pointRing π q z ⟶ pointRing π q z'}
    (hg : IsPairMap π q u x y x' y' g)
    (c₀ : projectionMap π q u x' = g.hom.toRingHom.comp (projectionMap π q u x))
    (c₁ : projectionMap π q u y' = g.hom.toRingHom.comp (projectionMap π q u y)) :
    (D.iso i j z x y).hom ≫ extendScalarsMap c₁ (D.obj j) =
      extendScalarsMap c₀ (D.obj i) ≫ (ModuleCat.restrictScalars g.hom.toRingHom).map
        (D.iso i j z' x' y').hom := by
  obtain ⟨e, rfl⟩ := hg
  exact D.natural i j _ _ e

/-- A choice of universal tuples of points of the family `u`: for each labelled tuple a point of
`Y` with legs, and for each further tuple of legs with the same entries a map of rings, those of
maps of tuples. -/
structure TuplePoints : Type (u + 1) where
  /-- The point of a labelled tuple. -/
  base : LabelledTuple.{u} ι → Y _⦋0⦌
  /-- Its legs. -/
  leg : ∀ a p, PointOver u (a.label p) (base a)
  /-- The map of rings to a point with legs. -/
  ringMap : ∀ (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌},
    (∀ p, PointOver u (a.label p) z) → (pointRing π q (base a) ⟶ pointRing π q z)
  ringMap_self : ∀ a, ringMap a (leg a) = 𝟙 _
  ringMap_comap : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (b.label p) z),
    ringMap a (tupleComap θ X) = ringMap a (tupleComap θ (leg b)) ≫ ringMap b X
  projectionMap_eq : ∀ (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) z) (p : Fin (a.len + 1)),
    projectionMap π q u (X p) = (ringMap a X).hom.toRingHom.comp (projectionMap π q u (leg a p))
  bijective_projectionMap : ∀ i,
    Function.Bijective (projectionMap π q u (leg (LabelledTuple.vertex i) 0))
  isPairMap : ∀ (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌} (X : ∀ p, PointOver u (a.label p) z)
    (p p' : Fin (a.len + 1)),
    IsPairMap π q u (leg a p) (leg a p') (X p) (X p') (ringMap a X)
  ringMap_edge : ∀ {i j : ι} (w w' : (overlap u i j : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge w w'),
    ringMap (LabelledTuple.pair i j) (pairLegs (overlap.fst w') (overlap.snd w')) =
      ringMap (LabelledTuple.pair i j) (pairLegs (overlap.fst w) (overlap.snd w)) ≫
        pointMap π q (overlap.edge e)

namespace TuplePoints

variable {π q u} (P : TuplePoints π q u)

/-- The rings of the universal tuples. -/
noncomputable abbrev rings : LabelledTuple.{u} ι ⥤ CommAlgCat.{u} k where
  obj a := pointRing π q (P.base a)
  map θ := P.ringMap _ (tupleComap θ (P.leg _))
  map_id a := P.ringMap_self a
  map_comp θ θ' := by
    rw [tupleComap_comp, P.ringMap_comap θ]

/-- The map of rings of a tuple of legs, as a ring homomorphism. -/
noncomputable abbrev ringHom (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) z) : pointRing π q (P.base a) →+* pointRing π q z :=
  (P.ringMap a X).hom.toRingHom

theorem ringHom_self (a : LabelledTuple.{u} ι) :
    P.ringHom a (P.leg a) = RingHom.id _ := by
  rw [ringHom, P.ringMap_self]
  rfl

theorem ringHom_comap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (b.label p) z) :
    P.ringHom a (tupleComap θ X) = (P.ringHom b X).comp (ringTransition P.rings θ) := by
  rw [ringHom, P.ringMap_comap θ X]
  rfl

/-- The leg of a position factors through the arrow of the position. -/
theorem projectionMap_position (a : LabelledTuple.{u} ι) (p : Fin (a.len + 1)) :
    projectionMap π q u (P.leg a p) = (ringTransition P.rings (a.position p)).comp
      (projectionMap π q u (P.leg (LabelledTuple.vertex (a.label p)) 0)) :=
  P.projectionMap_eq _ (tupleComap (a.position p) (P.leg a)) 0

end TuplePoints

end DerivedGeometry
