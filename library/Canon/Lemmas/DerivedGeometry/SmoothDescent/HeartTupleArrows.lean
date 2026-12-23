import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTupleExistence
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The classes of the maps out of universal tuples

When the legs of universal tuples are strongly initial tuples, each tuple of legs at a point
receives one class of maps from the point of its universal tuple.  These classes are natural in
maps of tuples and compose along arrows of labelled tuples.

## Main definitions and results

* `DerivedGeometry.TuplePoints.arrowTo`: the class.
* `DerivedGeometry.TuplePoints.arrowTo_comp_edge`, `DerivedGeometry.TuplePoints.arrowTo_comap`:
  naturality and composition.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

namespace DerivedGeometry.TuplePoints

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type (u + 1)} {u : ι → Y _⦋0⦌}

/-- An edge of a slice, over an edge `g`, as an edge of one-entry tuples. -/
noncomputable def vertexEdge {i : ι} {z z' : Y _⦋0⦌} {x : PointOver u i z} {x' : PointOver u i z'}
    (s : SSet.Edge x.1 x'.1) (g : SSet.Edge z z') (h : (atlasMap u i).app _ s.edge = g.edge) :
    SSet.Edge (tupleVertex (LabelledTuple.vertex.{u} i) fun _ => x)
      (tupleVertex (LabelledTuple.vertex.{u} i) fun _ => x') :=
  SSet.Edge.mk ⟨⟨(g.edge, fun _ => ⟨i, s.edge⟩), fun _ => h⟩, fun _ => rfl⟩
    (Subtype.ext (Subtype.ext (Prod.ext g.src_eq
      (funext fun _ => congrArg (Sigma.mk i) s.src_eq))))
    (Subtype.ext (Subtype.ext (Prod.ext g.tgt_eq
      (funext fun _ => congrArg (Sigma.mk i) s.tgt_eq))))

variable (P : TuplePoints π q u) (hini : ∀ a, IsStronglyInitial (tupleVertex a (P.leg a)))

/-- The class of the maps from the point of a universal tuple to a point with legs. -/
noncomputable def arrowTo (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) z) : hoObj (P.base a) ⟶ hoObj z :=
  homMk (((hini a).nonempty_edge (tupleVertex a X)).some.map (partImage u a)).toTruncated

/-- The class composed with the image of a map of tuples is the class at its end. -/
theorem arrowTo_comp_edge (a : LabelledTuple.{u} ι) {z z' : Y _⦋0⦌}
    {X : ∀ p, PointOver u (a.label p) z} {X' : ∀ p, PointOver u (a.label p) z'}
    (m : SSet.Edge (tupleVertex a X) (tupleVertex a X')) (g : SSet.Edge z z')
    (hg : (partImage u a).app _ m.edge = g.edge) :
    P.arrowTo hini a X ≫ homMk g.toTruncated = P.arrowTo hini a X' := by
  obtain ⟨t⟩ := (hini a).nonempty_compStruct ((hini a).nonempty_edge (tupleVertex a X)).some m
    ((hini a).nonempty_edge (tupleVertex a X')).some
  exact Truncated.HomotopyCategory.homMk_comp_homMk
    ((t.map (partImage u a)).ofEq rfl hg rfl).toTruncated

/-- The class is that of any map of tuples out of the universal one. -/
theorem arrowTo_eq_homMk (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) z)
    (e : SSet.Edge (tupleVertex a (P.leg a)) (tupleVertex a X)) (g : SSet.Edge (P.base a) z)
    (hg : (partImage u a).app _ e.edge = g.edge) :
    P.arrowTo hini a X = homMk g.toTruncated := by
  obtain ⟨t⟩ := (hini a).nonempty_compStruct e (SSet.Edge.id (tupleVertex a X))
    ((hini a).nonempty_edge (tupleVertex a X)).some
  refine (Truncated.HomotopyCategory.homMk_comp_homMk
    ((t.map (partImage u a)).ofEq hg (congrArg SSet.Edge.edge
      (SSet.Edge.map_id _ (partImage u a))) rfl).toTruncated).symm.trans ?_
  exact (congrArg (homMk g.toTruncated ≫ ·)
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y) z)).trans (Category.comp_id _)

/-- The classes compose along an arrow of labelled tuples. -/
theorem arrowTo_comap {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) {z : Y _⦋0⦌}
    (X : ∀ p, PointOver u (b.label p) z) :
    P.arrowTo hini a (tupleComap θ (P.leg b)) ≫ P.arrowTo hini b X =
      P.arrowTo hini a (tupleComap θ X) :=
  P.arrowTo_comp_edge hini a
    ((((hini b).nonempty_edge (tupleVertex b X)).some.map (partComap θ)).ofEq
      (tupleVertex_tupleComap θ _).symm (tupleVertex_tupleComap θ _).symm) _ rfl

end DerivedGeometry.TuplePoints
