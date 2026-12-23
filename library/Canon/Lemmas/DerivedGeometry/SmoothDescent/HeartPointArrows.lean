import Canon.Lemmas.DerivedGeometry.PointRingFunctor
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTupleArrows

/-!
# Classes out of universal tuples, on rings and on points mapping to the points

On the rings of the points, the class of a tuple of legs gives the map of rings of the universal
tuples.  For a map `t` to the points that is fully faithful on homotopy categories and a diagram
over the universal tuples, the classes lift along `t`.

## Main definitions and results

* `DerivedGeometry.TuplePoints.map_arrowTo`: the maps of rings.
* `DerivedGeometry.TuplePoints.tupleArrow`: the lifted classes, with
  `DerivedGeometry.TuplePoints.tupleArrow_comp` and `DerivedGeometry.TuplePoints.tupleArrow_comap`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B}

namespace TuplePoints

variable {ι : Type (u + 1)} {u : ι → Y _⦋0⦌} (P : TuplePoints π q u)
  (hini : ∀ a, IsStronglyInitial (tupleVertex a (P.leg a)))

/-- The class of a tuple of legs gives the map of rings of the universal tuple. -/
theorem map_arrowTo
    (hmap : ∀ (a : LabelledTuple.{u} ι) (z : Y _⦋0⦌) (X : ∀ p, PointOver u (a.label p) z)
      (e : SSet.Edge (tupleVertex a (P.leg a)) (tupleVertex a X)),
      P.ringMap a X ≍ pointMap π q (e.map (partImage u a)))
    (a : LabelledTuple.{u} ι) {z : Y _⦋0⦌} (X : ∀ p, PointOver u (a.label p) z) :
    (pointRingFunctor π q).map (P.arrowTo hini a X) = P.ringMap a X :=
  (pointRingFunctor_map_homMk π q _).trans
    (eq_of_heq (hmap a z X ((hini a).nonempty_edge (tupleVertex a X)).some)).symm

variable {A : SSet.{u + 1}} (t : A ⟶ Y) [(hoFunctor.map t).toFunctor.Full]
  [(hoFunctor.map t).toFunctor.Faithful] (j : nerve (LabelledTuple.{u} ι) ⟶ A)
  (hpt : ∀ a, t.app _ (j.app (op ⦋0⦌) (nerveEquiv.symm a)) = P.base a)

/-- The lift of the class of a tuple of legs. -/
def tupleArrow (a : LabelledTuple.{u} ι) {v : A _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) (t.app _ v)) :
    hoObj (j.app (op ⦋0⦌) (nerveEquiv.symm a)) ⟶ hoObj v :=
  (hoFunctor.map t).toFunctor.preimage (eqToHom (congrArg hoObj (hpt a)) ≫ P.arrowTo hini a X)

omit [(hoFunctor.map t).toFunctor.Faithful] in
/-- The image of the lifted class. -/
theorem map_tupleArrow (a : LabelledTuple.{u} ι) {v : A _⦋0⦌}
    (X : ∀ p, PointOver u (a.label p) (t.app _ v)) :
    (hoFunctor.map t).toFunctor.map (P.tupleArrow hini t j hpt a X) =
      eqToHom (congrArg hoObj (hpt a)) ≫ P.arrowTo hini a X :=
  Functor.map_preimage _ _

/-- The lifted classes are natural in maps of tuples. -/
theorem tupleArrow_comp (a : LabelledTuple.{u} ι) {v v' : A _⦋0⦌}
    {X : ∀ p, PointOver u (a.label p) (t.app _ v)}
    {X' : ∀ p, PointOver u (a.label p) (t.app _ v')}
    (m : SSet.Edge (tupleVertex a X) (tupleVertex a X')) (E : SSet.Edge v v')
    (hm : (partImage u a).app _ m.edge = (E.map t).edge) :
    P.tupleArrow hini t j hpt a X ≫ homMk E.toTruncated = P.tupleArrow hini t j hpt a X' := by
  refine (hoFunctor.map t).toFunctor.map_injective ?_
  refine ((hoFunctor.map t).toFunctor.map_comp _ _).trans ?_
  refine (congrArg (· ≫ _) (P.map_tupleArrow hini t j hpt a X)).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (P.map_tupleArrow hini t j hpt a X').symm))
  exact congrArg (eqToHom _ ≫ ·) (P.arrowTo_comp_edge hini a m (E.map t) hm)

/-- The lifted classes compose along the diagram. -/
theorem tupleArrow_comap
    (hedge : ∀ {a b : LabelledTuple.{u} ι} (θ : a ⟶ b),
      ∃ e : SSet.Edge (tupleVertex a (P.leg a)) (tupleVertex a (tupleComap θ (P.leg b))),
        (partImage u a).app _ e.edge = t.app _ (j.app (op ⦋1⦌) (nerve.edgeMk θ).edge))
    {a b : LabelledTuple.{u} ι} (θ : a ⟶ b) {v : A _⦋0⦌}
    (X : ∀ p, PointOver u (b.label p) (t.app _ v)) :
    homMk ((nerve.edgeMk θ).map j).toTruncated ≫ P.tupleArrow hini t j hpt b X =
      P.tupleArrow hini t j hpt a (tupleComap θ X) := by
  obtain ⟨e, he⟩ := hedge θ
  refine (hoFunctor.map t).toFunctor.map_injective ?_
  refine ((hoFunctor.map t).toFunctor.map_comp _ _).trans ?_
  refine (congrArg (_ ≫ ·) (P.map_tupleArrow hini t j hpt b X)).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans (congrArg (eqToHom (congrArg hoObj (hpt a)) ≫ ·)
    (P.arrowTo_comap hini θ X))).trans (P.map_tupleArrow hini t j hpt a (tupleComap θ X)).symm)
  refine congrArg (· ≫ P.arrowTo hini b X) ?_
  let g : SSet.Edge (P.base a) (P.base b) :=
    (((nerve.edgeMk θ).map j).map t).ofEq (hpt a) (hpt b)
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (P.arrowTo_eq_homMk hini a _ e g he).symm)
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (TwoCells.eqToHom_homMk_eqToHom
    (((nerve.edgeMk θ).map j).map t).toTruncated g.toTruncated rfl
    (congrArg hoObj (hpt a)).symm (congrArg hoObj (hpt b))))
  exact (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (eqToHom_trans _ _))).trans (Category.id_comp _)).symm

end TuplePoints

end DerivedGeometry

end
