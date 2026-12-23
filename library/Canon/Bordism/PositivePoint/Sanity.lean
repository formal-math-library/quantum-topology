/-
Tests of the positive point.
-/
import Canon.Bordism.PositivePoint
import Canon.Bordism.Bend
import Canon.Bordism.BordismBicat
import Canon.Bordism.OneDim.Duality
import Canon.Lemmas.Bordism.PointFundamentalCycle

/-!
# The positive point: tests

The positive point has one point, and its sign is positive.  The sum of the signs of the points
is the same for the two ends of an oriented bordism of dimension one, and this tells the positive
point apart from the negative point and from the empty manifold by bordisms, not only as
manifolds.

## Main results

* `BordismB.card_carrier_point`, `BordismB.finsum_sign_point`: the positive point has one point,
  and the signs of its points add up to `1`.
* `BordismB.sum_coeff_of_isFundamentalCycle_point`, `BordismB.exists_isFundamentalCycle_point`:
  the positive point has fundamental cycles, and the coefficients of each add up to `1`.
* `BordismB.reverse_point`, `BordismB.positivePoint_eq_point`: the negative point of the lemma
  files is its reverse, and the positive point of the one-dimensional duality is the same manifold.
* `BordismB.nonempty_bordism_point_point`: the interval is an oriented bordism from the positive
  point to itself.
* `BordismB.isEmpty_bordism_point_reverse`, `BordismB.isEmpty_bordism_point_empty`: there is no
  oriented bordism from the positive point to the negative point, and none to the empty manifold.
* `BordismB.nonempty_bordism_reverse_sum_point_empty`: the bent interval is an oriented bordism
  from the negative and the positive point together to the empty manifold.
* `BordismB.isEmpty_hom_point_reverse`, `BordismB.isEmpty_hom_point_unit`,
  `BordismB.card_tensorObj_point`: in the oriented bordism bicategory of dimensions 0, 1 and 2,
  the positive point has no 1-cell to the negative point or to the unit object, and its product
  with itself has two points.
-/

namespace BordismB

open CategoryTheory

/-- The positive point has exactly one point. -/
theorem card_carrier_point : Nat.card point.carrier = 1 :=
  Nat.card_unique (α := EuclideanSpace ℝ (Fin 0))

open Classical in
/-- The signs of the points of the positive point add up to `1`: its one point is positive.  The
sign of a point is `1` if its orientation is the standard one of `ℝ⁰` and `-1` otherwise. -/
theorem finsum_sign_point :
    (∑ᶠ x : point.carrier,
      if point.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0
      then (1 : ℤ) else -1) = 1 := by
  have : Unique point.carrier := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  rw [finsum_unique, if_pos]
  exact congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

/-- The coefficients of every fundamental cycle of the positive point add up to `1`: the
fundamental class of the positive point is the class of its point, not the opposite class. -/
theorem sum_coeff_of_isFundamentalCycle_point
    {y : AlgebraicTopology.singularChain point.carrier 0}
    (hy : Manifold.IsFundamentalCycle point.orientation y) :
    Finsupp.linearCombination ℤ
      (fun _ : (TopCat.toSSet.obj (TopCat.of point.carrier)).obj
        (Opposite.op (SimplexCategory.mk 0)) => (1 : ℤ)) y = 1 :=
  linearCombination_one_of_isFundamentalCycle_point hy

/-- The positive point has a fundamental cycle. -/
theorem exists_isFundamentalCycle_point :
    ∃ y : AlgebraicTopology.singularChain point.carrier 0,
      Manifold.IsFundamentalCycle point.orientation y :=
  point.exists_isFundamentalCycle

/-- The negative point of the lemma files is the positive point with the opposite orientation. -/
theorem reverse_point : point.reverse = negPoint :=
  rfl

/-- The positive point of the duality of one-dimensional theories is the positive point. -/
theorem positivePoint_eq_point : positivePoint = point :=
  rfl

/-- The interval is an oriented bordism from the positive point to itself. -/
theorem nonempty_bordism_point_point : Nonempty (BordismB point point) :=
  ⟨interval⟩

/-- There is no oriented bordism from the positive point to the negative point: the two ends of
an oriented bordism of dimension one have the same sum of signs. -/
theorem isEmpty_bordism_point_reverse : IsEmpty (BordismB point point.reverse) := by
  classical
  refine ⟨fun W => ?_⟩
  have h := finsum_sign_eq_of_bordism W
  rw [finsum_sign_point] at h
  have : Unique point.reverse.carrier := inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  rw [finsum_unique, if_neg] at h
  · exact absurd h (by decide)
  · intro h'
    have h0 : (default : point.reverse.carrier) = (0 : EuclideanSpace ℝ (Fin 0)) :=
      Subsingleton.elim _ _
    rw [h0] at h'
    exact Module.Ray.ne_neg_self _ h'.symm

/-- There is no oriented bordism from the positive point to the empty manifold: one point is not
the boundary of a compact oriented manifold of dimension one. -/
theorem isEmpty_bordism_point_empty :
    IsEmpty (BordismB point (ClosedOrientedManifold.empty 0)) := by
  classical
  refine ⟨fun W => ?_⟩
  have h := finsum_sign_eq_of_bordism W
  rw [finsum_sign_point, finsum_of_isEmpty] at h
  exact one_ne_zero h

/-- The bent interval is an oriented bordism from the negative and the positive point together
to the empty manifold. -/
theorem nonempty_bordism_reverse_sum_point_empty :
    Nonempty (BordismB (point.reverse.sum point) (ClosedOrientedManifold.empty 0)) :=
  ⟨interval.bendOut⟩

/-- In the oriented bordism bicategory of dimensions 0, 1 and 2, there is no 1-cell from the
positive point to the negative point. -/
theorem isEmpty_hom_point_reverse :
    IsEmpty ((Oriented.CobBicat.of point : (BordismBicat 0).carrier) ⟶
      Oriented.CobBicat.of point.reverse) :=
  ⟨fun f => isEmpty_bordism_point_reverse.false f⟩

/-- In the oriented bordism bicategory of dimensions 0, 1 and 2, there is no 1-cell from the
positive point to the unit object. -/
theorem isEmpty_hom_point_unit :
    IsEmpty ((Oriented.CobBicat.of point : (BordismBicat 0).carrier) ⟶
      (BordismBicat 0).monoidal.tensorUnit.unit) :=
  ⟨fun f => isEmpty_bordism_point_empty.false f⟩

/-- In the oriented bordism bicategory of dimensions 0, 1 and 2, the product of the positive
point with itself has two points. -/
theorem card_tensorObj_point :
    Nat.card (Oriented.CobBicat.as ((BordismBicat 0).monoidal.tensorObj
      (Oriented.CobBicat.of point) (Oriented.CobBicat.of point))).carrier = 2 := by
  have : Finite point.carrier :=
    Nat.finite_of_card_ne_zero (by rw [card_carrier_point]; exact one_ne_zero)
  exact (Nat.card_sum (α := point.carrier) (β := point.carrier)).trans
    (by rw [card_carrier_point])

end BordismB
