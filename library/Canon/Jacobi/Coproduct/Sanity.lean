import Canon.Jacobi.Algebra
import Canon.Jacobi.Coproduct
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.SplitSumUnion
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.VertexFree
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests of the coproduct on open Jacobi diagrams

The coproduct of the empty diagram is the empty diagram on both sides, a connected diagram is
primitive, and the strut is an example. The coproduct is cocommutative, and the functional that
reads off the coefficient of the empty diagram is a counit for it.

When `2` is invertible the space of open diagrams is a ring under disjoint union. The coproduct
of a product is then the product of the coproducts, so the space is a bialgebra; for two
connected diagrams this gives the four terms of the example of the source. The diagram of two
struts is not primitive: its coproduct has the cross term `2 (strut ⊗ strut)`, which is not
zero.
-/

noncomputable section

namespace Jacobi

namespace CoproductTest

open TensorProduct TangleSpace TangleDiagram

section Module

variable (k : Type*) [CommRing k]

/-- The coproduct of the class of a diagram, as a split sum: the sum over the colourings of the
diagram with two colours of the tensor product of the two parts. -/
theorem coproduct_of (D : TangleDiagram Unit) :
    OpenSpace.coproduct k (of k _ D) =
      splitSum (TensorProduct.mk k (OpenSpace k) (OpenSpace k)) D :=
  lift_of _ _ _ _ _ _ D

/-- The coproduct of the class of the empty diagram is the empty diagram on both sides: the
empty diagram has no components, so the only subset is the empty one. -/
theorem coproduct_of_empty :
    OpenSpace.coproduct k (of k _ (empty Unit)) =
      of k _ (empty Unit) ⊗ₜ[k] of k _ (empty Unit) := by
  rw [coproduct_of, splitSum_empty]
  rfl

/-- A connected diagram is primitive: it has one component, which goes to the left or to the
right. -/
theorem coproduct_of_connected (D : TangleDiagram Unit) (hD : D.graph.Connected) :
    OpenSpace.coproduct k (of k _ D) =
      of k _ D ⊗ₜ[k] of k _ (empty Unit) + of k _ (empty Unit) ⊗ₜ[k] of k _ D := by
  rw [coproduct_of, splitSum_of_connected _ D hD]
  rfl

/-- The coproduct is cocommutative: exchanging the two tensor factors exchanges a set of
components with its complement. -/
theorem comm_coproduct (x : OpenSpace k) :
    TensorProduct.comm k (OpenSpace k) (OpenSpace k) (OpenSpace.coproduct k x) =
      OpenSpace.coproduct k x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [coproduct_of]
    conv_rhs => rw [← splitSum_flip]
    unfold splitSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : D.IsNodeColoring c
    · rw [dif_pos hc, dif_pos hc]
      rfl
    · rw [dif_neg hc, dif_neg hc, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]

/-- The counit law: the functional that is `1` on the empty diagram and `0` on the other
diagrams, applied to the left factor of the coproduct, gives the identity. -/
theorem lift_vertexFree_coproduct (x : OpenSpace k) :
    TensorProduct.lift ((LinearMap.lsmul k (OpenSpace k)).comp
      (vertexFree k (fun _ : Unit => SiteKind.asterisk) 0)) (OpenSpace.coproduct k x) = x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [coproduct_of,
      ← splitSum_vertexFree_smul (k := k) (κ := fun _ : Unit => SiteKind.asterisk) D]
    unfold splitSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : D.IsNodeColoring c
    · rw [dif_pos hc, dif_pos hc]
      exact TensorProduct.lift.tmul _ _
    · rw [dif_neg hc, dif_neg hc, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]

end Module

section Ring

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- The coproduct of the unit of the ring of open diagrams is `1 ⊗ 1`. -/
theorem coproduct_one : OpenSpace.coproduct k 1 = 1 ⊗ₜ[k] 1 :=
  coproduct_of_empty k

/-- The coproduct of the product of two diagrams is the product of their coproducts: a set of
components of a disjoint union is a set of components of each of the two diagrams. -/
theorem coproduct_of_mul_of (D E : TangleDiagram Unit) :
    OpenSpace.coproduct k (of k _ D * of k _ E) =
      OpenSpace.coproduct k (of k _ D) * OpenSpace.coproduct k (of k _ E) := by
  rw [OpenSpace.of_mul_of, coproduct_of, coproduct_of, coproduct_of, splitSum_unionAt]
  unfold splitSum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  by_cases hc : D.IsNodeColoring c
  · by_cases he : E.IsNodeColoring e
    · rw [dif_pos ⟨hc, he⟩, dif_pos hc, dif_pos he]
      change _ = (of k _ (D.part c hc 0) ⊗ₜ[k] of k _ (D.part c hc 1)) *
        (of k _ (E.part e he 0) ⊗ₜ[k] of k _ (E.part e he 1))
      rw [Algebra.TensorProduct.tmul_mul_tmul, OpenSpace.of_mul_of, OpenSpace.of_mul_of]
      rfl
    · rw [dif_neg fun h => he h.2, dif_neg he, mul_zero]
  · rw [dif_neg fun h => hc h.1, dif_neg hc, zero_mul]

/-- The coproduct is multiplicative: with the disjoint union as product, the space of open
diagrams is a bialgebra. -/
theorem coproduct_mul (x y : OpenSpace k) :
    OpenSpace.coproduct k (x * y) = OpenSpace.coproduct k x * OpenSpace.coproduct k y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E => exact coproduct_of_mul_of k D E
    | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | hsmul r a ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
  | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]

/-- The example of the source: for two connected diagrams `D` and `E`, the coproduct of their
disjoint union has four terms, one for each of the subsets of the set of the two components. -/
theorem coproduct_of_mul_of_connected (D E : TangleDiagram Unit) (hD : D.graph.Connected)
    (hE : E.graph.Connected) :
    OpenSpace.coproduct k (of k _ D * of k _ E) =
      1 ⊗ₜ[k] (of k _ D * of k _ E) + of k _ D ⊗ₜ[k] of k _ E + of k _ E ⊗ₜ[k] of k _ D +
        (of k _ D * of k _ E) ⊗ₜ[k] 1 := by
  rw [coproduct_mul, coproduct_of_connected k D hD, coproduct_of_connected k E hE,
    ← OpenSpace.one_def, add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

end Ring

/-- The strut is primitive. -/
theorem coproduct_strut :
    OpenSpace.coproduct ℚ (of ℚ _ SmallDiagram.strut) =
      of ℚ _ SmallDiagram.strut ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] of ℚ _ SmallDiagram.strut :=
  coproduct_of_connected ℚ _ SmallDiagram.connected_strut

/-- The coproduct of the diagram of two struts: the two struts go to the same side or to
different sides. -/
theorem coproduct_strut_mul_strut :
    OpenSpace.coproduct ℚ (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) =
      (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) ⊗ₜ[ℚ] 1 +
        (2 : ℚ) • (of ℚ _ SmallDiagram.strut ⊗ₜ[ℚ] of ℚ _ SmallDiagram.strut) +
        1 ⊗ₜ[ℚ] (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) := by
  rw [coproduct_of_mul_of_connected ℚ _ _ SmallDiagram.connected_strut
    SmallDiagram.connected_strut, two_smul]
  abel

/-- The diagram of two struts is not primitive: its coproduct is not the sum of the two terms
in which both struts go to the same side. -/
theorem coproduct_strut_mul_strut_ne :
    OpenSpace.coproduct ℚ (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) ≠
      (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) ⊗ₜ[ℚ] 1 +
        1 ⊗ₜ[ℚ] (of ℚ _ SmallDiagram.strut * of ℚ _ SmallDiagram.strut) := by
  rw [coproduct_strut_mul_strut, add_right_comm]
  intro h
  rcases smul_eq_zero.mp (add_eq_left.mp h) with h4 | h4
  · norm_num at h4
  · exact SmallDiagram.of_strut_tmul_of_strut_ne_zero ℚ _ h4

end CoproductTest

end Jacobi

end
