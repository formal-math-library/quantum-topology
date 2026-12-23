import Canon.Jacobi.FullOpenProduct
import Canon.Jacobi.FullSymmetrization
import Canon.Jacobi.SymmetrizationAt.Sanity
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.FullOpenOfOpen
import Canon.Lemmas.Jacobi.FullSymmetrization
import Canon.Lemmas.Jacobi.FullWheelingLink
import Canon.Lemmas.Jacobi.SupportSO3Weight
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the product of open Jacobi diagrams

The product of two graphs is their disjoint union, whatever the names of their vertices and legs,
and this fixes the bilinear map. The product of two struts is the graph made of two struts: it is
not zero and it is not a strut. The empty graph is the unit, also for graphs without legs, the
product is commutative and associative, and it adds degrees. It is the multiplication of the
algebra of open diagrams, it gives the product of formal sums in the completed algebra, and it
extends the product of the diagrams with a leg on every component. The symmetrization map does not
carry it to the connected sum: the symmetrization of two struts is not the circle with two chords
side by side.

The weight system of the cross product with one colour on all legs is multiplicative for the
product. It does not vanish on the theta graph or on the wheel `ω₂` with two spokes, so neither
do the products of these graphs with each other.
-/

namespace Jacobi

namespace FullOpenProductTest

open FullOpenSpace OpenGraph

/-! ### The product of two diagrams -/

/-- The product of the classes of two graphs, on any finite sets of vertices and of legs, is the
class of their disjoint union. -/
theorem mulHom_cls_cls {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (D : Diagram V L) (E : Diagram W M) :
    FullOpenSpace.mulHom ℚ (cls ℚ D) (cls ℚ E) = cls ℚ (D.sum E) :=
  FullOpenSpace.mulHom_cls_cls D E

/-- The product is the only bilinear map that sends two graphs to their disjoint union. -/
theorem eq_mulHom (f : FullOpenSpace ℚ →ₗ[ℚ] FullOpenSpace ℚ →ₗ[ℚ] FullOpenSpace ℚ)
    (hf : ∀ (n a n' b : ℕ) (D : Diagram (Fin n) (Fin a)) (E : Diagram (Fin n') (Fin b)),
      f (FullOpenSpace.of ℚ n a D) (FullOpenSpace.of ℚ n' b E) = cls ℚ (D.sum E)) :
    f = FullOpenSpace.mulHom ℚ :=
  hom_ext fun n a D => hom_ext fun n' b E => by rw [hf, mulHom_of_of]

/-- The product of two struts is the graph made of two struts. -/
theorem mulHom_strut_strut :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 0 2 strut) (FullOpenSpace.of ℚ 0 2 strut) =
      FullOpenSpace.of ℚ 0 4
        (struts (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) (by decide) (by decide)) := by
  rw [mulHom_of_of,
    cls_eq_of (strut.sum strut) (Equiv.sumEmpty (Fin 0) (Fin 0)) finSumFinEquiv]
  congr 1
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, _⟩ | l
  · exact v.elim0
  · fin_cases l <;> rfl

/-- The product of two struts is not zero. -/
theorem mulHom_strut_strut_ne_zero :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 0 2 strut) (FullOpenSpace.of ℚ 0 2 strut) ≠ 0 := by
  intro h
  have h1 := strutCoeff_strut_pow (R := ℚ) 2
  rw [pow_two, mul_def, h, map_zero] at h1
  exact zero_ne_one h1

/-- The product of two struts is not a strut: the product is not a projection. -/
theorem mulHom_strut_strut_ne_strut :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 0 2 strut) (FullOpenSpace.of ℚ 0 2 strut) ≠
      FullOpenSpace.of ℚ 0 2 strut := by
  intro h
  have h1 := strutCoeff_strut_pow (R := ℚ) 2
  rw [pow_two, mul_def, h, strutCoeff_of, if_neg (by omega)] at h1
  exact zero_ne_one h1

/-- The product of the theta graph, which has no leg, and the empty graph is the theta graph, and
it is not zero: the graphs without legs are multiplied as the others. -/
theorem mulHom_theta_empty :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 2 0 theta) (FullOpenSpace.of ℚ 0 0 empty) =
        FullOpenSpace.of ℚ 2 0 theta ∧
      FullOpenSpace.of ℚ 2 0 theta ≠ 0 := by
  refine ⟨(FullOpenSpace.mulHom_comm _ _).trans (mulHom_nil _), fun h => ?_⟩
  have h2 := closedPart_of_theta (R := ℚ)
  rw [h, map_zero] at h2
  exact cls_theta_ne_zero ℚ h2.symm

/-! ### A multiplicative weight system, and products of graphs with trivalent vertices -/

/-- The weight system of the cross product with the colour `0` on every leg. It does not see the
names of the legs, so it is defined on all open diagrams. -/
noncomputable def colourWeight : FullOpenSpace ℚ →ₗ[ℚ] ℚ :=
  liftSpace (fun m => Space.epsilonWeight ℚ fun _ : Fin m => 0) fun m σ x => by
    induction x using Space.induction_on with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
    | hof n D =>
      rw [Space.relabelLegs_of, ← Diagram.cls_fin, ← Diagram.cls_fin, Space.epsilonWeight_cls,
        Space.epsilonWeight_cls, Diagram.stateSum_relabelLegs]
      rfl

theorem colourWeight_of (n m : ℕ) (D : Diagram (Fin n) (Fin m)) :
    colourWeight (FullOpenSpace.of ℚ n m D) = (D.stateSum epsilonInt fun _ => 0 : ℤ) := by
  rw [colourWeight, liftSpace_of, ← Diagram.cls_fin, Space.epsilonWeight_cls]

theorem colourWeight_cls {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (D : Diagram V L) :
    colourWeight (cls ℚ D) = (D.stateSum epsilonInt fun _ => 0 : ℤ) := by
  rw [cls, colourWeight_of, Diagram.stateSum_relabelLegs, Diagram.stateSum_relabel]
  rfl

/-- The weight of a product is the product of the weights: the two graphs share no edge. -/
theorem colourWeight_mulHom (x y : FullOpenSpace ℚ) :
    colourWeight (FullOpenSpace.mulHom ℚ x y) = colourWeight x * colourWeight y := by
  induction x using FullOpenSpace.induction_on with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_mul_assoc]
  | hof n a D =>
    induction y using FullOpenSpace.induction_on with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy', mul_add]
    | hsmul r y hy => simp only [map_smul, hy, mul_smul_comm]
    | hof n' b E =>
      rw [mulHom_of_of, colourWeight_cls, colourWeight_of, colourWeight_of, ← Int.cast_mul,
        ← Diagram.stateSum_sum]
      congr 2
      funext l
      rcases l with l | l <;> rfl

/-- The theta graph with no leg has weight `-6`. -/
theorem colourWeight_theta : colourWeight (FullOpenSpace.of ℚ 2 0 OpenGraph.theta) = -6 := by
  rw [colourWeight_of, OpenGraph.theta, Diagram.stateSum_relabelLegs, stateSum_epsilonInt_theta]
  norm_num

/-- The edge of the wheel with two spokes to which a half-edge belongs: the two spokes, the rim
edge from the vertex `0` to the vertex `1` and the one back. -/
def wheelTwoEdge : HalfEdge (Fin 2) (Fin 2) → Fin 4
  | Sum.inl (v, i) => if i = 0 then ![0, 1] v else if i = 1 then ![2, 3] v else ![3, 2] v
  | Sum.inr l => ![0, 1] l

/-- The wheel `ω₂` with two spokes has weight `-2`. -/
theorem colourWeight_wheelTwo :
    colourWeight (FullOpenSpace.of ℚ 2 2 (wheelGraph 2)) = -2 := by
  rw [colourWeight_of, Diagram.stateSum_eq_sum_comp epsilonInt (wheelGraph 2) _ wheelTwoEdge
    (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  norm_cast

/-- The product of two wheels `ω₂`, a graph with four trivalent vertices and four legs, has
weight `4`. -/
theorem colourWeight_wheelTwo_sq :
    colourWeight (FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 2 2 (wheelGraph 2))
      (FullOpenSpace.of ℚ 2 2 (wheelGraph 2))) = 4 := by
  rw [colourWeight_mulHom, colourWeight_wheelTwo]
  norm_num

/-- The product of two wheels `ω₂` is not zero: the trivalent vertices of both factors are
kept. -/
theorem mulHom_wheelTwo_wheelTwo_ne_zero :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 2 2 (wheelGraph 2))
      (FullOpenSpace.of ℚ 2 2 (wheelGraph 2)) ≠ 0 := fun h => by
  have h1 := colourWeight_wheelTwo_sq
  rw [h, map_zero] at h1
  norm_num at h1

/-- The product of two theta graphs, graphs without legs, is not zero. -/
theorem mulHom_theta_theta_ne_zero :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 2 0 OpenGraph.theta)
      (FullOpenSpace.of ℚ 2 0 OpenGraph.theta) ≠ 0 := fun h => by
  have h1 := colourWeight_mulHom (FullOpenSpace.of ℚ 2 0 OpenGraph.theta)
    (FullOpenSpace.of ℚ 2 0 OpenGraph.theta)
  rw [h, map_zero, colourWeight_theta] at h1
  norm_num at h1

/-! ### The laws -/

/-- The empty graph is a unit on the right, also for the graphs without legs. -/
theorem mulHom_empty_right (x : FullOpenSpace ℚ) :
    FullOpenSpace.mulHom ℚ x (FullOpenSpace.of ℚ 0 0 empty) = x :=
  (FullOpenSpace.mulHom_comm x _).trans (mulHom_nil x)

/-- The empty graph is a unit on the left. -/
theorem mulHom_empty_left (x : FullOpenSpace ℚ) :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 0 0 empty) x = x :=
  mulHom_nil x

/-- The product is commutative. -/
theorem mulHom_comm (x y : FullOpenSpace ℚ) :
    FullOpenSpace.mulHom ℚ x y = FullOpenSpace.mulHom ℚ y x :=
  FullOpenSpace.mulHom_comm x y

/-- The product is associative. -/
theorem mulHom_assoc (x y z : FullOpenSpace ℚ) :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.mulHom ℚ x y) z =
      FullOpenSpace.mulHom ℚ x (FullOpenSpace.mulHom ℚ y z) :=
  FullOpenSpace.mulHom_assoc x y z

/-- The product adds degrees: the product of combinations of graphs with `2 * d` and with
`2 * e` vertices is a combination of graphs with `2 * (d + e)` vertices. -/
theorem mulHom_mem_span {d e : ℕ} {x y : FullOpenSpace ℚ}
    (hx : x ∈ Submodule.span ℚ {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
      n + m = 2 * d ∧ x = FullOpenSpace.of ℚ n m D})
    (hy : y ∈ Submodule.span ℚ {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
      n + m = 2 * e ∧ x = FullOpenSpace.of ℚ n m D}) :
    FullOpenSpace.mulHom ℚ x y ∈ Submodule.span ℚ {x | ∃ (n m : ℕ)
      (D : Diagram (Fin n) (Fin m)), n + m = 2 * (d + e) ∧ x = FullOpenSpace.of ℚ n m D} :=
  SetLike.mul_mem_graded (A := degreePart ℚ) hx hy

/-! ### The algebra -/

/-- The product is the multiplication of the algebra of open diagrams. -/
theorem mul_eq_mulHom (x y : FullOpenSpace ℚ) : x * y = FullOpenSpace.mulHom ℚ x y :=
  rfl

/-- The product extends to the completion for the degree, the algebra `B` of formal sums: the term
of degree `d` of the product of two formal sums is the sum of the products of a term of degree `i`
and a term of degree `j` with `i + j = d`. -/
theorem coeff_completed_mul (x y : Completed ℚ) (d : ℕ) :
    PowerSeries.coeff d ((x * y : Completed ℚ) : PowerSeries (FullOpenSpace ℚ)) =
      ∑ p ∈ Finset.antidiagonal d, FullOpenSpace.mulHom ℚ
        (PowerSeries.coeff p.1 (x : PowerSeries (FullOpenSpace ℚ)))
        (PowerSeries.coeff p.2 (y : PowerSeries (FullOpenSpace ℚ))) := by
  rw [Subalgebra.coe_mul, PowerSeries.coeff_mul]
  rfl

/-- On the diagrams with a leg on every component the product is the product of the algebra of
these diagrams. -/
theorem ofOpen_mul (x y : OpenSpace ℚ) :
    ofOpen ℚ (x * y) = FullOpenSpace.mulHom ℚ (ofOpen ℚ x) (ofOpen ℚ y) :=
  FullOpenSpace.ofOpen_mul x y

/-! ### The product and the symmetrization map -/

/-- The product of two struts, seen from the diagrams with a leg on every component. -/
theorem mulHom_strut_strut_eq_ofOpen :
    FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 0 2 strut) (FullOpenSpace.of ℚ 0 2 strut) =
      ofOpen ℚ (TangleSpace.of ℚ _ SmallDiagram.parallelChords) := by
  rw [mulHom_strut_strut, FullOpenSpace.ofOpen_of,
    cls_eq_of SmallDiagram.parallelChords.graph (Equiv.equivOfIsEmpty Empty (Fin 0))
      (Equiv.refl (Fin 4))]
  congr 1
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, _⟩ | l
  · exact v.elim0
  · rfl

/-- The symmetrization map is not multiplicative: it sends the disjoint union of two struts to
two thirds of two chords side by side, the connected sum of the chords that are the values at
the struts, plus one third of two crossing chords, and not to the first of these diagrams. -/
theorem symmetrization_mulHom_strut_strut_ne :
    FullOpenSpace.symmetrization ℚ (fun _ : Unit => true)
        (FullOpenSpace.mulHom ℚ (FullOpenSpace.of ℚ 0 2 strut) (FullOpenSpace.of ℚ 0 2 strut)) ≠
      SupportSpace.of ℚ (fun _ : Unit => true) SmallDiagram.parallelChords.toSupport := by
  have h2 := SymmetrizationAtSanity.symmetrizationAt_twoStruts
  rw [SymmetrizationAtSanity.twoStruts_eq, SymmetrizationAtSanity.crossedStruts_eq] at h2
  rw [mulHom_strut_strut_eq_ofOpen, FullOpenSpace.symmetrization_ofOpen_circle, h2]
  intro h
  have hp : SupportSpace.ofTangle (closed := fun _ : Unit => true)
      ((2 / 3 : ℚ) • TangleSpace.of ℚ _ SmallDiagram.parallelChords +
        (1 / 3 : ℚ) • TangleSpace.of ℚ _ SmallDiagram.crossedChords) =
      (2 / 3 : ℚ) • SupportSpace.of ℚ _ SmallDiagram.parallelChords.toSupport +
        (1 / 3 : ℚ) • SupportSpace.of ℚ _ SmallDiagram.crossedChords.toSupport := by
    rw [map_add, map_smul, map_smul, SupportSpace.ofTangle_of, SupportSpace.ofTangle_of]
  have h3 := hp.symm.trans h
  refine SupportSpace.of_crossedChords_ne_of_parallelChords ℚ (fun _ : Unit => true) ?_
  linear_combination (norm := module) (3 : ℚ) • h3

end FullOpenProductTest

end Jacobi
