/-
Tests for the pairing of wheels of a lens space and for the exponential of the theta graph.
-/
import Canon.Aarhus.LensPairing
import Canon.Lemmas.Aarhus.LensPairing
import Canon.Jacobi.InnerProduct.Sanity
import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.StateSumValues
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tests for the pairing of wheels of a lens space

* For `p = 1`, the three-sphere, the pairing is `1`; it begins with `1` and has no term of
  degree one for every `p`.
* The wheel with two spokes has the coefficient `1/48` and pairs with itself to twice the
  necklace graph, so the term of degree two is `(1/p² - 1) / 1152` times the necklace: it is
  `-1/1536` times it for `p = 2`, and the pairings for `p = 1, 2, 3` differ.
* `exp (c θ)` has the terms `c ^ d / d! · θ ^ d`; it is `1` for `c = 0`, additive in `c`, and its
  term of degree one is `c / 2` times the strut glued to the wheel with two spokes. For the
  weight system of the cross product its terms of degree one and two have the weights `-6 c` and
  `18 c²`.
-/

namespace Aarhus.LensPairingSanity

open Jacobi Jacobi.InnerProductSanity GradedCompletion SmallDiagram

noncomputable section

theorem component_wheelSeries_zero :
    component (FullOpenSpace.degreePart ℂ) 0 (FullOpenSpace.wheelSeries ℂ) = 0 := by
  rw [FullOpenSpace.component_wheelSeries, modifiedBernoulli_zero, map_zero, zero_smul]

theorem component_neg_wheelSeries_zero :
    component (FullOpenSpace.degreePart ℂ) 0 (-FullOpenSpace.wheelSeries ℂ) = 0 := by
  rw [map_neg, component_wheelSeries_zero, neg_zero]

theorem innerProduct_one_one :
    FullOpenSpace.innerProduct ℂ (1 : FullOpenSpace ℂ) 1 = 1 := by
  have : IsEmpty (TangleDiagram.empty Unit).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
  have h : (1 : FullOpenSpace ℂ) = FullOpenSpace.cls ℂ (TangleDiagram.empty Unit).graph := by
    rw [FullOpenSpace.one_def, ← FullOpenSpace.cls_fin,
      FullOpenSpace.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0)) (Equiv.equivOfIsEmpty _ (Fin 0)),
      FullOpenSpace.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0)) (Equiv.equivOfIsEmpty _ (Fin 0))]
    congr 1
    exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim0]
  rw [h, innerProduct_empty_empty]

theorem component_exp_neg_mul (p : ℕ) :
    component (FullOpenSpace.degreePart ℂ) 0
        (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p) = 1 ∧
      component (FullOpenSpace.degreePart ℂ) 2
        (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p) =
        (((p : ℂ)⁻¹ ^ 2 - 1) / 48) • FullOpenSpace.wheel ℂ 2 := by
  have h1 : component (FullOpenSpace.degreePart ℂ) 1 (-FullOpenSpace.wheelSeries ℂ) = 0 := by
    rw [map_neg, FullOpenSpace.component_wheelSeries, modifiedBernoulli_one, map_zero, zero_smul,
      neg_zero]
  constructor
  · rw [component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, component_zero_exp,
      component_scaledWheels, FullOpenSpace.component_zero_wheels, pow_zero, one_smul, one_mul]
  · rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [zero_add, Nat.reduceAdd]
    rw [component_zero_exp, component_one_exp, h1, component_two_exp component_neg_wheelSeries_zero,
      h1, component_scaledWheels, component_scaledWheels, component_scaledWheels,
      FullOpenSpace.component_two_wheels, FullOpenSpace.component_zero_wheels, map_neg,
      FullOpenSpace.component_wheelSeries, modifiedBernoulli_two]
    simp only [one_mul, zero_mul, smul_zero, add_zero, zero_add, pow_zero, one_smul, mul_one]
    rw [smul_smul, ← neg_smul, ← add_smul]
    congr 1
    push_cast [map_div₀, map_one, map_ofNat]
    ring

/-- The wheel with two spokes paired with itself gives twice the necklace graph. -/
theorem innerProduct_wheel_two :
    FullOpenSpace.innerProduct ℂ (FullOpenSpace.wheel ℂ 2) (FullOpenSpace.wheel ℂ 2) =
      (2 : ℂ) • Diagram.necklace.cls ℂ := by
  rw [show FullOpenSpace.wheel ℂ 2 = FullOpenSpace.cls ℂ (wheelDiagram 2).graph from
    (FullOpenSpace.cls_fin 2 2 (wheelGraph 2)).symm]
  have key : ∀ b, Space.relabelLegs ℂ (Equiv.equivEmpty _)
      (Space.contract ℂ 0 (pairLegs (wheelWheel b)) (pairLegs_pairLegs _)
        (((wheelDiagram 2).graph.sum (wheelDiagram 2).graph).cls ℂ)) = Diagram.necklace.cls ℂ := by
    intro b
    rw [Space.contract_cls, glueLoops_wheel_wheel, pow_zero, one_smul, Space.relabelLegs_cls,
      ← glue_wheel_wheel b, Diagram.cls_relabel]
  rw [innerProduct_cls_cls]
  refine (sum_twoLegs _).trans ?_
  rw [show twoLegs true = wheelWheel true from rfl, show twoLegs false = wheelWheel false from rfl,
    key, key, two_smul]

/-- Example. For `p = 1`, the three-sphere, the pairing is `1`. -/
theorem lensPairing_one : lensPairing 1 = 1 := by
  refine GradedCompletion.ext fun n => ?_
  have hw : scaledWheels 1 = FullOpenSpace.wheels ℂ :=
    GradedCompletion.ext fun d => by rw [component_scaledWheels]; simp
  have he : GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels 1 = 1 := by
    rw [hw, FullOpenSpace.wheels,
      ← exp_add component_neg_wheelSeries_zero component_wheelSeries_zero (Commute.all _ _),
      neg_add_cancel, exp_zero]
  rw [component_lensPairing, he, component_one, component_one]
  rcases n with - | n
  · rw [if_pos rfl, if_pos rfl, FullOpenSpace.component_zero_wheels, innerProduct_one_one]
    exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)
  · simp

/-- Property. The pairing begins with `1` and has no term of degree one. -/
theorem component_zero_one (p : ℕ) :
    component (Space.degreePart ℂ) 0 (lensPairing p) = 1 ∧
      component (Space.degreePart ℂ) 1 (lensPairing p) = 0 := by
  constructor
  · rw [component_lensPairing, (component_exp_neg_mul p).1, FullOpenSpace.component_zero_wheels,
      innerProduct_one_one]
    exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)
  · rw [component_lensPairing, FullOpenSpace.component_one_wheels]
    simp

theorem necklace_mem : Diagram.necklace.cls ℂ ∈ Space.trivalentPart ℂ Empty (2 * 2) := by
  simpa using Space.cls_mem_trivalentPart ℂ Diagram.necklace

/-- Value. The term of degree two is `(1/p² - 1) / 1152` times the necklace graph. -/
theorem component_two (p : ℕ) :
    component (Space.degreePart ℂ) 2 (lensPairing p) =
      ((1 / (p : ℂ) ^ 2 - 1) / 1152) • Diagram.necklace.cls ℂ := by
  rw [component_lensPairing, (component_exp_neg_mul p).2, FullOpenSpace.component_two_wheels,
    map_smul, map_smul]
  simp only [LinearMap.smul_apply, map_smul, innerProduct_wheel_two]
  simp only [smul_smul, map_smul, Space.vertexProj_of_mem ℂ (2 * 2) necklace_mem]
  congr 1
  ring

/-- Value. For `p = 2` the term of degree two is `-1/1536` times the necklace graph. -/
theorem component_two_two :
    component (Space.degreePart ℂ) 2 (lensPairing 2) =
      (-1 / 1536 : ℂ) • Diagram.necklace.cls ℂ := by
  rw [component_two]
  norm_num

/-- Non-example. The pairings for `p = 1, 2, 3` differ. -/
theorem lensPairing_ne : lensPairing 2 ≠ 1 ∧ lensPairing 2 ≠ lensPairing 3 := by
  have h : ∀ a b : ℂ, a • Diagram.necklace.cls ℂ = b • Diagram.necklace.cls ℂ → a = b :=
    fun a b e => smul_left_injective ℂ (cls_necklace_ne_zero ℂ) e
  constructor <;> intro e
  · have e2 := congrArg (component (Space.degreePart ℂ) 2) e
    rw [component_two_two, component_one, if_neg (by norm_num)] at e2
    exact absurd (h _ 0 (e2.trans (zero_smul ℂ _).symm)) (by norm_num)
  · have e2 := congrArg (component (Space.degreePart ℂ) 2) e
    rw [component_two, component_two] at e2
    exact absurd (h _ _ e2) (by norm_num)

/-- Value. The term of degree `d` of `exp (c θ)` is `c ^ d / d! · θ ^ d`. -/
theorem component_thetaExp (c : ℂ) (d : ℕ) :
    component (Space.degreePart ℂ) d (thetaExp c) =
      (c ^ d / (d.factorial : ℂ)) • Diagram.theta.cls ℂ ^ d := by
  rw [thetaExp, component_exp_ofHomogeneous_one, smul_pow, smul_smul, map_inv₀, map_natCast,
    inv_mul_eq_div]

/-- Property. `exp (0 θ)` is `1`, and `exp (a θ) · exp (b θ) = exp ((a + b) θ)`. -/
theorem thetaExp_zero_add (a b : ℂ) :
    thetaExp 0 = 1 ∧ thetaExp (a + b) = thetaExp a * thetaExp b := by
  constructor
  · refine GradedCompletion.ext fun d => ?_
    rw [component_thetaExp, component_one]
    rcases d with - | d <;> simp
  · have h0 : ∀ x : Space.degreePart ℂ 1,
        component (Space.degreePart ℂ) 0 (ofHomogeneous _ 1 x) = 0 := fun x => by
      rw [component_ofHomogeneous, if_neg (by norm_num)]
    rw [thetaExp, thetaExp, thetaExp, ← exp_add (h0 _) (h0 _) (Commute.all _ _)]
    congr 1
    refine GradedCompletion.ext fun d => ?_
    rw [map_add, component_ofHomogeneous, component_ofHomogeneous, component_ofHomogeneous]
    split_ifs with hd
    · exact add_smul a b _
    · rw [add_zero]

/-- Non-example. `exp (c θ)` is not `1` unless `c = 0`. -/
theorem thetaExp_ne_one {c : ℂ} (hc : c ≠ 0) : thetaExp c ≠ 1 := fun e => by
  have e1 := congrArg (component (Space.degreePart ℂ) 1) e
  rw [component_thetaExp, component_one, if_neg one_ne_zero] at e1
  rw [pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one, smul_eq_zero] at e1
  exact e1.elim hc (cls_theta_ne_zero ℂ)

/-- Convention. The term of degree one of `exp (c θ)` is `c / 2` times the wheel with two spokes
glued to a strut. -/
theorem thetaExp_one_wheel_strut (c : ℂ) :
    component (Space.degreePart ℂ) 1 (thetaExp c) =
      (c / 2) • FullOpenSpace.innerProduct ℂ (FullOpenSpace.cls ℂ (wheelDiagram 2).graph)
        (FullOpenSpace.cls ℂ strut.graph) := by
  rw [innerProduct_cls_cls, sum_contract_wheel_strut, component_thetaExp, smul_smul, pow_one,
    pow_one, Nat.factorial_one, Nat.cast_one, div_one, div_mul_cancel₀ c (two_ne_zero' ℂ)]

/-- Orientation and scale. For the weight system of the cross product the planar theta graph has
the value `-6`, so the term of degree one of `exp (c θ)` has the weight `-6 c`. -/
theorem epsilonWeight_component_one_thetaExp (c : ℂ) :
    Space.epsilonWeight ℂ Empty.elim (component (Space.degreePart ℂ) 1 (thetaExp c)) = -6 * c := by
  rw [component_thetaExp, pow_one, pow_one, map_smul, Space.epsilonWeight_cls,
    stateSum_epsilonInt_theta]
  norm_num [mul_comm]

/-- Value. The term of degree two is half the square for the disjoint union, two theta graphs
side by side, of weight `36`: it has the weight `18 c²`. -/
theorem epsilonWeight_component_two_thetaExp (c : ℂ) :
    Space.epsilonWeight ℂ Empty.elim (component (Space.degreePart ℂ) 2 (thetaExp c)) =
      18 * c ^ 2 := by
  rw [component_thetaExp, pow_two (Diagram.theta.cls ℂ), Space.cls_mul_cls, map_smul,
    Space.epsilonWeight_cls, Diagram.closedSum, Diagram.stateSum_relabelLegs,
    stateSum_epsilonInt_theta_sum_theta, Nat.factorial_two]
  norm_num
  ring

end

end Aarhus.LensPairingSanity
