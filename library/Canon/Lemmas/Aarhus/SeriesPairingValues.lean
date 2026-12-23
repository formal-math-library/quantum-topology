/-
Values of the pairing of two series of open diagrams in low degrees.
-/
import Canon.Aarhus.SeriesPairing
import Canon.Jacobi.InnerProduct
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Aarhus.SeriesPairing
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Low degrees of the pairings of wheels and struts

## Main results

* `Aarhus.innerProduct_wheel_two_strut`, `Aarhus.innerProduct_wheel_two_wheel_two`: the wheel with
  two spokes glued to a strut is twice the theta graph, to itself twice the necklace.
* `Aarhus.component_inverse_wheelsPairing`: the first terms of the inverse of `⟨Ω, Ω⟩`.
* `Aarhus.component_one_kernel`, `Aarhus.component_two_seifertWheels`: the first terms of the
  series that the formulas of rational surgeries pair.
-/

noncomputable section

namespace Aarhus

open Jacobi GradedCompletion SmallDiagram

/-- The inner product of two graphs as the sum over the gluings of their legs. -/
theorem innerProduct_cls_cls_eq_sum {V L V' L' : Type*} [Fintype V] [Fintype L] [DecidableEq L]
    [Fintype V'] [Fintype L'] [DecidableEq L'] (C : Diagram V L) (C' : Diagram V' L') :
    FullOpenSpace.innerProduct ℂ (FullOpenSpace.cls ℂ C) (FullOpenSpace.cls ℂ C') =
      ∑ φ : L ≃ L', Space.relabelLegs ℂ (Equiv.equivEmpty _)
        (Space.contract ℂ 0 (pairLegs φ) (pairLegs_pairLegs φ) ((C.sum C').cls ℂ)) := by
  rw [FullOpenSpace.cls, FullOpenSpace.cls, FullOpenSpace.innerProduct, FullOpenSpace.lift_of,
    FullOpenSpace.lift_of, ← Space.relabelLegs_of, ← Space.relabelLegs_of,
    Space.legPairing_relabelLegs]
  change Space.legPairing ℂ (C.cls ℂ) (C'.cls ℂ) = _
  rw [Space.legPairing_apply, Space.union_cls_cls]

/-- The empty graph glued to itself is the empty graph. -/
theorem innerProduct_one_one : FullOpenSpace.innerProduct ℂ (1 : FullOpenSpace ℂ) 1 = 1 := by
  have : IsEmpty (TangleDiagram.empty Unit).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
  have h : (1 : FullOpenSpace ℂ) = FullOpenSpace.cls ℂ (TangleDiagram.empty Unit).graph := by
    rw [← FullOpenSpace.ofOpen_of, ← FullOpenSpace.ofOpen_one, OpenSpace.one_def]
  rw [h, innerProduct_cls_cls_eq_sum, Fintype.sum_eq_single (Equiv.refl _)
    (fun φ h => absurd (Equiv.ext fun x => x.elim) h), Space.contract_cls]
  have h0 : ((TangleDiagram.empty Unit).graph.sum (TangleDiagram.empty Unit).graph).glueLoops
      (pairLegs (Equiv.refl (TangleDiagram.empty Unit).L)) = 0 := by decide
  have hV : IsEmpty ((TangleDiagram.empty Unit).V ⊕ (TangleDiagram.empty Unit).V) :=
    (inferInstance : IsEmpty (Empty ⊕ Empty))
  rw [h0, pow_zero, one_smul, Space.relabelLegs_cls, Space.one_def,
    Diagram.cls_eq_of _ (Equiv.equivOfIsEmpty _ (Fin 0)), Diagram.cls_fin]
  congr 1
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- The empty graph and a strut have no gluing. -/
theorem innerProduct_one_strut :
    FullOpenSpace.innerProduct ℂ 1 (FullOpenSpace.cls ℂ SmallDiagram.strut.graph) = 0 := by
  rw [FullOpenSpace.one_def, ← FullOpenSpace.cls_fin, innerProduct_cls_cls_eq_sum]
  have : IsEmpty (Fin 0 ≃ SmallDiagram.strut.L) :=
    ⟨fun φ => (φ.symm (0 : Fin 2)).elim0⟩
  exact Finset.sum_of_isEmpty _

/-- The two bijections between two sets of two legs. -/
def twoLegs (b : Bool) : Fin 2 ≃ Fin 2 :=
  if b then Equiv.swap 0 1 else Equiv.refl (Fin 2)

theorem twoLegs_bijective : Function.Bijective twoLegs := by
  constructor <;> decide

/-- A sum over the bijections between two sets of two legs has two terms. -/
theorem sum_twoLegs {M : Type*} [AddCommMonoid M] (f : (Fin 2 ≃ Fin 2) → M) :
    ∑ φ, f φ = f (twoLegs true) + f (twoLegs false) :=
  (Fintype.sum_equiv (Equiv.ofBijective twoLegs twoLegs_bijective) (fun b => f (twoLegs b)) f
    fun _ => rfl).symm.trans (Fintype.sum_bool _)

/-- The two ways of gluing the two spokes of the wheel with two spokes to the ends of a
strut. -/
def wheelStrut (b : Bool) : (wheelDiagram 2).L ≃ strut.L := twoLegs b

/-- The two ways of gluing the ends of a strut to the ends of a strut. -/
def strutStrut (b : Bool) : strut.L ≃ strut.L := twoLegs b

/-- The vertices of the wheel with two spokes and of a strut together: the two vertices of the
wheel. -/
def wheelStrutVertices : (wheelDiagram 2).V ⊕ strut.V ≃ Fin 2 := Equiv.sumEmpty (Fin 2) Empty

/-- Gluing the two spokes of the wheel with two spokes to the ends of a strut closes no
circle. -/
theorem glueLoops_wheel_strut (b : Bool) :
    ((wheelDiagram 2).graph.sum strut.graph).glueLoops (pairLegs (wheelStrut b)) = 0 := by
  revert b
  decide

/-- Gluing the two spokes of the wheel with two spokes to the ends of a strut, in either way,
gives the theta graph. -/
theorem glue_wheel_strut (b : Bool) :
    ((((wheelDiagram 2).graph.sum strut.graph).glue (pairLegs (wheelStrut b))
      (Diagram.glueValid_of_involutive _ (pairLegs_pairLegs _))).relabelLegs
        (Equiv.equivEmpty _)).relabel wheelStrutVertices = Diagram.theta := by
  apply Diagram.ext
  revert b
  decide

/-- The pairing of the wheel with two spokes and a strut. -/
theorem innerProduct_wheel_two_strut :
    FullOpenSpace.innerProduct ℂ (FullOpenSpace.wheel ℂ 2)
        (FullOpenSpace.cls ℂ SmallDiagram.strut.graph) =
      (2 : ℂ) • Diagram.theta.cls ℂ := by
  rw [show FullOpenSpace.wheel ℂ 2 = FullOpenSpace.cls ℂ (wheelDiagram 2).graph from
    (FullOpenSpace.cls_fin 2 2 (wheelGraph 2)).symm, innerProduct_cls_cls_eq_sum]
  have key : ∀ b, Space.relabelLegs ℂ (Equiv.equivEmpty _)
      (Space.contract ℂ 0 (pairLegs (wheelStrut b)) (pairLegs_pairLegs _)
        (((wheelDiagram 2).graph.sum strut.graph).cls ℂ)) = Diagram.theta.cls ℂ := by
    intro b
    rw [Space.contract_cls, glueLoops_wheel_strut, pow_zero, one_smul, Space.relabelLegs_cls,
      ← glue_wheel_strut b, Diagram.cls_relabel]
  refine (sum_twoLegs _).trans ?_
  rw [show twoLegs true = wheelStrut true from rfl, show twoLegs false = wheelStrut false from rfl,
    key, key, two_smul]

/-- The two ways of gluing the spokes of two wheels with two spokes. -/
def wheelWheel (b : Bool) : (wheelDiagram 2).L ≃ (wheelDiagram 2).L := twoLegs b

/-- The four vertices of two graphs with two vertices each, numbered from `0` to `3`: the
vertices of the first graph are `0` and `1`; those of the second are `3` and `2`, or `2` and
`3` when `b` holds. -/
def fourVertices (b : Bool) : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim (fun i => if i = 0 then 0 else 1)
    (fun i => if b then (if i = 0 then 2 else 3) else (if i = 0 then 3 else 2))
  invFun j := if j = 0 then Sum.inl 0 else if j = 1 then Sum.inl 1
    else if j = 2 then (if b then Sum.inr 0 else Sum.inr 1)
    else (if b then Sum.inr 1 else Sum.inr 0)
  left_inv := by revert b; decide
  right_inv := by revert b; decide

/-- The vertices of two wheels with two spokes as the vertices of the necklace graph, for each
way of gluing the spokes: the vertices of the first wheel are `0` and `1`, and the vertex of the
second wheel glued to `0` is `3`. -/
def wheelWheelVertices (b : Bool) : (wheelDiagram 2).V ⊕ (wheelDiagram 2).V ≃ Fin 4 :=
  fourVertices b

/-- Gluing the spokes of two wheels with two spokes closes no circle. -/
theorem glueLoops_wheel_wheel (b : Bool) :
    ((wheelDiagram 2).graph.sum (wheelDiagram 2).graph).glueLoops (pairLegs (wheelWheel b)) =
      0 := by
  revert b
  decide

/-- Gluing the spokes of two wheels with two spokes, in either way, gives the necklace graph:
two double edges joined in a ring. -/
theorem glue_wheel_wheel (b : Bool) :
    ((((wheelDiagram 2).graph.sum (wheelDiagram 2).graph).glue (pairLegs (wheelWheel b))
      (Diagram.glueValid_of_involutive _ (pairLegs_pairLegs _))).relabelLegs
        (Equiv.equivEmpty _)).relabel (wheelWheelVertices b) = Diagram.necklace := by
  apply Diagram.ext
  revert b
  decide

/-- The pairing of the wheel with two spokes with itself. -/
theorem innerProduct_wheel_two_wheel_two :
    FullOpenSpace.innerProduct ℂ (FullOpenSpace.wheel ℂ 2) (FullOpenSpace.wheel ℂ 2) =
      (2 : ℂ) • Diagram.necklace.cls ℂ := by
  rw [show FullOpenSpace.wheel ℂ 2 = FullOpenSpace.cls ℂ (wheelDiagram 2).graph from
    (FullOpenSpace.cls_fin 2 2 (wheelGraph 2)).symm, innerProduct_cls_cls_eq_sum]
  have key : ∀ b, Space.relabelLegs ℂ (Equiv.equivEmpty _)
      (Space.contract ℂ 0 (pairLegs (wheelWheel b)) (pairLegs_pairLegs _)
        (((wheelDiagram 2).graph.sum (wheelDiagram 2).graph).cls ℂ)) = Diagram.necklace.cls ℂ := by
    intro b
    rw [Space.contract_cls, glueLoops_wheel_wheel, pow_zero, one_smul, Space.relabelLegs_cls,
      ← glue_wheel_wheel b, Diagram.cls_relabel]
  refine (sum_twoLegs _).trans ?_
  rw [show twoLegs true = wheelWheel true from rfl, show twoLegs false = wheelWheel false from rfl,
    key, key, two_smul]

/-- The necklace has four vertices. -/
theorem necklace_mem_trivalentPart :
    Diagram.necklace.cls ℂ ∈ Space.trivalentPart ℂ Empty (2 * 2) := by
  simpa using Space.cls_mem_trivalentPart ℂ Diagram.necklace

/-- The wheel with two spokes is not zero, as it glues with itself to a non-zero multiple of
the necklace. -/
theorem wheel_two_ne_zero {c : ℂ} (hc : c ≠ 0) : c • FullOpenSpace.wheel ℂ 2 ≠ 0 := by
  intro h
  have h3 := congrArg (FullOpenSpace.innerProduct ℂ (FullOpenSpace.wheel ℂ 2)) h
  rw [map_zero, map_smul, innerProduct_wheel_two_wheel_two, smul_smul, smul_eq_zero] at h3
  exact h3.elim (mul_ne_zero hc two_ne_zero) (cls_necklace_ne_zero ℂ)

/-- The term of degree one of the second series of the surgery pairing. -/
theorem component_one_kernel (p : ℕ) (c : ℂ) :
    component (FullOpenSpace.degreePart ℂ) 1
        (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential c) =
      c • FullOpenSpace.cls ℂ SmallDiagram.strut.graph := by
  have h1 : ∀ X Y : FullOpenSpace.Completed ℂ,
      component (FullOpenSpace.degreePart ℂ) 1 (X * Y) =
        component (FullOpenSpace.degreePart ℂ) 0 X * component (FullOpenSpace.degreePart ℂ) 1 Y +
        component (FullOpenSpace.degreePart ℂ) 1 X *
          component (FullOpenSpace.degreePart ℂ) 0 Y := fun X Y => by
    rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
  rw [h1, h1, component_one_exp, component_zero_mul, component_zero_exp, component_scaledWheels,
    component_scaledWheels, FullOpenSpace.component_one_wheels,
    FullOpenSpace.component_zero_wheels, map_neg, FullOpenSpace.component_wheelSeries,
    modifiedBernoulli_one, strutExponential, component_zero_exp, component_one_exp,
    component_ofHomogeneous_self]
  simp

/-- The series of wheels of a Seifert fibred space have as many legs as vertices. -/
theorem component_seifertWheels_mem {n : ℕ} (c : ℂ) (p : Fin n → ℕ) (d : ℕ) :
    component (FullOpenSpace.degreePart ℂ) d
      (GradedCompletion.exp (c • FullOpenSpace.wheelSeries ℂ) * ∏ i, scaledWheels (p i)) ∈
        FullOpenSpace.wheelsPart ℂ d := by
  have hm : ∀ X Y : FullOpenSpace.Completed ℂ,
      (∀ d, component _ d X ∈ FullOpenSpace.wheelsPart ℂ d) →
      (∀ d, component _ d Y ∈ FullOpenSpace.wheelsPart ℂ d) →
      ∀ d, component _ d (X * Y) ∈ FullOpenSpace.wheelsPart ℂ d := fun X Y hX hY d => by
    rw [component_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
    exact SetLike.GradedMul.mul_mem (hX q.1) (hY q.2)
  refine hm _ _ (fun e => component_exp_mem _ (fun m => ?_) e) (fun e => ?_) d
  · rw [map_smul, FullOpenSpace.component_wheelSeries]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (FullOpenSpace.wheel_mem_wheelsPart ℂ m))
  · revert e
    refine Finset.prod_induction _
      (fun X => ∀ d, component _ d X ∈ FullOpenSpace.wheelsPart ℂ d) hm (fun d => ?_)
      fun i _ d => ?_
    · rw [component_one]
      split_ifs with h
      · subst h
        exact SetLike.GradedOne.one_mem
      · exact Submodule.zero_mem _
    · rw [component_scaledWheels]
      exact Submodule.smul_mem _ _ (FullOpenSpace.component_wheels_mem ℂ d)

/-- The terms of degree one and two of the series of wheels of a Seifert fibred space. -/
theorem component_two_seifertWheels {n : ℕ} (c : ℂ) (p : Fin n → ℕ) :
    component (FullOpenSpace.degreePart ℂ) 1
        (GradedCompletion.exp (c • FullOpenSpace.wheelSeries ℂ) * ∏ i, scaledWheels (p i)) = 0 ∧
      component (FullOpenSpace.degreePart ℂ) 2
        (GradedCompletion.exp (c • FullOpenSpace.wheelSeries ℂ) * ∏ i, scaledWheels (p i)) =
      ((c + ∑ i, (p i : ℂ)⁻¹ ^ 2) / 48) • FullOpenSpace.wheel ℂ 2 := by
  have hm : ∀ (X Y : FullOpenSpace.Completed ℂ) (a b : ℂ),
      component _ 0 X = 1 → component _ 1 X = 0 →
      component _ 2 X = a • FullOpenSpace.wheel ℂ 2 →
      component _ 0 Y = 1 → component _ 1 Y = 0 →
      component _ 2 Y = b • FullOpenSpace.wheel ℂ 2 →
      component _ 0 (X * Y) = 1 ∧ component _ 1 (X * Y) = 0 ∧
        component _ 2 (X * Y) = (a + b) • FullOpenSpace.wheel ℂ 2 := by
    intro X Y a b x0 x1 x2 y0 y1 y2
    refine ⟨by rw [component_zero_mul, x0, y0, one_mul], ?_, ?_⟩
    · rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, x0, y1, one_mul, x1, zero_mul, zero_add]
    · rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, x0, y2, x1, y1, x2, y0, zero_mul,
        zero_add, one_mul, mul_one, add_smul, add_comm]
  have hprod : ∀ s : Finset (Fin n),
      component _ 0 (∏ i ∈ s, scaledWheels (p i)) = 1 ∧
      component _ 1 (∏ i ∈ s, scaledWheels (p i)) = 0 ∧
        component _ 2 (∏ i ∈ s, scaledWheels (p i)) =
          ((∑ i ∈ s, (p i : ℂ)⁻¹ ^ 2) / 48) • FullOpenSpace.wheel ℂ 2 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, add_div]
      refine hm _ _ _ _ ?_ ?_ ?_ ih.1 ih.2.1 ih.2.2
      · rw [component_scaledWheels, pow_zero, one_smul, FullOpenSpace.component_zero_wheels]
      · rw [component_scaledWheels, FullOpenSpace.component_one_wheels, smul_zero]
      · rw [component_scaledWheels, FullOpenSpace.component_two_wheels, smul_smul]
        congr 1
        ring
  have h0 : component (FullOpenSpace.degreePart ℂ) 0 (c • FullOpenSpace.wheelSeries ℂ) = 0 := by
    rw [map_smul, FullOpenSpace.component_wheelSeries, modifiedBernoulli_zero, map_zero,
      zero_smul, smul_zero]
  have h1 : component (FullOpenSpace.degreePart ℂ) 1 (c • FullOpenSpace.wheelSeries ℂ) = 0 := by
    rw [map_smul, FullOpenSpace.component_wheelSeries, modifiedBernoulli_one, map_zero,
      zero_smul, smul_zero]
  obtain ⟨g0, g1, g2⟩ := hprod Finset.univ
  rw [add_div]
  exact (hm _ _ _ _ (component_zero_exp _) (by rw [component_one_exp, h1]) (by
    rw [component_two_exp h0, h1, zero_mul, smul_zero, add_zero, map_smul,
      FullOpenSpace.component_wheelSeries, modifiedBernoulli_two, smul_smul]
    congr 1
    simp
    ring) g0 g1 g2).2

/-- The pairing of `Ω` with itself and its inverse: the terms of degree `0`, `1` and `2` of
the inverse are `1`, `0` and `-1/1152` times the necklace. -/
theorem component_inverse_wheelsPairing :
    component (Space.degreePart ℂ) 0
        (Ring.inverse (seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ))) = 1 ∧
      component (Space.degreePart ℂ) 1
        (Ring.inverse (seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ))) = 0 ∧
      component (Space.degreePart ℂ) 2
        (Ring.inverse (seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ))) =
          (-1 / 1152 : ℂ) • Diagram.necklace.cls ℂ := by
  obtain ⟨P, hP⟩ : ∃ P, P = seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ) :=
    ⟨_, rfl⟩
  have hW := fun d => wheelsPart_le_leggyPart d (FullOpenSpace.component_wheels_mem ℂ d)
  have h11 : Space.vertexProj ℂ Empty (2 * 0) (FullOpenSpace.innerProduct ℂ 1 1) = 1 := by
    rw [innerProduct_one_one]
    exact Space.vertexProj_of_mem ℂ 0 (Space.one_mem_trivalentPart ℂ)
  have hP0 : component (Space.degreePart ℂ) 0 P = 1 := by
    rw [hP, component_seriesPairing (FullOpenSpace.component_wheels_mem ℂ) hW,
      show 2 * 0 + 1 = 1 from rfl, Finset.sum_range_one, FullOpenSpace.component_zero_wheels,
      h11]
  have hP1 : component (Space.degreePart ℂ) 1 P = 0 := by
    rw [hP, component_seriesPairing (FullOpenSpace.component_wheels_mem ℂ) hW,
      Finset.sum_eq_zero]
    intro i _
    rw [FullOpenSpace.component_one_wheels, map_zero, map_zero]
  have hI : Ring.inverse P * P = 1 :=
    Ring.inverse_mul_cancel P (GradedCompletion.isUnit_of_component_zero_eq_one _ hP0)
  have hI0 : component (Space.degreePart ℂ) 0 (Ring.inverse P) = 1 := by
    have h := congrArg (component (Space.degreePart ℂ) 0) hI
    rwa [component_zero_mul, hP0, mul_one, component_zero_one] at h
  have hI1 : component (Space.degreePart ℂ) 1 (Ring.inverse P) = 0 := by
    have h := congrArg (component (Space.degreePart ℂ) 1) hI
    rwa [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, hP1, mul_zero, zero_add, hP0, mul_one, component_one,
      if_neg one_ne_zero] at h
  have hP2 : component (Space.degreePart ℂ) 2 P = (1 / 1152 : ℂ) • Diagram.necklace.cls ℂ := by
    rw [hP, component_seriesPairing (FullOpenSpace.component_wheels_mem ℂ) hW,
      Finset.sum_eq_single 2 (fun i _ hi => by
        rw [(innerProduct_wheelsPart (FullOpenSpace.component_wheels_mem ℂ i)
          (FullOpenSpace.component_wheels_mem ℂ 2)).1 hi, map_zero]) (by simp)]
    rw [FullOpenSpace.component_two_wheels]
    simp only [map_smul, LinearMap.smul_apply, innerProduct_wheel_two_wheel_two, smul_smul,
      Space.vertexProj_of_mem ℂ (2 * 2) necklace_mem_trivalentPart]
    congr 1
    norm_num
  refine ⟨by rw [← hP]; exact hI0, by rw [← hP]; exact hI1, ?_⟩
  have h := congrArg (component (Space.degreePart ℂ) 2) hI
  rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, component_one, if_neg two_ne_zero] at h
  simp only [zero_add, Nat.reduceAdd, hI0, hI1, hP0, hP1, hP2, one_mul, mul_one, zero_mul] at h
  rw [← hP, eq_neg_of_add_eq_zero_right h, ← neg_smul]
  congr 1
  norm_num

end Aarhus

end
