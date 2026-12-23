import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.FullOpenSpace
import Canon.Topology.Knot.Kontsevich.Basic

/-!
# The theta graph with two legs on one edge

The structure constants of the cross product, with the same unit vector at every leg, give a linear
functional on all open Jacobi diagrams. It does not vanish on the theta graph with two legs on one
edge. So the label `t` on one edge of the theta graph changes its series of open diagrams.

## Main definitions

* `ComplementaryLemmas.ThetaLegs.legWeight`: the linear functional.
* `ComplementaryLemmas.ThetaLegs.theta`: the theta graph with a power series on every edge.

## Main results

* `ComplementaryLemmas.ThetaLegs.cls_ne_zero`: the theta graph with two legs on one edge is not zero.
* `ComplementaryLemmas.ThetaLegs.fullExpand_ne`: the series of the theta graph with `t` on one edge is not
  that of the theta graph with all labels `1`.
-/

noncomputable section

namespace ComplementaryLemmas.ThetaLegs

open Jacobi Jacobi.Diagram PowerSeries

/-- The state sum of the cross product with the first unit vector at every leg, as a linear
functional on all open Jacobi diagrams. -/
def legWeight : FullOpenSpace ℚ →ₗ[ℚ] ℚ :=
  FullOpenSpace.liftSpace (fun m => Space.epsilonWeight ℚ fun _ : Fin m => 0) fun m σ x => by
    induction x using Space.induction_on with
    | h0 => simp
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
    | hof n D =>
      rw [Space.relabelLegs_of, ← cls_fin, ← cls_fin, Space.epsilonWeight_cls,
        Space.epsilonWeight_cls, stateSum_relabelLegs]
      rfl

/-- The functional on the class of a graph is the state sum of the graph. -/
theorem legWeight_cls {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (D : Diagram V L) :
    legWeight (FullOpenSpace.cls ℚ D) = (D.stateSum epsilonInt fun _ => 0 : ℤ) := by
  rw [FullOpenSpace.cls, legWeight, FullOpenSpace.liftSpace_of, ← cls_fin, Space.epsilonWeight_cls,
    stateSum_relabelLegs, ← stateSum_relabel epsilonInt D (Fintype.equivFin V)]
  rfl

/-- The theta graph with a power series on every edge: the edge `k` runs from the half-edge `k` of
the vertex `0` to the half-edge `k` of the vertex `1`. -/
abbrev theta (f : Fin 3 → PowerSeries ℚ) : MarkedOpenDiagram ℚ where
  V := Fin 2
  E := Fin 3
  glue := Sum.elim (fun x => .inr (x.2, x.1)) fun y => .inl (y.2, y.1)
  glue_glue := by decide
  glue_slot := by decide
  glue_end := by decide
  series := f

/-- The edge of the theta graph with two legs on the edge `0` to which a half-edge belongs: `0` and
`1` are the legs, `2`, `3`, `4` the pieces of the edge `0`, and `5`, `6` the other edges. -/
def edge : HalfEdge (Fin 2 ⊕ Σ e : Fin 3, Fin (![2, 0, 0] e)) (Σ e : Fin 3, Fin (![2, 0, 0] e)) →
    Fin 7
  | .inr l => if l.2.1 = 0 then 0 else 1
  | .inl (.inl v, j) => ![![2, 5, 6], ![4, 5, 6]] v j
  | .inl (.inr p, j) => if p.2.1 = 0 then ![0, 3, 2] j else ![1, 4, 3] j

theorem edge_surjective : Function.Surjective edge := by decide

set_option synthInstance.maxSize 1024 in
/-- Two half-edges lie on the same edge exactly when they are equal or partners. -/
theorem edge_eq_iff : ∀ x y, edge x = edge y ↔
    y = x ∨ y = MarkedOpenDiagram.attachFun (Sum.elim (fun x => Sum.inr (x.2, x.1))
      (fun y => Sum.inl (y.2, y.1)) : (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2) →
        (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2)) ![2, 0, 0] x := by
  decide

theorem stateSum_theta (f : Fin 3 → PowerSeries ℚ) :
    ((theta f).attachGraph ![2, 0, 0]).stateSum epsilonInt (fun _ => 0) = -4 := by
  rw [stateSum_eq_sum_comp epsilonInt _ _ edge edge_surjective edge_eq_iff]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  decide

/-- The theta graph with two legs on one edge is not zero among all open diagrams. -/
theorem cls_ne_zero (f : Fin 3 → PowerSeries ℚ) :
    FullOpenSpace.cls ℚ ((theta f).attachGraph ![2, 0, 0]) ≠ 0 := fun h => by
  have h1 := legWeight_cls ((theta f).attachGraph ![2, 0, 0])
  rw [stateSum_theta, h, map_zero] at h1
  norm_num at h1

/-- If one edge carries a series and the others carry `1`, the open diagrams of degree `3` are a
multiple of the theta graph with two legs on this edge. -/
theorem coeff_three_fullExpand (f : PowerSeries ℚ) :
    coeff 3 (fullExpand (theta ![f, 1, 1])).1 =
      coeff 2 f • FullOpenSpace.cls ℚ ((theta ![f, 1, 1]).attachGraph ![2, 0, 0]) := by
  rw [fullExpand, coeff_mk, Finset.sum_eq_single ![2, 0, 0]]
  · simp [Fin.prod_univ_three]
  · intro n hn hne
    have h2 : 2 + 2 * (n 0 + n 1 + n 2) = 2 * 3 := by
      simpa [Fin.sum_univ_three] using (Finset.mem_filter.1 hn).2
    rw [Fin.prod_univ_three]
    by_cases h : n 1 = 0 ∧ n 2 = 0
    · refine absurd (funext fun e => ?_) hne
      fin_cases e
      · change n 0 = 2
        omega
      · exact h.1
      · exact h.2
    · rcases not_and_or.1 h with h | h <;> simp [coeff_one, h]
  · refine fun h => absurd (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun e => ?_, ?_⟩) h
    · fin_cases e <;> simp
    · simp [Fin.sum_univ_three]

/-- The label `t` on one edge changes the series of the theta graph. -/
theorem fullExpand_ne : fullExpand (theta ![exp ℚ, 1, 1]) ≠ fullExpand (theta ![1, 1, 1]) := by
  intro h
  have h1 := congrArg (fun x => coeff 3 x.1) h
  simp only [coeff_three_fullExpand, coeff_exp, coeff_one] at h1
  exact smul_ne_zero (by norm_num) (cls_ne_zero _) (h1.trans (by simp))

end ComplementaryLemmas.ThetaLegs
