import Canon.GroupTheory.Coxeter.Subexpression
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace SubexpressionSuffixWidening

open CoxeterSystem

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.I 3) W)

/-- The reflections `sr 0`, `sr 1` of the dihedral group of order `10` satisfy the Coxeter
relations of `I₂(5)`, so `s ↦ sr 0`, `t ↦ sr 1` lifts to the Coxeter group.

See more: Williamson, *Schubert calculus and torsion explosion*, §5, unnumbered (p. 10).
Catalogue: rt-def-subexpression. -/
theorem isLiftable_sr : (CoxeterMatrix.I 3).IsLiftable
    ![(DihedralGroup.sr 0 : DihedralGroup 5), DihedralGroup.sr 1] := by
  intro i i'
  fin_cases i <;> fin_cases i' <;> simp [CoxeterMatrix.I, DihedralGroup.sr_mul_sr] <;> decide

/-- In a Coxeter system of type `I₂(5)` the product `s t` of the two simple reflections has
order `5`: `(s t)^5 = 1` is a Coxeter relation, and `s t` maps to the rotation `r 1` of order `5`.

See more: Williamson, *Schubert calculus and torsion explosion*, §5, unnumbered (p. 10).
Catalogue: rt-def-subexpression. -/
theorem orderOf_simple_mul_simple : orderOf (cs.simple 0 * cs.simple 1) = 5 := by
  have h5 : (cs.simple 0 * cs.simple 1) ^ 5 = 1 := cs.simple_mul_simple_pow 0 1
  have hφ : cs.lift ⟨_, isLiftable_sr⟩ (cs.simple 0 * cs.simple 1) = DihedralGroup.r 1 := by
    rw [map_mul, cs.lift_apply_simple, cs.lift_apply_simple]
    simp [DihedralGroup.sr_mul_sr]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h5) ?_
  have h := orderOf_map_dvd (cs.lift ⟨_, isLiftable_sr⟩) (cs.simple 0 * cs.simple 1)
  rwa [hφ, DihedralGroup.orderOf_r_one] at h

/-- Williamson's `y_1` for the word `y = s t` of `I₂(5)` and `e = 11` is `t`: the last factor.
See more: Williamson, *Schubert calculus and torsion explosion*, §5, unnumbered (p. 10).
Catalogue: rt-def-subexpression. -/
theorem subexpressionSuffix_one :
    cs.subexpressionSuffix [0, 1] (fun _ ↦ true) 1 = cs.simple 1 := by
  simp [subexpressionSuffix, List.ofFn_succ]

/-- Williamson's `y_2` for the word `y = s t` of `I₂(5)` and `e = 11` is `s t`.
See more: Williamson, *Schubert calculus and torsion explosion*, §5, unnumbered (p. 10).
Catalogue: rt-def-subexpression. -/
theorem subexpressionSuffix_last :
    cs.subexpressionSuffix [0, 1] (fun _ ↦ true) (Fin.last 2) = cs.simple 0 * cs.simple 1 := by
  simp [subexpressionSuffix, List.ofFn_succ]

/-- The element `y_e = s^1 t^1` of the word `y = s t` of `I₂(5)` is `s t`.
See more: Williamson, *Schubert calculus and torsion explosion*, §5, unnumbered (p. 10).
Catalogue: rt-def-subexpression. -/
theorem subexpressionEndpoint_eq :
    cs.subexpressionEndpoint [0, 1] (fun _ ↦ true) = cs.simple 0 * cs.simple 1 := by
  simp [subexpressionEndpoint, bruhatStroll, List.ofFn_succ]

/-- The widening: `y_e` of the word `s t` of `I₂(5)` and `e = 11`, a product of two simple
reflections, has order `5` (`orderOf_simple_mul_simple`), which is not among the orders
`1, 2, 3, 4, 6` that such a product
has in the Weyl group of a reductive group. The source's assumption fails of this instance.
See more: Williamson, *Schubert calculus and torsion explosion*, §5, unnumbered (p. 10).
Catalogue: rt-def-subexpression. -/
theorem orderOf_subexpressionEndpoint_not_mem :
    orderOf (cs.subexpressionEndpoint [0, 1] (fun _ ↦ true)) ∉ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  rw [subexpressionEndpoint_eq, orderOf_simple_mul_simple]
  decide

/-- The same at the named instance, Mathlib's Coxeter system of the Coxeter group of `I₂(5)`:
`y_e = s t` for the word `s t` and `e = 11`, and its order is not `1, 2, 3, 4` or `6`.
See more: Williamson, *Schubert calculus and torsion explosion*, §5, unnumbered (p. 10).
Catalogue: rt-def-subexpression. -/
theorem toCoxeterSystem_subexpressionEndpoint :
    (CoxeterMatrix.I 3).toCoxeterSystem.subexpressionEndpoint [0, 1] (fun _ ↦ true) =
        (CoxeterMatrix.I 3).toCoxeterSystem.simple 0 *
          (CoxeterMatrix.I 3).toCoxeterSystem.simple 1 ∧
      orderOf ((CoxeterMatrix.I 3).toCoxeterSystem.subexpressionEndpoint [0, 1]
        (fun _ ↦ true)) ∉ ({1, 2, 3, 4, 6} : Finset ℕ) :=
  ⟨subexpressionEndpoint_eq _, orderOf_subexpressionEndpoint_not_mem _⟩

end SubexpressionSuffixWidening
