import Canon.GroupTheory.Coxeter.Subexpression
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace BelowSubwordsWidening

open CoxeterSystem

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.I 3) W)

/-- The reflections `sr 0`, `sr 1` of the dihedral group of order `10` satisfy the Coxeter
relations of `I₂(5)`, so `s ↦ sr 0`, `t ↦ sr 1` lifts to the Coxeter group.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §3.4, unnumbered (lead-in to Definition 3.9) (p. 12).
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem isLiftable_sr : (CoxeterMatrix.I 3).IsLiftable
    ![(DihedralGroup.sr 0 : DihedralGroup 5), DihedralGroup.sr 1] := by
  intro i i'
  fin_cases i <;> fin_cases i' <;> simp [CoxeterMatrix.I, DihedralGroup.sr_mul_sr] <;> decide

/-- In a Coxeter system of type `I₂(5)` the product `s t` of the two simple reflections has
order `5`: `(s t)^5 = 1` is a Coxeter relation, and `s t` maps to the rotation `r 1` of order `5`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §3.4, unnumbered (lead-in to Definition 3.9) (p. 12).
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem orderOf_simple_mul_simple : orderOf (cs.simple 0 * cs.simple 1) = 5 := by
  have h5 : (cs.simple 0 * cs.simple 1) ^ 5 = 1 := cs.simple_mul_simple_pow 0 1
  have hφ : cs.lift ⟨_, isLiftable_sr⟩ (cs.simple 0 * cs.simple 1) = DihedralGroup.r 1 := by
    rw [map_mul, cs.lift_apply_simple, cs.lift_apply_simple]
    simp [DihedralGroup.sr_mul_sr]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h5) ?_
  have h := orderOf_map_dvd (cs.lift ⟨_, isLiftable_sr⟩) (cs.simple 0 * cs.simple 1)
  rwa [hφ, DihedralGroup.orderOf_r_one] at h

/-- For the sequence `(s, t)` of `I₂(5)`, the simple reflection `t` lies in `J(s)`: it is the
product of the subword with `e = 01`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §3.4, unnumbered (lead-in to Definition 3.9) (p. 12).
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem simple_mem_belowSubwords : cs.simple 1 ∈ cs.belowSubwords [0, 1] := by
  refine ⟨fun k ↦ decide ((k : ℕ) = 1), ?_⟩
  rw [show cs.subexpressionEndpoint [0, 1] (fun k ↦ decide ((k : ℕ) = 1)) = cs.simple 1 by
    simp [subexpressionEndpoint, bruhatStroll, List.ofFn_succ]]
  exact Relation.ReflTransGen.refl

/-- For the sequence `(s, t)` of `I₂(5)`, the element `t s` is not in `J(s)`: it has length `2`,
so it lies below no subword product `1, s, t`, and it is not `s t` because `s t` has order `5`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §3.4, unnumbered (lead-in to Definition 3.9) (p. 12).
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem simple_mul_simple_not_mem_belowSubwords :
    cs.simple 1 * cs.simple 0 ∉ cs.belowSubwords [0, 1] := by
  have hmono : ∀ {u v : W}, cs.BruhatLE u v → u = v ∨ cs.length u < cs.length v := by
    intro u v h
    unfold CoxeterSystem.BruhatLE at h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      obtain ⟨_, _, _, hlt⟩ := hbc
      rcases ih with rfl | h
      · exact Or.inr hlt
      · exact Or.inr (h.trans hlt)
  have hne : cs.simple 1 ≠ cs.simple 0 := by
    intro h
    have h' := congrArg (cs.lift ⟨_, isLiftable_sr⟩) h
    rw [cs.lift_apply_simple, cs.lift_apply_simple] at h'
    revert h'
    decide
  have hl : cs.length (cs.simple 1 * cs.simple 0) = 2 := by
    rcases cs.length_simple_mul (cs.simple 0) 1 with h2 | h2
    · rw [h2, cs.length_simple]
    · rw [cs.length_simple] at h2
      have h1 : cs.simple 1 * cs.simple 0 = 1 := cs.length_eq_zero_iff.mp (by omega)
      have h3 := congrArg (· * cs.simple 0) h1
      simp only [mul_assoc, cs.simple_mul_simple_self, mul_one, one_mul] at h3
      exact absurd h3 hne
  have hcomm : cs.simple 1 * cs.simple 0 ≠ cs.simple 0 * cs.simple 1 := by
    intro h
    have h2 : (cs.simple 0 * cs.simple 1) ^ 2 = 1 := by
      have h4 : (cs.simple 0 * cs.simple 1) ^ 2 =
          cs.simple 0 * (cs.simple 1 * cs.simple 0) * cs.simple 1 := by
        simp [pow_two, mul_assoc]
      rw [h4, h, ← mul_assoc, cs.simple_mul_simple_self, one_mul, cs.simple_mul_simple_self]
    have h5 := orderOf_dvd_of_pow_eq_one h2
    rw [orderOf_simple_mul_simple] at h5
    omega
  rintro ⟨e, he⟩
  have hend : cs.subexpressionEndpoint [0, 1] e =
      (if e 0 then cs.simple 0 else 1) * (if e 1 then cs.simple 1 else 1) := by
    simp [subexpressionEndpoint, bruhatStroll, List.ofFn_succ]
  rw [hend] at he
  have h01 : cs.length (cs.simple 0 * cs.simple 1) ≤ 2 :=
    (cs.length_mul_le _ _).trans (by simp [cs.length_simple])
  rcases hmono he with h | h <;> cases h0 : e 0 <;> cases h1 : e 1 <;>
    simp only [h0, h1, ↓reduceIte, Bool.false_eq_true, mul_one, one_mul] at h
  all_goals first
    | exact hcomm h
    | exact absurd (congrArg cs.length h) (by simp [hl, cs.length_simple])
    | (rw [hl] at h; simp [cs.length_simple] at h)
    | (rw [hl] at h; omega)

/-- The widening: `s t`, the product of the whole sequence `(s, t)` of `I₂(5)` and the top of
its `J(s)`, has order `5`, which is not among the orders `1, 2, 3, 4, 6` and infinity (`0`) that a
product of two simple reflections has in the alcove Coxeter system of an affine Weyl group. The
source's assumption fails of this instance.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §3.4, unnumbered (lead-in to Definition 3.9) (p. 12).
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem orderOf_subexpressionEndpoint_not_mem :
    orderOf (cs.subexpressionEndpoint [0, 1] (fun _ ↦ true)) ∉
      ({0, 1, 2, 3, 4, 6} : Finset ℕ) := by
  have hs : cs.subexpressionEndpoint [0, 1] (fun _ ↦ true) = cs.simple 0 * cs.simple 1 := by
    simp [subexpressionEndpoint, bruhatStroll, List.ofFn_succ]
  rw [hs, orderOf_simple_mul_simple]
  decide

/-- The same at the named instance, Mathlib's Coxeter system of the Coxeter group of `I₂(5)`:
`t ∈ J(s, t)`, `t s ∉ J(s, t)`, and the order of `s t` is not `1, 2, 3, 4, 6` or infinite.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §3.4, unnumbered (lead-in to Definition 3.9) (p. 12).
Catalogue: rt-con-set-j-elements-below-subword. -/
theorem toCoxeterSystem_belowSubwords :
    (CoxeterMatrix.I 3).toCoxeterSystem.simple 1 ∈
        (CoxeterMatrix.I 3).toCoxeterSystem.belowSubwords [0, 1] ∧
      (CoxeterMatrix.I 3).toCoxeterSystem.simple 1 * (CoxeterMatrix.I 3).toCoxeterSystem.simple 0 ∉
        (CoxeterMatrix.I 3).toCoxeterSystem.belowSubwords [0, 1] ∧
      orderOf ((CoxeterMatrix.I 3).toCoxeterSystem.subexpressionEndpoint [0, 1]
        (fun _ ↦ true)) ∉ ({0, 1, 2, 3, 4, 6} : Finset ℕ) :=
  ⟨simple_mem_belowSubwords _, simple_mul_simple_not_mem_belowSubwords _,
    orderOf_subexpressionEndpoint_not_mem _⟩

end BelowSubwordsWidening
