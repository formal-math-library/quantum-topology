import Canon.GroupTheory.Coxeter.Subexpression
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace DefectRightToLeftWidening

open CoxeterSystem

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.I 3) W)

/-- The reflections `sr 0`, `sr 1` of the dihedral group of order `10` satisfy the Coxeter
relations of `I₂(5)`, so `s ↦ sr 0`, `t ↦ sr 1` lifts to the Coxeter group.

See more: Williamson, *Schubert calculus and torsion explosion*, p. 11, prose, preceding
Remark 5.4.
Catalogue: rt-def-defect-subexpression. -/
theorem isLiftable_sr : (CoxeterMatrix.I 3).IsLiftable
    ![(DihedralGroup.sr 0 : DihedralGroup 5), DihedralGroup.sr 1] := by
  intro i i'
  fin_cases i <;> fin_cases i' <;> simp [CoxeterMatrix.I, DihedralGroup.sr_mul_sr] <;> decide

/-- In a Coxeter system of type `I₂(5)` the product `s t` of the two simple reflections has
order `5`: `(s t)^5 = 1` is a Coxeter relation, and `s t` maps to the rotation `r 1` of order `5`.

See more: Williamson, *Schubert calculus and torsion explosion*, p. 11, prose, preceding
Remark 5.4.
Catalogue: rt-def-defect-subexpression. -/
theorem orderOf_simple_mul_simple : orderOf (cs.simple 0 * cs.simple 1) = 5 := by
  have h5 : (cs.simple 0 * cs.simple 1) ^ 5 = 1 := cs.simple_mul_simple_pow 0 1
  have hφ : cs.lift ⟨_, isLiftable_sr⟩ (cs.simple 0 * cs.simple 1) = DihedralGroup.r 1 := by
    rw [map_mul, cs.lift_apply_simple, cs.lift_apply_simple]
    simp [DihedralGroup.sr_mul_sr]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h5) ?_
  have h := orderOf_map_dvd (cs.lift ⟨_, isLiftable_sr⟩) (cs.simple 0 * cs.simple 1)
  rwa [hφ, DihedralGroup.orderOf_r_one] at h

/-- For the word `y = s s t` of `I₂(5)` and `e = 011`, Williamson's first position is decorated
`D`: `y_2 = s t` and `s y_2 = t` is shorter than `y_2`.
See more: Williamson, *Schubert calculus and torsion explosion*, p. 11, prose, preceding
Remark 5.4.
Catalogue: rt-def-defect-subexpression. -/
theorem not_isUpTokenRightToLeft_sst_011 :
    ¬ cs.IsUpTokenRightToLeft [0, 0, 1] (fun k ↦ decide ((k : ℕ) ≠ 0)) 0 := by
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
  have key : ∀ (u : W) (k : Fin 2), (cs.BruhatLE u (cs.simple k * u) ∧ u ≠ cs.simple k * u) ↔
      cs.length u < cs.length (cs.simple k * u) := by
    intro u k
    have ht : cs.IsReflection (u⁻¹ * cs.simple k * u) := ⟨u⁻¹, k, by rw [inv_inv]⟩
    have he : cs.simple k * u = u * (u⁻¹ * cs.simple k * u) := by simp [mul_assoc]
    rw [he]
    exact ⟨fun h ↦ (hmono h.1).resolve_left h.2,
      fun h ↦ ⟨Relation.ReflTransGen.single ⟨_, ht, rfl, h⟩, ne_of_apply_ne cs.length h.ne⟩⟩
  have hne : cs.simple 0 ≠ cs.simple 1 := by
    intro h
    have h' := congrArg (cs.lift ⟨_, isLiftable_sr⟩) h
    rw [cs.lift_apply_simple, cs.lift_apply_simple] at h'
    revert h'
    decide
  have hl : cs.length (cs.simple 0 * cs.simple 1) = 2 := by
    rcases cs.length_simple_mul (cs.simple 1) 0 with h2 | h2
    · rw [h2, cs.length_simple]
    · rw [cs.length_simple] at h2
      have h1 : cs.simple 0 * cs.simple 1 = 1 := cs.length_eq_zero_iff.mp (by omega)
      have h3 := congrArg (· * cs.simple 1) h1
      simp only [mul_assoc, cs.simple_mul_simple_self, mul_one, one_mul] at h3
      exact absurd h3 hne
  simp only [IsUpTokenRightToLeft, key]
  simp [subexpressionSuffix, List.ofFn_succ, hl, cs.length_simple, ← mul_assoc]

/-- Williamson's defect of `e = 011` of the word `y = s s t` of `I₂(5)` is `-1`: the one
position with `e_i = 0` is decorated `D` (`D0`), the two others carry `e_i = 1`.
See more: Williamson, *Schubert calculus and torsion explosion*, p. 11, prose, preceding
Remark 5.4.
Catalogue: rt-def-defect-subexpression. -/
theorem defectRightToLeft_sst_011 :
    cs.defectRightToLeft [0, 0, 1] (fun k ↦ decide ((k : ℕ) ≠ 0)) = -1 := by
  have hD := not_isUpTokenRightToLeft_sst_011 cs
  simp only [ne_eq, Fin.val_eq_zero_iff, decide_not] at hD
  unfold defectRightToLeft
  rw [show (-1 : ℤ) = ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) by norm_num]
  congr 2
  · rw [Finset.card_eq_zero]
    ext k
    fin_cases k <;> simp
    exact hD
  · rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext k
    fin_cases k <;> simp
    exact hD

/-- The widening: the element `y_2 = s t` against which the first position of `e = 011` of
`s s t` is decorated, a product of two simple reflections of `I₂(5)`, has order `5`
(`orderOf_simple_mul_simple`), which is not among the orders `1, 2, 3, 4, 6` that such a product has
in the Weyl group of a reductive group.
The source's assumption fails of this instance.
See more: Williamson, *Schubert calculus and torsion explosion*, p. 11, prose, preceding
Remark 5.4.
Catalogue: rt-def-defect-subexpression. -/
theorem orderOf_subexpressionSuffix_not_mem :
    orderOf (cs.subexpressionSuffix [0, 0, 1] (fun k ↦ decide ((k : ℕ) ≠ 0)) 2) ∉
      ({1, 2, 3, 4, 6} : Finset ℕ) := by
  have hs : cs.subexpressionSuffix [0, 0, 1] (fun k ↦ decide ((k : ℕ) ≠ 0)) 2 =
      cs.simple 0 * cs.simple 1 := by
    simp [subexpressionSuffix, List.ofFn_succ]
  rw [hs, orderOf_simple_mul_simple]
  decide

/-- The same at the named instance, Mathlib's Coxeter system of the Coxeter group of `I₂(5)`:
`df(011) = -1` for `s s t`, and the order of `y_2 = s t` is not `1, 2, 3, 4` or `6`.
See more: Williamson, *Schubert calculus and torsion explosion*, p. 11, prose, preceding
Remark 5.4.
Catalogue: rt-def-defect-subexpression. -/
theorem toCoxeterSystem_defectRightToLeft :
    (CoxeterMatrix.I 3).toCoxeterSystem.defectRightToLeft [0, 0, 1]
        (fun k ↦ decide ((k : ℕ) ≠ 0)) = -1 ∧
      orderOf ((CoxeterMatrix.I 3).toCoxeterSystem.subexpressionSuffix [0, 0, 1]
        (fun k ↦ decide ((k : ℕ) ≠ 0)) 2) ∉ ({1, 2, 3, 4, 6} : Finset ℕ) :=
  ⟨defectRightToLeft_sst_011 _, orderOf_subexpressionSuffix_not_mem _⟩

end DefectRightToLeftWidening
