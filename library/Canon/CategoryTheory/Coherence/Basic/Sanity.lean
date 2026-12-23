/-
Tests for the generators of the standard presentation of the symmetric group.
-/
import Canon.CategoryTheory.Coherence.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Tests for `Equiv.Perm.coxeterGen`

The generator `σ i` of the standard presentation of the symmetric group on `n + 1` letters is
the transposition exchanging the letters `i` and `i + 1`.  The tests compute its values, prove
the three families of relations of the presentation and that neighbouring generators do not
commute, and show that the generators present the symmetric group: they generate it, a word in
them is trivial exactly when it follows from the relations, and elements of any group that
satisfy the relations are the images of the generators under exactly one homomorphism.
-/

namespace Equiv.Perm

section Values

variable (n : ℕ)

/-- **Value.**  The generator `σ i` sends the letter `i` to the letter `i + 1`. -/
theorem coxeterGen_apply_castSucc (i : Fin n) : coxeterGen n i i.castSucc = i.succ := by
  rw [coxeterGen, swap_apply_left]

/-- **Value.**  The generator `σ i` sends the letter `i + 1` to the letter `i`. -/
theorem coxeterGen_apply_succ (i : Fin n) : coxeterGen n i i.succ = i.castSucc := by
  rw [coxeterGen, swap_apply_right]

/-- **Value.**  The generator `σ i` fixes every letter other than `i` and `i + 1`. -/
theorem coxeterGen_apply_of_ne (i : Fin n) {k : Fin (n + 1)} (h₁ : k ≠ i.castSucc)
    (h₂ : k ≠ i.succ) : coxeterGen n i k = k := by
  rw [coxeterGen, swap_apply_of_ne_of_ne h₁ h₂]

/-- The generator `σ i` is a transposition: it exchanges two letters and fixes the others. -/
theorem isSwap_coxeterGen (i : Fin n) : (coxeterGen n i).IsSwap :=
  ⟨i.castSucc, i.succ, Fin.castSucc_lt_succ.ne, rfl⟩

/-- The generator `σ i` is an odd permutation. -/
theorem sign_coxeterGen (i : Fin n) : sign (coxeterGen n i) = -1 :=
  (isSwap_coxeterGen n i).sign_eq

/-- **Value.**  For three letters the first generator exchanges the letters `0` and `1`. -/
theorem coxeterGen_two_zero : coxeterGen 2 0 = swap (0 : Fin 3) 1 := by
  decide

/-- **Value.**  For three letters the second generator exchanges the letters `1` and `2`. -/
theorem coxeterGen_two_one : coxeterGen 2 1 = swap (1 : Fin 3) 2 := by
  decide

/-- **Value.**  For three letters the two sides of the braid relation are the transposition of
the letters `0` and `2`. -/
theorem coxeterGen_two_zero_mul_one_mul_zero :
    coxeterGen 2 0 * coxeterGen 2 1 * coxeterGen 2 0 = swap (0 : Fin 3) 2 := by
  decide

/-- **Value.**  For two letters there is one generator, and the symmetric group consists of the
identity and this generator. -/
theorem eq_one_or_eq_coxeterGen_one_zero (w : Perm (Fin 2)) : w = 1 ∨ w = coxeterGen 1 0 := by
  revert w
  decide

/-- **Degenerate case.**  For one letter there is no generator. -/
theorem range_coxeterGen_zero : Set.range (coxeterGen 0) = ∅ :=
  Set.range_eq_empty _

end Values

section Relations

variable (n : ℕ)

/-- **Relation.**  Every generator is an involution: `σ i * σ i = 1`. -/
theorem coxeterGen_mul_self (i : Fin n) : coxeterGen n i * coxeterGen n i = 1 := by
  have h := lift_swap_eq_one_of_mem_coxeterRelators (n := n) (Or.inl ⟨i, rfl⟩)
  simpa only [map_mul, FreeGroup.lift_apply_of, coxeterGen_eq_swap] using h

/-- **Relation.**  Two generators commute when their indices differ by at least two:
`σ i * σ j = σ j * σ i` for `j` different from `i`, `i + 1` and `i - 1`. -/
theorem coxeterGen_mul_comm {i j : Fin n} (hji : j ≠ i) (hj : (j : ℕ) ≠ i + 1)
    (hi : (i : ℕ) ≠ j + 1) : coxeterGen n i * coxeterGen n j = coxeterGen n j * coxeterGen n i := by
  have h := lift_swap_eq_one_of_mem_coxeterRelators (n := n)
    (Or.inr (Or.inl ⟨i, j, hji, hj, hi, rfl⟩))
  simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, coxeterGen_eq_swap]
    using h

/-- **Relation.**  Two neighbouring generators satisfy the braid relation:
`σ i * σ j * σ i = σ j * σ i * σ j` for `j = i + 1`. -/
theorem coxeterGen_mul_mul_of_adjacent {i j : Fin n} (hj : (j : ℕ) = i + 1) :
    coxeterGen n i * coxeterGen n j * coxeterGen n i =
      coxeterGen n j * coxeterGen n i * coxeterGen n j := by
  have h := lift_swap_eq_one_of_mem_coxeterRelators (n := n) (Or.inr (Or.inr ⟨i, j, hj, rfl⟩))
  simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, coxeterGen_eq_swap]
    using h

/-- **Non-example.**  No generator is the identity. -/
theorem coxeterGen_ne_one (i : Fin n) : coxeterGen n i ≠ 1 := fun h => by
  have h' := congrArg (fun σ : Perm (Fin (n + 1)) => σ i.castSucc) h
  simp only [coxeterGen_apply_castSucc, one_apply] at h'
  exact Fin.castSucc_lt_succ.ne h'.symm

/-- Every generator has order two. -/
theorem orderOf_coxeterGen (i : Fin n) : orderOf (coxeterGen n i) = 2 :=
  (isSwap_coxeterGen n i).orderOf

/-- **Non-example.**  Two neighbouring generators do not commute, so the commutation relation
does not hold for `j = i + 1`. -/
theorem coxeterGen_mul_ne_of_adjacent {i j : Fin n} (hj : (j : ℕ) = i + 1) :
    coxeterGen n i * coxeterGen n j ≠ coxeterGen n j * coxeterGen n i := fun h => by
  have hb : j.castSucc = i.succ := Fin.ext (by simp [hj])
  have h₁ : j.succ ≠ i.castSucc := fun h' => by
    have := congrArg Fin.val h'
    simp only [Fin.val_succ, Fin.val_castSucc] at this
    omega
  have h₂ : j.succ ≠ i.succ := fun h' => by
    have := congrArg Fin.val h'
    simp only [Fin.val_succ] at this
    omega
  have h' := congrArg (fun σ : Perm (Fin (n + 1)) => (σ j.succ : ℕ)) h
  simp only [mul_apply, coxeterGen_apply_succ, coxeterGen_apply_of_ne n i h₁ h₂, hb,
    Fin.val_castSucc, Fin.val_succ] at h'
  omega

/-- The product of two neighbouring generators has order three. -/
theorem orderOf_coxeterGen_mul_of_adjacent {i j : Fin n} (hj : (j : ℕ) = i + 1) :
    orderOf (coxeterGen n i * coxeterGen n j) = 3 := by
  have hb : j.castSucc = i.succ := Fin.ext (by simp [hj])
  have h₁ : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
  have h₂ : i.succ ≠ j.succ := fun h' => by
    have := congrArg Fin.val h'
    simp only [Fin.val_succ] at this
    omega
  have h₃ : i.castSucc ≠ j.succ := fun h' => by
    have := congrArg Fin.val h'
    simp only [Fin.val_succ, Fin.val_castSucc] at this
    omega
  rw [coxeterGen, coxeterGen, hb, swap_comm i.castSucc i.succ]
  exact (isThreeCycle_swap_mul_swap_same h₁ h₂ h₃).orderOf

/-- **Non-example.**  Different indices give different generators. -/
theorem coxeterGen_injective : Function.Injective (coxeterGen n) := fun i j h => by
  have h' := congrArg (fun σ : Perm (Fin (n + 1)) => (σ i.castSucc : ℕ)) h
  simp only [coxeterGen_apply_castSucc, Fin.val_succ] at h'
  by_contra hij
  have hv : (i : ℕ) ≠ j := fun h'' => hij (Fin.ext h'')
  by_cases hs : (i : ℕ) = j + 1
  · have hc : i.castSucc = j.succ := Fin.ext (by simp [hs])
    rw [hc, coxeterGen_apply_succ, Fin.val_castSucc] at h'
    omega
  · have h₁ : i.castSucc ≠ j.castSucc := fun h'' => hij (Fin.castSucc_injective _ h'')
    have h₂ : i.castSucc ≠ j.succ := fun h'' => by
      have := congrArg Fin.val h''
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      omega
    rw [coxeterGen_apply_of_ne n j h₁ h₂, Fin.val_castSucc] at h'
    omega

end Relations

section Presentation

variable (n : ℕ)

/-- The generators generate the symmetric group as a monoid. -/
theorem mclosure_range_coxeterGen : Submonoid.closure (Set.range (coxeterGen n)) = ⊤ :=
  mclosure_swap_castSucc_succ n

/-- The generators generate the symmetric group. -/
theorem closure_range_coxeterGen : Subgroup.closure (Set.range (coxeterGen n)) = ⊤ :=
  Subgroup.closure_eq_top_of_mclosure_eq_top (mclosure_range_coxeterGen n)

/-- **The presentation.**  The group with generators `σ i`, `i : Fin n`, and the relations of
the Coxeter presentation is isomorphic to the symmetric group on `n + 1` letters by an
isomorphism which sends the `i`-th generator to `coxeterGen n i`. -/
theorem exists_mulEquiv_of_eq_coxeterGen :
    ∃ e : PresentedGroup (coxeterRelators n) ≃* Perm (Fin (n + 1)),
      ∀ i : Fin n, e (PresentedGroup.of i) = coxeterGen n i :=
  ⟨MulEquiv.ofBijective _ (bijective_ofCoxeterPresentation n), fun _ => rfl⟩

/-- **The relations are defining.**  A word in the generators is the identity permutation
exactly when it lies in the normal subgroup of the free group generated by the relators of the
Coxeter presentation. -/
theorem lift_coxeterGen_eq_one_iff (w : FreeGroup (Fin n)) :
    FreeGroup.lift (coxeterGen n) w = 1 ↔ w ∈ Subgroup.normalClosure (coxeterRelators n) := by
  have h : FreeGroup.lift (coxeterGen n) w =
      ofCoxeterPresentation n (PresentedGroup.mk (coxeterRelators n) w) := rfl
  rw [h, ← map_one (ofCoxeterPresentation n), (bijective_ofCoxeterPresentation n).1.eq_iff,
    PresentedGroup.mk_eq_one_iff]

/-- **Universal property.**  Elements `h i` of a group which satisfy the relations of the
presentation (involutions, commutation for indices at least two apart, the braid relation for
neighbours) are the images of the generators under exactly one homomorphism from the symmetric
group. -/
theorem existsUnique_monoidHom_coxeterGen {H : Type*} [Group H] (h : Fin n → H)
    (hsq : ∀ i, h i * h i = 1)
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 1 < j → h i * h j = h j * h i)
    (hbraid : ∀ i j : Fin n, (i : ℕ) + 1 = j → h i * h j * h i = h j * h i * h j) :
    ∃! φ : Perm (Fin (n + 1)) →* H, ∀ i : Fin n, φ (coxeterGen n i) = h i := by
  obtain ⟨φ, hφ⟩ := exists_lift_of_coxeter_relations h hsq hcomm hbraid
  refine ⟨φ, hφ, fun ψ hψ => ?_⟩
  refine MonoidHom.eq_of_eqOn_denseM (mclosure_range_coxeterGen n) ?_
  rintro _ ⟨i, rfl⟩
  exact (hψ i).trans (hφ i).symm

/-- The symmetric group on `n + 1` letters with the generators `coxeterGen n i` is a Coxeter
system of type `A n`. -/
theorem exists_coxeterSystem_simple_eq_coxeterGen :
    ∃ cs : CoxeterSystem (CoxeterMatrix.A n) (Perm (Fin (n + 1))),
      ∀ i : Fin n, cs.simple i = coxeterGen n i :=
  ⟨coxeterSystem n, coxeterSystem_simple n⟩

end Presentation

end Equiv.Perm
