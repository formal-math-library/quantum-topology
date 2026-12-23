import Canon.Lemmas.BraidRep.GenericVerma.WeightTwo

/-!
# The weight spaces of the tensor powers of the generic Verma module

Jackson and Kerler prove that their highest weight spaces `W_{n,l}` are free by splitting the
weight space `V_{n,l}` into two parts: `A_{n,l}` is spanned by the `v_α` whose first entry that is
not zero is `1`, and `B_{n,l}` by those where it is larger than `1`.  This file proves, for the
spaces `QuantumGroup.GenericVerma.level` over a field, that for `l ≥ 2` the operator `E` maps
`B_{n,l}` isomorphically onto `V_{n,l-1}`.

## Main results

* `Checks.HighestWeight.isCompl_leadingPart`: the weight space is the direct sum of the two parts.
* `Checks.HighestWeight.bijOn_raise_leadingPart`: `E` maps `B_{n,l}` isomorphically to `V_{n,l-1}`.
-/

open scoped TensorProduct

namespace Checks.HighestWeight

open QuantumGroup QuantumGroup.GenericVerma

noncomputable section

variable {𝕜 : Type*} [Field 𝕜] {q s : 𝕜ˣ}

/-- The tensor powers of `V` as additive groups, over the monoid structure of Mathlib. -/
local instance tensorPowerAddCommGroup {ι : Type} : AddCommGroup (⨂[𝕜] _ : ι, (ℕ →₀ 𝕜)) :=
  Module.addCommMonoidToAddCommGroup 𝕜

/-- The span of the `v_α` with `α_1 + ⋯ + α_n = l` whose first entry that is not zero has the
property `P`. -/
def leadingPart (𝕜 : Type*) [Field 𝕜] (n l : ℕ) (P : ℕ → Prop) : Submodule 𝕜 (⨂[𝕜]^n (ℕ →₀ 𝕜)) :=
  Submodule.span 𝕜 (tensorBasis 𝕜 n ''
    {α | ∑ i, α i = l ∧ ∃ k, α k ≠ 0 ∧ (∀ j < k, α j = 0) ∧ P (α k)})

/-- A multi-index that is not zero has a first entry that is not zero. -/
theorem exists_first_ne_zero {n : ℕ} {α : Fin n → ℕ} (h : ∑ i, α i ≠ 0) :
    ∃ k, α k ≠ 0 ∧ ∀ j < k, α j = 0 := by
  have hne : ({k | α k ≠ 0} : Set (Fin n)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hemp
    exact h (Finset.sum_eq_zero fun i _ => not_not.1 (hemp i))
  obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min _ hne
  exact ⟨k, hk, fun j hj => not_not.1 fun h0 => hmin j h0 hj⟩

/-- There is only one first entry that is not zero. -/
theorem first_ne_zero_unique {n : ℕ} {α : Fin n → ℕ} {k k' : Fin n} (hk : α k ≠ 0)
    (h0 : ∀ j < k, α j = 0) (hk' : α k' ≠ 0) (h0' : ∀ j < k', α j = 0) : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · exact absurd (h0' k h) hk
  · exact h
  · exact absurd (h0 k' h) hk'

/-- For `l ≥ 1` the weight space `V_{n,l}` is the direct sum of `A_{n,l}`, spanned by the `v_α` with
first entry `1`, and of `B_{n,l}`, spanned by those with a larger first entry. -/
theorem isCompl_leadingPart {n l : ℕ} (hl : 1 ≤ l) :
    leadingPart 𝕜 n l (· = 1) ⊔ leadingPart 𝕜 n l (1 < ·) = level 𝕜 n l ∧
      Disjoint (leadingPart 𝕜 n l (· = 1)) (leadingPart 𝕜 n l (1 < ·)) := by
  refine ⟨?_, ?_⟩
  · rw [leadingPart, leadingPart, ← Submodule.span_union, ← Set.image_union, level_eq_span]
    congr 2
    ext α
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      have h' : ∑ i, α i = l := h
      obtain ⟨k, hk, h0⟩ := exists_first_ne_zero (α := α) (by omega)
      rcases Nat.lt_or_ge 1 (α k) with h1 | h1
      · exact Or.inr ⟨h, k, hk, h0, h1⟩
      · exact Or.inl ⟨h, k, hk, h0, by omega⟩
  · refine (tensorBasis 𝕜 n).linearIndependent.disjoint_span_image ?_
    rw [Set.disjoint_left]
    rintro α ⟨-, k, hk, h0, h1⟩ ⟨-, k', hk', h0', h1'⟩
    rw [← first_ne_zero_unique hk h0 hk' h0'] at h1'
    omega

/-- The basis vectors of one level are in the image under `E` of the span of the basis vectors of
the next one that have, at the same first place, a larger entry. -/
theorem mem_map_raise {n l a : ℕ} {k : Fin n} {S : Set (Fin n → ℕ)}
    (hS : ∀ β : Fin n → ℕ, ∑ i, β i = l + 1 → (∀ j < k, β j = 0) → a < β k → β ∈ S)
    {α : Fin n → ℕ} (hα : ∑ i, α i = l) (h0 : ∀ j < k, α j = 0) (hk : a ≤ α k) :
    tensorBasis 𝕜 n α ∈ Submodule.map (powRep q s n (Uq.E 𝕜 q _ 0))
      (Submodule.span 𝕜 (tensorBasis 𝕜 n '' S)) := by
  induction h : l - α k using Nat.strong_induction_on generalizing α with
  | _ N ih =>
    set β := Function.update α k (α k + 1) with hβ
    have hβk : β k = α k + 1 := by simp [hβ]
    have hβj : ∀ j, j ≠ k → β j = α j := fun j hj => by simp [hβ, hj]
    have hsum : ∑ i, β i = l + 1 := by
      rw [hβ, Finset.sum_update_of_mem (Finset.mem_univ k), ← Finset.erase_eq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hα
      omega
    have hmem := Submodule.mem_map_of_mem (f := powRep q s n (Uq.E 𝕜 q _ 0))
      (Submodule.subset_span (R := 𝕜) (Set.mem_image_of_mem (tensorBasis 𝕜 n)
        (hS β hsum (fun j hj => (hβj j hj.ne).trans (h0 j hj)) (by omega))))
    rw [powRep_E_tensorBasis, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hβk,
      if_neg (Nat.succ_ne_zero _), one_mul, Nat.add_sub_cancel,
      show Function.update β k (α k) = α by simp [hβ]] at hmem
    refine (Submodule.smul_mem_iff _ ?_).1 ((Submodule.add_mem_iff_left _
      (Submodule.sum_mem _ fun j hj => ?_)).1 hmem)
    · exact Finset.prod_ne_zero_iff.2 fun m _ =>
        mul_ne_zero s.ne_zero (pow_ne_zero _ (q⁻¹).ne_zero)
    · have hjk := (Finset.mem_erase.1 hj).1
      by_cases hj0 : β j = 0
      · rw [if_pos hj0, zero_mul, zero_smul]
        exact Submodule.zero_mem _
      refine Submodule.smul_mem _ _ ?_
      have hjlt : ¬ j < k := fun hlt => hj0 ((hβj j hjk).trans (h0 j hlt))
      have hle : β k + β j ≤ l + 1 := by
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        exact Nat.add_le_add_left (Finset.single_le_sum (f := β) (fun x _ => Nat.zero_le _) hj) _
      have hk' : Function.update β j (β j - 1) k = α k + 1 := by
        rw [Function.update_of_ne (Ne.symm hjk), hβk]
      refine ih (l - (α k + 1)) (by omega) ?_ (fun i hi => ?_) (by omega) (by rw [hk'])
      · rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.erase_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
        omega
      · rw [Function.update_of_ne (fun e : i = j => hjlt (e ▸ hi)), hβj i hi.ne, h0 i hi]

/-- `E` maps a level into the next one above. -/
theorem map_raise_level_le (n l : ℕ) :
    Submodule.map (powRep q s n (Uq.E 𝕜 q _ 0)) (level 𝕜 n (l + 1)) ≤ level 𝕜 n l := by
  rw [level_eq_span, level_eq_span, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, powRep_E_tensorBasis]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : α j = 0
  · simp [hj]
  · refine Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ ?_))
    rw [Set.mem_ofPred_eq, Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.erase_eq]
    rw [Set.mem_ofPred_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hα
    omega

/-- For `n ≥ 1` the operator `E` maps every level onto the next one above. -/
theorem map_raise_level {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    Submodule.map (powRep q s n (Uq.E 𝕜 q _ 0)) (level 𝕜 n (l + 1)) = level 𝕜 n l := by
  refine le_antisymm (map_raise_level_le n l) ?_
  rw [level_eq_span, level_eq_span, Submodule.span_le]
  rintro _ ⟨α, hα, rfl⟩
  have : NeZero n := ⟨by omega⟩
  exact mem_map_raise (a := 0) (k := 0) (fun β hβ _ _ => hβ) hα
    (fun j hj => absurd hj (Fin.not_lt_zero j)) (Nat.zero_le _)

/-- A level has finite dimension. -/
theorem finiteDimensional_level (n l : ℕ) : FiniteDimensional 𝕜 (level 𝕜 n l) := by
  have : Finite {α : Fin n → ℕ | ∑ i, α i = l} :=
    Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin n) l)
  rw [level_eq_span]
  exact FiniteDimensional.span_of_finite 𝕜 ((Set.toFinite {α : Fin n → ℕ | ∑ i, α i = l}).image _)

/-- **The lemma of Jackson and Kerler.**  For `l ≥ 2` the operator `E` restricts to an isomorphism
from `B_{n,l}` to `V_{n,l-1}`. -/
theorem bijOn_raise_leadingPart {n l : ℕ} (hl : 2 ≤ l) :
    Set.BijOn (powRep q s n (Uq.E 𝕜 q _ 0)) (leadingPart 𝕜 n l (1 < ·)) (level 𝕜 n (l - 1)) := by
  obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set E := powRep q s n (Uq.E 𝕜 q _ 0)
  set B := leadingPart 𝕜 n (l + 1) (1 < ·) with hB
  have hBle : B ≤ level 𝕜 n (l + 1) :=
    (isCompl_leadingPart (𝕜 := 𝕜) (n := n) (Nat.succ_le_succ l.zero_le)).1 ▸ le_sup_right
  have hmap : Submodule.map E B = level 𝕜 n l := by
    refine le_antisymm ((Submodule.map_mono hBle).trans (map_raise_level_le n l)) ?_
    rw [level_eq_span, Submodule.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hα' : ∑ i, α i = l := hα
    obtain ⟨k, hk, h0⟩ := exists_first_ne_zero (α := α) (by omega)
    exact mem_map_raise (a := 1) (k := k)
      (S := {α | ∑ i, α i = l + 1 ∧ ∃ k, α k ≠ 0 ∧ (∀ j < k, α j = 0) ∧ 1 < α k})
      (fun β hβ h h1 => ⟨hβ, k, by omega, h, h1⟩) hα h0 (by omega)
  have hinj : Set.InjOn E B := by
    let _ : Fintype {α : Fin n → ℕ // ∑ i, α i = l} :=
      Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin n) l)
    let T : Set (Fin n → ℕ) :=
      {α | ∑ i, α i = l + 1 ∧ ∃ k, α k ≠ 0 ∧ (∀ j < k, α j = 0) ∧ 1 < α k}
    choose k hk h0 h1 using fun β : T => β.2.2
    let r : T → {α : Fin n → ℕ // ∑ i, α i = l} := fun β =>
      ⟨Function.update β.1 (k β) (β.1 (k β) - 1), by
        have h := β.2.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (k β))] at h
        rw [Finset.sum_update_of_mem (Finset.mem_univ (k β)), ← Finset.erase_eq]
        have := h1 β
        omega⟩
    have hr : Function.Injective r := by
      intro β γ hβγ
      have e : Function.update β.1 (k β) (β.1 (k β) - 1) =
          Function.update γ.1 (k γ) (γ.1 (k γ) - 1) := congrArg Subtype.val hβγ
      have hkk : k β = k γ := by
        refine first_ne_zero_unique (α := Function.update β.1 (k β) (β.1 (k β) - 1)) ?_ ?_ ?_ ?_
        · have := h1 β
          rw [Function.update_self]
          omega
        · intro j hj
          rw [Function.update_of_ne hj.ne, h0 β j hj]
        · have := h1 γ
          rw [e, Function.update_self]
          omega
        · intro j hj
          rw [e, Function.update_of_ne hj.ne, h0 γ j hj]
      refine Subtype.ext (funext fun j => ?_)
      have hj := congrFun e j
      by_cases h : j = k β
      · subst h
        rw [Function.update_self, hkk, Function.update_self] at hj
        have hβ1 := h1 β
        have hγ1 := h1 γ
        rw [hkk] at hβ1 ⊢
        omega
      · rwa [Function.update_of_ne h, Function.update_of_ne (hkk ▸ h)] at hj
    let _ : Fintype T := Fintype.ofInjective r hr
    have hBT : B = Submodule.span 𝕜 (Set.range fun β : T => tensorBasis 𝕜 n β.1) := by
      rw [hB, leadingPart, Set.image_eq_range]
    have hfin : FiniteDimensional 𝕜 B := by
      rw [hBT]
      exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
    have hcard : Module.finrank 𝕜 B ≤ Module.finrank 𝕜 (level 𝕜 n l) := by
      rw [hBT, finrank_level]
      refine (finrank_range_le_card _).trans ((Fintype.card_le_of_injective r hr).trans_eq ?_)
      rw [← Fintype.card_congr (Sym.equivNatSumOfFintype (Fin n) l), Sym.card_sym_eq_choose,
        Fintype.card_fin]
    have hrank := (E.domRestrict B).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, hmap] at hrank
    have hker : LinearMap.ker (E.domRestrict B) = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    exact fun x hx y hy h => congrArg Subtype.val
      (LinearMap.ker_eq_bot.1 hker (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  refine ⟨fun x hx => hmap ▸ Submodule.mem_map_of_mem hx, hinj, fun y hy => ?_⟩
  rw [← hmap] at hy
  exact hy

end

end Checks.HighestWeight
