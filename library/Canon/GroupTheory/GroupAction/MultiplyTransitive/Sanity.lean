import Canon.GroupTheory.GroupAction.MultiplyTransitive

open MulAction

namespace MultiplyTransitiveSanity

/-- `Sₙ` acts `n`-transitively on `{1, …, n}`, and
the symmetric group of `ℕ` acts `n`-transitively on `ℕ` for every `n`.
Catalogue: rt-def-multiply-transitive-action. -/
theorem perm_isMultiplyTransitive (n : ℕ) :
    IsMultiplyTransitive (Equiv.Perm (Fin n)) (Fin n) n ∧
      IsMultiplyTransitive (Equiv.Perm ℕ) ℕ n :=
  ⟨⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin],
      Equiv.Perm.isMultiplyPretransitive (Fin n) n⟩,
    ⟨by rw [ENat.card_eq_top_of_infinite]; exact le_top,
      Equiv.Perm.isMultiplyPretransitive ℕ n⟩⟩

/-- Inhabitant of `MulAction.IsMultiplyTransitive`, Webb's example at `n = 3`: the symmetric
group `S₃` acts `3`-transitively on `{1, 2, 3}` (Webb, §5.2, p. 77).
Catalogue: rt-def-multiply-transitive-action. -/
theorem perm_fin_three_multTrans :
    IsMultiplyTransitive (Equiv.Perm (Fin 3)) (Fin 3) 3 :=
  (perm_isMultiplyTransitive 3).1

/-- For `n ≥ 3`, `Aₙ` acts `(n − 2)`-transitively
but not `(n − 1)`-transitively on `{1, …, n}`.
Catalogue: rt-def-multiply-transitive-action. -/
theorem alternatingGroup_isMultiplyTransitive (n : ℕ) (hn : 3 ≤ n) :
    IsMultiplyTransitive (alternatingGroup (Fin n)) (Fin n) (n - 2) ∧
      ¬ IsMultiplyTransitive (alternatingGroup (Fin n)) (Fin n) (n - 1) := by
  have hc : Nat.card (Fin n) = n := Nat.card_eq_fintype_card.trans (Fintype.card_fin n)
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast Nat.sub_le n 2
  · have := alternatingGroup.isMultiplyPretransitive (Fin n)
    rwa [hc] at this
  · have hp : IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n)
        (Nat.card (Fin n) - 1) := by
      rw [hc]
      exact h.isMultiplyPretransitive
    have htop := Equiv.Perm.eq_top_of_isMultiplyPretransitive hp
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hmem : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ∈ alternatingGroup (Fin n) :=
      htop ▸ Subgroup.mem_top _
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap h01] at hmem
    exact absurd hmem (by decide)

/-- Degenerate cases of `rt-def-multiply-transitive-action`: every action is `0`-transitive, and
an action on the empty set is not `1`-transitive (Webb requires at least `n` points).
Catalogue: rt-def-multiply-transitive-action. -/
theorem isMultiplyTransitive_zero_and_not_one_of_isEmpty (G α : Type*) [Group G]
    [MulAction G α] :
    IsMultiplyTransitive G α 0 ∧ (IsEmpty α → ¬ IsMultiplyTransitive G α 1) := by
  refine ⟨⟨by simp, is_zero_pretransitive'⟩, fun hα h => ?_⟩
  have h1 := h.le_card
  rw [(ENat.card_eq_zero_iff_empty α).2 hα] at h1
  exact absurd h1 (by simp)

/-- Characterisation item of `rt-def-multiply-transitive-action` (Webb, p. 77): an
`(n + 1)`-transitive action is `n`-transitive.
Catalogue: rt-def-multiply-transitive-action. -/
theorem isMultiplyTransitive_of_succ {G α : Type*} [Group G] [MulAction G α] {n : ℕ}
    (h : IsMultiplyTransitive G α (n + 1)) : IsMultiplyTransitive G α n := by
  have := h.isMultiplyPretransitive
  refine ⟨le_trans (by exact_mod_cast Nat.le_succ n) h.le_card, ?_⟩
  exact isMultiplyPretransitive_of_le' (Nat.le_succ n) h.le_card

/-- Characterisation item of `rt-not-notation-orbit-sets-orbit-representatives`: the library's
chosen `[G\Ω]`, `MulAction.orbitReps G Ω`, is a set of orbit representatives.
Catalogue: rt-not-notation-orbit-sets-orbit-representatives. -/
theorem orbitReps_isOrbitTransversal (G α : Type*) [Group G] [MulAction G α] :
    IsOrbitTransversal G (orbitReps G α) := by
  refine ⟨?_, fun q => ⟨⟨q.out, q, rfl⟩, q.out_eq⟩⟩
  rintro ⟨_, p, rfl⟩ ⟨_, r, rfl⟩ hst
  have hpr : p = r := by simpa only [Quotient.out_eq] using hst
  subst hpr
  rfl

/-- Degenerate case of `rt-not-notation-orbit-sets-orbit-representatives`: under the trivial
group every orbit is a point, so the only set of orbit representatives is all of `Ω`.
Catalogue: rt-not-notation-orbit-sets-orbit-representatives. -/
theorem isOrbitTransversal_bot_iff (α : Type*) (S : Set α) :
    IsOrbitTransversal (⊥ : Subgroup (Equiv.Perm α)) S ↔ S = Set.univ := by
  have key : ∀ x y : α, (Quotient.mk (orbitRel (⊥ : Subgroup (Equiv.Perm α)) α) x =
      Quotient.mk _ y) ↔ x = y := by
    intro x y
    rw [Quotient.eq, orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      rw [Subsingleton.elim g 1, one_smul] at hg
      exact hg.symm
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  constructor
  · rintro ⟨-, hsurj⟩
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨s, hs⟩ := hsurj (Quotient.mk _ x)
    exact (key _ _).1 hs ▸ s.2
  · rintro rfl
    refine ⟨fun s t hst => Subtype.ext ((key _ _).1 hst), fun q => ?_⟩
    induction q using Quotient.ind with
    | _ x => exact ⟨⟨x, Set.mem_univ x⟩, rfl⟩

/-- Non-instance of `rt-not-notation-orbit-sets-orbit-representatives`: `S₃` acts transitively
on `{0, 1, 2}`, so `S₃ ⧹ {0, 1, 2}` has exactly one element and `{0, 1}` is not a set of orbit
representatives.
Catalogue: rt-not-notation-orbit-sets-orbit-representatives. -/
theorem perm_fin_three_orbits :
    Nat.card (Equiv.Perm (Fin 3) ⧹ Fin 3) = 1 ∧
      ¬ IsOrbitTransversal (Equiv.Perm (Fin 3)) ({0, 1} : Set (Fin 3)) := by
  have hu := (pretransitive_iff_unique_quotient_of_nonempty (Equiv.Perm (Fin 3)) (Fin 3)).1
    inferInstance
  obtain ⟨u⟩ := hu
  refine ⟨Nat.card_unique, fun h => ?_⟩
  have h01 := h.1 (a₁ := ⟨0, by simp⟩) (a₂ := ⟨1, by simp⟩) (Subsingleton.elim _ _)
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val h01)

end MultiplyTransitiveSanity
