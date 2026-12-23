/-
The chains of a matching: their linking numbers and their existence.
-/
import Canon.Export.FiniteType.MatchingBracket
import Canon.Lemmas.Export.FiniteType.PureClosureSurgery

/-!
# Chains of a matching

The braid of the chains of a matching is pure and its crossing counts are twice the linking
numbers of the chains. A permutation of the legs has chains exactly when it is an involution
without fixed points.

## Main results

* `Export.IsMatchingBracket.toPerm_chainBraid`, `crossingCount_leaf_leaf`,
  `crossingCount_ring_leaf`, `crossingCount_ring_ring`
* `Export.IsMatchingBracket.involutive_of_adjacent`
* `Export.IsMatchingBracket.exists_chains`
-/

noncomputable section

namespace Export.IsMatchingBracket

open Braid Braid.BraidGroup

variable {v N : ℕ} {τ : Equiv.Perm (Fin v × Fin 3)}
  {e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N}

open scoped Classical in
/-- A full twist of neighbours links them. -/
theorem crossingCount_σ_zpow (p : Fin (N - 1)) (k : ℤ) (a b : Fin N) :
    crossingCount (σ p ^ (2 * k)) id s(a, b) =
      if s(p.val, p.val + 1) = s(a.val, b.val) then 2 * k else 0 := by
  have hone : crossingCount (1 : BraidGroup N) id s(a, b) = 0 := by
    rw [show (1 : BraidGroup N) = mk N (FreeGroup.mk []) from (map_one _).symm, crossingCount_mk_eq]
    simp [weightedExponent]
  have hsq : crossingCount (σ p ^ (2 : ℕ)) id s(a, b) =
      if s(p.val, p.val + 1) = s(a.val, b.val) then 2 else 0 := by
    rw [show σ p ^ (2 : ℕ) = mk N (FreeGroup.mk [(p, true), (p, true)]) by
      rw [pow_two]; exact (map_mul (mk N) _ _).symm, crossingCount_mk_eq]
    simp only [weightedExponent_cons, weightedExponent_nil, Sym2.eq_iff]
    simp [adjSwap, Fin.ext_iff]
    split_ifs <;> omega
  have hperm : ∀ j : ℤ, toPerm N ((σ p ^ (2 : ℕ)) ^ j) = 1 := fun j => by
    rw [map_zpow, toPerm_σ_sq, one_zpow]
  rw [show (2 * k) = ((2 : ℕ) : ℤ) * k from rfl, zpow_mul, zpow_natCast]
  induction k using Int.induction_on with
  | zero => simp [hone]
  | succ i ih =>
    rw [zpow_add, zpow_one, crossingCount_mul_of_toPerm_eq_one (hperm _), ih, hsq]
    split_ifs <;> ring
  | pred i ih =>
    have h := crossingCount_mul_of_toPerm_eq_one (hperm (-(i : ℤ) - 1))
      (b := σ p ^ (2 : ℕ)) s(a, b)
    rw [← zpow_add_one, sub_add_cancel, ih, hsq] at h
    split_ifs at h ⊢ <;> omega

open scoped Classical in
/-- The counts of a product of full twists of neighbours add up. -/
theorem crossingCount_prod_zpow (l : List (Fin (N - 1))) (c : Fin (N - 1) → ℤ) (a b : Fin N) :
    toPerm N (l.map fun p => σ p ^ (2 * c p)).prod = 1 ∧
    crossingCount (l.map fun p => σ p ^ (2 * c p)).prod id s(a, b) =
      (l.map fun p => if s(p.val, p.val + 1) = s(a.val, b.val) then 2 * c p else 0).sum := by
  induction l with
  | nil =>
    refine ⟨map_one _, ?_⟩
    rw [List.map_nil, List.prod_nil, show (1 : BraidGroup N) = mk N (FreeGroup.mk []) from
      (map_one _).symm, crossingCount_mk_eq]
    simp [weightedExponent]
  | cons p l ih =>
    have hp : toPerm N (σ p ^ (2 * c p)) = 1 := by
      rw [zpow_mul, map_zpow, show σ p ^ (2 : ℤ) = σ p ^ (2 : ℕ) from zpow_natCast _ 2,
        toPerm_σ_sq, one_zpow]
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨by rw [map_mul, hp, ih.1, one_mul],
      by rw [crossingCount_mul_of_toPerm_eq_one hp, ih.2, crossingCount_σ_zpow]⟩

/-- The braid of the chains is pure. -/
theorem toPerm_chainBraid : toPerm N (chainBraid τ e) = 1 := by
  rw [chainBraid, List.ofFn_eq_map]
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    exact Subsingleton.elim _ _
  · exact (crossingCount_prod_zpow _ _ ⟨0, h⟩ ⟨0, h⟩).1

open scoped Classical in
/-- The count of two strands in the chains. -/
theorem crossingCount_chainBraid (a b : Fin N) :
    crossingCount (chainBraid τ e) id s(a, b) =
      ∑ p : Fin (N - 1),
        if s(p.val, p.val + 1) = s(a.val, b.val) then 2 * claspTwist τ e p else 0 := by
  rw [chainBraid, List.ofFn_eq_map, (crossingCount_prod_zpow _ _ a b).2, ← List.ofFn_eq_map,
    List.sum_ofFn]

/-- Strands which are not neighbours do not link in the chains. -/
theorem crossingCount_of_not_adjacent {a b : Fin N} (h : ¬ Adjacent a b) :
    crossingCount (chainBraid τ e) id s(a, b) = 0 := by
  rw [crossingCount_chainBraid, Finset.sum_eq_zero]
  intro p _
  rw [if_neg]
  intro hp
  rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [h (.inl (by omega)), h (.inr (by omega))]

/-- Neighbours link by the twist between them. -/
theorem exists_crossingCount_of_adjacent {a b : Fin N} (h : Adjacent a b) :
    ∃ p : Fin (N - 1), s(p.val, p.val + 1) = s(a.val, b.val) ∧
      crossingCount (chainBraid τ e) id s(a, b) = 2 * claspTwist τ e p := by
  obtain ⟨p, hp⟩ : ∃ p : Fin (N - 1), s(p.val, p.val + 1) = s(a.val, b.val) := by
    rcases h with h | h
    · exact ⟨⟨a.val, by omega⟩, by rw [← h]⟩
    · exact ⟨⟨b.val, by omega⟩, by rw [← h]; exact Sym2.eq_swap⟩
  refine ⟨p, hp, ?_⟩
  rw [crossingCount_chainBraid, Finset.sum_eq_single p, if_pos hp]
  · intro q _ hq
    refine if_neg fun hq' => hq (Fin.ext ?_)
    rcases Sym2.eq_iff.1 (hq'.trans hp.symm) with ⟨h1, -⟩ | ⟨h1, h2⟩
    exacts [h1, by omega]
  · exact fun h => absurd (Finset.mem_univ p) h

/-- A leaf has only two neighbours, so pairing by neighbours is an involution. -/
theorem involutive_of_adjacent (hr : ∀ s, Adjacent (e (.inr s)) (e (.inl s)))
    (hl : ∀ s, Adjacent (e (.inl s)) (e (.inl (τ s)))) : Function.Involutive τ := by
  intro s
  by_contra hs
  have h1 : e (.inl (τ (τ s))) ≠ e (.inl s) := fun h => hs (Sum.inl_injective (e.injective h))
  have h2 : e (.inr (τ s)) ≠ e (.inl s) := e.injective.ne (by simp)
  have h3 : e (.inr (τ s)) ≠ e (.inl (τ (τ s))) := e.injective.ne (by simp)
  rw [Ne, Fin.ext_iff] at h1 h2 h3
  rcases hr (τ s) with a | a <;> rcases hl s with b | b <;> rcases hl (τ s) with c | c <;> omega

/-- No leaf is its own neighbour. -/
theorem apply_ne_of_adjacent (hl : ∀ s, Adjacent (e (.inl s)) (e (.inl (τ s))))
    (s : Fin v × Fin 3) : τ s ≠ s := fun h => by
  have := hl s
  rw [h] at this
  rcases this with a | a <;> omega

/-- Two leaves link once when they are paired and otherwise not. -/
theorem crossingCount_leaf_leaf (hr : ∀ s, Adjacent (e (.inr s)) (e (.inl s)))
    (hl : ∀ s, Adjacent (e (.inl s)) (e (.inl (τ s)))) (s t : Fin v × Fin 3) :
    crossingCount (chainBraid τ e) id s(e (.inl s), e (.inl t)) = if τ s = t then 2 else 0 := by
  by_cases hadj : Adjacent (e (.inl s)) (e (.inl t))
  · obtain ⟨p, hp, hc⟩ := exists_crossingCount_of_adjacent (τ := τ) (e := e) hadj
    rw [hc, claspTwist, if_neg]
    · by_cases ht : τ s = t
      · rw [if_pos ⟨s, by rw [hp, ht]⟩, if_pos ht, mul_one]
      · rw [if_neg, if_neg ht, mul_zero]
        rintro ⟨u, hu⟩
        rw [hp, Sym2.eq_iff] at hu
        simp only [Fin.val_inj, e.apply_eq_iff_eq, Sum.inl.injEq] at hu
        rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [ht rfl, ht (involutive_of_adjacent hr hl _)]
    · rintro ⟨u, hu⟩
      rw [hp, Sym2.eq_iff] at hu
      simp [Fin.val_inj, e.apply_eq_iff_eq] at hu
  · rw [crossingCount_of_not_adjacent hadj, if_neg]
    rintro rfl
    exact hadj (hl s)

/-- A ring links once, negatively, with its own leaf and not with the others. -/
theorem crossingCount_ring_leaf (hr : ∀ s, Adjacent (e (.inr s)) (e (.inl s)))
    (s t : Fin v × Fin 3) :
    crossingCount (chainBraid τ e) id s(e (.inr s), e (.inl t)) = if s = t then -2 else 0 := by
  by_cases hadj : Adjacent (e (.inr s)) (e (.inl t))
  · obtain ⟨p, hp, hc⟩ := exists_crossingCount_of_adjacent (τ := τ) (e := e) hadj
    rw [hc, claspTwist]
    by_cases ht : s = t
    · rw [if_pos ⟨s, by rw [hp, ht]⟩, if_pos ht]
      rfl
    · rw [if_neg, if_neg, if_neg ht, mul_zero]
      · rintro ⟨u, hu⟩
        rw [hp, Sym2.eq_iff] at hu
        simp [Fin.val_inj, e.apply_eq_iff_eq] at hu
      · rintro ⟨u, hu⟩
        rw [hp, Sym2.eq_iff] at hu
        simp only [Fin.val_inj, e.apply_eq_iff_eq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
          false_and, or_false] at hu
        exact ht (hu.1.trans hu.2.symm)
  · rw [crossingCount_of_not_adjacent hadj, if_neg]
    rintro rfl
    exact hadj (hr s)

/-- Two rings do not link. -/
theorem crossingCount_ring_ring (s t : Fin v × Fin 3) :
    crossingCount (chainBraid τ e) id s(e (.inr s), e (.inr t)) = 0 := by
  by_cases hadj : Adjacent (e (.inr s)) (e (.inr t))
  · obtain ⟨p, hp, hc⟩ := exists_crossingCount_of_adjacent (τ := τ) (e := e) hadj
    rw [hc, claspTwist, if_neg, if_neg, mul_zero] <;>
      · rintro ⟨u, hu⟩
        rw [hp, Sym2.eq_iff] at hu
        simp [Fin.val_inj, e.apply_eq_iff_eq] at hu
  · exact crossingCount_of_not_adjacent hadj

/-- A matching has chains. -/
theorem exists_chains (hτ : Function.Involutive τ) (hne : ∀ s, τ s ≠ s) :
    ∃ (N : ℕ) (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N),
      (∀ s, Adjacent (e (.inr s)) (e (.inl s))) ∧ ∀ s, Adjacent (e (.inl s)) (e (.inl (τ s))) := by
  classical
  let r := Fintype.equivFin (Fin v × Fin 3)
  let L := {s : Fin v × Fin 3 // r s < r (τ s)}
  let m := Fintype.card L
  let q := Fintype.equivFin L
  let f : Fin m × Fin 4 → (Fin v × Fin 3) ⊕ (Fin v × Fin 3) := fun x =>
    ![.inr (q.symm x.1).1, .inl (q.symm x.1).1, .inl (τ (q.symm x.1).1),
      .inr (τ (q.symm x.1).1)] x.2
  have hlt : ∀ s, ¬ r s < r (τ s) → r (τ s) < r (τ (τ s)) := fun s h => by
    rw [hτ s]
    exact lt_of_le_of_ne (not_lt.1 h) fun h' => hne s (r.injective h')
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, i⟩ ⟨b, j⟩ h
      have key : ∀ a b : Fin m, (q.symm a).1 ≠ τ (q.symm b).1 := fun a b h => by
        have ha := (q.symm a).2
        have hb := (q.symm b).2
        rw [h, hτ] at ha
        exact lt_asymm ha hb
      have eq1 : ∀ a b : Fin m, (q.symm a).1 = (q.symm b).1 → a = b := fun a b h =>
        q.symm.injective (Subtype.ext h)
      fin_cases i <;> fin_cases j <;> simp [f] at h <;>
        first
        | exact absurd h (key _ _)
        | exact absurd h.symm (key _ _)
        | rw [eq1 _ _ h]
    · intro y
      rcases y with s | s <;> by_cases hs : r s < r (τ s)
      · exact ⟨(q ⟨s, hs⟩, 1), by simp [f]⟩
      · exact ⟨(q ⟨τ s, hlt s hs⟩, 2), by simp [f, hτ s]⟩
      · exact ⟨(q ⟨s, hs⟩, 0), by simp [f]⟩
      · exact ⟨(q ⟨τ s, hlt s hs⟩, 3), by simp [f, hτ s]⟩
  let E := (Equiv.ofBijective f hf).symm.trans finProdFinEquiv
  have hE : ∀ x, (E (f x)).val = x.2.val + 4 * x.1.val := fun x => by
    simp [E, Equiv.ofBijective_symm_apply_apply, finProdFinEquiv]
  refine ⟨m * 4, E, fun s => ?_, fun s => ?_⟩ <;> by_cases hs : r s < r (τ s)
  · have h0 := hE (q ⟨s, hs⟩, 0)
    have h1 := hE (q ⟨s, hs⟩, 1)
    simp [f] at h0 h1
    exact .inl (by omega)
  · have h2 := hE (q ⟨τ s, hlt s hs⟩, 2)
    have h3 := hE (q ⟨τ s, hlt s hs⟩, 3)
    simp [f, hτ s] at h2 h3
    exact .inr (by omega)
  · have h1 := hE (q ⟨s, hs⟩, 1)
    have h2 := hE (q ⟨s, hs⟩, 2)
    simp [f] at h1 h2
    exact .inl (by omega)
  · have h1 := hE (q ⟨τ s, hlt s hs⟩, 1)
    have h2 := hE (q ⟨τ s, hlt s hs⟩, 2)
    simp [f, hτ s] at h1 h2
    exact .inr (by omega)

end Export.IsMatchingBracket
