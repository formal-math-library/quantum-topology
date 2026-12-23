/-
Inversions of partial injections of a finite linear order.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Inversions

A partial injection of `Fin n` is read here as a function `v : Fin n → ℕ` whose value `0` means
undefined and which is injective where it is positive.  An inversion is a pair `i < j` where both
values are positive and `v j < v i`.

## Main results

* `BorderedFloer.card_inversions_swap_lt`: undoing an inversion lowers their number.
* `BorderedFloer.card_inversions_comp_le`: the number of inversions is subadditive.
* `BorderedFloer.sum_inversions_twice`: in characteristic two the sum over all ways to lower
  the number of inversions twice by one of a function of the result vanishes.
-/

namespace BorderedFloer

open Finset

variable {n : ℕ}

/-- The inversions of a partial injection given by its values. -/
def inversions (v : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ 0 < v p.2 ∧ v p.2 < v p.1

theorem mem_inversions {v : Fin n → ℕ} {p : Fin n × Fin n} :
    p ∈ inversions v ↔ p.1 < p.2 ∧ 0 < v p.2 ∧ v p.2 < v p.1 := by
  simp [inversions]

/-- An unordered pair written in increasing order. -/
def sortPair (a b : Fin n) : Fin n × Fin n :=
  if a < b then (a, b) else (b, a)

/-- The values after the values at the two points of `p` are exchanged. -/
def swapValues (v : Fin n → ℕ) (p : Fin n × Fin n) : Fin n → ℕ :=
  fun m => v (Equiv.swap p.1 p.2 m)

theorem card_inversions_swap_lt {v : Fin n → ℕ} {p : Fin n × Fin n} (hp : p ∈ inversions v) :
    (inversions (swapValues v p)).card < (inversions v).card := by
  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hp
  let φ : Fin n × Fin n → Fin n × Fin n := fun q =>
    if q ∈ inversions v then q
    else sortPair (Equiv.swap p.1 p.2 q.1) (Equiv.swap p.1 p.2 q.2)
  have hmem : ∀ q ∈ inversions (swapValues v p), φ q ∈ (inversions v).erase p := by
    intro q hq
    rw [mem_inversions] at hq
    simp only [swapValues, Equiv.swap_apply_def] at hq
    simp only [φ, sortPair, Finset.mem_erase, mem_inversions, Equiv.swap_apply_def, ne_eq,
      Prod.ext_iff]
    grind
  have hinj : Set.InjOn φ ↑(inversions (swapValues v p)) := by
    intro q hq r hr h
    simp only [Finset.mem_coe, mem_inversions, swapValues, Equiv.swap_apply_def] at hq hr
    simp only [φ, sortPair, mem_inversions, Equiv.swap_apply_def] at h
    rw [Prod.ext_iff]
    grind
  calc (inversions (swapValues v p)).card ≤ ((inversions v).erase p).card :=
        Finset.card_le_card_of_injOn φ hmem hinj
    _ < (inversions v).card := Finset.card_erase_lt_of_mem hp

theorem card_inversions_comp_le (f : Fin n → Option (Fin n))
    (hf : ∀ i i' j, f i = some j → f i' = some j → i = i') (v : Fin n → ℕ) :
    (inversions fun i => (f i).elim 0 v).card ≤
      (inversions fun i => (f i).elim 0 fun j => (j : ℕ) + 1).card + (inversions v).card := by
  rw [← Finset.card_disjSum]
  let φ : Fin n × Fin n → (Fin n × Fin n) ⊕ (Fin n × Fin n) := fun q =>
    match f q.1, f q.2 with
    | some a, some b => if b < a then Sum.inl q else Sum.inr (a, b)
    | _, _ => Sum.inl q
  refine Finset.card_le_card_of_injOn φ (fun q hq => ?_) fun q hq r hr h => ?_
  · simp only [mem_inversions, Finset.mem_coe] at hq ⊢
    obtain ⟨q₁, q₂⟩ := q
    rcases h₁ : f q₁ with _ | a <;> rcases h₂ : f q₂ with _ | b <;>
      simp_all only [φ, Option.elim] <;> try omega
    split_ifs with hba
    · simp [mem_inversions, h₁, h₂]
      omega
    · simp [mem_inversions]
      have hne : a ≠ b := by rintro rfl; omega
      omega
  · simp only [mem_inversions, Finset.mem_coe] at hq hr
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨r₁, r₂⟩ := r
    rcases h₁ : f q₁ with _ | a <;> rcases h₂ : f q₂ with _ | b <;>
      simp_all only [Option.elim] <;> try omega
    rcases h₃ : f r₁ with _ | c <;> rcases h₄ : f r₂ with _ | d <;>
      simp_all only [φ] <;> try omega
    split_ifs at h with hab hcd hcd
    · exact Sum.inl.inj h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
      rw [hf _ _ _ h₁ h₃, hf _ _ _ h₂ h₄]

/-- The other way of undoing the two inversions `x.1` and then `x.2`. -/
def otherDescent (v : Fin n → ℕ) (x : (Fin n × Fin n) × (Fin n × Fin n)) :
    (Fin n × Fin n) × (Fin n × Fin n) :=
  if x.2 ∈ inversions v ∧
      sortPair (Equiv.swap x.2.1 x.2.2 x.1.1) (Equiv.swap x.2.1 x.2.2 x.1.2) ∈
        inversions (swapValues v x.2) then
    (x.2, sortPair (Equiv.swap x.2.1 x.2.2 x.1.1) (Equiv.swap x.2.1 x.2.2 x.1.2))
  else (sortPair (Equiv.swap x.1.1 x.1.2 x.2.1) (Equiv.swap x.1.1 x.1.2 x.2.2), x.1)

private theorem swap_sortPair (a b : Fin n) :
    Equiv.swap (sortPair a b).1 (sortPair a b).2 = Equiv.swap a b := by
  unfold sortPair; split_ifs
  · rfl
  · exact Equiv.swap_comm b a

private theorem sortPair_mem_inversions {v : Fin n → ℕ} {a b : Fin n} :
    sortPair a b ∈ inversions v ↔ (a, b) ∈ inversions v ∨ (b, a) ∈ inversions v := by
  simp only [mem_inversions, sortPair]
  split_ifs <;> grind

private theorem sortPair_swap_sortPair (a b c d : Fin n) :
    sortPair (Equiv.swap c d (sortPair (Equiv.swap c d a) (Equiv.swap c d b)).1)
      (Equiv.swap c d (sortPair (Equiv.swap c d a) (Equiv.swap c d b)).2) = sortPair a b := by
  generalize hσ : Equiv.swap c d = σ
  have hσσ : ∀ m, σ (σ m) = m := fun m => by rw [← hσ]; simp
  unfold sortPair
  split_ifs <;> simp only [hσσ] <;> grind

theorem swapValues_otherDescent (v : Fin n → ℕ) (x : (Fin n × Fin n) × (Fin n × Fin n)) :
    swapValues (swapValues v (otherDescent v x).1) (otherDescent v x).2 =
      swapValues (swapValues v x.1) x.2 := by
  funext m
  simp only [swapValues, otherDescent]
  split_ifs
  · simp only [swap_sortPair, Equiv.swap_apply_apply]
    simp
  · simp only [swap_sortPair, Equiv.swap_apply_apply]
    simp

/-- The pairs of inversions that lower the number of inversions twice by one. -/
def descents (v : Fin n → ℕ) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  univ.filter fun x => x.1 ∈ inversions v ∧ x.2 ∈ inversions (swapValues v x.1) ∧
    (inversions (swapValues v x.1)).card + 1 = (inversions v).card ∧
    (inversions (swapValues (swapValues v x.1) x.2)).card + 1 =
      (inversions (swapValues v x.1)).card

theorem otherDescent_spec {v : Fin n → ℕ} (hv : Set.InjOn v {m | 0 < v m})
    {x : (Fin n × Fin n) × (Fin n × Fin n)} (hx : x ∈ descents v) :
    otherDescent v x ∈ descents v ∧ otherDescent v x ≠ x ∧
      otherDescent v (otherDescent v x) = x := by
  simp only [descents, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨h1, h2, c1, c2⟩ := hx
  have hinj : ∀ a b, 0 < v a → v a = v b → a = b := fun a b ha h =>
    hv ha (show 0 < v b from h ▸ ha) h
  have hy : (otherDescent v x).1 ∈ inversions v ∧
      (otherDescent v x).2 ∈ inversions (swapValues v (otherDescent v x).1) ∧
      otherDescent v x ≠ x ∧ otherDescent v (otherDescent v x) = x := by
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
    have hsort : sortPair a b = (a, b) := if_pos (mem_inversions.1 h1).1
    have hcd : sortPair c d = (c, d) := if_pos (mem_inversions.1 h2).1
    by_cases hd : (c, d) ∈ inversions v ∧
        sortPair (Equiv.swap c d a) (Equiv.swap c d b) ∈ inversions (swapValues v (c, d))
    · simp only [otherDescent, hd, and_self, if_true]
      refine ⟨trivial, trivial, fun h => ?_, ?_⟩
      · have hca := congrArg Prod.fst h
        simp only [Prod.mk.injEq] at hca
        simp only [mem_inversions, swapValues, hca.1, hca.2, Equiv.swap_apply_left,
          Equiv.swap_apply_right] at h1 h2
        omega
      · split_ifs with h
        · have key : Equiv.swap c d a = a ∧ Equiv.swap c d b = b := by
            obtain ⟨hd1, hd2⟩ := hd
            obtain ⟨h, h'⟩ := h
            rw [sortPair_mem_inversions] at h hd2
            rw [swap_sortPair, sortPair_mem_inversions] at h'
            simp only [mem_inversions, swapValues, swap_sortPair] at h1 h2 hd1 hd2 h h'
            simp only [Equiv.swap_apply_def] at h2 hd2 h h' ⊢
            split_ifs at h2 ⊢ <;> grind
          obtain ⟨ha, hb⟩ := key
          rw [ha, hb, hsort]
          refine Prod.ext rfl ?_
          have e : Equiv.swap a b c = c ∧ Equiv.swap a b d = d := by
            simp only [mem_inversions, Equiv.swap_apply_def] at ha hb h1 hd ⊢
            grind
          simp only [e.1, e.2]
          exact hcd
        · simp only [sortPair_swap_sortPair, hsort]
    · simp only [otherDescent, hd, if_false]
      refine ⟨?_, ?_, fun h => ?_, ?_⟩
      · rw [sortPair_mem_inversions] at hd ⊢
        simp only [mem_inversions, swapValues] at h1 h2 hd ⊢
        simp only [Equiv.swap_apply_def] at h2 hd ⊢
        split_ifs at h2 ⊢ <;> grind
      · rw [sortPair_mem_inversions] at hd
        simp only [swapValues, mem_inversions, swap_sortPair] at h1 h2 hd ⊢
        simp only [Equiv.swap_apply_def] at h2 hd ⊢
        split_ifs at h2 ⊢ <;> grind
      · have hac := congrArg Prod.snd h
        simp only [Prod.mk.injEq] at hac
        simp only [mem_inversions, swapValues, hac.1, hac.2, Equiv.swap_apply_left,
          Equiv.swap_apply_right] at h1 h2
        omega
      · rw [sortPair_swap_sortPair, hcd, if_pos ⟨h1, h2⟩]
  refine ⟨⟨hy.1, hy.2.1, ?_, ?_⟩, hy.2.2.1, hy.2.2.2⟩
  · have l1 := card_inversions_swap_lt hy.1
    have l2 := card_inversions_swap_lt hy.2.1
    rw [swapValues_otherDescent] at l2
    omega
  · have l1 := card_inversions_swap_lt hy.1
    have l2 := card_inversions_swap_lt hy.2.1
    rw [swapValues_otherDescent] at l2 ⊢
    omega

theorem sum_inversions_twice {v : Fin n → ℕ} (hv : Set.InjOn v {m | 0 < v m})
    {R : Type*} [Ring R] [CharP R 2] (F : (Fin n → ℕ) → R) :
    ∑ x ∈ descents v, F (swapValues (swapValues v x.1) x.2) = 0 :=
  Finset.sum_involution (fun x _ => otherDescent v x)
    (fun x _ => by rw [swapValues_otherDescent, CharTwo.add_self_eq_zero])
    (fun x hx _ => (otherDescent_spec hv hx).2.1)
    (fun x hx => (otherDescent_spec hv hx).1)
    fun x hx => (otherDescent_spec hv hx).2.2

end BorderedFloer
