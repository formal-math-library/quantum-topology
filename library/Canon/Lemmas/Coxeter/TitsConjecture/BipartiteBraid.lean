import Canon.Lemmas.Garside.Inversion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.Tactic.Linarith

/-!
# The bipartite form of Garside's fundamental braid

Colour the generators `x 0, …, x (n - 1)` of a braid relation family of type `A_n` by the parity
of their index, and let `P` and `Q` be the products of the two colour classes. Then the two
alternating products of `P` and `Q` with `n + 1` factors are equal (Brieskorn–Saito). The proof
reads both products as reduced words of the order-reversing permutation and applies Matsumoto's
lemma: a point moves under the alternating layers like a ball bouncing between two walls.

* `Garside.Perm.parityLayer`: the indices of one colour.
* `Garside.Perm.layeredWord`: alternating layers.
* `Garside.Perm.alternatingWord_prod_parityLayer`: the identity.
-/

open CoxeterSystem

namespace Garside.Perm

variable {n : ℕ}

/-- The indices `i` of `Fin n` with `i + e` even, in increasing order. -/
def parityLayer (n e : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i : Fin n => ((i : ℕ) + e) % 2 = 0

/-- The word made of `k` alternating layers, the last of which is the layer of parity `e`. -/
def layeredWord (n : ℕ) (e : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => layeredWord n (e + 1) k ++ parityLayer n e

/-- Membership in a parity layer. -/
@[simp] theorem mem_parityLayer {e : ℕ} {i : Fin n} :
    i ∈ parityLayer n e ↔ ((i : ℕ) + e) % 2 = 0 := by
  simp [parityLayer]

/-- A parity layer depends only on the parity of its label. -/
theorem parityLayer_add_two (n e : ℕ) : parityLayer n (e + 2) = parityLayer n e := by
  simp [parityLayer, ← Nat.add_assoc]

/-- The permutation of a list of pairwise far apart adjacent transpositions moves each of their
points to its neighbour and fixes the others. -/
theorem wordPerm_apply_of_far (l : List (Fin n)) (hl : l.Nodup)
    (hfar : ∀ i ∈ l, ∀ j ∈ l, (i : ℕ) ≠ (j : ℕ) + 1) (p : Fin (n + 1)) :
    ((∀ i ∈ l, (i : ℕ) = p → (wordPerm l p : ℕ) = p + 1) ∧
      (∀ i ∈ l, (i : ℕ) + 1 = p → (wordPerm l p : ℕ) + 1 = p) ∧
      ((∀ i ∈ l, (i : ℕ) ≠ p ∧ (i : ℕ) + 1 ≠ p) → wordPerm l p = p)) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨h1, h2, h3⟩ := ih hl' fun i hi k hk =>
      hfar i (List.mem_cons_of_mem _ hi) k (List.mem_cons_of_mem _ hk)
    have hne : ∀ i ∈ l, (i : ℕ) ≠ j := fun i hi h => hj (Fin.ext h ▸ hi)
    have hja : ∀ i ∈ l, (i : ℕ) ≠ (j : ℕ) + 1 := fun i hi =>
      hfar i (List.mem_cons_of_mem _ hi) j List.mem_cons_self
    have hjb : ∀ i ∈ l, (j : ℕ) ≠ (i : ℕ) + 1 := fun i hi =>
      hfar j List.mem_cons_self i (List.mem_cons_of_mem _ hi)
    refine ⟨fun i hi hp => ?_, fun i hi hp => ?_, fun h => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · rw [wordPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply,
          h3 fun k hk => ⟨by have := hne k hk; omega, by have := hjb k hk; omega⟩, adjSwap_val]
        split_ifs <;> omega
      · have := h1 i hi hp
        have := hne i hi
        have := hjb i hi
        rw [wordPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_val]
        split_ifs <;> omega
    · rcases List.mem_cons.1 hi with rfl | hi
      · rw [wordPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply,
          h3 fun k hk => ⟨by have := hja k hk; omega, by have := hne k hk; omega⟩, adjSwap_val]
        split_ifs <;> omega
      · have := h2 i hi hp
        have := hne i hi
        have := hja i hi
        rw [wordPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_val]
        split_ifs <;> omega
    · have h0 := h j List.mem_cons_self
      rw [wordPerm_cons, Equiv.Perm.coe_mul, Function.comp_apply,
        h3 fun k hk => h k (List.mem_cons_of_mem _ hk)]
      exact adjSwap_apply_of_ne (by omega) (by omega)

/-- The position in `{0, …, n}` of the point `z` of the circle of length `2 (n + 1)`, folded onto
the interval. -/
def bounce (n z : ℕ) : ℕ :=
  if z % (2 * (n + 1)) ≤ n then z % (2 * (n + 1)) else 2 * n + 1 - z % (2 * (n + 1))

/-- A folded position lies in `{0, …, n}`. -/
theorem bounce_lt (n z : ℕ) : bounce n z < n + 1 := by
  have := Nat.mod_lt z (show 2 * (n + 1) > 0 by omega)
  unfold bounce
  split_ifs <;> omega

/-- The step on the circle made by the layer of parity `e` at `z`: one step forwards or one step
backwards. -/
def stepLength (n e z : ℕ) : ℕ := if (z + e) % 2 = 0 then 1 else 2 * n + 1

/-- A parity layer moves a folded position one step along the circle. -/
theorem wordPerm_parityLayer_bounce (e z : ℕ) :
    (wordPerm (parityLayer n e) ⟨bounce n z, bounce_lt n z⟩ : ℕ) =
      bounce n (z + stepLength n e z) := by
  obtain ⟨h1, h2, h3⟩ := wordPerm_apply_of_far (parityLayer n e)
    ((List.nodup_finRange n).filter _)
    (fun i hi j hj => by simp only [mem_parityLayer] at hi hj; omega) ⟨bounce n z, bounce_lt n z⟩
  simp only at h1 h2 h3
  have hzr := Nat.mod_add_div z (2 * (n + 1))
  have hr := Nat.mod_lt z (show 2 * (n + 1) > 0 by omega)
  generalize hw : (wordPerm (parityLayer n e) ⟨bounce n z, bounce_lt n z⟩) = w at h1 h2 h3
  generalize z % (2 * (n + 1)) = r at hzr hr
  generalize z / (2 * (n + 1)) = q at hzr
  subst hzr
  have hpar : (r + 2 * (n + 1) * q + e) % 2 = (r + e) % 2 := by
    rw [Nat.mul_assoc]; omega
  have hb : bounce n (r + 2 * (n + 1) * q) = if r ≤ n then r else 2 * n + 1 - r := by
    simp only [bounce, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hd : ∀ d, bounce n (r + 2 * (n + 1) * q + d) = bounce n (r + d) := fun d => by
    rw [show r + 2 * (n + 1) * q + d = r + d + 2 * (n + 1) * q by omega]
    simp only [bounce, Nat.add_mul_mod_self_left]
  have hmod : ∀ d ≤ 2 * (n + 1), (r + d) % (2 * (n + 1)) =
      if r + d < 2 * (n + 1) then r + d else r + d - 2 * (n + 1) := fun d hd => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have key : ∀ p, p < n + 1 → bounce n (r + 2 * (n + 1) * q) = p →
      (∀ i : ℕ, i < n → (i + e) % 2 = 0 → i = p → (w : ℕ) = p + 1) ∧
      (∀ i : ℕ, i < n → (i + e) % 2 = 0 → i + 1 = p → (w : ℕ) + 1 = p) ∧
      ((∀ i : ℕ, i < n → (i + e) % 2 = 0 → i ≠ p ∧ i + 1 ≠ p) → (w : ℕ) = p) := by
    intro p _ hp
    subst hp
    exact ⟨fun i hi hie he => h1 ⟨i, hi⟩ (mem_parityLayer.2 hie) he,
      fun i hi hie he => h2 ⟨i, hi⟩ (mem_parityLayer.2 hie) he,
      fun h => congrArg Fin.val (h3 fun i hi => h i i.2 (mem_parityLayer.1 hi))⟩
  obtain ⟨k1, k2, k3⟩ := key _ (bounce_lt n _) rfl
  rw [hb] at k1 k2 k3
  unfold stepLength
  rw [hpar, hd]
  by_cases hre : (r + e) % 2 = 0
  · rw [if_pos hre, bounce, hmod 1 (by omega)]
    by_cases hrn : r ≤ n
    · rw [if_pos hrn] at k1 k2 k3
      by_cases hlast : r = n
      · have := k3 fun i hi hie => ⟨by omega, by omega⟩
        split_ifs <;> omega
      · have := k1 r (by omega) hre rfl
        split_ifs <;> omega
    · rw [if_neg hrn] at k1 k2 k3
      by_cases hlast : r = 2 * n + 1
      · have := k3 fun i hi hie => ⟨by omega, by omega⟩
        split_ifs <;> omega
      · have := k2 (2 * n - r) (by omega) (by omega) (by omega)
        split_ifs <;> omega
  · rw [if_neg hre, bounce, hmod (2 * n + 1) (by omega)]
    by_cases hrn : r ≤ n
    · rw [if_pos hrn] at k1 k2 k3
      by_cases hfirst : r = 0
      · have := k3 fun i hi hie => ⟨by omega, by omega⟩
        split_ifs <;> omega
      · have := k2 (r - 1) (by omega) (by omega) (by omega)
        split_ifs <;> omega
    · rw [if_neg hrn] at k1 k2 k3
      by_cases hfirst : r = n + 1
      · have := k3 fun i hi hie => ⟨by omega, by omega⟩
        split_ifs <;> omega
      · have := k1 (2 * n + 1 - r) (by omega) (by omega) rfl
        split_ifs <;> omega

/-- Alternating layers move a folded position straight along the circle. -/
theorem wordPerm_layeredWord_bounce (k : ℕ) : ∀ e z : ℕ,
    (wordPerm (layeredWord n e k) ⟨bounce n z, bounce_lt n z⟩ : ℕ) =
      bounce n (z + k * stepLength n e z) := by
  induction k with
  | zero => intro e z; simp [layeredWord]
  | succ k ih =>
    intro e z
    have h := wordPerm_parityLayer_bounce (n := n) e z
    have h' := ih (e + 1) (z + stepLength n e z)
    rw [layeredWord, wordPerm_append, Equiv.Perm.coe_mul, Function.comp_apply]
    have hs : stepLength n (e + 1) (z + stepLength n e z) = stepLength n e z := by
      unfold stepLength
      split_ifs <;> omega
    rw [hs] at h'
    rw [show wordPerm (parityLayer n e) ⟨bounce n z, bounce_lt n z⟩ =
        ⟨bounce n (z + stepLength n e z), bounce_lt n _⟩ from Fin.ext h, h',
      Nat.succ_mul, Nat.add_assoc, Nat.add_comm (stepLength n e z)]

/-- After `n + 1` alternating layers the order of the points is reversed. -/
theorem wordPerm_layeredWord (n e : ℕ) : wordPerm (layeredWord n e (n + 1)) = Fin.revPerm := by
  refine Equiv.ext fun p => Fin.ext ?_
  have hp : bounce n p = (p : ℕ) := by
    have := p.2
    rw [bounce, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hp' : (⟨bounce n p, bounce_lt n p⟩ : Fin (n + 1)) = p := Fin.ext hp
  have h := wordPerm_layeredWord_bounce (n := n) (n + 1) e (p : ℕ)
  rw [hp'] at h
  rw [h, Fin.revPerm_apply, Fin.val_rev]
  have hlt := p.2
  have : ((p : ℕ) + (n + 1) * stepLength n e p) % (2 * (n + 1)) = p + (n + 1) := by
    unfold stepLength
    split_ifs
    · rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
    · rw [show (p : ℕ) + (n + 1) * (2 * n + 1) = p + (n + 1) + 2 * (n + 1) * n by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [bounce, this]
  split_ifs <;> omega

/-- The number of naturals below `n` of a given parity. -/
theorem length_parityLayer (n e : ℕ) :
    (parityLayer n e).length = (n + (1 - e % 2)) / 2 := by
  have h : (parityLayer n e).map Fin.val =
      (List.range n).filter fun i => (i + e) % 2 = 0 := by
    rw [parityLayer, ← List.map_coe_finRange_eq_range, List.filter_map]
    rfl
  rw [← List.length_map Fin.val, h]
  clear h
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hn : (n + e) % 2 = 0 <;> simp [hn] <;> omega

/-- The length of `k` alternating layers on `n` indices. -/
theorem length_layeredWord (n k : ℕ) :
    ∀ e : ℕ, (layeredWord n e k).length =
      k / 2 * n + k % 2 * ((n + (1 - e % 2)) / 2) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [layeredWord]
  | one => simp [layeredWord, length_parityLayer]
  | more k ih _ =>
    intro e
    rw [show k + 2 = k + 1 + 1 from rfl, layeredWord, List.length_append, layeredWord,
      List.length_append, ih (e + 1 + 1), length_parityLayer, length_parityLayer,
      show (e + 1 + 1) % 2 = e % 2 by omega, show (k + 1 + 1) % 2 = k % 2 by omega,
      show (k + 1 + 1) / 2 = k / 2 + 1 by omega, Nat.succ_mul]
    generalize k / 2 * n = a, k % 2 * ((n + (1 - e % 2)) / 2) = b
    omega

/-- The number of inversions of the order-reversing permutation is the number of pairs. -/
theorem invCount_revPerm (n : ℕ) :
    2 * invCount (Fin.revPerm : Equiv.Perm (Fin (n + 1))) = n * (n + 1) := by
  have h : invCount (Fin.revPerm : Equiv.Perm (Fin (n + 1))) = ∑ b : Fin (n + 1), (b : ℕ) := by
    have : inversions (Fin.revPerm : Equiv.Perm (Fin (n + 1))) =
        Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 := by
      ext p
      simp [mem_inversions]
    rw [invCount, this, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.card_filter, ← Fin.card_Iio b]
    congr 1
    ext a
    simp
  rw [h, Fin.sum_univ_eq_sum_range (fun i => i), mul_comm, Finset.sum_range_id_mul_two,
    Nat.add_sub_cancel, mul_comm]

/-- The word of `n + 1` alternating layers is reduced. -/
theorem isReduced_layeredWord (n e : ℕ) : IsReduced (layeredWord n e (n + 1)) := by
  have h := invCount_revPerm n
  have hl := length_layeredWord n (n + 1) e
  rw [IsReduced, wordPerm_layeredWord, hl]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
      show (2 * j + (1 - e % 2)) / 2 = j by omega, one_mul]
    nlinarith
  · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1 + 1) % 2 = 0 by omega]
    nlinarith

section Identity

variable {G : Type*} [Monoid G]

/-- The product of alternating layers is the alternating product of the products of the two
layers. -/
theorem prod_map_layeredWord (x : Fin n → G) (k : ℕ) : ∀ e : ℕ,
    ((layeredWord n e k).map x).prod =
      (alternatingWord ((parityLayer n (e + 1)).map x).prod ((parityLayer n e).map x).prod
        k).prod := by
  induction k with
  | zero => intro e; simp [layeredWord, alternatingWord]
  | succ k ih =>
    intro e
    rw [layeredWord, List.map_append, List.prod_append, ih, alternatingWord_succ,
      List.concat_eq_append, List.prod_append, List.prod_singleton, parityLayer_add_two]

/-- **The bipartite braid identity.** For elements `x i` satisfying the braid relations of type
`A_n`, the products `P`, `Q` over the indices of the two parities satisfy the braid relation of
length `n + 1`. -/
theorem alternatingWord_prod_parityLayer (x : Fin n → G)
    (hcomm : ∀ i j : Fin n, (i : ℕ) + 2 ≤ j → x i * x j = x j * x i)
    (hbraid : ∀ i j : Fin n, (i : ℕ) + 1 = j → x i * x j * x i = x j * x i * x j) (e : ℕ) :
    (alternatingWord ((parityLayer n e).map x).prod ((parityLayer n (e + 1)).map x).prod
        (n + 1)).prod =
      (alternatingWord ((parityLayer n (e + 1)).map x).prod ((parityLayer n e).map x).prod
        (n + 1)).prod := by
  have h := matsumoto hcomm hbraid (isReduced_layeredWord n (e + 1)) (isReduced_layeredWord n e)
    (by rw [wordPerm_layeredWord, wordPerm_layeredWord])
  rwa [prod_map_layeredWord, prod_map_layeredWord, parityLayer_add_two] at h

end Identity

end Garside.Perm
