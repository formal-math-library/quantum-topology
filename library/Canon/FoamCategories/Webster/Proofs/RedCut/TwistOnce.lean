/-
The twist of a strand whose colour is met only once.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.Strands

/-!
# The twist of a strand whose colour is met only once

Where a colour is met exactly once, the error terms of moving a strand of that colour through a
crossing vanish, as they need the colour twice. So the word across all strands carries the
diagrams under a first strand of that colour exactly to those under a last one.

## Main definitions

* `FloerLinks.Webster.RedCut.onceIdem`: the weights with the colour exactly once.

## Main statements

* `FloerLinks.Webster.RedCut.fullCycle_twist_onceIdem`: the exchange.
* `FloerLinks.Webster.RedCut.fullCycle_mul_addFirst`: the exchange under an idempotent.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {n : ℕ} {b : I}

variable (P n b) in
/-- The sum of the idempotents of the weights with the colour exactly once. -/
def onceIdem : SizeAlgebra P n := fun ν => if ν.1 b = 1 then 1 else 0

/-- The idempotent of one occurrence is central. -/
theorem commute_onceIdem (r : SizeAlgebra P n) : Commute (onceIdem P n b) r :=
  funext fun ν => by
    show onceIdem P n b ν * r ν = r ν * onceIdem P n b ν
    unfold onceIdem
    split_ifs <;> simp

/-- A sequence with the colour once is kept. -/
theorem E_mul_onceIdem {l : List I} (hl : l.count b = 1) :
    E P l * onceIdem P n b = E P l :=
  funext fun ν => by
    show E (n := n) P l ν * onceIdem P n b ν = E (n := n) P l ν
    by_cases h : (l : Multiset I) = Finsupp.toMultiset ν.1
    · have hν : ν.1 b = 1 := by
        rw [← Finsupp.count_toMultiset, ← h, Multiset.coe_count, hl]
      rw [onceIdem, if_pos hν, mul_one]
    · rw [E_apply_of_ne _ h, zero_mul]

/-- Two places do not both have a colour that is met once. -/
theorem colour_mul_colour_mul_onceIdem {a a' : ℕ} (h : a ≠ a') :
    colour P a b * colour P a' b * onceIdem P n b = 0 := by
  wlog hlt : a < a' generalizing a a'
  · rw [(commute_colour a a' b b).eq]
    exact this h.symm (by omega)
  refine ext_e fun ν s => ?_
  show colour (n := n) P a b ν * colour (n := n) P a' b ν * onceIdem P n b ν * e P s = 0 * e P s
  rw [zero_mul, onceIdem]
  split_ifs with hν
  swap
  · rw [mul_zero, zero_mul]
  rw [mul_one, mul_assoc, colour_mul_e, mul_ite, mul_zero, colour_mul_e]
  split_ifs with h2 h1
  · exfalso
    have hcount : s.1.count b = 1 := by
      rw [← Multiset.coe_count, s.2, Finsupp.count_toMultiset, hν]
    rw [← List.take_append_drop a' s.1, List.count_append] at hcount
    have e1 : b ∈ s.1.take a' :=
      List.mem_of_getElem? (i := a) (by rw [List.getElem?_take, if_pos hlt, h1])
    have e2 : b ∈ s.1.drop a' :=
      List.mem_of_getElem? (i := 0) (by rw [List.getElem?_drop, add_zero, h2])
    have := List.count_pos_iff.2 e1
    have := List.count_pos_iff.2 e2
    omega
  all_goals rfl

/-- The colour of a strand passes through the word that brings the first strand to its place. -/
theorem colour_mul_cycle {N m : ℕ} (hm : m < N) (i : I) :
    colour (n := N) P m i * cycle P m m = cycle P m m * colour P 0 i := by
  have key : ∀ d ≤ m, colour (n := N) P m i * cycle P m d = cycle P m d * colour P (m - d) i := by
    intro d hd
    induction d with
    | zero => simp [cycle]
    | succ d ih =>
      rw [cycle, ← mul_assoc, ih (by omega), mul_assoc, mul_assoc, T_mul_colour (by omega)]
      congr 2
      rw [show m - (d + 1) = m - 1 - d by omega, Equiv.swap_apply_left]
      congr 1
      omega
  simpa using key m le_rfl

/-- The colour in the middle of a word and one occurrence pass through its lower part. -/
theorem cycle_mul_colour_zero_mul_onceIdem {N m : ℕ} (hm : m < N) :
    cycle P m m * (colour P 0 b * onceIdem P N b) =
      colour P m b * onceIdem P N b * cycle P m m := by
  rw [← mul_assoc, ← colour_mul_cycle hm, mul_assoc, mul_assoc,
    (commute_onceIdem (cycle P m m)).eq]

variable [Fintype I]

/-- Where the colour is met once, no two neighbours have equal colours at it. -/
theorem sameColour_mul_colour_mul_onceIdem (c : ℕ) :
    sameColour P c * (colour P c b * onceIdem P n b) = 0 := by
  rw [sameColour, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(commute_colour c (c + 1) i i).eq, mul_assoc, ← mul_assoc (colour P c i), colour_mul_colour]
  split_ifs with h
  · subst h
    rw [← mul_assoc, colour_mul_colour_mul_onceIdem (by omega)]
  · rw [zero_mul, mul_zero]

/-- Where the colour is met once, crossings at it braid. -/
theorem braid_mul_colour_mul_onceIdem {c : ℕ} (hc : c + 2 < n) :
    (T P c * T P (c + 1) * T P c - T P (c + 1) * T P c * T P (c + 1)) *
      (colour P c b * onceIdem P n b) = 0 := by
  have hsplit : colour (n := n) P c b * onceIdem P n b =
      ∑ i, ∑ l, colour P c b * colour P (c + 1) i * colour P (c + 2) l * onceIdem P n b := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_colour (show c + 2 < n from hc), sum_colour (show c + 1 < n by omega), mul_one,
      mul_one]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_assoc, braid hc]
  split_ifs with h
  · subst h
    rw [mul_assoc, (commute_colour c (c + 1) b i).eq, mul_assoc (colour P (c + 1) i),
      mul_assoc (colour P (c + 1) i), colour_mul_colour_mul_onceIdem (by omega), mul_zero,
      mul_zero]
  · rw [zero_mul]

/-- An old dot moves through the word to the next position. -/
theorem X_old_mul_fullCycle_onceIdem {c : ℕ} (hc : c < n) :
    X P c * fullCycle P n * (colour P 0 b * onceIdem P (n + 1) b) =
      fullCycle P n * X P (c + 1) * (colour P 0 b * onceIdem P (n + 1) b) := by
  have hV : fullCycle P n = cycle P n (n - 1 - c) * T P c * cycle P c c := by
    have h := cycle_add (P := P) (N := n + 1) (m := n) (n - 1 - c) (c + 1)
    rw [show n - 1 - c + (c + 1) = n by omega, show n - (n - 1 - c) = c + 1 by omega,
      cycle_succ, ← mul_assoc] at h
    exact h
  have h1 : Commute (X (n := n + 1) P c) (cycle P n (n - 1 - c)) :=
    commute_cycle (by omega) fun _ _ _ => (commute_T_X (by omega) (by omega)).symm
  have h2 : Commute (X (n := n + 1) P (c + 1)) (cycle P c c) :=
    commute_cycle le_rfl fun _ _ _ => (commute_T_X (by omega) (by omega)).symm
  have hstep : X P c * fullCycle P n - fullCycle P n * X P (c + 1) =
      cycle P n (n - 1 - c) * sameColour P c * cycle P c c := by
    rw [hV, ← mul_assoc, ← mul_assoc, h1.eq, mul_assoc _ (X P c) (T P c),
      X_mul_T (by omega), mul_add, add_mul, mul_assoc _ (cycle P c c) (X P (c + 1)), ← h2.eq]
    simp only [mul_assoc]
    abel
  rw [← sub_eq_zero, ← sub_mul, hstep, mul_assoc,
    cycle_mul_colour_zero_mul_onceIdem (show c < n + 1 by omega), mul_assoc,
    ← mul_assoc (sameColour P c), sameColour_mul_colour_mul_onceIdem, zero_mul, mul_zero]

/-- An old crossing moves through the word to the next position. -/
theorem T_old_mul_fullCycle_onceIdem {c : ℕ} (hc : c + 1 < n) :
    T P c * fullCycle P n * (colour P 0 b * onceIdem P (n + 1) b) =
      fullCycle P n * T P (c + 1) * (colour P 0 b * onceIdem P (n + 1) b) := by
  have hV : fullCycle P n = cycle P n (n - 2 - c) * (T P (c + 1) * T P c) * cycle P c c := by
    have h := cycle_add (P := P) (N := n + 1) (m := n) (n - 2 - c) (c + 1 + 1)
    rw [show n - 2 - c + (c + 1 + 1) = n by omega, show n - (n - 2 - c) = c + 1 + 1 by omega,
      cycle_succ, cycle_succ, ← mul_assoc (T P (c + 1)), ← mul_assoc] at h
    exact h
  have h1 : Commute (T (n := n + 1) P c) (cycle P n (n - 2 - c)) :=
    commute_cycle (by omega) fun _ _ _ => commute_T (by omega)
  have h2 : Commute (T (n := n + 1) P (c + 1)) (cycle P c c) :=
    commute_cycle le_rfl fun _ _ _ => (commute_T (by omega)).symm
  have hstep : T P c * fullCycle P n - fullCycle P n * T P (c + 1) =
      cycle P n (n - 2 - c) * (T P c * T P (c + 1) * T P c - T P (c + 1) * T P c * T P (c + 1)) *
        cycle P c c := by
    rw [hV, ← mul_assoc, ← mul_assoc, h1.eq, mul_assoc _ (cycle P c c) (T P (c + 1)), ← h2.eq]
    simp only [mul_sub, sub_mul, mul_assoc]
  rw [← sub_eq_zero, ← sub_mul, hstep, mul_assoc,
    cycle_mul_colour_zero_mul_onceIdem (show c < n + 1 by omega), mul_assoc,
    ← mul_assoc (T P c * T P (c + 1) * T P c - T P (c + 1) * T P c * T P (c + 1)),
    braid_mul_colour_mul_onceIdem (show c + 2 < n + 1 by omega), zero_mul, mul_zero]

variable (b) in
/-- **The word across all strands carries a first strand of a colour met once to a last one.** -/
theorem fullCycle_twist_onceIdem (g : SizeAlgebra P n) :
    addStrand P n g * fullCycle P n * (colour P 0 b * onceIdem P (n + 1) b) =
      fullCycle P n * (addFirst P n b g * onceIdem P (n + 1) b) := by
  induction g using SizeAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    have h : addFirst P n b (r • (1 : SizeAlgebra P n)) = r • colour P 0 b := by
      rw [← addFirst_one]
      simp [addFirst_apply, addLast_apply]
    rw [h, smul_mul_assoc, one_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  | E l =>
    by_cases hl : l.length = n
    · rw [addStrand_E, if_pos hl, addFirst_E b hl, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_eq_single b]
      · rw [E_mul_fullCycle l b hl, mul_assoc, ← mul_assoc (E P (b :: l)), E_mul_colour,
          if_pos (by simp)]
      · intro j _ hj
        rw [E_mul_fullCycle l j hl, mul_assoc, ← mul_assoc (E P (j :: l)), E_mul_colour,
          if_neg (by simpa using hj), zero_mul, mul_zero]
      · simp
    · have h0 : E (n := n) P l = 0 := funext fun ν => E_apply_of_ne _ fun h =>
        hl (by simpa using (Seq.length_eq ⟨l, h⟩).trans ν.2)
      rw [h0, map_zero, map_zero, zero_mul, zero_mul, zero_mul, mul_zero]
  | X m hm =>
    rw [addStrand_X hm, addFirst_X b hm, X_old_mul_fullCycle_onceIdem hm]
    simp only [mul_assoc]
  | T m hm =>
    rw [addStrand_T hm, addFirst_T b hm, T_old_mul_fullCycle_onceIdem hm]
    simp only [mul_assoc]
  | add r s hr hs => simp only [map_add, add_mul, mul_add, hr, hs]
  | mul r s hr hs =>
    have hcol : colour P 0 b * addFirst P n b s = addFirst P n b s := by
      rw [← addFirst_one, ← map_mul, one_mul]
    rw [map_mul (addStrand P n), mul_assoc (addStrand P n r), mul_assoc (addStrand P n r), hs,
      map_mul (addFirst P n b)]
    conv_lhs => rw [← hcol, mul_assoc (colour P 0 b), ← (commute_onceIdem (addFirst P n b s)).eq,
      ← mul_assoc (colour P 0 b), ← mul_assoc, ← mul_assoc, hr, mul_assoc, mul_assoc,
      (commute_onceIdem (addFirst P n b s)).eq]
    simp only [mul_assoc]

/-- The colour is met once under a last strand of it over sequences without it. -/
theorem addLast_mul_onceIdem {O : Set (List I)} (hO : ∀ l ∈ O, b ∉ l) :
    addLast P n b (cornerIdem P n O) * onceIdem P (n + 1) b = addLast P n b (cornerIdem P n O) := by
  rw [cornerIdem_eq_sum P n, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hlen, h⟩ := mem_listsOfLength.1 hl
  rw [addLast_E b hlen]
  exact E_mul_onceIdem (by simp [List.count_eq_zero.2 (hO _ h)])

/-- The colour is met once under a first strand of it over sequences without it. -/
theorem addFirst_mul_onceIdem {O : Set (List I)} (hO : ∀ l ∈ O, b ∉ l) :
    addFirst P n b (cornerIdem P n O) * onceIdem P (n + 1) b =
      addFirst P n b (cornerIdem P n O) := by
  rw [cornerIdem_eq_sum P n, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨hlen, h⟩ := mem_listsOfLength.1 hl
  rw [addFirst_E b hlen]
  exact E_mul_onceIdem (by simp [List.count_eq_zero.2 (hO _ h)])

/-- **The exchange under sequences without the colour.** -/
theorem fullCycle_mul_addFirst {O : Set (List I)} (hO : ∀ l ∈ O, b ∉ l) {g : SizeAlgebra P n}
    (hg : g * cornerIdem P n O = g) :
    fullCycle P n * addFirst P n b g = addLast P n b g * fullCycle P n := by
  have h₁ : addFirst P n b g * onceIdem P (n + 1) b = addFirst P n b g := by
    rw [← hg, map_mul, mul_assoc, addFirst_mul_onceIdem hO]
  have h₂ : addLast P n b g * onceIdem P (n + 1) b = addLast P n b g := by
    rw [← hg, map_mul, mul_assoc, addLast_mul_onceIdem hO]
  calc fullCycle P n * addFirst P n b g
      = addStrand P n g * fullCycle P n * (colour P 0 b * onceIdem P (n + 1) b) := by
        rw [fullCycle_twist_onceIdem, h₁]
    _ = addLast P n b g * fullCycle P n * onceIdem P (n + 1) b := by
        rw [← mul_assoc, mul_assoc (addStrand P n g), ← colour_mul_fullCycle, addLast_apply]
        simp only [mul_assoc]
    _ = addLast P n b g * fullCycle P n := by
        rw [mul_assoc, ← (commute_onceIdem (fullCycle P n)).eq, ← mul_assoc, h₂]

end FloerLinks.Webster.RedCut

end
