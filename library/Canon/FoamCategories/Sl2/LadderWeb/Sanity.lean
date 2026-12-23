/-
Tests for ladder webs of `sl_2`.
-/
import Canon.FoamCategories.Sl2.LadderWeb
import Canon.Lemmas.FoamCategories.Sl2.MoveIsos
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Tests for ladder webs of `sl_2`

* The rungs at explicit labels: the direction of `E` and `F`, the labels `1` and `2`, and the
  zero object outside `{0, 1, 2}`.
* The labels are `0`, `1`, `2`.
* A rung preserves the sum of the labels and changes only its two uprights; the objects of one
  sum `N`, the zero object among them, are closed under rungs and are the source's objects.
* A single rung followed by the opposite one returns to the labels; two equal single rungs move
  what one double rung moves.
* There are one `E` and one `F` at each node, and one rung for each of them and each label `1`,
  `2`.
* A rung changes the weight by the simple root of its step, rungs at different nodes commute on
  labels, and the two orders of `E` and `F` at a node differ as the relation of `sl_2` says.
* As foams, the webs of `F_j E_i` and `E_i F_j` are isomorphic, so are those of `E F` and `F E` at
  weight `0`, `E F` at weight `1` is the identity web, and at weight `2` it is the sum of the
  identity webs shifted by `1` and by `-1`.
-/

namespace FoamCat.Sl2.LadderWebSanity

/-- `(1, 0)` moves a unit from the upright `1` to the upright `0`. -/
theorem act_single_left :
    (Rung.single ((1, 0) : Step 2)).act (some ![1, 1]) = some ![2, 0] ∧
      (Rung.single ((1, 0) : Step 2)).act (some ![0, 2]) = some ![1, 1] ∧
      (Rung.single ((1, 0) : Step 2)).act (some ![0, 1]) = some ![1, 0] := by
  decide

/-- `(-1, 0)` moves a unit from the upright `0` to the upright `1`. -/
theorem act_single_right :
    (Rung.single ((-1, 0) : Step 2)).act (some ![1, 1]) = some ![0, 2] ∧
      (Rung.single ((-1, 0) : Step 2)).act (some ![2, 1]) = some ![1, 2] := by
  decide

/-- A rung labelled `2` moves two units. -/
theorem act_double :
    (Rung.double ((1, 0) : Step 2)).act (some ![0, 2]) = some ![2, 0] ∧
      (Rung.double ((-1, 0) : Step 2)).act (some ![2, 0]) = some ![0, 2] := by
  decide

/-- A ladder that would need a label outside `{0, 1, 2}` is the zero object, for either end. -/
theorem act_zero :
    (Rung.single ((1, 0) : Step 2)).act (some ![2, 1]) = none ∧
      (Rung.single ((1, 0) : Step 2)).act (some ![1, 0]) = none ∧
      (Rung.double ((1, 0) : Step 2)).act (some ![0, 1]) = none ∧
      (Rung.double ((1, 0) : Step 2)).act (some ![1, 2]) = none := by
  decide

/-- On three uprights the rung at the node `1` leaves the upright `0` alone. -/
theorem act_node_one :
    (Rung.single ((1, 1) : Step 3)).act (some ![2, 0, 1]) = some ![2, 1, 0] ∧
      (Rung.single ((-1, 1) : Step 3)).act (some ![0, 1, 1]) = some ![0, 0, 2] := by
  decide

/-- The label of a rung and its step. -/
theorem label_step (a : Step 4) :
    (Rung.single a).label = 1 ∧ (Rung.double a).label = 2 ∧ (Rung.single a).step = a ∧
      (Rung.double a).step = a :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two uprights of a step are neighbours, the left one with the smaller number. -/
theorem left_right :
    Step.left ((1, 1) : Step 3) = 1 ∧ Step.right ((1, 1) : Step 3) = 2 ∧
      Step.source ((1, 1) : Step 3) = 2 ∧ Step.target ((1, 1) : Step 3) = 1 ∧
      Step.source ((-1, 1) : Step 3) = 1 ∧ Step.target ((-1, 1) : Step 3) = 2 := by
  decide

/-- Labels are conserved: the sum is unchanged, checked on every rung and every sequence for
three uprights. -/
theorem sum_preserved :
    ∀ (e : ℤˣ) (i : Fin 2) (ℓ : Labels 3),
      (∀ ℓ', (Rung.single ((e, i) : Step 3)).act (some ℓ) = some ℓ' →
        ∑ j, (ℓ' j : ℕ) = ∑ j, (ℓ j : ℕ)) ∧
      ∀ ℓ', (Rung.double ((e, i) : Step 3)).act (some ℓ) = some ℓ' →
        ∑ j, (ℓ' j : ℕ) = ∑ j, (ℓ j : ℕ) := by
  decide +kernel

/-- For all numbers of uprights a rung keeps the sum of the labels, and changes no upright but
its two. -/
theorem act_keeps_sum : ∀ (m : ℕ) (l : Rung m) (ℓ ℓ' : Labels m), l.act (some ℓ) = some ℓ' →
    ∑ j, (ℓ' j : ℕ) = ∑ j, (ℓ j : ℕ) ∧
      ∀ j, j ≠ l.step.source → j ≠ l.step.target → ℓ' j = ℓ j := by
  intro m l ℓ ℓ' h
  have hst := l.step.source_ne_target
  simp only [Rung.act] at h
  split_ifs at h with hc
  · obtain rfl := Option.some.inj h
    refine ⟨?_, fun j h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]⟩
    have key := Fintype.sum_congr
      (fun j => (Function.update (Function.update ℓ l.step.source
          ⟨ℓ l.step.source - l.label, by omega⟩) l.step.target
          ⟨ℓ l.step.target + l.label, by omega⟩ j : ℕ) + if j = l.step.source then l.label else 0)
      (fun j => (ℓ j : ℕ) + if j = l.step.target then l.label else 0) fun j => by
        rcases eq_or_ne j l.step.target with rfl | h1
        · simp [hst.symm]
        · rcases eq_or_ne j l.step.source with rfl | h2
          · simp [h1]; omega
          · simp [h1, h2]
    simpa [Finset.sum_add_distrib] using key

/-- The source's objects for one `N`, the sequences `a_1, …, a_m` with entries `0`, `1`, `2` of
sum `N` and a zero object, are the zero object and the sequences of labels of sum `N`: any ladder
leads from one of them to one of them. -/
theorem source_objects : ∀ (m N : ℕ),
    (∀ a : Fin m → ℕ, (∀ j, a j ≤ 2) → ∑ j, a j = N →
      ∃! ℓ : Labels m, ∑ j, (ℓ j : ℕ) = N ∧ ∀ j, (ℓ j : ℕ) = a j) ∧
    ∀ (w : List (Rung m)) (x : Option (Labels m)), (∀ ℓ ∈ x, ∑ j, (ℓ j : ℕ) = N) →
      ∀ ℓ ∈ w.foldr Rung.act x, ∑ j, (ℓ j : ℕ) = N := by
  intro m N
  refine ⟨fun a ha hN => ⟨fun j => ⟨a j, Nat.lt_succ_of_le (ha j)⟩, ⟨hN, fun _ => rfl⟩,
    fun ℓ hℓ => funext fun j => Fin.ext (hℓ.2 j)⟩, fun w x hx => ?_⟩
  induction w with
  | nil => exact hx
  | cons l w ih =>
    intro ℓ hℓ
    rw [List.foldr_cons] at hℓ
    cases hy : w.foldr Rung.act x with
    | none => rw [hy] at hℓ; cases hℓ
    | some ℓ₀ =>
      rw [hy] at hℓ
      exact (act_keeps_sum m l ℓ₀ ℓ hℓ).1.trans (ih ℓ₀ hy)

/-- For two uprights the objects of sum `2` are `(0, 2)`, `(1, 1)` and `(2, 0)`, and no sequence
has sum `5`. -/
theorem objects_two : ∀ ℓ : Labels 2,
    ((ℓ 0 : ℕ) + ℓ 1 = 2 ↔ ℓ = ![0, 2] ∨ ℓ = ![1, 1] ∨ ℓ = ![2, 0]) ∧ (ℓ 0 : ℕ) + ℓ 1 ≠ 5 := by
  decide

/-- A rung followed by the opposite one returns to the labels. -/
theorem act_reverse : ∀ (e : ℤˣ) (ℓ : Labels 2),
    (Rung.single ((e, 0) : Step 2)).act (some ℓ) ≠ none →
      (Rung.single (Step.reverse ((e, 0) : Step 2))).act
        ((Rung.single ((e, 0) : Step 2)).act (some ℓ)) = some ℓ := by
  decide +kernel

/-- Two rungs labelled `1` move the units of one rung labelled `2`. -/
theorem act_single_single : ∀ (e : ℤˣ) (ℓ : Labels 2),
    (Rung.single ((e, 0) : Step 2)).act ((Rung.single ((e, 0) : Step 2)).act (some ℓ)) =
      (Rung.double ((e, 0) : Step 2)).act (some ℓ) := by
  decide +kernel

/-- The zero object stays zero. -/
theorem act_none_word (l l' : Rung 3) : l.act (l'.act none) = none := rfl

/-- There are two steps at each node between neighbouring uprights, one in each direction. -/
theorem card_step (m : ℕ) : Nat.card (Step m) = 2 * (m - 1) := by
  simp [Step, Nat.card_eq_fintype_card, Fintype.card_prod]

/-- Each of the `m` uprights has three possible labels. -/
theorem labels_card (m : ℕ) : Nat.card (Labels m) = 3 ^ m := by
  simp [Labels, Nat.card_eq_fintype_card]

/-- The rungs are the pairs of a step and a label `1` or `2`. -/
theorem existsUnique_rung {m : ℕ} (a : Step m) :
    (∀ l : Rung m, l.label = 1 ∨ l.label = 2) ∧
      ∀ k, k = 1 ∨ k = 2 → ∃! l : Rung m, l.step = a ∧ l.label = k := by
  refine ⟨fun l => by cases l <;> simp [Rung.label], ?_⟩
  rintro k (rfl | rfl)
  · exact ⟨.single a, ⟨rfl, rfl⟩, fun l ⟨h, h'⟩ => by cases l <;> simp_all [Rung.step, Rung.label]⟩
  · exact ⟨.double a, ⟨rfl, rfl⟩, fun l ⟨h, h'⟩ => by cases l <;> simp_all [Rung.step, Rung.label]⟩

/-- A rung of `E` at the node `i`, labelled `k`, raises the difference of the labels at `i` and
`i + 1` by `2 k` and lowers it by `k` at a neighbouring node; one of `F` does the opposite. -/
theorem weight_act : ∀ (e : ℤˣ) (ℓ : Labels 3),
    (∀ ℓ', (Rung.single ((e, 0) : Step 3)).act (some ℓ) = some ℓ' →
      (ℓ' 0 : ℤ) - ℓ' 1 = (ℓ 0 : ℤ) - ℓ 1 + 2 * e ∧ (ℓ' 1 : ℤ) - ℓ' 2 = (ℓ 1 : ℤ) - ℓ 2 - e) ∧
    ∀ ℓ', (Rung.double ((e, 0) : Step 3)).act (some ℓ) = some ℓ' →
      (ℓ' 0 : ℤ) - ℓ' 1 = (ℓ 0 : ℤ) - ℓ 1 + 4 * e ∧
        (ℓ' 1 : ℤ) - ℓ' 2 = (ℓ 1 : ℤ) - ℓ 2 - 2 * e := by
  decide +kernel

/-- `E` at a node and `F` at another commute on labels. -/
theorem act_comm : ∀ ℓ : Labels 3,
    (Rung.single ((1, 0) : Step 3)).act ((Rung.single ((-1, 1) : Step 3)).act (some ℓ)) =
        (Rung.single ((-1, 1) : Step 3)).act ((Rung.single ((1, 0) : Step 3)).act (some ℓ)) ∧
      (Rung.single ((-1, 0) : Step 3)).act ((Rung.single ((1, 1) : Step 3)).act (some ℓ)) =
        (Rung.single ((1, 1) : Step 3)).act ((Rung.single ((-1, 0) : Step 3)).act (some ℓ)) := by
  decide +kernel

/-- `E F` and `F E` at a node both return to the labels or are zero, and over weight `0` both or
neither is zero; over positive weight only `E F` survives, over negative weight only `F E`. -/
theorem act_ef_fe : ∀ ℓ : Labels 2,
    let ef := (Rung.single ((1, 0) : Step 2)).act ((Rung.single ((-1, 0) : Step 2)).act (some ℓ))
    let fe := (Rung.single ((-1, 0) : Step 2)).act ((Rung.single ((1, 0) : Step 2)).act (some ℓ))
    ((ℓ 1 : ℕ) < ℓ 0 → ef = some ℓ ∧ fe = none) ∧
      ((ℓ 0 : ℕ) < ℓ 1 → fe = some ℓ ∧ ef = none) ∧
      (ℓ 0 = ℓ 1 → ef = fe) := by
  decide +kernel

/-- The isomorphisms of ladder webs as foams: `F_j E_i ≅ E_i F_j`; at weight `0` on `1, 1`
`E F ≅ F E`; at weight `1` the web of `E F` is the identity web, and at weight `2` it is the sum
of its shifts by `1` and `-1`. -/
theorem ladder_isomorphisms (x : Option (Labels 3)) :
    LadderIso x [.single ((1, 0) : Step 3), .single (-1, 1)]
        [.single (-1, 1), .single (1, 0)] ∧
      LadderIso (some ![1, 1]) [.single ((1, 0) : Step 2), .single (-1, 0)]
        [.single (-1, 0), .single (1, 0)] ∧
      LadderIso (some ![1, 0]) [.single ((1, 0) : Step 2), .single (-1, 0)] [] ∧
      LadderIso (some ![2, 1]) [.single ((1, 0) : Step 2), .single (-1, 0)] [] ∧
      SplitsTwo (some ![2, 0]) [.single ((1, 0) : Step 2), .single (-1, 0)] [] :=
  ⟨ladderIso_exchange _ _ (by decide) (by decide), ladderIso_square _ rfl rfl,
    ladderIso_tube (by decide), ladderIso_tube (by decide), splitsTwo_circle rfl rfl⟩

end FoamCat.Sl2.LadderWebSanity
