import Canon.Lemmas.Diagram.Detach
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.Diagram.ResolveCommute
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Cutting a list of pairs out of a pairing

Several pairs cut out of a pairing one after the other give the same pairing in whatever order
they are cut out, and close the same number of circles.

## Main results

* `Diagram.cutPairs_perm_and`: independence of the order.
* `Diagram.cutPairs_semiconj`: naturality in the pairing.
-/

namespace Diagram

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The pairing after the pairs of a list are cut out, the first pair first. -/
def cutPairs (e : α → α) : List (α × α) → α → α
  | [] => e
  | (a, b) :: l => cutPairs (detach e a b) l

/-- The number of pairs of a list that are arcs when they are cut out: the number of circles
that appear. -/
def cutCount (e : α → α) : List (α × α) → ℕ
  | [] => 0
  | (a, b) :: l => (if e a = b then 1 else 0) + cutCount (detach e a b) l

/-- The values of a pairing after one pair is cut out. -/
theorem detach_eq_ite {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) {a b : α}
    (hab : a ≠ b) (x : α) :
    detach e a b x = if x = a then b else if x = b then a else if x = e a then e b
      else if x = e b then e a else e x := by
  split_ifs with h1 h3 h4 h5
  · rw [h1, detach_left h2 h hab]
  · rw [h3, detach_right h hab]
  · rw [h4, detach_partner h2 h hab]
  · rw [h5, ← detach_partner h2 h hab, detach_detach h2]
  · exact detach_of_pair h2 rfl h1 (fun hh => h4 (by rw [← hh, h2])) h3
      (fun hh => h5 (by rw [← hh, h2]))

/-- The number of circles of two disjoint pairs does not depend on their order. -/
theorem count_detach_comm {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x)
    {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) :
    ((if e a = b then 1 else 0) + if detach e a b c = d then 1 else 0) =
      ((if e c = d then 1 else 0) + if detach e c d a = b then 1 else 0 : ℕ) := by
  rw [detach_eq_ite h2 h hab, detach_eq_ite h2 h hcd]
  grind

/-- The points of a list of pairs. -/
abbrev pairPoints (l : List (α × α)) : List α := l.flatMap fun p => [p.1, p.2]

/-- Permuting pairs without a point in common changes neither the pairing nor the count. -/
theorem cutPairs_perm_and {e : α → α} {l l' : List (α × α)} (hl : l.Perm l')
    (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x) (hn : (pairPoints l).Nodup) :
    cutPairs e l = cutPairs e l' ∧ cutCount e l = cutCount e l' := by
  induction hl generalizing e with
  | nil => exact ⟨rfl, rfl⟩
  | cons x hl ih =>
    obtain ⟨hx, ha, hb⟩ : _ ∧ _ ∧ _ := by
      simpa [pairPoints, List.nodup_cons] using hn
    have hn' : (pairPoints _).Nodup := hb
    obtain ⟨h₁, h₂⟩ := ih (detach_detach h2 x.1 x.2) (detach_ne h x.1 x.2) hn'
    exact ⟨h₁, congrArg (_ + ·) h₂⟩
  | swap x y l =>
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    simp only [pairPoints, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hn
    obtain ⟨⟨hcd, hca, hcb, -⟩, ⟨hda, hdb, -⟩, ⟨hab, -⟩, -⟩ := hn
    simp only [cutPairs, cutCount]
    rw [detach_detach_comm h2 h hcd hab hca hcb hda hdb]
    refine ⟨rfl, ?_⟩
    rw [← add_assoc, ← add_assoc, count_detach_comm h2 h hcd hab hca hcb hda hdb]
  | trans h₁₂ _ ih₁ ih₂ =>
    obtain ⟨a₁, b₁⟩ := ih₁ h2 h hn
    obtain ⟨a₂, b₂⟩ := ih₂ h2 h ((h₁₂.flatMap_right _).nodup hn)
    exact ⟨a₁.trans a₂, b₁.trans b₂⟩

/-- Cutting out a pair commutes with an injective map that carries one pairing to another. -/
theorem detach_semiconj {e : α → α} {e' : β → β} {φ : α → β} (hφ : φ.Injective)
    (he : ∀ x, e' (φ x) = φ (e x)) (a b x : α) :
    detach e' (φ a) (φ b) (φ x) = φ (detach e a b x) := by
  simp only [detach, he, hφ.swap_apply]

/-- Cutting out pairs and counting circles commute with such a map. -/
theorem cutPairs_semiconj {φ : α → β} (hφ : φ.Injective) :
    ∀ (l : List (α × α)) {e : α → α} {e' : β → β}, (∀ x, e' (φ x) = φ (e x)) →
      (∀ x, cutPairs e' (l.map (Prod.map φ φ)) (φ x) = φ (cutPairs e l x)) ∧
        cutCount e' (l.map (Prod.map φ φ)) = cutCount e l
  | [], _, _, he => ⟨he, rfl⟩
  | (a, b) :: l, e, e', he => by
    obtain ⟨h₁, h₂⟩ := cutPairs_semiconj hφ l
      (e := detach e a b) (e' := detach e' (φ a) (φ b)) (detach_semiconj hφ he a b)
    refine ⟨h₁, ?_⟩
    simp only [List.map_cons, Prod.map_apply, cutCount, h₂, he, hφ.eq_iff]

/-- The two points of every pair may be exchanged. -/
theorem cutPairs_map_swap :
    ∀ (l : List (α × α)) {e : α → α}, (∀ x, e (e x) = x) → (∀ x, e x ≠ x) →
      (∀ p ∈ l, p.1 ≠ p.2) →
      cutPairs e (l.map Prod.swap) = cutPairs e l ∧ cutCount e (l.map Prod.swap) = cutCount e l
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | (a, b) :: l, e, h2, h, hl => by
    obtain ⟨hab, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨h₁, h₂⟩ := cutPairs_map_swap l (detach_detach h2 a b) (detach_ne h a b) hl
    simp only [List.map_cons, Prod.swap_prod_mk, cutPairs, cutCount, detach_comm h2 h hab.symm, h₁,
      h₂, true_and, Nat.add_right_cancel_iff]
    exact if_congr ⟨fun hh => by rw [← hh, h2], fun hh => by rw [← hh, h2]⟩ rfl rfl

/-- Cutting out pairs one list after another. -/
theorem cutPairs_append (e : α → α) : ∀ l l' : List (α × α),
    cutPairs e (l ++ l') = cutPairs (cutPairs e l) l' ∧
      cutCount e (l ++ l') = cutCount e l + cutCount (cutPairs e l) l'
  | [], l' => ⟨rfl, (Nat.zero_add _).symm⟩
  | (a, b) :: l, l' => by
    obtain ⟨h₁, h₂⟩ := cutPairs_append (detach e a b) l l'
    exact ⟨h₁, by simp only [List.cons_append, cutCount, cutPairs, h₂, add_assoc]⟩

end Diagram
