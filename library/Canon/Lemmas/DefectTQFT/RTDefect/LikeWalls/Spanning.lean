/-
Spanning trees as lists.
-/
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Spanning trees as lists

* `DefectTQFT.RTDefect.exists_spanning`: the points that are joined to one of them are listed so
  that each of them hangs on a later one.
-/

namespace DefectTQFT.RTDefect

/-- The points of a finite set to which one comes from one of them are listed so that each of them
but the last one hangs on a later one. -/
theorem exists_spanning {α : Type*} {r : α → α → Prop} {A : Set α} (hA : A.Finite) {a : α}
    (ha : a ∈ A) (h : ∀ b ∈ A, Relation.ReflTransGen (fun u v => v ∈ A ∧ r u v) a b) :
    ∃ (T : List α) (f : α → α), T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A) ∧
      (∀ w l, w :: l <:+ T → l ≠ [] → f w ∈ l ∧ r (f w) w) ∧ ∀ w, [w] <:+ T → f w = w := by
  classical
  suffices H : ∀ (n : ℕ) (T : List α) (f : α → α), A.ncard ≤ T.length + n → T.Nodup → a ∈ T →
      (∀ v ∈ T, v ∈ A) → (∀ w l, w :: l <:+ T → l ≠ [] → f w ∈ l ∧ r (f w) w) →
      (∀ w, [w] <:+ T → f w = w) → ∃ (T : List α) (f : α → α), T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A) ∧
        (∀ w l, w :: l <:+ T → l ≠ [] → f w ∈ l ∧ r (f w) w) ∧ ∀ w, [w] <:+ T → f w = w by
    refine H _ [a] id (Nat.le_add_left ..) (List.nodup_singleton a) (List.mem_singleton_self a)
      (by simpa) ?_ fun _ _ => rfl
    intro w l h hl
    simp_all [List.suffix_cons_iff]
  intro n
  induction n with
  | zero =>
    intro T f hn hT haT hTA hf hr
    refine ⟨T, f, hT, fun v => ⟨hTA v, fun hv => ?_⟩, hf, hr⟩
    have := Set.eq_of_subset_of_ncard_le (s := (T.toFinset : Set α)) (by simpa [Set.subset_def])
      (by rwa [Set.ncard_coe_finset, List.toFinset_card_of_nodup hT]) hA
    simpa using this.ge hv
  | succ n ih =>
    intro T f hn hT haT hTA hf hr
    by_cases hAT : ∀ v ∈ A, v ∈ T
    · exact ⟨T, f, hT, fun v => ⟨hTA v, hAT v⟩, hf, hr⟩
    push Not at hAT
    obtain ⟨b, hb, hbT⟩ := hAT
    obtain ⟨u, v, hu, hv, hvA, huv⟩ : ∃ u v, u ∈ T ∧ v ∉ T ∧ v ∈ A ∧ r u v := by
      have := h b hb
      clear hb
      induction this with
      | refl => exact absurd haT hbT
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ T
        · exact ⟨b, c, hb, hbT, hbc⟩
        · exact ih hb
    refine ih (v :: T) (Function.update f v u) (by rw [List.length_cons]; omega)
      (List.nodup_cons.2 ⟨hv, hT⟩) (List.mem_cons_of_mem _ haT) (by simpa [hvA] using hTA) ?_ ?_
    · intro w l hwl hl
      rw [List.suffix_cons_iff] at hwl
      obtain hwl | hwl := hwl
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hwl
        simpa using ⟨hu, huv⟩
      · have hw : w ≠ v := ne_of_mem_of_not_mem (hwl.subset (List.mem_cons_self ..)) hv
        rw [Function.update_of_ne hw]
        exact hf w l hwl hl
    · intro w hw
      rw [List.suffix_cons_iff] at hw
      obtain hw | hw := hw
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        simp at hu
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem (hw.subset (List.mem_cons_self ..)) hv)]
        exact hr w hw

end DefectTQFT.RTDefect
