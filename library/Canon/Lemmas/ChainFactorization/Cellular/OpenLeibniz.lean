/-
Splitting the items of a list.
-/
import Canon.Lemmas.ChainFactorization.Cellular.OpenGlue
import Canon.Lemmas.ChainFactorization.Cellular.Quotient

/-!
# Splitting the items of a list

The ways of splitting an item commute with renaming slots, and those of a concatenation are those
of either part, the sign of the degree of the first part in front of the second.

* `ChainFactorization.CellList.splitTerms_natural`: splitting and renaming.
* `ChainFactorization.CellList.splitList_append`: splitting a concatenation.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {W CI OI OO W' CI' OI' OO' : Type} {α β γ : OpenClosedBoundary L}

/-- Cutting commutes with mapping the letters. -/
theorem cuts_map {E E' : Type*} (f : E → E') (w : List E) :
    cuts (w.map f) = (cuts w).map (Prod.map (List.map f) (Prod.map (List.map f) (List.map f))) := by
  simp only [cuts, List.length_map, List.map_flatMap, List.map_map, Function.comp_def,
    Prod.map_apply, List.map_take, List.map_drop]

/-- The brane after the last slot does not depend on the names of the slots. -/
theorem lastBrane_map (g : ℕ → ℕ) (w : List (ℕ × Option L)) :
    lastBrane (w.map (Prod.map g id)) = lastBrane w := by
  simp [lastBrane, Option.bind_map]

/-- An item without word does not split. -/
theorem splitTerms_eq_nil (d : ℤ) (x : CellItem L W CI OI OO) (h : x.word = []) :
    x.splitTerms d = [] := by
  cases x <;> simp_all [CellItem.word, splitTerms, cuts]

/-- Splitting commutes with a renaming that keeps the two new slots, changing indices as well. -/
theorem splitTerms_natural (d : ℤ) {g : ℕ → ℕ} (h0 : g 0 = 0) (h1 : g 1 = 1)
    (F : CellItem L W CI OI OO → Option (CellItem L W' CI' OI' OO'))
    (hdisc : ∀ w, F (.disc w) = some (.disc (w.map (Prod.map g id))))
    (hedge : ∀ a b, F (.edge a b) = some (.edge (g a) (g b))) (w : List (ℕ × Option L)) :
    (CellItem.disc (w.map (Prod.map g id))).splitTerms d =
        ((CellItem.disc w).splitTerms d).map (Prod.map id (List.filterMap F)) ∧
      ∀ c c', (∀ v, F (.annulus c v) = some (.annulus c' (v.map (Prod.map g id)))) →
        (CellItem.annulus c' (w.map (Prod.map g id))).splitTerms d =
          ((CellItem.annulus c w).splitTerms d).map (Prod.map id (List.filterMap F)) := by
  refine ⟨?_, fun c c' hann => ?_⟩
  · simp only [splitTerms, cuts_map, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun ⟨P, B, R⟩ _ => ?_
    simp only [Function.comp_apply, Prod.map_apply, List.length_map, ne_eq, List.map_eq_nil_iff]
    split <;> simp [splitWord, lastBrane_map, hdisc, hedge, h0, h1]
  · simp only [splitTerms, cuts_map, List.filterMap_map, List.map_filterMap, List.map_append]
    refine congrArg₂ (· ++ ·) (List.filterMap_congr fun ⟨P, B, R⟩ _ => ?_)
      (List.filterMap_congr fun ⟨P, B, R⟩ _ => ?_) <;>
    · have hPB : lastBrane (P.map (Prod.map g id) ++ B.map (Prod.map g id)) =
        lastBrane (P ++ B) := by
        rw [← List.map_append, lastBrane_map]
      simp only [Function.comp_apply, Prod.map_apply, List.length_map, ne_eq, List.map_eq_nil_iff,
        ← List.map_append]
      split <;> simp [splitWord, lastBrane_map, hdisc, hedge, hann, hPB, h0, h1]

/-- The terms of splitting a list in two parts. -/
theorem splitList_append (d : ℤ) (A B : List (CellItem L W CI OI OO)) :
    splitList d (A ++ B) = (splitList d A).map (fun t => (t.1, t.2 ++ B)) ++
      (splitList d B).map fun t => ((A.map (CellItem.degree d)).sum + t.1, A ++ t.2) := by
  induction A with
  | nil => simp [splitList]
  | cons x A ih => simp [splitList, ih, Function.comp_def, add_assoc]

/-- Splitting commutes with a partial map of items that commutes with splitting each item and
keeps degrees, the dropped items having degree `0`. -/
theorem splitList_filterMap (d : ℤ)
    (F : CellItem L W CI OI OO → Option (CellItem L W' CI' OI' OO'))
    (l : List (CellItem L W CI OI OO))
    (h : ∀ x ∈ l, (∀ y, F x = some y → y.degree d = x.degree d ∧
        y.splitTerms d = (x.splitTerms d).map (Prod.map id (List.filterMap F))) ∧
      (F x = none → x.degree d = 0 ∧ x.splitTerms d = [])) :
    splitList d (l.filterMap F) = (splitList d l).map (Prod.map id (List.filterMap F)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨hs, hn⟩ := h x List.mem_cons_self
    cases hx : F x with
    | none =>
      obtain ⟨hd, he⟩ := hn hx
      simp [splitList, hx, ih, he, hd, Function.comp_def]
    | some y =>
      obtain ⟨hd, he⟩ := hs y hx
      simp [splitList, hx, ih, he, hd, Function.comp_def, List.filterMap_append]

/-- Splitting keeps the incoming open boundaries. -/
theorem openInIndex_splitList (d : ℤ) (l : List (CellItem L W CI OI OO)) :
    ∀ t ∈ splitList d l, t.2.filterMap openInIndex = l.filterMap openInIndex := by
  induction l with
  | nil => simp [splitList]
  | cons x l ih =>
    intro t ht
    simp only [splitList, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [List.filterMap_append, List.filterMap_cons]
      cases x <;> simp only [splitTerms, List.not_mem_nil, List.mem_append,
        List.mem_filterMap] at hu
      · obtain ⟨⟨P, B, R⟩, -, hu⟩ := hu
        split at hu <;> simp at hu
        simp [← hu, openInIndex]
      · rcases hu with ⟨⟨P, B, R⟩, -, hu⟩ | ⟨⟨P, B, R⟩, -, hu⟩ <;>
        · split at hu <;> simp at hu
          simp [← hu, openInIndex]
    · simp [List.filterMap_cons, ih u hu]

/-- Renaming slots keeps degrees. -/
theorem degree_rename (d : ℤ) (f : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    (CellItem.degree d ∘ mapSlots f) x = CellItem.degree d x := by
  cases x <;> simp [mapSlots, CellItem.degree, cellDim, detCount]

end ChainFactorization.CellList
