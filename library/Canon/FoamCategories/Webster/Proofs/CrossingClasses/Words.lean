import Canon.Lemmas.FloerLinks.Webster.WordVectors
import Canon.FoamCategories.Webster.Proofs.RedOrder.CrossingValueGdim
import Canon.FoamCategories.Webster.Proofs.RedOrder.OrderedReds
import Canon.Bridge.Proofs.Stendhal.Word

/-!
# The words of triples in groups of black strands

The colours of the strands of a Stendhal triple are the black strands on the left of all red ones,
followed by the word of its groups of black strands.  A renaming of the red colours renames those
of the groups.

## Main results

* `FloerLinks.Webster.colours_word_eq`: the colours of a triple.
* `FloerLinks.Webster.valueScale_map`: the scale of a word with renamed red colours.
-/

universe u

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.StendhalTriple QuantumGroup
open Canon.Stendhal (colours redCount)

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

/-- Renamed red colours of a word of groups are those of the groups. -/
theorem map_groupWord (σ : ℕ → ℕ) : ∀ (ns : List ℕ) (B : List (List I)),
    (groupWord ns B).map (Sum.map id σ) = groupWord (ns.map σ) B
  | [], _ => rfl
  | m :: ns, B => by
    rw [groupWord, List.map_append, map_groupWord σ ns, List.map_cons, List.map_map]
    rfl

/-- The weight of a word with renamed red colours. -/
theorem lettersWeight_map (C : CartanDatum I) (L : ℕ → I → ℤ) (σ : ℕ → ℕ) :
    ∀ s : List (I ⊕ ℕ), lettersWeight C L (s.map (Sum.map id σ)) = lettersWeight C (L ∘ σ) s
  | [] => rfl
  | a :: s => by
    rw [List.map_cons, lettersWeight_cons, lettersWeight_cons, lettersWeight_map C L σ s]
    rcases a with i | m <;> rfl

/-- The scale of a word with renamed red colours. -/
theorem valueScale_map (C : CartanDatum I) (L : ℕ → I → ℤ) (σ : ℕ → ℕ) (N : ℤ) :
    ∀ s : List (I ⊕ ℕ), RedOrder.valueScale C L N (s.map (Sum.map id σ)) =
      RedOrder.valueScale C (L ∘ σ) N s
  | [] => rfl
  | .inl j :: s => by
    rw [List.map_cons, Sum.map_inl, RedOrder.valueScale, RedOrder.valueScale,
      valueScale_map C L σ N s, lettersWeight_map C L σ s]
    rfl
  | .inr m :: s => by
    rw [List.map_cons, Sum.map_inr, RedOrder.valueScale, RedOrder.valueScale,
      valueScale_map C L σ N s]

variable {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} (s : StendhalTriple ls ν)

/-- The red strands left of a black strand between two red ones. -/
theorem kappaCount_eq_of_between {m a : ℕ} (hm : m ≤ l) (ha : a < kappaOrCard s m)
    (hb : ∀ m' : Fin l, (m' : ℕ) + 1 = m → (s.kappa m' : ℕ) ≤ a) :
    kappaCount s.kappa a = m := by
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · have hml : m < l := h.trans_le (kappaCount_le _ _)
    have := (kappa_le_iff s.kappa a ⟨m, hml⟩).2 h
    rw [kappaOrCard, dif_pos hml] at ha
    omega
  · have := (kappa_le_iff s.kappa a ⟨m - 1, by omega⟩).1 (hb ⟨m - 1, by omega⟩ (by simp; omega))
    simp at this
    omega

/-- The strands from one red strand to the next. -/
theorem take_word_succ {m : ℕ} (hm : m < l) :
    s.word.take (kappaOrCard s (m + 1) + (m + 1)) =
      s.word.take (kappaOrCard s m + m) ++ none :: (blacksAfter s m).map some := by
  have hk := kappaOrCard_le_succ s m
  have hc := kappaOrCard_le_card s (m + 1)
  have hlen := length_word s
  have hseg : (s.word.drop (kappaOrCard s m + m)).take
      (kappaOrCard s (m + 1) + (m + 1) - (kappaOrCard s m + m)) =
      none :: (blacksAfter s m).map some := by
    refine List.ext_getElem? fun p => ?_
    rw [List.getElem?_take]
    rcases p with _ | p
    · rw [if_pos (by omega), List.getElem?_drop, List.getElem?_cons_zero, Nat.add_zero,
        kappaOrCard, dif_pos hm]
      exact getElem?_redPos s ⟨m, hm⟩
    · rw [List.getElem?_cons_succ, List.getElem?_map, blacksAfter, List.getElem?_take]
      by_cases hp : p < kappaOrCard s (m + 1) - kappaOrCard s m
      · rw [if_pos (by omega), if_pos hp, List.getElem?_drop, List.getElem?_drop,
          List.getElem?_ofFn, dif_pos (by omega : kappaOrCard s m + p < Multiset.card ν)]
        have hcount : kappaCount s.kappa (kappaOrCard s m + p) = m + 1 :=
          kappaCount_eq_of_between s hm (by omega) fun m' hm' => by
            rw [show m' = ⟨m, hm⟩ from Fin.ext (Nat.succ_injective hm'), kappaOrCard, dif_pos hm]
            exact Nat.le_add_right _ _
        have h := getElem?_blackPos s ⟨kappaOrCard s m + p, by omega⟩
        rw [blackPos] at h
        simp only [hcount] at h
        rw [show kappaOrCard s m + m + (p + 1) = kappaOrCard s m + p + (m + 1) by omega, h]
        rfl
      · rw [if_neg (by omega), if_neg hp]
        rfl
  rw [show kappaOrCard s (m + 1) + (m + 1) = kappaOrCard s m + m +
    (kappaOrCard s (m + 1) + (m + 1) - (kappaOrCard s m + m)) by omega, List.take_add, hseg]

/-- The strands left of all red ones. -/
theorem take_word_zero :
    s.word.take (kappaOrCard s 0) =
      ((List.ofFn s.seq.1).take (kappaOrCard s 0)).map some := by
  have hc := kappaOrCard_le_card s 0
  refine List.ext_getElem? fun p => ?_
  rw [List.getElem?_map, List.getElem?_take, List.getElem?_take]
  by_cases hp : p < kappaOrCard s 0
  · rw [if_pos hp, if_pos hp, List.getElem?_ofFn, dif_pos (by omega : p < Multiset.card ν)]
    have hcount : kappaCount s.kappa p = 0 :=
      kappaCount_eq_of_between s (Nat.zero_le _) hp fun m' hm' => absurd hm' (Nat.succ_ne_zero _)
    have h := getElem?_blackPos s ⟨p, by omega⟩
    rw [blackPos] at h
    simp only [hcount, Nat.add_zero] at h
    rw [h]
    rfl
  · rw [if_neg hp, if_neg hp]
    rfl

/-- The red strands left of a position between two red ones. -/
theorem redCount_take_word {m : ℕ} (hm : m < l) :
    redCount (s.word.take (kappaOrCard s m + m)) = m := by
  rw [kappaOrCard, dif_pos hm]
  exact redCount_take_redPos s ⟨m, hm⟩

/-- The colours of the strands left of a red one. -/
theorem colours_take_word : ∀ m ≤ l,
    colours 0 (s.word.take (kappaOrCard s m + m)) =
      ((List.ofFn s.seq.1).take (kappaOrCard s 0)).map Sum.inl ++
        groupWord (List.range m).reverse ((List.range m).reverse.map (blacksAfter s))
  | 0, _ => by
    rw [Nat.add_zero, take_word_zero, RedOrder.colours_map_some]
    simp [groupWord]
  | m + 1, hm => by
    have hr : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
      simp [List.range_succ]
    rw [take_word_succ s hm, Canon.Stendhal.colours_append, colours,
      colours_take_word m (Nat.le_of_succ_le hm), zero_add, redCount_take_word s hm,
      RedOrder.colours_map_some, hr, List.map_cons, groupWord_cons, List.append_assoc]

/-- **The colours of a triple** are the black strands on the left of all red ones and the word of
its groups. -/
theorem colours_word_eq :
    colours 0 s.word = ((List.ofFn s.seq.1).take (kappaOrCard s 0)).map Sum.inl ++
      groupWord (List.ofFn fun a : Fin l => (a.rev : ℕ))
        (List.ofFn fun a : Fin l => blacksAfter s a.rev) := by
  have hl : kappaOrCard s l = Multiset.card ν := dif_neg (lt_irrefl l)
  have hr : (List.range l).reverse = List.ofFn fun a : Fin l => (a.rev : ℕ) := by
    refine List.ext_getElem (by simp) fun p h₁ h₂ => ?_
    simp [List.getElem_reverse, Fin.val_rev]
    omega
  have h := colours_take_word s l le_rfl
  rw [hl, List.take_of_length_le (by rw [length_word]), hr, List.map_ofFn] at h
  exact h

/-- Without black strands left of all red ones the colours are those of the groups. -/
theorem colours_word_eq_groupWord (h : kappaOrCard s 0 = 0) :
    colours 0 s.word = groupWord (List.ofFn fun a : Fin l => (a.rev : ℕ))
      (List.ofFn fun a : Fin l => blacksAfter s a.rev) := by
  rw [colours_word_eq, h, List.take_zero, List.map_nil, List.nil_append]

/-- With black strands left of all red ones the colours begin with a black one. -/
theorem exists_colours_word_eq_cons (h : kappaOrCard s 0 ≠ 0) :
    ∃ (i : I) (u : List (I ⊕ ℕ)), colours 0 s.word = .inl i :: u := by
  rw [colours_word_eq]
  rcases hv : (List.ofFn s.seq.1).take (kappaOrCard s 0) with _ | ⟨i, v⟩
  · have hlen := congrArg List.length hv
    have := kappaOrCard_le_card s 0
    rw [List.length_take, List.length_ofFn, List.length_nil] at hlen
    omega
  · exact ⟨i, _, rfl⟩

end FloerLinks.Webster
