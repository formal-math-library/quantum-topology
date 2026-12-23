import Canon.GroupTheory.Perm.Word

namespace PermWordFurtherChecks

open List

/-- Renaming the entries of a list along an injective map keeps the position of each entry.
See more: none (library support for `List.wordComp`).
Catalogue: qt-con-block-substitution-of-words. -/
theorem idxOf_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (a : α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : b = a
    · subst h
      rw [List.map_cons, List.idxOf_cons_self, List.idxOf_cons_self]
    · rw [List.map_cons, List.idxOf_cons_ne _ (hf.ne h), List.idxOf_cons_ne _ h, ih]

/-- The position of the letter `⟨i, r⟩` in `w(v₁, …, vₖ)`: the total length of the blocks that
`w` puts before block `i`, plus the position of `r` in `vᵢ`.
See more: none (library support for `List.wordComp`; the order is that of Higher Algebra,
Definition 4.1.1.1, pdf p. 455).
Catalogue: qt-con-block-substitution-of-words. -/
theorem idxOf_wordComp {k : ℕ} (js : Fin k → ℕ) {w : List (Fin k)}
    {v : ∀ i, List (Fin (js i))} (hw : IsWord w) (hv : ∀ i, IsWord (v i))
    (x : Σ i, Fin (js i)) :
    (wordComp js w v).idxOf (finSigmaFinEquiv x) =
      ((w.take (w.idxOf x.1)).flatMap fun i =>
          (v i).map fun r => finSigmaFinEquiv ⟨i, r⟩).length + (v x.1).idxOf x.2 := by
  obtain ⟨a, r⟩ := x
  have hlt : w.idxOf a < w.length := List.idxOf_lt_length_of_mem (hw.2 a)
  have hdrop : w.drop (w.idxOf a) = a :: w.drop (w.idxOf a + 1) := by
    rw [List.drop_eq_getElem_cons hlt, List.getElem_idxOf]
  have hnot : finSigmaFinEquiv ⟨a, r⟩ ∉ (w.take (w.idxOf a)).flatMap fun i =>
      (v i).map fun r => finSigmaFinEquiv ⟨i, r⟩ := by
    intro hm
    obtain ⟨j, hj, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨s, -, hs⟩ := List.mem_map.1 hm
    have hja : j = a := congrArg Sigma.fst (finSigmaFinEquiv.injective hs)
    subst hja
    exact absurd ((List.mem_take_iff_idxOf_lt (hw.2 j)).1 hj) (lt_irrefl _)
  have hmem : finSigmaFinEquiv ⟨a, r⟩ ∈ (v a).map fun r => finSigmaFinEquiv ⟨a, r⟩ :=
    List.mem_map.2 ⟨r, (hv a).2 r, rfl⟩
  have hinj : Function.Injective fun r : Fin (js a) =>
      finSigmaFinEquiv (⟨a, r⟩ : Σ i, Fin (js i)) :=
    fun r s h => by simpa using finSigmaFinEquiv.injective h
  conv_lhs => rw [wordComp, ← List.take_append_drop (w.idxOf a) w, hdrop, List.flatMap_append,
    List.flatMap_cons]
  rw [List.idxOf_append_of_notMem hnot, List.idxOf_append_of_mem hmem,
    idxOf_map_of_injective hinj]

/-- Under `hw : IsWord w`, `hv : ∀ i, IsWord (v i)`: the letter `x` comes no later than the letter
`y` in `w(v₁, …, vₖ)` exactly when the block of `x` comes strictly before the block of `y` in `w`,
or the two blocks are one and `x` comes no later than `y` in that block's word. This is the
composite ordering of Higher Algebra, Definition 4.1.1.1 (pdf p. 455).
See more: Lurie, Higher Algebra, Definition 4.1.1.1 (pdf p. 455): the composition of linear
orderings in `Assoc`.
Catalogue: qt-con-block-substitution-of-words. -/
theorem idxOf_wordComp_le_iff {k : ℕ} (js : Fin k → ℕ) {w : List (Fin k)}
    {v : ∀ i, List (Fin (js i))} (hw : IsWord w) (hv : ∀ i, IsWord (v i))
    (x y : Σ i, Fin (js i)) :
    (wordComp js w v).idxOf (finSigmaFinEquiv x) ≤ (wordComp js w v).idxOf (finSigmaFinEquiv y) ↔
      w.idxOf x.1 < w.idxOf y.1 ∨
        ∃ h : x.1 = y.1, (v y.1).idxOf (h ▸ x.2) ≤ (v y.1).idxOf y.2 := by
  set P : Fin k → ℕ := fun i => ((w.take (w.idxOf i)).flatMap fun j =>
    (v j).map fun r => finSigmaFinEquiv ⟨j, r⟩).length with hP
  have hstep : ∀ a b : Fin k, w.idxOf a < w.idxOf b → P a + (v a).length ≤ P b := by
    intro a b hab
    have htake : w.take (w.idxOf a + 1) = w.take (w.idxOf a) ++ [a] := by
      rw [List.take_add_one,List.getElem?_idxOf (hw.2 a)]
      rfl
    have hpre : w.take (w.idxOf a + 1) <+: w.take (w.idxOf b) := by
      have h1 : (w.take (w.idxOf b)).take (w.idxOf a + 1) = w.take (w.idxOf a + 1) := by
        rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hab)]
      exact h1 ▸ List.take_prefix _ _
    have hlen := (hpre.flatMap fun j => (v j).map fun r => finSigmaFinEquiv ⟨j, r⟩).length_le
    rw [htake, List.flatMap_append, List.length_append] at hlen
    simpa [hP] using hlen
  have hx : (wordComp js w v).idxOf (finSigmaFinEquiv x) = P x.1 + (v x.1).idxOf x.2 :=
    idxOf_wordComp js hw hv x
  have hy : (wordComp js w v).idxOf (finSigmaFinEquiv y) = P y.1 + (v y.1).idxOf y.2 :=
    idxOf_wordComp js hw hv y
  have hxl : (v x.1).idxOf x.2 < (v x.1).length := List.idxOf_lt_length_of_mem ((hv x.1).2 x.2)
  have hyl : (v y.1).idxOf y.2 < (v y.1).length := List.idxOf_lt_length_of_mem ((hv y.1).2 y.2)
  rw [hx, hy]
  constructor
  · intro hle
    rcases lt_trichotomy (w.idxOf x.1) (w.idxOf y.1) with hlt | heq | hgt
    · exact Or.inl hlt
    · have hxy : x.1 = y.1 := (List.idxOf_inj (hw.2 x.1)).1 heq
      refine Or.inr ⟨hxy, ?_⟩
      obtain ⟨a, r⟩ := x
      obtain ⟨b, s⟩ := y
      dsimp only at hxy hle ⊢
      subst hxy
      exact Nat.le_of_add_le_add_left hle
    · have := hstep y.1 x.1 hgt
      exact absurd hle (by omega)
  · rintro (hlt | ⟨hxy, hle⟩)
    · have := hstep x.1 y.1 hlt
      omega
    · obtain ⟨a, r⟩ := x
      obtain ⟨b, s⟩ := y
      dsimp only at hxy hle ⊢
      subst hxy
      exact Nat.add_le_add_left hle _

end PermWordFurtherChecks
