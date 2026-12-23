/-
Sums, quarter turns and closures of tangle words with four ends.
-/
import Canon.Bridge.Proofs.Montesinos.PlatWords

/-!
# Sums and quarter turns of tangle words

A word from the empty line to four ends is a tangle with its ends NW, NE, SE, SW at the places
`0`, `1`, `2`, `3`.  Two of them are added by putting the second between the middle ends of the
first and joining NE to NW and SE to SW; a tangle is turned by taking its first end round below it
to the last place, and closed by joining NW to NE and SE to SW.

## Main definitions

* `Canon.UnorientedWord.addWord`, `Canon.UnorientedWord.turnWord`,
  `Canon.UnorientedWord.closeWord`

## Main results

* `Canon.UnorientedWord.same_addWord_assoc`, `Canon.UnorientedWord.same_turnWord_turnWord_addWord`
* `Canon.UnorientedWord.same_closeWord_addWord_comm`
-/

namespace Canon.UnorientedWord

open UnorientedSlicedTangle

/-- The two maxima of a sum. -/
def addCaps : List UnorientedSlice := [⟨1, .cap, 5⟩, ⟨3, .cap, 1⟩]

/-- The two maxima that close a tangle up. -/
def closeCaps : List UnorientedSlice := [⟨0, .cap, 2⟩, ⟨0, .cap, 0⟩]

/-- The sum of two tangle words. -/
def addWord (A B : List UnorientedSlice) : List UnorientedSlice :=
  A ++ (B.map (·.whisker 2 2) ++ addCaps)

/-- A tangle word turned once. -/
def turnWord (A : List UnorientedSlice) : List UnorientedSlice :=
  [⟨0, .cup, 0⟩] ++ (A.map (·.whisker 1 1) ++ [⟨0, .cap, 4⟩])

/-- A tangle word closed up. -/
def closeWord (A : List UnorientedSlice) : List UnorientedSlice := A ++ closeCaps

@[simp]
theorem map_whisker_zero (A : List UnorientedSlice) : A.map (·.whisker 0 0) = A := by
  simp [UnorientedSlice.whisker]

theorem isPath_addWord {A B : List UnorientedSlice} (hA : IsPath 0 A 4) (hB : IsPath 0 B 4) :
    IsPath 0 (addWord A B) 4 :=
  hA.append ((isPath_whisker 2 2 hB).append ⟨rfl, rfl, rfl⟩)

theorem isPath_turnWord {A : List UnorientedSlice} (hA : IsPath 0 A 4) :
    IsPath 0 (turnWord A) 4 :=
  IsPath.append (m := 2) ⟨rfl, rfl⟩ ((isPath_whisker 1 1 hA).append ⟨rfl, rfl⟩)

theorem isPath_closeWord {A : List UnorientedSlice} (hA : IsPath 0 A 4) :
    IsPath 0 (closeWord A) 0 :=
  hA.append ⟨rfl, rfl, rfl⟩

@[simp]
theorem flags_addWord (A B : List UnorientedSlice) :
    flags (addWord A B) = flags A ++ flags B := by
  simp [addWord, addCaps, flags]

@[simp]
theorem flags_turnWord (A : List UnorientedSlice) : flags (turnWord A) = flags A := by
  simp [turnWord, flags]

@[simp]
theorem flags_closeWord (A : List UnorientedSlice) : flags (closeWord A) = flags A := by
  simp [closeWord, closeCaps, flags]

variable {K : Type} [Fintype K] [DecidableEq K]

/-- A line of four colours. -/
theorem exists_four {A : List UnorientedSlice} (hA : IsPath 0 A 4) {C : List (Fin 4 → K)}
    {M : List K} (hM : M ∈ threads A C []) : ∃ a b c d, M = [a, b, c, d] := by
  match M, length_of_mem_threads hA hM rfl with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- The threadings of a sum. -/
theorem threads_addWord {A B : List UnorientedSlice} (hA : IsPath 0 A 4) {C₁ C₂ : List (Fin 4 → K)}
    (h₁ : C₁.length = (flags A).length) (h₂ : C₂.length = (flags B).length) :
    threads (addWord A B) (C₁ ++ C₂) [] = (threads A C₁ []).bind fun M =>
      (threads B C₂ []).bind fun N => threads addCaps [] (M.take 2 ++ (N ++ M.drop 2)) := by
  rw [addWord, threads_append _ _ _ _ _ h₁]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  rw [← List.append_nil C₂, threads_append _ _ _ _ _ (by simpa using h₂), List.append_nil]
  have h := threads_whisker B C₂ [a, b] [] [c, d]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, List.cons_append,
    List.nil_append] at h
  rw [h, Multiset.bind_map]
  rfl

/-- The two maxima of a sum compare the inner colours. -/
theorem threads_addCaps (a b c d p q r s : K) :
    threads addCaps [] [a, b, p, q, r, s, c, d] =
      if b = p ∧ s = c then {[a, q, r, d]} else 0 := by
  simp only [addCaps, threads]
  simp
  split_ifs <;> simp_all

/-- The threadings of a turned tangle. -/
theorem threads_turnWord {A : List UnorientedSlice} (hA : IsPath 0 A 4) {C : List (Fin 4 → K)}
    (h : C.length = (flags A).length) :
    threads (turnWord A) C [] = (threads A C []).map fun M => M.drop 1 ++ M.take 1 := by
  rw [turnWord, ← List.nil_append C, threads_append _ _ _ _ _ rfl]
  simp only [threads, List.length_nil, zero_add, if_true, List.take_zero, List.drop_zero,
    List.nil_append, List.append_nil, Multiset.bind_assoc, Multiset.singleton_bind]
  have e : ∀ y : K, threads (A.map (·.whisker 1 1) ++ [⟨0, .cap, 4⟩]) C [y, y] =
      (threads A C []).bind fun M => threads [⟨0, .cap, 4⟩] [] ([y] ++ (M ++ [y])) := by
    intro y
    rw [← List.append_nil C, threads_append _ _ _ _ _ (by simpa using h), List.append_nil]
    have h' := threads_whisker A C [y] [] [y]
    simp only [List.length_cons, List.length_nil, zero_add, List.cons_append,
      List.nil_append] at h'
    rw [h', Multiset.bind_map]
    rfl
  rw [Multiset.bind_congr fun y _ => e y, Multiset.bind_bind, ← Multiset.bind_singleton]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  have e' : ∀ y : K, threads [⟨0, .cap, 4⟩] [] ([y] ++ ([a, b, c, d] ++ [y])) =
      if a = y then {[b, c, d, a]} else 0 := fun y => by
    simp only [threads]
    simp
    split_ifs <;> simp_all
  simp only [e']
  rw [Multiset.bind, Multiset.join, ← Finset.sum_eq_multiset_sum, Finset.sum_ite_eq]
  simp

/-- The threadings of a closure. -/
theorem threads_closeWord {A : List UnorientedSlice} {C : List (Fin 4 → K)}
    (h : C.length = (flags A).length) :
    threads (closeWord A) C [] = (threads A C []).bind (threads closeCaps []) := by
  rw [closeWord, ← List.append_nil C, threads_append _ _ _ _ _ h, List.append_nil]

/-- The two maxima of a closure compare the upper and the lower colours. -/
theorem threads_closeCaps (a b c d : K) :
    threads closeCaps [] [a, b, c, d] = if a = b ∧ c = d then {[]} else 0 := by
  simp only [closeCaps, threads]
  simp
  split_ifs <;> simp_all

/-- Words with the same crossings and threadings draw the same picture. -/
theorem SamePicture.of_threads {A B : List UnorientedSlice} (hf : flags A = flags B)
    (h : ∀ (K : Type) [Fintype K] [DecidableEq K] (C : List (Fin 4 → K)),
      C.length = (flags A).length → threads A C [] = threads B C []) : SamePicture A B := by
  refine ⟨(List.range (flags A).length).map (·, 0), by simp [Function.comp_def], ?_,
    fun K _ _ F => ?_⟩
  · refine List.ext_getElem (by simp [hf]) fun i h₁ h₂ => ?_
    simp [List.getD_eq_getElem?_getD, hf, List.getElem?_eq_getElem h₁]
  · simp only [List.map_map, Function.comp_def, Fin.add_zero]
    exact h K _ (by simp)

/-- Words in which two blocks of crossings change places, each block turned alike, with the same
threadings draw the same picture. -/
theorem SamePicture.of_swap {A B : List UnorientedSlice} (fa fb : List Bool) (s t : Fin 4)
    (hA : flags A = fa ++ fb)
    (hB : flags B = fb.map (xor · (decide (t = 1 ∨ t = 3))) ++
      fa.map (xor · (decide (s = 1 ∨ s = 3))))
    (h : ∀ (K : Type) [Fintype K] [DecidableEq K] (C C' : List (Fin 4 → K)),
      C.length = fa.length → C'.length = fb.length → threads A (C ++ C') [] =
        threads B (C'.map (fun c q => c (q + t)) ++ C.map (fun c q => c (q + s))) []) :
    SamePicture A B := by
  refine ⟨(List.range fb.length).map (fun i => (fa.length + i, t)) ++
    (List.range fa.length).map (fun i => (i, s)), ?_, ?_, fun K _ _ F => ?_⟩
  · simp only [hA, List.length_append, List.range_add, List.map_append, List.map_map,
      Function.comp_def, List.map_id']
    exact List.perm_append_comm
  · rw [hB, List.map_append, List.map_map, List.map_map]
    congr 1 <;> refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_ <;>
      simp only [List.length_map, List.length_range] at h₁ h₂
    · simp [hA, List.getD_eq_getElem?_getD, h₁]
    · simp [hA, List.getD_eq_getElem?_getD, List.getElem?_append_left, h₁]
  · simp only [hA, List.length_append, List.range_add, List.map_append, List.map_map]
    rw [h K _ _ (by simp) (by simp)]
    simp [List.map_map, Function.comp_def]

theorem same_of_samePicture {n : ℕ} {A B : List UnorientedSlice} (hA : IsPath 0 A n)
    (hB : IsPath 0 B n) (h : SamePicture A B) : Same n A B :=
  Relation.EqvGen.rel _ _ ⟨hA, hB, Or.inr h⟩

/-- Sums of `Same` words are `Same`. -/
theorem Same.addWord {A A' B B' : List UnorientedSlice} (hA : Same 4 A A') (hB : Same 4 B B')
    (pA' : IsPath 0 A' 4) (pB : IsPath 0 B 4) : Same 4 (addWord A B) (addWord A' B') := by
  have h₁ := hA.context (pre := []) (l := 0) (r := 0) rfl
    ((isPath_whisker 2 2 pB).append (w' := addCaps) ⟨rfl, rfl, rfl⟩)
  have h₂ := hB.context (pre := A') (l := 2) (r := 2) (post := addCaps) (m := 4) pA' ⟨rfl, rfl, rfl⟩
  simp only [List.nil_append, map_whisker_zero] at h₁
  exact h₁.trans h₂

/-- Turns of `Same` words are `Same`. -/
theorem Same.turnWord {A A' : List UnorientedSlice} (h : Same 4 A A') :
    Same 4 (turnWord A) (turnWord A') :=
  h.context (pre := [⟨0, .cup, 0⟩]) (l := 1) (r := 1) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- Closures of `Same` words are `Same`. -/
theorem Same.closeWord {A A' : List UnorientedSlice} (h : Same 4 A A') :
    Same 0 (closeWord A) (closeWord A') := by
  have := h.context (pre := []) (l := 0) (r := 0) (post := closeCaps) (m := 0) rfl ⟨rfl, rfl, rfl⟩
  simpa [UnorientedWord.closeWord] using this

variable {A B C : List UnorientedSlice}

/-- Sums are associative. -/
theorem same_addWord_assoc (hA : IsPath 0 A 4) (hB : IsPath 0 B 4) (hC : IsPath 0 C 4) :
    Same 4 (addWord (addWord A B) C) (addWord A (addWord B C)) := by
  refine same_of_samePicture (isPath_addWord (isPath_addWord hA hB) hC)
    (isPath_addWord hA (isPath_addWord hB hC)) (SamePicture.of_threads (by simp) ?_)
  intro K _ _ D hD
  obtain ⟨D₁, D₂, D₃, rfl, h₁, h₂, h₃⟩ : ∃ D₁ D₂ D₃, D = D₁ ++ (D₂ ++ D₃) ∧
      D₁.length = (flags A).length ∧ D₂.length = (flags B).length ∧
      D₃.length = (flags C).length :=
    ⟨D.take (flags A).length, (D.drop (flags A).length).take (flags B).length,
      (D.drop (flags A).length).drop (flags B).length,
      by rw [List.take_append_drop, List.take_append_drop], by simp at hD ⊢; omega,
      by simp at hD ⊢; omega, by simp at hD ⊢; omega⟩
  rw [threads_addWord hA h₁ (by simp [h₂, h₃]), ← List.append_assoc,
    threads_addWord (isPath_addWord hA hB) (by simp [h₁, h₂]) h₃, threads_addWord hA h₁ h₂,
    threads_addWord hB h₂ h₃, Multiset.bind_assoc]
  refine Multiset.bind_congr fun M hM => ?_
  rw [Multiset.bind_assoc, Multiset.bind_assoc]
  refine Multiset.bind_congr fun N hN => ?_
  rw [Multiset.bind_assoc, Multiset.bind_bind]
  refine Multiset.bind_congr fun P hP => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  obtain ⟨e, f, g, i, rfl⟩ := exists_four hB hN
  obtain ⟨p, q, r, u, rfl⟩ := exists_four hC hP
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, threads_addCaps]
  split_ifs <;> simp_all [threads_addCaps]

private theorem threads_platOf_nil :
    threads (platOf []) [] ([] : List K) =
      (Finset.univ : Finset K).val.bind fun x =>
        (Finset.univ : Finset K).val.bind fun y => {[x, x, y, y]} := by
  simp [platOf, sideCups, letters, threads]

/-- Two minima side by side are neutral on the left. -/
theorem same_addWord_left_zero (hA : IsPath 0 A 4) : Same 4 (addWord (platOf []) A) A := by
  refine same_of_samePicture (isPath_addWord (isPath_platOf []) hA) hA
    (SamePicture.of_threads (by simp [platOf, sideCups, letters, flags]) ?_)
  intro K _ _ C hC
  rw [← List.nil_append C, threads_addWord (isPath_platOf []) rfl
    (by simpa [platOf, sideCups, letters, flags] using hC), threads_platOf_nil,
    Multiset.bind_assoc, List.nil_append]
  simp only [Multiset.bind_assoc, Multiset.singleton_bind]
  conv_lhs => enter [2, x]; rw [Multiset.bind_bind]
  rw [Multiset.bind_bind]
  conv_rhs => rw [← Multiset.map_id' (threads A C []), ← Multiset.bind_singleton]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, threads_addCaps, ite_and]
  simp only [Multiset.bind, Multiset.join, ← Finset.sum_eq_multiset_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- Two minima side by side are neutral on the right. -/
theorem same_addWord_right_zero (hA : IsPath 0 A 4) : Same 4 (addWord A (platOf [])) A := by
  refine same_of_samePicture (isPath_addWord hA (isPath_platOf [])) hA
    (SamePicture.of_threads (by simp [platOf, sideCups, letters, flags]) ?_)
  intro K _ _ C hC
  rw [← List.append_nil C, threads_addWord hA
    (by simpa [platOf, sideCups, letters, flags] using hC) rfl, threads_platOf_nil,
    List.append_nil]
  conv_rhs => rw [← Multiset.map_id' (threads A C []), ← Multiset.bind_singleton]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  simp only [Multiset.bind_assoc, Multiset.singleton_bind, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, threads_addCaps, ite_and]
  simp only [Multiset.bind, Multiset.join, ← Finset.sum_eq_multiset_sum, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem threads_letter (o : Bool) (c : Fin 4 → K) :
    threads (platOf [(1, o)]) [c] ([] : List K) = {[c 3, c 2, c 1, c 0]} := by
  simp [platOf, sideCups, letters, threads]
  simp only [Multiset.bind, Multiset.join, ← Finset.sum_eq_multiset_sum, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Adding a horizontal crossing on the right twists the two right-hand ends. -/
theorem same_addWord_crossing (hA : IsPath 0 A 4) (o : Bool) :
    Same 4 (addWord A (platOf [(1, o)])) (A ++ letters [(1, o)]) := by
  refine same_of_samePicture (isPath_addWord hA (isPath_platOf _))
    (hA.append (isPath_letters _))
    (SamePicture.of_threads (by simp [platOf, sideCups, letters, flags]) ?_)
  intro K _ _ D hD
  obtain ⟨D₁, c, rfl⟩ : ∃ D₁ c, D = D₁ ++ [c] := by
    rcases List.eq_nil_or_concat D with rfl | ⟨D₁, c, rfl⟩
    · simp [platOf, sideCups, letters, flags] at hD
    · exact ⟨D₁, c, by simp⟩
  have h₁ : D₁.length = (flags A).length := by
    simp [platOf, sideCups, letters, flags] at hD
    omega
  rw [threads_addWord hA h₁ (by simp [platOf, sideCups, letters, flags]),
    threads_append _ _ _ _ _ h₁]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, e, d, rfl⟩ := exists_four hA hM
  rw [threads_letter, Multiset.singleton_bind]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, threads_addCaps]
  simp [letters, threads]
  split_ifs <;> first | rfl | grind

/-- Adding a horizontal crossing on the left twists the two left-hand ends. -/
theorem same_crossing_addWord (hA : IsPath 0 A 4) (o : Bool) :
    Same 4 (addWord (platOf [(1, o)]) A)
      (turnWord (turnWord (turnWord (turnWord A ++ letters [(2, o)])))) := by
  have p₀ := (isPath_turnWord hA).append (isPath_letters [(2, o)])
  refine same_of_samePicture (isPath_addWord (isPath_platOf _) hA)
    (isPath_turnWord (isPath_turnWord (isPath_turnWord p₀)))
    (SamePicture.of_swap [o] (flags A) 2 0 (by simp [platOf, sideCups, letters, flags])
      (by simp [letters, flags]) ?_)
  intro K _ _ D D' hD hD'
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hD
  rw [threads_addWord (isPath_platOf _) (by simp [platOf, sideCups, letters, flags]) hD',
    threads_letter, Multiset.singleton_bind]
  simp only [List.map_cons, List.map_nil, Fin.add_zero, List.map_id']
  rw [threads_turnWord (isPath_turnWord (isPath_turnWord p₀)) (by simp [letters, flags, hD']),
    threads_turnWord (isPath_turnWord p₀) (by simp [letters, flags, hD']),
    threads_turnWord p₀ (by simp [letters, flags, hD']),
    threads_append _ _ _ _ _ (by simp [hD']), threads_turnWord hA hD',
    Multiset.bind_map, Multiset.map_bind, Multiset.map_bind, Multiset.map_bind]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, e, d, rfl⟩ := exists_four hA hM
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, threads_addCaps]
  simp [letters, threads]
  split_ifs <;> first | rfl | grind

/-- A turned crossing on top of a tangle is a crossing on top of the turned tangle. -/
theorem same_turnWord_append_letters (hA : IsPath 0 A 4) {i : Fin 3} (hi : i = 0 ∨ i = 1)
    (o : Bool) : Same 4 (turnWord (A ++ letters [(i + 1, o)])) (turnWord A ++ letters [(i, o)]) := by
  refine same_of_samePicture (isPath_turnWord (hA.append (isPath_letters _)))
    ((isPath_turnWord hA).append (isPath_letters _))
    (SamePicture.of_threads (by simp [letters, flags]) ?_)
  intro K _ _ D hD
  obtain ⟨D₁, c, rfl⟩ : ∃ D₁ c, D = D₁ ++ [c] := by
    rcases List.eq_nil_or_concat D with rfl | ⟨D₁, c, rfl⟩
    · simp [letters, flags] at hD
    · exact ⟨D₁, c, by simp⟩
  have h₁ : D₁.length = (flags A).length := by simp [letters, flags] at hD; omega
  rw [threads_turnWord (hA.append (isPath_letters _)) (by simp [letters, flags, h₁]),
    threads_append _ _ _ _ _ h₁, threads_append _ _ _ _ _ (by simp [h₁]),
    threads_turnWord hA h₁, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, e, d, rfl⟩ := exists_four hA hM
  clear hD
  rcases hi with rfl | rfl <;> simp [letters, threads] <;> split_ifs <;> simp_all

/-- Minima side by side turned are nested minima. -/
theorem same_turnWord_zero : Same 4 (turnWord (platOf [])) nestedCups := by
  refine same_of_samePicture (isPath_turnWord (isPath_platOf [])) isPath_nestedCups
    (SamePicture.of_threads rfl ?_)
  intro K _ _ C hC
  obtain rfl : C = [] := List.length_eq_zero_iff.1 hC
  rw [threads_turnWord (isPath_platOf []) rfl, threads_platOf_nil]
  simp [nestedCups, threads, Multiset.map_bind, Function.comp_def]

/-- A closed sum does not care which tangle comes first. -/
theorem same_closeWord_addWord_comm (hA : IsPath 0 A 4) (hB : IsPath 0 B 4) :
    Same 0 (closeWord (addWord A B)) (closeWord (addWord B A)) := by
  refine same_of_samePicture (isPath_closeWord (isPath_addWord hA hB))
    (isPath_closeWord (isPath_addWord hB hA))
    (SamePicture.of_swap (flags A) (flags B) 0 0 (by simp) (by simp) ?_)
  intro K _ _ D D' hD hD'
  simp only [Fin.add_zero, List.map_id']
  rw [threads_closeWord (by simp [hD, hD']), threads_closeWord (by simp [hD, hD']),
    threads_addWord hA hD hD', threads_addWord hB hD' hD]
  simp only [Multiset.bind_assoc]
  rw [Multiset.bind_bind]
  refine Multiset.bind_congr fun N hN => Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  obtain ⟨e, f, g, i, rfl⟩ := exists_four hB hN
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, threads_addCaps]
  split_ifs <;> simp only [Multiset.zero_bind, Multiset.singleton_bind, threads_closeCaps] <;>
    split_ifs <;> first | rfl | grind

/-- A half turn reverses a sum. -/
theorem same_turnWord_turnWord_addWord (hA : IsPath 0 A 4) (hB : IsPath 0 B 4) :
    Same 4 (turnWord (turnWord (addWord A B)))
      (addWord (turnWord (turnWord B)) (turnWord (turnWord A))) := by
  refine same_of_samePicture (isPath_turnWord (isPath_turnWord (isPath_addWord hA hB)))
    (isPath_addWord (isPath_turnWord (isPath_turnWord hB)) (isPath_turnWord (isPath_turnWord hA)))
    (SamePicture.of_swap (flags A) (flags B) 0 0 (by simp) (by simp) ?_)
  intro K _ _ D D' hD hD'
  simp only [Fin.add_zero, List.map_id']
  rw [threads_turnWord (isPath_turnWord (isPath_addWord hA hB)) (by simp [hD, hD']),
    threads_turnWord (isPath_addWord hA hB) (by simp [hD, hD']), threads_addWord hA hD hD',
    threads_addWord (isPath_turnWord (isPath_turnWord hB)) (by simpa using hD') (by simpa using hD),
    threads_turnWord (isPath_turnWord hB) (by simpa using hD'), threads_turnWord hB hD',
    threads_turnWord (isPath_turnWord hA) (by simpa using hD), threads_turnWord hA hD]
  simp only [Multiset.map_map, Multiset.map_bind, Multiset.bind_map]
  rw [Multiset.bind_bind]
  refine Multiset.bind_congr fun N hN => Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  obtain ⟨e, f, g, i, rfl⟩ := exists_four hB hN
  simp only [Function.comp_apply, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.cons_append, List.nil_append]
  rw [threads_addCaps, threads_addCaps]
  split_ifs <;> simp_all

/-- A half turn does not change a closure. -/
theorem same_closeWord_turnWord_turnWord (hA : IsPath 0 A 4) :
    Same 0 (closeWord (turnWord (turnWord A))) (closeWord A) := by
  refine same_of_samePicture (isPath_closeWord (isPath_turnWord (isPath_turnWord hA)))
    (isPath_closeWord hA) (SamePicture.of_threads (by simp) ?_)
  intro K _ _ C hC
  simp only [flags_closeWord, flags_turnWord] at hC
  rw [threads_closeWord (by simpa using hC), threads_closeWord hC,
    threads_turnWord (isPath_turnWord hA) (by simpa using hC), threads_turnWord hA hC,
    Multiset.bind_map, Multiset.bind_map]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  simp [threads_closeCaps, and_comm]

end Canon.UnorientedWord
