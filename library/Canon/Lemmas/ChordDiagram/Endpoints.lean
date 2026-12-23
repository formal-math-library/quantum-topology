/-
The chord diagram of a configuration of chords: number of chords, words, and every chord diagram
as the diagram of a configuration.
-/
import Canon.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.TwoChords

/-!
# The chord diagram of a configuration of chords: first properties

* `ChordDiagram.order_ofEndpoints`: the chord diagram of a configuration of `m` chords on circles
  has order `m`.
* `ChordDiagram.endpointWords_eq_map_of_pairwise_lt`: the word of a circle, read along any list
  of its feet with strictly increasing coordinates.
* `ChordDiagram.exists_ofEndpoints_eq`: every chord diagram on `k` circles is the diagram of a
  configuration of chords with pairwise distinct feet; `ChordDiagram.exists_ofEndpoints_eq_circle`
  is the form for one circle, with the two feet of each chord given by two functions.
-/

namespace ChordDiagram

variable {k m : ℕ}

/-- The list of all feet of `m` chords has `2 m` entries. -/
theorem length_allFeet :
    ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).length = 2 * m := by
  rw [List.length_flatMap]
  simp [mul_comm]

/-- The words of a configuration of `m` chords have total length `2 m`. -/
theorem sum_length_endpointWords (e : Fin m → Bool → Fin k × ℝ) :
    ∑ c, (endpointWords e c).length = 2 * m := by
  have h := sum_countP_filter_eq ((List.finRange m).flatMap fun j => [(j, false), (j, true)])
    (fun x : Fin m × Bool => (e x.1 x.2).1) fun _ => true
  simp only [List.countP_true] at h
  rw [← length_allFeet (m := m), ← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold endpointWords
  rw [List.length_map, List.length_insertionSort]

/-- The chord diagram of a configuration of `m` chords has order `m`. -/
theorem order_ofEndpoints (e : Fin m → Bool → Fin k × ℝ) : (ofEndpoints e).order = m := by
  unfold ofEndpoints
  rw [OnCircles.order_mk, sum_length_endpointWords]
  simp

/-- The list of all feet of `m` chords has no repetition. -/
theorem nodup_allFeet :
    ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => by simp, ?_⟩
  refine (List.nodup_finRange m).imp ?_
  intro j j' hjj' x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h <;> exact hjj' (congrArg Prod.fst h)

/-- Every foot is in the list of all feet. -/
theorem mem_allFeet (x : Fin m × Bool) :
    x ∈ (List.finRange m).flatMap fun j => [(j, false), (j, true)] := by
  rw [List.mem_flatMap]
  refine ⟨x.1, List.mem_finRange _, ?_⟩
  obtain ⟨j, s⟩ := x
  cases s <;> simp

/-- The word of a configuration on the circle `c` reads the names of the chords along any list of
the feet on `c` in which every such foot occurs and the coordinates increase strictly. -/
theorem endpointWords_eq_map_of_pairwise_lt (e : Fin m → Bool → Fin k × ℝ) (c : Fin k)
    {l : List (Fin m × Bool)} (hmem : ∀ x, x ∈ l ↔ (e x.1 x.2).1 = c)
    (hs : l.Pairwise fun x y => (e x.1 x.2).2 < (e y.1 y.2).2) :
    endpointWords e c = l.map fun x => (x.1 : ℕ) := by
  unfold endpointWords
  have hnd : l.Nodup := hs.imp fun h => fun h' => by
    rw [h'] at h
    exact lt_irrefl _ h
  have hperm : l.Perm (((List.finRange m).flatMap fun j => [(j, false), (j, true)]).filter
      fun x => (e x.1 x.2).1 = c) := by
    rw [List.perm_ext_iff_of_nodup hnd (nodup_allFeet.filter _)]
    intro x
    rw [hmem, List.mem_filter]
    exact ⟨fun h => ⟨mem_allFeet x, by simpa using h⟩, fun h => by simpa using h.2⟩
  rw [insertionSort_eq_of_perm_of_pairwise_lt (fun x : Fin m × Bool => (e x.1 x.2).2) hperm hs]

/-- The coordinate given to the `i`-th place of a word: a strictly increasing function of `i`
with values in `[0, 2π)`. -/
noncomputable def placeCoord (i : ℕ) : ℝ := 2 * Real.pi * (1 - 1 / ((i : ℝ) + 1))

/-- The coordinates of the places of a word lie in `[0, 2π)`. -/
theorem placeCoord_mem_Ico (i : ℕ) : placeCoord i ∈ Set.Ico 0 (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hi]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h2 : 0 < 1 / ((i : ℝ) + 1) := by positivity
  unfold placeCoord
  constructor
  · have : 0 ≤ 1 - 1 / ((i : ℝ) + 1) := by linarith
    positivity
  · nlinarith

/-- The coordinates of the places of a word increase strictly. -/
theorem placeCoord_strictMono : StrictMono placeCoord := by
  intro i j hij
  have hpi := Real.pi_pos
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hij' : (i : ℝ) + 1 < (j : ℝ) + 1 := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  have h1 : 1 / ((j : ℝ) + 1) < 1 / ((i : ℝ) + 1) := one_div_lt_one_div_of_lt hi hij'
  unfold placeCoord
  nlinarith

/-- **Every chord diagram is the diagram of a configuration of chords.** For every chord diagram
`D` on `k` circles there is a configuration of chords with pairwise distinct feet, with
coordinates in `[0, 2π)`, whose chord diagram is `D`. -/
theorem exists_ofEndpoints_eq (D : OnCircles k) :
    ∃ (m : ℕ) (e : Fin m → Bool → Fin k × ℝ),
      (∀ j s, (e j s).2 ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ j s j' s', e j s = e j' s' → j = j' ∧ s = s') ∧ ofEndpoints e = D := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  -- the letters of the code, each once
  set A := (flat w).dedup with hA
  have hAnd : A.Nodup := List.nodup_dedup _
  have hAmem : ∀ a, a ∈ A ↔ ∃ c, a ∈ w c := fun a => by rw [hA, List.mem_dedup, mem_flat]
  -- the letter at each place
  obtain ⟨letter, hl⟩ : ∃ letter : (Σ c : Fin k, Fin (w c).length) → ℕ,
      ∀ (c : Fin k) (i : Fin (w c).length), letter ⟨c, i⟩ = (w c)[i] :=
    ⟨fun p => (w p.1)[p.2], fun _ _ => rfl⟩
  -- every letter stands at exactly two places
  have hfib : ∀ j : Fin A.length,
      (Finset.univ.filter fun p : (Σ c : Fin k, Fin (w c).length) =>
        letter p = A[j]).card = 2 := by
    intro j
    obtain ⟨c, hc⟩ := (hAmem A[j]).1 (List.getElem_mem _)
    rw [← hw c A[j] hc, Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.card_filter]
    simp only [hl]
    have h := Fin.card_filter_univ_eq_vector_get_eq_count A[j]
      (⟨w c', rfl⟩ : List.Vector ℕ (w c').length)
    simp only [List.Vector.get, List.Vector.toList] at h
    rw [← h]
    congr 1
  choose x y hxy using fun j => Finset.card_eq_two.1 (hfib j)
  -- the place of each foot
  set pos : Fin A.length × Bool → (Σ c : Fin k, Fin (w c).length) :=
    fun q => if q.2 then x q.1 else y q.1 with hpos
  have hmemfib : ∀ (j : Fin A.length) (p : Σ c : Fin k, Fin (w c).length),
      letter p = A[j] ↔ p = x j ∨ p = y j := by
    intro j p
    have h := (hxy j).2
    have h1 : p ∈ (Finset.univ.filter fun p : (Σ c : Fin k, Fin (w c).length) =>
        letter p = A[j]) ↔ p ∈ ({x j, y j} : Finset _) := by rw [h]
    simpa using h1
  have hletter : ∀ q, letter (pos q) = A[q.1] := by
    rintro ⟨j, s⟩
    cases s
    · exact (hmemfib j (y j)).2 (Or.inr rfl)
    · exact (hmemfib j (x j)).2 (Or.inl rfl)
  have hinj : Function.Injective pos := by
    rintro ⟨j, s⟩ ⟨j', s'⟩ h
    have h1 : A[j] = A[j'] := by
      rw [← hletter (j, s), ← hletter (j', s'), h]
    have h2 : j = j' := Fin.ext ((hAnd.getElem_inj_iff).1 h1)
    subst h2
    cases s <;> cases s'
    · rfl
    · exact absurd h.symm (hxy j).1
    · exact absurd h (hxy j).1
    · rfl
  have hsurj : Function.Surjective pos := by
    intro p
    have hp : letter p ∈ A := by
      obtain ⟨c, i⟩ := p
      rw [hl]
      exact (hAmem _).2 ⟨c, List.getElem_mem _⟩
    have hj : A.idxOf (letter p) < A.length := List.idxOf_lt_length_of_mem hp
    rcases (hmemfib ⟨_, hj⟩ p).1 (List.getElem_idxOf hj).symm with h | h
    · exact ⟨(⟨_, hj⟩, true), h.symm⟩
    · exact ⟨(⟨_, hj⟩, false), h.symm⟩
  have hext : ∀ p q : (Σ c : Fin k, Fin (w c).length), p.1 = q.1 → (p.2 : ℕ) = q.2 →
      p = q := by
    rintro ⟨c, i⟩ ⟨c', i'⟩ h1 h2
    dsimp only at h1 h2
    subst h1
    rw [Fin.ext h2]
  set E := Equiv.ofBijective pos ⟨hinj, hsurj⟩ with hE
  have hEpos : ∀ p, pos (E.symm p) = p := fun p => E.apply_symm_apply p
  refine ⟨A.length, fun j s => ((pos (j, s)).1, placeCoord (pos (j, s)).2),
    fun j s => placeCoord_mem_Ico _, fun j s j' s' h => ?_, ?_⟩
  · have h1 : (pos (j, s)).1 = (pos (j', s')).1 := congrArg Prod.fst h
    have h2 : ((pos (j, s)).2 : ℕ) = (pos (j', s')).2 :=
      placeCoord_strictMono.injective (congrArg Prod.snd h)
    have h4 := hinj (hext _ _ h1 h2)
    exact ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩
  · -- the words are those of the code with the letters renamed
    have hwords : ∀ c, endpointWords
        (fun j s => ((pos (j, s)).1, placeCoord (pos (j, s)).2)) c =
        (w c).map fun a => A.idxOf a := by
      intro c
      rw [endpointWords_eq_map_of_pairwise_lt _ c
        (l := List.ofFn fun i : Fin (w c).length => E.symm ⟨c, i⟩)]
      · rw [List.map_ofFn, ← List.ofFn_getElem_eq_map]
        congr 1
        funext i
        have h1 := hletter (E.symm ⟨c, i⟩)
        rw [hEpos, hl] at h1
        show ((E.symm ⟨c, i⟩).1 : ℕ) = A.idxOf (w c)[i]
        rw [h1, Fin.getElem_fin, hAnd.idxOf_getElem]
      · intro q
        rw [List.mem_ofFn]
        constructor
        · rintro ⟨i, rfl⟩
          show (pos (E.symm ⟨c, i⟩)).1 = c
          rw [hEpos]
        · intro hq
          have hq' : (pos q).1 = c := hq
          subst hq'
          exact ⟨(pos q).2, E.symm_apply_apply q⟩
      · rw [List.pairwise_ofFn]
        intro i j hij
        show placeCoord (pos (E.symm ⟨c, i⟩)).2 < placeCoord (pos (E.symm ⟨c, j⟩)).2
        rw [hEpos, hEpos]
        exact placeCoord_strictMono hij
    have hAinj : ∀ a ∈ flat w, ∀ b ∈ flat w, A.idxOf a = A.idxOf b → a = b := by
      intro a ha b _ hab
      exact (List.idxOf_inj (List.mem_dedup.2 ha)).1 hab
    rw [← OnCircles.mk_map hw _ hAinj]
    exact Subtype.ext (congrArg codes (funext hwords))

/-- **Every chord diagram on the circle is the diagram of a configuration of chords.** For every
chord diagram `D` on one circle there are pairwise distinct points `a j`, `b j` of `[0, 2π)` such
that `D` is the diagram of the chords joining `a j` and `b j`. -/
theorem exists_ofEndpoints_eq_circle (D : OnCircles 1) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), (∀ j, a j ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ j, b j ∈ Set.Ico 0 (2 * Real.pi)) ∧ (∀ j j', a j = a j' → j = j') ∧
      (∀ j j', b j = b j' → j = j') ∧ (∀ j j', a j ≠ b j') ∧
      ofEndpoints (fun j c => ((0 : Fin 1), if c then a j else b j)) = D := by
  obtain ⟨m, e, hIco, hinj, he⟩ := exists_ofEndpoints_eq D
  have hext : ∀ j s j' s', (e j s).2 = (e j' s').2 → e j s = e j' s' := fun j s j' s' h =>
    Prod.ext (Subsingleton.elim _ _) h
  refine ⟨m, fun j => (e j true).2, fun j => (e j false).2, fun j => hIco j true,
    fun j => hIco j false, fun j j' h => (hinj _ _ _ _ (hext _ _ _ _ h)).1,
    fun j j' h => (hinj _ _ _ _ (hext _ _ _ _ h)).1,
    fun j j' h => Bool.noConfusion (hinj _ _ _ _ (hext _ _ _ _ h)).2, ?_⟩
  rw [← he]
  congr 1
  funext j c
  cases c
  · exact Prod.ext (Subsingleton.elim _ _) rfl
  · exact Prod.ext (Subsingleton.elim _ _) rfl

end ChordDiagram
