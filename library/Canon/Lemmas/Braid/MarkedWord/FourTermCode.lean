/-
The four chord diagrams of a four-term relation as Gauss words of four lists of contacts.
-/
import Canon.Lemmas.Braid.MarkedWord.GaussCode

/-!
# Contacts for the four-term relation

The four chord diagrams of a four-term relation have Gauss codes obtained from one cyclic word
`L`, in which the moving chord `b` has one foot only, by putting the other foot of `b` just
before or just after one of the two feet of a chord `a`. Give every place of `L` a slot, let the
slots follow each other in a cycle, and join the two slots of every chord by a contact: the
contact of `b` joins its slot to one of the two slots of `a`, before or after the contact of `a`
in the list. The Gauss words of these four lists of contacts are the four codes.
-/

namespace Braid

namespace MarkedWord

/-- The number of occurrences of a letter in a word is the number of its places. -/
private theorem count_eq_card_places (L : List ℕ) (c : ℕ) :
    L.count c = (Finset.univ.filter fun u : Fin L.length => L[u.val] = c).card := by
  rw [Finset.card_filter, Fin.sum_univ_fun_getElem L fun x => if x = c then 1 else 0]
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.count_cons, ih, List.map_cons, List.sum_cons, add_comm]; simp

/-- A letter that occurs once in a word has one place. -/
private theorem exists_place_of_count_eq_one {L : List ℕ} {c : ℕ} (h : L.count c = 1) :
    ∃ z : Fin L.length, ∀ u : Fin L.length, L[u.val] = c ↔ u = z := by
  rw [count_eq_card_places, Finset.card_eq_one] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z, fun u => ?_⟩
  have := Finset.ext_iff.1 hz u
  simpa using this

/-- A letter that occurs twice in a word has, besides any of its places, one other place. -/
private theorem exists_place_of_count_eq_two {L : List ℕ} {c : ℕ} (h : L.count c = 2)
    (u : Fin L.length) (hu : L[u.val] = c) :
    ∃ u' : Fin L.length, u' ≠ u ∧ ∀ v : Fin L.length, L[v.val] = c ↔ v = u ∨ v = u' := by
  rw [count_eq_card_places, Finset.card_eq_two] at h
  obtain ⟨s, t, hst, hs⟩ := h
  have key : ∀ v : Fin L.length, L[v.val] = c ↔ v = s ∨ v = t := fun v => by
    have := Finset.ext_iff.1 hs v
    simpa using this
  rcases (key u).1 hu with rfl | rfl
  · exact ⟨t, hst.symm, key⟩
  · exact ⟨s, hst, fun v => (key v).trans or_comm⟩

/-- A word with one more letter just before, or just after, its place `i`, read place by
place. -/
private theorem insertIdx_eq_flatMap (L : List ℕ) (b i : ℕ) (hi : i < L.length) :
    L.insertIdx i b = (List.finRange L.length).flatMap
        (fun τ => if τ = ⟨i, hi⟩ then [b, L[τ.val]] else [L[τ.val]]) ∧
      L.insertIdx (i + 1) b = (List.finRange L.length).flatMap
        (fun τ => if τ = ⟨i, hi⟩ then [L[τ.val], b] else [L[τ.val]]) := by
  simp only [Fin.ext_iff]
  induction L generalizing i with
  | nil => simp at hi
  | cons c L ih =>
    have h : List.finRange (c :: L).length = 0 :: (List.finRange L.length).map Fin.succ :=
      List.finRange_succ
    rw [h, List.flatMap_cons, List.flatMap_cons, List.flatMap_map, List.flatMap_map]
    have h0 : (List.finRange L.length).flatMap (fun τ => [L[τ.val]]) = L := by
      rw [← List.map_eq_flatMap, List.map_getElem_finRange]
    cases i with
    | zero => simp [h0]
    | succ i =>
      obtain ⟨ih₁, ih₂⟩ := ih i (by simpa using hi)
      simp [ih₁, ih₂]

/-- A list without repetitions has exactly one entry with a property that holds for one of its
entries only. -/
private theorem filter_eq_singleton {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {x : α} (hx : x ∈ l) {P : α → Bool} (hP : ∀ y ∈ l, P y = true ↔ y = x) :
    l.filter P = [x] := by
  have h : l.filter P = l.filter fun y => y == x :=
    List.filter_congr fun y hy => by
      rw [Bool.eq_iff_iff, hP y hy, beq_iff_eq]
  rw [h, List.filter_beq, List.count_eq_one_of_mem hl hx, List.replicate_one]

variable {n d : ℕ}

/-- The pairs of places `s < t` of a word that carry the same letter, other than the letter
`a`. -/
private def chordPlaces (ℓ : Fin n → ℕ) (a : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter fun st =>
    st.1 < st.2 ∧ ℓ st.1 = ℓ st.2 ∧ ℓ st.1 ≠ a

/-- The pairs of places of the chords other than `a`. -/
private theorem mem_chordPlaces {ℓ : Fin n → ℕ} {a : ℕ} {st : Fin n × Fin n} :
    st ∈ chordPlaces ℓ a ↔ st.1 < st.2 ∧ ℓ st.1 = ℓ st.2 ∧ ℓ st.1 ≠ a := by
  obtain ⟨s, t⟩ := st
  simp [chordPlaces, List.mem_product]

/-- No pair of places is listed twice. -/
private theorem nodup_chordPlaces (ℓ : Fin n → ℕ) (a : ℕ) : (chordPlaces ℓ a).Nodup :=
  ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

/-- A letter other than `a` with exactly two places has one pair of places. -/
private theorem exists_mem_chordPlaces {ℓ : Fin n → ℕ} {a : ℕ} {u u' : Fin n} (hu : ℓ u ≠ a)
    (hne : u' ≠ u) (h : ∀ v, ℓ v = ℓ u ↔ v = u ∨ v = u') :
    ∃ st ∈ chordPlaces ℓ a, (st.1 = u ∨ st.2 = u) ∧
      ∀ st' ∈ chordPlaces ℓ a, ℓ st'.1 = ℓ u → st' = st := by
  have hu' : ℓ u' = ℓ u := (h u').2 (Or.inr rfl)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨(u', u), mem_chordPlaces.2 ⟨hlt, hu', hu' ▸ hu⟩, Or.inr rfl, fun st' hst' hℓ => ?_⟩
    obtain ⟨h1, h2, -⟩ := mem_chordPlaces.1 hst'
    rcases (h st'.1).1 hℓ with e1 | e1 <;> rcases (h st'.2).1 (h2 ▸ hℓ) with e2 | e2
    · exact absurd (e1.trans e2.symm) h1.ne
    · exact absurd (e1 ▸ e2 ▸ h1) hlt.asymm
    · exact Prod.ext e1 e2
    · exact absurd (e1.trans e2.symm) h1.ne
  · refine ⟨(u, u'), mem_chordPlaces.2 ⟨hlt, hu'.symm, hu⟩, Or.inl rfl, fun st' hst' hℓ => ?_⟩
    obtain ⟨h1, h2, -⟩ := mem_chordPlaces.1 hst'
    rcases (h st'.1).1 hℓ with e1 | e1 <;> rcases (h st'.2).1 (h2 ▸ hℓ) with e2 | e2
    · exact absurd (e1.trans e2.symm) h1.ne
    · exact Prod.ext e1 e2
    · exact absurd (e1 ▸ e2 ▸ h1) hlt.asymm
    · exact absurd (e1.trans e2.symm) h1.ne

/-- The contacts of the chords other than `a`: for every two places of the word with the same
letter, other than `a`, a contact with the mark of this letter between the slots of the two
places. -/
private def chordContacts (ℓ : Fin n → ℕ) (mark : ℕ → Fin d) (a : ℕ) :
    List (Fin d × Fin n × Fin n) :=
  (chordPlaces ℓ a).map fun st => (mark (ℓ st.1), st.1, st.2)

/-- The marks met in a slot by the contacts of the chords other than `a`. -/
private theorem turnMarks_chordContacts (ℓ : Fin n → ℕ) (mark : ℕ → Fin d) (a : ℕ) (τ : Fin n) :
    Data.turnMarks (chordContacts ℓ mark a) τ =
      ((chordPlaces ℓ a).filter fun st => st.1 = τ ∨ st.2 = τ).map fun st => mark (ℓ st.1) := by
  simp [Data.turnMarks, chordContacts, List.filter_map, Function.comp_def]

/-- The slot of a place with the letter `a`, or with a letter that has no other place, has none
of the contacts of the chords other than `a`. -/
private theorem turnMarks_chordContacts_eq_nil {ℓ : Fin n → ℕ} {mark : ℕ → Fin d} {a : ℕ}
    {τ : Fin n} (h : ℓ τ = a ∨ ∀ v, ℓ v = ℓ τ → v = τ) :
    Data.turnMarks (chordContacts ℓ mark a) τ = [] := by
  rw [turnMarks_chordContacts, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro st hst
  obtain ⟨h1, h2, h3⟩ := mem_chordPlaces.1 hst
  simp only [decide_eq_true_eq]
  rintro (rfl | rfl)
  · rcases h with h | h
    · exact h3 h
    · exact h1.ne' (h st.2 h2.symm)
  · rcases h with h | h
    · exact h3 (h2.trans h)
    · exact h1.ne (h st.1 h2)

/-- The slot of a place with a letter other than `a` that has exactly two places has one of the
contacts of the chords other than `a`: that of its letter. -/
private theorem map_turnMarks_chordContacts {ℓ : Fin n → ℕ} {mark : ℕ → Fin d} {a : ℕ}
    {ν : Fin d → ℕ} {τ u' : Fin n} (hτ : ℓ τ ≠ a) (hne : u' ≠ τ)
    (h : ∀ v, ℓ v = ℓ τ ↔ v = τ ∨ v = u') (hν : ν (mark (ℓ τ)) = ℓ τ) :
    (Data.turnMarks (chordContacts ℓ mark a) τ).map ν = [ℓ τ] := by
  obtain ⟨st, hst, hst', huniq⟩ := exists_mem_chordPlaces hτ hne h
  have hℓ : ℓ st.1 = ℓ τ := by
    rcases hst' with rfl | rfl
    · rfl
    · exact (mem_chordPlaces.1 hst).2.1
  rw [turnMarks_chordContacts, filter_eq_singleton (nodup_chordPlaces ℓ a) hst]
  · simp [hℓ, hν]
  · intro st' hst''
    simp only [decide_eq_true_eq]
    constructor
    · intro hq
      refine huniq st' hst'' ?_
      rcases hq with rfl | rfl
      · rfl
      · exact (mem_chordPlaces.1 hst'').2.1
    · rintro rfl
      exact hst'

/-- The mark of a letter other than `a` with exactly two places has one of the contacts of the
chords other than `a`. -/
private theorem count_map_fst_chordContacts {ℓ : Fin n → ℕ} {mark : ℕ → Fin d} {a : ℕ}
    {j : Fin d} {u u' : Fin n} (hu : ℓ u ≠ a) (hne : u' ≠ u)
    (h : ∀ v, ℓ v = ℓ u ↔ v = u ∨ v = u') (hj : mark (ℓ u) = j)
    (hν : ∀ v, mark (ℓ v) = j → ℓ v = ℓ u) :
    ((chordContacts ℓ mark a).map Prod.fst).count j = 1 := by
  obtain ⟨st, hst, hst', huniq⟩ := exists_mem_chordPlaces hu hne h
  have hℓ : ℓ st.1 = ℓ u := by
    rcases hst' with rfl | rfl
    · rfl
    · exact (mem_chordPlaces.1 hst).2.1
  rw [List.count_eq_length_filter, chordContacts, List.map_map, List.filter_map, List.length_map,
    filter_eq_singleton (nodup_chordPlaces ℓ a) hst]
  · rfl
  · intro st' hst''
    simp only [Function.comp_apply, beq_iff_eq]
    constructor
    · intro hq
      exact huniq st' hst'' (hν _ hq)
    · rintro rfl
      rw [hℓ, hj]

/-- The marks met in a slot by two contacts. -/
private theorem turnMarks_pair (c₁ c₂ : Fin d × Fin n × Fin n) (τ : Fin n) :
    Data.turnMarks [c₁, c₂] τ = (if c₁.2.1 = τ ∨ c₁.2.2 = τ then [c₁.1] else []) ++
      if c₂.2.1 = τ ∨ c₂.2.2 = τ then [c₂.1] else [] := by
  by_cases h₁ : c₁.2.1 = τ ∨ c₁.2.2 = τ <;> by_cases h₂ : c₂.2.1 = τ ∨ c₂.2.2 = τ <;>
    simp [Data.turnMarks, h₁, h₂]

/-- The marks met in a slot by two lists of contacts, one after the other. -/
private theorem turnMarks_append (cs cs' : List (Fin d × Fin n × Fin n)) (τ : Fin n) :
    Data.turnMarks (cs ++ cs') τ = Data.turnMarks cs τ ++ Data.turnMarks cs' τ := by
  simp [Data.turnMarks]

/-- The marks met in a slot by the four lists of contacts of a four-term relation: those of the
letter of its place, and of the moving chord `b` before or after the chord `a` in the slot `y`,
or in the slot `x`. -/
private theorem map_turnMarks_fourTerm {ℓ : Fin n → ℕ} {ν : Fin d → ℕ}
    {cs : List (Fin d × Fin n × Fin n)} {x y z : Fin n} {j₁ j₂ : Fin d} {a b : ℕ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hx : ℓ x = a) (hy : ℓ y = a) (hz : ℓ z = b)
    (h₁ : ν j₁ = a) (h₂ : ν j₂ = b)
    (hcs : ∀ τ, (Data.turnMarks cs τ).map ν = if τ = x ∨ τ = y ∨ τ = z then [] else [ℓ τ])
    (τ : Fin n) :
    (Data.turnMarks (cs ++ [(j₂, y, z), (j₁, x, y)]) τ).map ν =
        (if τ = y then [b, ℓ τ] else [ℓ τ]) ∧
      (Data.turnMarks (cs ++ [(j₁, x, y), (j₂, y, z)]) τ).map ν =
        (if τ = y then [ℓ τ, b] else [ℓ τ]) ∧
      (Data.turnMarks (cs ++ [(j₂, x, z), (j₁, x, y)]) τ).map ν =
        (if τ = x then [b, ℓ τ] else [ℓ τ]) ∧
      (Data.turnMarks (cs ++ [(j₁, x, y), (j₂, x, z)]) τ).map ν =
        (if τ = x then [ℓ τ, b] else [ℓ τ]) := by
  simp only [turnMarks_append, List.map_append, hcs, turnMarks_pair]
  rcases eq_or_ne τ y with rfl | h1
  · simp [hxy, hxy.symm, hyz, hyz.symm, hy, h₁, h₂]
  rcases eq_or_ne τ x with rfl | h2
  · simp [hxy, hxy.symm, hxz, hxz.symm, hx, h₁, h₂]
  rcases eq_or_ne τ z with rfl | h3
  · simp [hyz, hyz.symm, hxz, hxz.symm, hz, h₂]
  · simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]

/-- The `τ`-th power of the cyclic shift of the slots moves the first slot to the slot `τ`. -/
private theorem finRotate_pow_apply_zero (τ : ℕ) (hτ : τ < n) :
    (finRotate n ^ τ) ⟨0, by omega⟩ = ⟨τ, hτ⟩ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact finRotate_of_lt (by omega)

/-- The Gauss word of a list of contacts between slots that follow each other in their order:
the marks met in the slots, one slot after the other. -/
private theorem gauss_finRotate (hn : 0 < n) (cs : List (Fin d × Fin n × Fin n)) :
    (⟨cs, finRotate n⟩ : Data n d).gauss ⟨0, hn⟩ =
      (List.finRange n).flatMap (Data.turnMarks cs) := by
  rw [Data.gauss, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  exact List.flatMap_congr fun τ _ => by rw [finRotate_pow_apply_zero τ.val τ.isLt]

/-- The four Gauss codes of a four-term relation on one circle, of order `d`,
are the Gauss words of four lists of contacts that differ only in two neighbouring contacts. -/
theorem exists_data_of_fourTerm {d : ℕ} (L : List ℕ) (a b : ℕ) (i₁ i₂ : ℕ)
    (h₁ : ChordDiagram.IsCode fun _ : Fin 1 => L.insertIdx i₁ b)
    (hd : (L.length + 1) / 2 = d)
    (ha₁ : L[i₁]? = some a) (ha₂ : L[i₂]? = some a) (hne : i₁ ≠ i₂) :
    ∃ (n : ℕ) (cs : List (Fin d × Fin n × Fin n)) (p : Equiv.Perm (Fin n)) (x₀ x y z : Fin n)
      (j₁ j₂ : Fin d) (ν : Fin d → ℕ),
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ j₁ ≠ j₂ ∧ Function.Injective ν ∧
      (∀ c ∈ cs, c.2.1 ≠ c.2.2) ∧ (∀ c ∈ cs, c.1 ≠ j₁ ∧ c.1 ≠ j₂) ∧
      (∀ j, j ≠ j₁ → j ≠ j₂ → (cs.map Prod.fst).count j = 1) ∧
      (∀ s, p.SameCycle x₀ s) ∧
      ((⟨cs ++ [(j₂, y, z), (j₁, x, y)], p⟩ : Data n d).gauss x₀).map ν = L.insertIdx i₁ b ∧
      ((⟨cs ++ [(j₁, x, y), (j₂, y, z)], p⟩ : Data n d).gauss x₀).map ν =
        L.insertIdx (i₁ + 1) b ∧
      ((⟨cs ++ [(j₂, x, z), (j₁, x, y)], p⟩ : Data n d).gauss x₀).map ν = L.insertIdx i₂ b ∧
      ((⟨cs ++ [(j₁, x, y), (j₂, x, z)], p⟩ : Data n d).gauss x₀).map ν =
        L.insertIdx (i₂ + 1) b := by
  obtain ⟨hi₁, ha₁⟩ := List.getElem?_eq_some_iff.1 ha₁
  obtain ⟨hi₂, ha₂⟩ := List.getElem?_eq_some_iff.1 ha₂
  -- the letters of the word with two feet of `b`, and their numbers of occurrences
  have hW : ∀ c ∈ L.insertIdx i₁ b, (L.insertIdx i₁ b).count c = 2 := fun c hc => by
    simpa using h₁ 0 c hc
  have hmemW : ∀ c, c ∈ L.insertIdx i₁ b ↔ c = b ∨ c ∈ L := fun c => List.mem_insertIdx hi₁.le
  have hcountW : ∀ c, (L.insertIdx i₁ b).count c = L.count c + if b = c then 1 else 0 :=
    fun c => by rw [(List.perm_insertIdx b L hi₁.le).count_eq, List.count_cons]; simp
  have hb : L.count b = 1 := by
    have := hW b ((hmemW b).2 (Or.inl rfl))
    rw [hcountW, if_pos rfl] at this
    omega
  have hc2 : ∀ c ∈ L, c ≠ b → L.count c = 2 := fun c hc hcb => by
    have := hW c ((hmemW c).2 (Or.inr hc))
    rwa [hcountW, if_neg (Ne.symm hcb), add_zero] at this
  -- the marks of the letters
  have hT : (L.insertIdx i₁ b).toFinset.card = d := by
    have h2 : ∑ c ∈ (L.insertIdx i₁ b).toFinset, (L.insertIdx i₁ b).count c =
        ∑ c ∈ (L.insertIdx i₁ b).toFinset, 2 :=
      Finset.sum_congr rfl fun c hc => hW c (List.mem_toFinset.1 hc)
    rw [List.sum_toFinset_count_eq_length, Finset.sum_const, smul_eq_mul,
      List.length_insertIdx_of_le_length hi₁.le] at h2
    omega
  obtain ⟨ν, hνinj, hνrange⟩ : ∃ ν : Fin d → ℕ, Function.Injective ν ∧
      ∀ c, (∃ j, ν j = c) ↔ c = b ∨ c ∈ L := by
    refine ⟨(L.insertIdx i₁ b).toFinset.orderEmbOfFin hT,
      ((L.insertIdx i₁ b).toFinset.orderEmbOfFin hT).injective, fun c => ?_⟩
    rw [← hmemW, ← List.mem_toFinset, ← Finset.mem_coe,
      ← Finset.range_orderEmbOfFin (L.insertIdx i₁ b).toFinset hT, Set.mem_range]
  have hd0 : 0 < d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  obtain ⟨mark, hmark, hνmark⟩ : ∃ mark : ℕ → Fin d, (∀ j, mark (ν j) = j) ∧
      ∀ c, c = b ∨ c ∈ L → ν (mark c) = c :=
    ⟨Function.invFun ν, Function.leftInverse_invFun hνinj,
      fun c hc => Function.invFun_eq ((hνrange c).2 hc)⟩
  -- the places of the letters
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨z, hz⟩ := exists_place_of_count_eq_one hb
    exact hne (Fin.mk.inj (((hz ⟨i₁, hi₁⟩).1 ha₁).trans ((hz ⟨i₂, hi₂⟩).1 ha₂).symm))
  obtain ⟨z, hz⟩ := exists_place_of_count_eq_one hb
  have hplaces : ∀ u : Fin L.length, L[u.val] ≠ b → ∃ u' : Fin L.length, u' ≠ u ∧
      ∀ v : Fin L.length, L[v.val] = L[u.val] ↔ v = u ∨ v = u' := fun u hu =>
    exists_place_of_count_eq_two (hc2 _ (List.getElem_mem u.isLt) hu) u rfl
  have hxy : (⟨i₂, hi₂⟩ : Fin L.length) ≠ ⟨i₁, hi₁⟩ := fun h => hne (Fin.mk.inj h).symm
  have hxa : ∀ v : Fin L.length, L[v.val] = a ↔ v = ⟨i₂, hi₂⟩ ∨ v = ⟨i₁, hi₁⟩ := by
    obtain ⟨u', hu', h⟩ := hplaces ⟨i₁, hi₁⟩ (by simpa [ha₁] using hab)
    simp only [ha₁] at h
    rcases (h ⟨i₂, hi₂⟩).1 ha₂ with e | e
    · exact absurd e hxy
    · exact fun v => (h v).trans (by rw [e, or_comm])
  have hyz : (⟨i₁, hi₁⟩ : Fin L.length) ≠ z := fun h => hab (ha₁.symm.trans ((hz _).2 h))
  have hxz : (⟨i₂, hi₂⟩ : Fin L.length) ≠ z := fun h => hab (ha₂.symm.trans ((hz _).2 h))
  have hj : mark a ≠ mark b := fun h => hab (by
    rw [← hνmark a (Or.inr (ha₁ ▸ List.getElem_mem hi₁)), h, hνmark b (Or.inl rfl)])
  have hA : ∀ τ : Fin L.length,
      (Data.turnMarks (chordContacts (fun u : Fin L.length => L[u.val]) mark a) τ).map ν =
        if τ = ⟨i₂, hi₂⟩ ∨ τ = ⟨i₁, hi₁⟩ ∨ τ = z then [] else [L[τ.val]] := fun τ => by
    by_cases h : τ = ⟨i₂, hi₂⟩ ∨ τ = ⟨i₁, hi₁⟩ ∨ τ = z
    · rw [if_pos h, turnMarks_chordContacts_eq_nil, List.map_nil]
      rcases or_assoc.2 h with h | h
      · exact Or.inl ((hxa τ).2 h)
      · exact Or.inr fun v hv => ((hz v).1 (hv.trans ((hz τ).2 h))).trans h.symm
    · rw [if_neg h]
      have hτa : L[τ.val] ≠ a := fun e => h (or_assoc.1 (Or.inl ((hxa τ).1 e)))
      have hτb : L[τ.val] ≠ b := fun e => h (Or.inr (Or.inr ((hz τ).1 e)))
      obtain ⟨u', hu', hu⟩ := hplaces τ hτb
      exact map_turnMarks_chordContacts hτa hu' hu
        (hνmark _ (Or.inr (List.getElem_mem τ.isLt)))
  have hνa : ν (mark a) = a := hνmark a (Or.inr (ha₁ ▸ List.getElem_mem hi₁))
  have hνb : ν (mark b) = b := hνmark b (Or.inl rfl)
  have hzb : L[z.val] = b := (hz z).2 rfl
  refine ⟨L.length, chordContacts (fun u : Fin L.length => L[u.val]) mark a, finRotate L.length,
    ⟨0, by omega⟩, ⟨i₂, hi₂⟩, ⟨i₁, hi₁⟩, z, mark a, mark b, ν, hxy, hyz, hxz, hj, hνinj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hc
    exact (mem_chordPlaces.1 hst).1.ne
  · intro c hc
    obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, h2, h3⟩ := mem_chordPlaces.1 hst
    have hmem : L[st.1.val] = b ∨ L[st.1.val] ∈ L := Or.inr (List.getElem_mem st.1.isLt)
    constructor
    · intro (e : mark L[st.1.val] = mark a)
      exact h3 (by rw [← hνmark _ hmem, e, hνa])
    · intro (e : mark L[st.1.val] = mark b)
      have hb' : L[st.1.val] = b := by rw [← hνmark _ hmem, e, hνb]
      exact h1.ne (((hz _).1 hb').trans ((hz _).1 (h2 ▸ hb')).symm)
  · intro j hj₁ hj₂
    have hjb : ν j ≠ b := fun e => hj₂ (by rw [← hmark j, e])
    have hja : ν j ≠ a := fun e => hj₁ (by rw [← hmark j, e])
    obtain ⟨u, hu, huj⟩ := List.getElem_of_mem (((hνrange (ν j)).1 ⟨j, rfl⟩).resolve_left hjb)
    obtain ⟨u', hu', h⟩ := hplaces ⟨u, hu⟩ (by simpa [huj] using hjb)
    refine count_map_fst_chordContacts (u := ⟨u, hu⟩) (by simpa [huj] using hja) hu' h
      (by simp [huj, hmark]) fun v hv => ?_
    change L[v.val] = L[u]
    rw [huj, ← hv, hνmark _ (Or.inr (List.getElem_mem v.isLt))]
  · intro s
    exact ⟨(s.val : ℤ), by rw [zpow_natCast]; exact finRotate_pow_apply_zero s.val s.isLt⟩
  · rw [gauss_finRotate, List.map_flatMap, (insertIdx_eq_flatMap L b i₁ hi₁).1]
    exact List.flatMap_congr fun τ _ =>
      (map_turnMarks_fourTerm hxy hyz hxz ha₂ ha₁ hzb hνa hνb hA τ).1
  · rw [gauss_finRotate, List.map_flatMap, (insertIdx_eq_flatMap L b i₁ hi₁).2]
    exact List.flatMap_congr fun τ _ =>
      (map_turnMarks_fourTerm hxy hyz hxz ha₂ ha₁ hzb hνa hνb hA τ).2.1
  · rw [gauss_finRotate, List.map_flatMap, (insertIdx_eq_flatMap L b i₂ hi₂).1]
    exact List.flatMap_congr fun τ _ =>
      (map_turnMarks_fourTerm hxy hyz hxz ha₂ ha₁ hzb hνa hνb hA τ).2.2.1
  · rw [gauss_finRotate, List.map_flatMap, (insertIdx_eq_flatMap L b i₂ hi₂).2]
    exact List.flatMap_congr fun τ _ =>
      (map_turnMarks_fourTerm hxy hyz hxz ha₂ ha₁ hzb hνa hνb hA τ).2.2.2

end MarkedWord

end Braid
