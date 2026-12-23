/-
The chord diagrams of a given order form the finite set `ChordDiagram.OnCircles.ofOrder`.
-/
import Canon.Lemmas.ChordDiagram.Code

/-!
# The chord diagrams of a given order

The finite set `ChordDiagram.OnCircles.ofOrder k m` is built from the codes
`ChordDiagram.codesOfOrder k m`, in which the chords are put in one at a time. This file proves
that it consists exactly of the chord diagrams of order `m` on `k` circles
(`ChordDiagram.OnCircles.mem_ofOrder`); in particular these are finitely many.
-/

namespace ChordDiagram

variable {k : ℕ}

/-- Putting a letter into a word of a family makes the concatenation one letter longer. -/
theorem length_flat_insertAt (w : Fin k → List ℕ) (c : Fin k) {i : ℕ} (hi : i ≤ (w c).length)
    (b : ℕ) : (flat (insertAt w c i b)).length = (flat w).length + 1 := by
  rw [length_flat, length_flat]
  unfold insertAt
  have h : ∀ c', (Function.update w c ((w c).insertIdx i b) c').length
      = (w c').length + if c' = c then 1 else 0 := by
    intro c'
    by_cases hc : c' = c
    · subst hc
      rw [Function.update_self, List.length_insertIdx_of_le_length hi, if_pos rfl]
    · rw [Function.update_of_ne hc, if_neg hc, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Renaming commutes with putting a letter into a word. -/
theorem map_insertAt (w : Fin k → List ℕ) (c : Fin k) (i b : ℕ) (f : ℕ → ℕ) :
    (fun c' => (insertAt w c i b c').map f) = insertAt (fun c' => (w c').map f) c i (f b) := by
  funext c'
  unfold insertAt
  by_cases hc : c' = c
  · subst hc
    rw [Function.update_self, Function.update_self, List.map_insertIdx]
  · rw [Function.update_of_ne hc, Function.update_of_ne hc]

/-- Putting a letter in after the first of two stretches of a word. -/
theorem insertIdx_append_length (s₁ s₂ : List ℕ) (a : ℕ) :
    (s₁ ++ s₂).insertIdx s₁.length a = s₁ ++ a :: s₂ := by
  induction s₁ with
  | nil => simp
  | cons x s ih => simp [ih]

/-- The concatenation of a family of empty words is empty. -/
theorem flat_nil : flat (fun _ : Fin k => ([] : List ℕ)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨c, hc⟩ := mem_flat.mp ha
  simp at hc

/-- A family whose concatenation is empty consists of empty words. -/
theorem eq_nil_of_flat_eq_nil {w : Fin k → List ℕ} (h : flat w = []) : w = fun _ => [] := by
  funext c
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have : a ∈ flat w := mem_flat.mpr ⟨c, ha⟩
  rw [h] at this
  simp at this

/-- The number of letters of a Gauss code is twice its number of different letters. -/
theorem IsCode.length_flat {w : Fin k → List ℕ} (hw : IsCode w) :
    (flat w).length = 2 * (flat w).dedup.length := by
  rw [isCode_iff_flat] at hw
  rw [← List.sum_map_count_dedup_eq_length (flat w)]
  have h : (flat w).dedup.map (fun x => (flat w).count x) = (flat w).dedup.map fun _ => 2 := by
    apply List.map_congr_left
    intro a ha
    exact hw a (List.mem_dedup.mp ha)
  rw [h, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

/-- The codes in `codesOfOrder k m` are Gauss codes with `2 m` letters, all less than `m`. -/
theorem codesOfOrder_spec : ∀ {m : ℕ} {w : Fin k → List ℕ}, w ∈ codesOfOrder k m →
    IsCode w ∧ (flat w).length = 2 * m ∧ ∀ a ∈ flat w, a < m
  | 0, w, hw => by
    rw [codesOfOrder, Finset.mem_singleton] at hw
    subst hw
    rw [isCode_iff_flat, flat_nil]
    simp
  | m + 1, w, hw => by
    rw [codesOfOrder] at hw
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_image]
      at hw
    obtain ⟨u, hu, c, i, hi, c', rfl⟩ := hw
    obtain ⟨hcode, hlen, hlt⟩ := codesOfOrder_spec hu
    have hi' : i ≤ (u c).length := Nat.lt_succ_iff.mp hi
    have h0 : 0 ≤ (insertAt u c i m c').length := Nat.zero_le _
    have hm : m ∉ flat u := fun h => lt_irrefl m (hlt m h)
    have hmiss : IsCodeMissing (insertAt u c i m) m := by
      constructor
      · rw [count_flat_insertAt u c hi', List.count_eq_zero_of_not_mem hm]
        simp
      · intro a ha hne
        rw [count_flat_insertAt u c hi', if_neg hne, add_zero]
        rw [mem_flat_insertAt u c hi'] at ha
        rcases ha with ha | ha
        · exact absurd ha hne
        · exact isCode_iff_flat.mp hcode a ha
    refine ⟨hmiss.isCode_insertAt c' h0, ?_, ?_⟩
    · rw [length_flat_insertAt _ c' h0, length_flat_insertAt u c hi', hlen]
      ring
    · intro a ha
      rw [mem_flat_insertAt _ c' h0, mem_flat_insertAt u c hi'] at ha
      rcases ha with ha | ha | ha
      · omega
      · omega
      · exact Nat.lt_succ_of_lt (hlt a ha)

/-- Every Gauss code with `2 m` letters is obtained from a code in `codesOfOrder k m` by renaming
the letters injectively. -/
theorem exists_mem_codesOfOrder : ∀ (m : ℕ) (w : Fin k → List ℕ), IsCode w →
    (flat w).length = 2 * m → ∃ u ∈ codesOfOrder k m, ∃ f : ℕ → ℕ,
      (∀ a ∈ flat u, ∀ b ∈ flat u, f a = f b → a = b) ∧ w = fun c => (u c).map f
  | 0, w, _, hlen => by
    have hnil : flat w = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    refine ⟨fun _ => [], by rw [codesOfOrder]; exact Finset.mem_singleton_self _, id, ?_, ?_⟩
    · intro a ha
      rw [flat_nil] at ha
      simp at ha
    · rw [eq_nil_of_flat_eq_nil hnil]
      rfl
  | m + 1, w, hw, hlen => by
    -- a word that is not empty, and its first letter `a`
    have hne : flat w ≠ [] := by
      intro h
      rw [h] at hlen
      simp at hlen
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨c₁, hc₁⟩ := mem_flat.mp hx
    obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hc₁)
    -- take the first letter away
    set w₀ : Fin k → List ℕ := Function.update w c₁ t with hw₀
    have hw_eq : w = insertAt w₀ c₁ 0 a := by
      unfold insertAt
      rw [hw₀, Function.update_self, List.insertIdx_zero, Function.update_idem, ← hat,
        Function.update_eq_self]
    have hcode := isCode_iff_flat.mp hw
    have ha_mem : a ∈ flat w := mem_flat.mpr ⟨c₁, by rw [hat]; exact List.mem_cons_self⟩
    have hcount : ∀ y, (flat w).count y = (flat w₀).count y + if y = a then 1 else 0 := by
      intro y
      conv_lhs => rw [hw_eq]
      exact count_flat_insertAt w₀ c₁ (Nat.zero_le _) a y
    have hcount₀ : (flat w₀).count a = 1 := by
      have := hcount a
      rw [hcode a ha_mem, if_pos rfl] at this
      omega
    -- the other foot of `a`
    have ha₀ : a ∈ flat w₀ := List.count_pos_iff.mp (by omega)
    obtain ⟨c₂, hc₂⟩ := mem_flat.mp ha₀
    obtain ⟨s₁, s₂, hs⟩ := List.append_of_mem hc₂
    set w' : Fin k → List ℕ := Function.update w₀ c₂ (s₁ ++ s₂) with hw'
    have hi : s₁.length ≤ (w' c₂).length := by
      rw [hw', Function.update_self, List.length_append]
      omega
    have hw₀_eq : w₀ = insertAt w' c₂ s₁.length a := by
      unfold insertAt
      rw [hw', Function.update_self, Function.update_idem]
      rw [insertIdx_append_length, ← hs, Function.update_eq_self]
    have hcount' : ∀ y, (flat w₀).count y = (flat w').count y + if y = a then 1 else 0 := by
      intro y
      conv_lhs => rw [hw₀_eq]
      exact count_flat_insertAt w' c₂ hi a y
    have ha' : a ∉ flat w' := by
      have := hcount' a
      rw [hcount₀, if_pos rfl] at this
      exact List.count_eq_zero.mp (by omega)
    have hmem' : ∀ y, y ∈ flat w' → y ∈ flat w := by
      intro y hy
      rw [hw_eq, mem_flat_insertAt w₀ c₁ (Nat.zero_le _), hw₀_eq, mem_flat_insertAt w' c₂ hi]
      exact Or.inr (Or.inr hy)
    have hcode' : IsCode w' := by
      rw [isCode_iff_flat]
      intro y hy
      have hya : y ≠ a := fun h => ha' (h ▸ hy)
      have h1 := hcount y
      have h2 := hcount' y
      rw [if_neg hya] at h1 h2
      rw [← hcode y (hmem' y hy)]
      omega
    have hlen' : (flat w').length = 2 * m := by
      have h1 : (flat w).length = (flat w₀).length + 1 := by
        conv_lhs => rw [hw_eq]
        exact length_flat_insertAt w₀ c₁ (Nat.zero_le _) a
      have h2 : (flat w₀).length = (flat w').length + 1 := by
        conv_lhs => rw [hw₀_eq]
        exact length_flat_insertAt w' c₂ hi a
      omega
    -- the smaller code comes from the list, by induction
    obtain ⟨u', hu', f', hf', hwu⟩ := exists_mem_codesOfOrder m w' hcode' hlen'
    obtain ⟨-, -, hlt⟩ := codesOfOrder_spec hu'
    have hlen_c : (w' c₂).length = (u' c₂).length := by
      rw [hwu, List.length_map]
    have hi' : s₁.length ≤ (u' c₂).length := hlen_c ▸ hi
    have hf'_mem : ∀ y ∈ flat u', f' y ∈ flat w' := by
      intro y hy
      rw [hwu, flat_map]
      exact List.mem_map_of_mem hy
    set f : ℕ → ℕ := Function.update f' m a with hf
    have hf_eq : ∀ y ∈ flat u', f y = f' y := by
      intro y hy
      rw [hf, Function.update_of_ne (ne_of_lt (hlt y hy))]
    have hfm : f m = a := by rw [hf, Function.update_self]
    refine ⟨insertAt (insertAt u' c₂ s₁.length m) c₁ 0 m, ?_, f, ?_, ?_⟩
    · rw [codesOfOrder]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
        Finset.mem_image]
      exact ⟨u', hu', c₂, s₁.length, Nat.lt_succ_of_le hi', c₁, rfl⟩
    · intro y hy z hz hyz
      rw [mem_flat_insertAt _ c₁ (Nat.zero_le _), mem_flat_insertAt u' c₂ hi'] at hy hz
      have hy' : y = m ∨ y ∈ flat u' := by tauto
      have hz' : z = m ∨ z ∈ flat u' := by tauto
      rcases hy' with hy' | hy' <;> rcases hz' with hz' | hz'
      · rw [hy', hz']
      · exfalso
        rw [hy', hfm, hf_eq z hz'] at hyz
        exact ha' (hyz ▸ hf'_mem z hz')
      · exfalso
        rw [hz', hfm, hf_eq y hy'] at hyz
        exact ha' (hyz ▸ hf'_mem y hy')
      · rw [hf_eq y hy', hf_eq z hz'] at hyz
        exact hf' y hy' z hz' hyz
    · have hmap : (fun c => (u' c).map f) = w' := by
        rw [hwu]
        funext c
        apply List.map_congr_left
        intro y hy
        exact hf_eq y (mem_flat.mpr ⟨c, hy⟩)
      rw [map_insertAt, map_insertAt, hmap, hfm, ← hw₀_eq, ← hw_eq]

/-- The set `OnCircles.ofOrder k m` consists of the chord diagrams of order `m` on `k` circles. -/
theorem OnCircles.mem_ofOrder {m : ℕ} {D : OnCircles k} :
    D ∈ OnCircles.ofOrder k m ↔ D.order = m := by
  unfold OnCircles.ofOrder
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu⟩, hmem, rfl⟩
    rw [Finset.mem_subtype] at hmem
    obtain ⟨-, hlen, -⟩ := codesOfOrder_spec hmem
    rw [OnCircles.order_mk, ← length_flat, hlen]
    simp
  · intro h
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [OnCircles.order_mk, ← length_flat, hw.length_flat] at h
    have hlen : (flat w).length = 2 * m := by
      rw [hw.length_flat]
      simp at h
      rw [h]
    obtain ⟨u, hu, f, hf, rfl⟩ := exists_mem_codesOfOrder m w hw hlen
    have hucode : IsCode u := (codesOfOrder_spec hu).1
    exact ⟨⟨u, hucode⟩, Finset.mem_subtype.mpr hu, (OnCircles.mk_map hucode f hf).symm⟩

/-- There are finitely many chord diagrams of a given order on `k` circles. -/
theorem OnCircles.finite_order (k m : ℕ) : {D : OnCircles k | D.order = m}.Finite := by
  have h : {D : OnCircles k | D.order = m} = ↑(OnCircles.ofOrder k m) := by
    ext D
    simp [OnCircles.mem_ofOrder]
  rw [h]
  exact Finset.finite_toSet _

end ChordDiagram
