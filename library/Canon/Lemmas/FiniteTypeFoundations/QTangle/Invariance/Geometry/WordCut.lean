import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.Rebracket
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.CutTarget
import Canon.Lemmas.Tangle.MorseWordPieces

/-!
# A tangle with a word is cut by the levels of a stack

When the diagram of a tangle reads a word of slabs and levels draw this word, regular levels of
the tangle cut it into windows that read these levels; moves of brackets get empty windows.

## Main results

* `FiniteTypeFoundations.DrawnTangle.exists_isCut`: the cuts.
-/

noncomputable section

namespace FiniteTypeFoundations.DrawnTangle

open Set TangleB
open Autonomous.WordCat (Slab IsPath)
open Kontsevich (Level)

variable {a c : ℕ} {T : TangleB a c}

/-- A window that reads a composite word is cut at a regular level between the two parts. -/
theorem exists_window_split {x₀ x₁ lo hi : ℝ} {w₁ w₂ : List (Slab RibbonCat.sig)} (hlt : lo < hi)
    (h : T.IsWordIn x₀ x₁ lo hi [] (w₁ ++ w₂)) :
    ∃ ζ l, lo < ζ ∧ ζ < hi ∧ T.IsLevelWord x₀ x₁ ζ l ∧ T.IsWordIn x₀ x₁ lo ζ [] w₁ ∧
      T.IsWordIn x₀ x₁ ζ hi [] w₂ := by
  obtain ⟨zs, ws, hs, hr, hf, hw, ho⟩ := h
  have hws : ws = ws.flatten.map fun s => [s] := by
    clear hr hs ho hw
    induction hf with
    | nil => rfl
    | cons hi' _ ih =>
      obtain ⟨s, -, rfl⟩ := isItemAt_nil_iff.1 hi'
      rw [List.flatten_cons, List.singleton_append, List.map_cons, ← ih]
  have hwn : ∀ w : List (Slab RibbonCat.sig), (w.map fun s => [s]).flatten = w := fun w => by
    induction w with
    | nil => rfl
    | cons s w ih => rw [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  set k := w₁.length
  rw [← List.take_append_drop k zs] at hs hr
  rw [List.pairwise_append] at hs
  classical
  obtain ⟨ζ, h₁, h₂⟩ := exists_between (show (insert lo (zs.take k).toFinset).max'
    (Finset.insert_nonempty _ _) < (insert hi (zs.drop k).toFinset).min'
      (Finset.insert_nonempty _ _) from by
    rw [Finset.max'_lt_iff]
    intro y hy
    rw [Finset.lt_min'_iff]
    intro y' hy'
    simp only [Finset.mem_insert, List.mem_toFinset] at hy hy'
    rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
    · exact hlt
    · exact (hr _ (List.mem_append_right _ hy')).1
    · exact (hr _ (List.mem_append_left _ hy)).2
    · exact hs.2.2 _ hy _ hy')
  rw [Finset.max'_lt_iff] at h₁
  rw [Finset.lt_min'_iff] at h₂
  simp only [Finset.mem_insert, List.mem_toFinset, forall_eq_or_imp] at h₁ h₂
  have hζ : ζ ∉ zs := fun hm => by
    rw [← List.take_append_drop k zs] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact lt_irrefl _ (h₁.2 _ hm)
    · exact lt_irrefl _ (h₂.2 _ hm)
  obtain ⟨l, hl⟩ := (ho ζ ⟨h₁.1.le, h₂.1.le⟩ hζ).1
  refine ⟨ζ, l, h₁.1, h₂.1, hl,
    ⟨zs.take k, ws.take k, hs.1, fun z hz => ⟨(hr z (List.mem_append_left _ hz)).1, h₁.2 z hz⟩,
      List.forall₂_take k hf, ?_, fun z hz hn => ho z ⟨hz.1, hz.2.trans h₂.1.le⟩ fun hm => ?_⟩,
    ⟨zs.drop k, ws.drop k, hs.2.1, fun z hz => ⟨h₂.2 z hz, (hr z (List.mem_append_right _ hz)).2⟩,
      List.forall₂_drop k hf, ?_, fun z hz hn => ho z ⟨h₁.1.le.trans hz.1, hz.2⟩ fun hm => ?_⟩⟩
  · rw [hws, ← List.map_take, hwn, ← hw, List.take_left]
  · rw [← List.take_append_drop k zs] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hn hm
    · exact absurd hz.2 (not_le.2 (h₂.2 z hm))
  · rw [hws, ← List.map_drop, hwn, ← hw, List.drop_left]
  · rw [← List.take_append_drop k zs] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact absurd hz.1 (not_le.2 (h₁.2 z hm))
    · exact hn hm

/-- Levels that draw the word of a window cut it into their windows. -/
theorem exists_windows : ∀ (ls : List Level) (t b : NonAssocWord Bool), IsChainOf ls t b →
    ∀ lo hi : ℝ, 0 ≤ lo → hi ≤ T.height → lo < hi →
    T.IsWordIn 0 T.width lo hi [] (ls.map fun l => (levelSlab l).toList).reverse.flatten →
    T.IsLevelWord 0 T.width hi (boundarySigns t) →
    ∃ z : ℕ → ℝ, z 0 = hi ∧ lo < z ls.length + 1 ∧ lo ≤ z ls.length ∧
      (∀ j < ls.length, z (j + 1) < z j) ∧
      (∀ j : Fin ls.length,
        T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (levelSlab ls[j]).toList) ∧
      (∀ j ≤ ls.length, T.IsLevelWord 0 T.width (z j)
        (((QTangle.dirs t ls).getD j []).map not)) ∧
      T.IsWordIn 0 T.width lo (z ls.length) [] []
  | [], t, b, _, lo, hi, _, _, hlt, hW, hl =>
    ⟨fun _ => hi, rfl, by linarith, hlt.le, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j => j.elim0, fun j hj => by
        obtain rfl : j = 0 := Nat.le_zero.1 hj
        exact hl, by simpa using hW⟩
  | l :: ls, t, b, hc, lo, hi, h0, hH, hlt, hW, hl => by
    obtain ⟨rfl, hc'⟩ := isChainOf_cons.1 hc
    rw [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hW
    obtain ⟨ζ, L, hlo, hhi, hL, hlow, hup⟩ := exists_window_split hlt hW
    have hL' : T.IsLevelWord 0 T.width ζ (boundarySigns l.bottom) := by
      have hp := hup.isPath hhi.le (h0.trans hlo.le) hH hL hl
      have hq := isPath_levelSlab l
      rcases hs : levelSlab l with - | s <;> rw [hs] at hp hq
      · rw [show boundarySigns l.bottom = L from Eq.trans hq (Eq.symm hp)]
        exact hL
      · rw [show boundarySigns l.bottom = L from hq.1.trans hp.1.symm]
        exact hL
    obtain ⟨z, hz0, -, hzn, hz, hwin, hlev, hbot⟩ :=
      exists_windows ls l.bottom b hc' lo ζ h0 (hhi.le.trans hH) hlo hlow hL'
    refine ⟨fun j => Nat.casesOn j hi z, rfl, ?_, hzn, fun j hj => ?_, fun j => ?_, fun j hj => ?_,
      hbot⟩
    · show lo < z ls.length + 1
      linarith
    · rcases j with - | j
      · show z 0 < hi
        rwa [hz0]
      · exact hz j (by simpa using hj)
    · obtain ⟨_ | j, hj⟩ := j
      · show T.IsWordIn 0 T.width (z 0) hi [] (levelSlab l).toList
        rwa [hz0]
      · exact hwin ⟨j, by simpa using hj⟩
    · rcases j with - | j
      · exact hl
      · exact hlev j (by simpa using hj)

/-- **A tangle with the word of given levels is cut by them.** -/
theorem exists_isCut_of_levels {ls : List Level} {t b : NonAssocWord Bool} (hls : IsChainOf ls t b)
    (h : T.IsMorseWord (ls.map fun l => (levelSlab l).toList).reverse.flatten)
    (ht : boundarySigns t = T.topWord) : ∃ z, IsCut T t b ls z := by
  set W := (ls.map fun l => (levelSlab l).toList).reverse.flatten
  obtain ⟨hi, L, hpos, hlt, hL, hlow, htop⟩ :=
    exists_window_split (w₁ := W) (w₂ := []) T.height_pos (by rw [List.append_nil]; exact h)
  obtain ⟨lo, L', hlo, hlohi, hL', hbelow, hmid⟩ :=
    exists_window_split (w₁ := []) (w₂ := W) hpos (by rw [List.nil_append]; exact hlow)
  have hLt : L = boundarySigns t := by
    rw [ht]
    exact htop.isPath hlt.le hpos.le le_rfl hL h.isLevelWord_topWord
  obtain ⟨z, hz0, -, hzn, hz, hwin, hlev, hend⟩ := exists_windows ls t b hls lo hi hlo.le hlt.le
    hlohi (hmid) (hLt ▸ hL)
  refine ⟨z, ⟨hls, hz, hlo.trans_le hzn, by rwa [hz0], by rwa [hz0], ?_, hwin, hlev⟩⟩
  simpa using hbelow.append hlo.le hzn hend

/-- **A tangle with a word is cut by levels that draw the word.** -/
theorem exists_isCut {W : List (Slab RibbonCat.sig)} (h : T.IsMorseWord W)
    (t b : NonAssocWord Bool) (ht : boundarySigns t = T.topWord)
    (hb : boundarySigns b = T.botWord) : ∃ ls z, IsCut T t b ls z := by
  obtain ⟨ls, hls, hslabs⟩ := exists_levels_slabs (t := t) (b := b) (W := W)
    (by rw [ht, hb]; exact h.isPath)
  exact ⟨ls, exists_isCut_of_levels hls (hslabs ▸ h) ht⟩

end FiniteTypeFoundations.DrawnTangle

end
