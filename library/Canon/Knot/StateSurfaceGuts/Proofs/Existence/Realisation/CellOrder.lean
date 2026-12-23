/-
The order of the cells along an edge.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Cells

/-!
# The order of cells

Steps are counted anticlockwise on one disc.  The key of a cell at one of its edges is the sum of
the fewest and of the most steps to its other edges.  Of two different cells one lies between two
consecutive edges of the other, and where they share one of these edges their keys say on which
side: so the key orders the cells along every edge and no choice is made.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.slotSteps`, `SkeinStructure.Guts.DiscSystem.firstStep`,
  `SkeinStructure.Guts.DiscSystem.lastStep`, `SkeinStructure.Guts.DiscSystem.cellKey`.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_gap_of_cells`: a cell lies in one gap of another.
-/

open Set Metric Topology

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The edges passed from `s` anticlockwise to `t`, on one disc. -/
def slotSteps (s t : Σ i, Fin (D.sides i)) : ℕ :=
  (D.sides s.1 + (t.2 : ℕ) - (s.2 : ℕ)) % D.sides s.1

variable (D) in
/-- The fewest steps from `s` to another edge of `V`. -/
def firstStep (V : Set (Σ i, Fin (D.sides i))) (s : Σ i, Fin (D.sides i)) : ℕ :=
  sInf (D.slotSteps s '' (V \ {s}))

variable (D) in
/-- The most steps from `s` to another edge of `V`. -/
def lastStep (V : Set (Σ i, Fin (D.sides i))) (s : Σ i, Fin (D.sides i)) : ℕ :=
  sSup (D.slotSteps s '' (V \ {s}))

variable (D) in
/-- The key by which the cells through an edge are ordered. -/
def cellKey (V : Set (Σ i, Fin (D.sides i))) (s : Σ i, Fin (D.sides i)) : ℕ :=
  D.firstStep V s + D.lastStep V s

/-- Steps on one disc by cases. -/
theorem slotSteps_eq {i : Fin m} (f g : Fin (D.sides i)) :
    D.slotSteps ⟨i, f⟩ ⟨i, g⟩ =
      if (f : ℕ) ≤ g then (g : ℕ) - f else D.sides i + (g : ℕ) - f := by
  have := f.isLt
  have := g.isLt
  simp only [slotSteps]
  split_ifs with h
  · rw [show D.sides i + (g : ℕ) - f = (g : ℕ) - f + D.sides i by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- Steps are fewer than a turn. -/
theorem slotSteps_lt (s t : Σ i, Fin (D.sides i)) : D.slotSteps s t < D.sides s.1 :=
  Nat.mod_lt _ s.2.pos

/-- No steps lead to the same edge only. -/
theorem slotSteps_pos {i : Fin m} {f g : Fin (D.sides i)} (h : f ≠ g) :
    0 < D.slotSteps ⟨i, f⟩ ⟨i, g⟩ := by
  have := f.isLt
  have := fun e : (f : ℕ) = g => h (Fin.ext e)
  rw [slotSteps_eq]
  split_ifs <;> omega

/-- Steps from another edge are differences. -/
theorem slotSteps_sub {i : Fin m} (e f g : Fin (D.sides i)) :
    D.slotSteps ⟨i, f⟩ ⟨i, g⟩ =
      if D.slotSteps ⟨i, e⟩ ⟨i, f⟩ ≤ D.slotSteps ⟨i, e⟩ ⟨i, g⟩ then
        D.slotSteps ⟨i, e⟩ ⟨i, g⟩ - D.slotSteps ⟨i, e⟩ ⟨i, f⟩
      else D.sides i + D.slotSteps ⟨i, e⟩ ⟨i, g⟩ - D.slotSteps ⟨i, e⟩ ⟨i, f⟩ := by
  have := e.isLt
  have := f.isLt
  have := g.isLt
  simp only [slotSteps_eq]
  split_ifs <;> omega

/-- The next edge is one step on. -/
theorem slotSteps_nextSlot (hD : D.IsPrime) (s : Σ i, Fin (D.sides i)) :
    D.slotSteps s (D.nextSlot s) = 1 := by
  obtain ⟨i, f⟩ := s
  have h2 := hD.two_le_sides i
  have := f.isLt
  simp only [nextSlot, slotSteps_eq]
  rcases (show (f : ℕ) + 1 ≤ D.sides i by omega).lt_or_eq with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · rw [h, Nat.mod_self]
    split_ifs <;> omega

/-- Equal steps lead to one edge. -/
theorem eq_of_slotSteps_eq {i : Fin m} {e f g : Fin (D.sides i)}
    (h : D.slotSteps ⟨i, e⟩ ⟨i, f⟩ = D.slotSteps ⟨i, e⟩ ⟨i, g⟩) : f = g := by
  have := e.isLt
  have := f.isLt
  have := g.isLt
  simp only [slotSteps_eq] at h
  refine Fin.ext ?_
  split_ifs at h <;> omega

/-- Chords whose ends alternate in steps cross. -/
theorem crosses_of_slotSteps {i : Fin m} {e e' x y : Fin (D.sides i)} (hn : e ≠ e') (hn' : x ≠ y)
    (h₁ : 0 < D.slotSteps ⟨i, e⟩ ⟨i, x⟩) (h₂ : D.slotSteps ⟨i, e⟩ ⟨i, x⟩ < D.slotSteps ⟨i, e⟩ ⟨i, e'⟩)
    (h₃ : D.slotSteps ⟨i, e⟩ ⟨i, e'⟩ < D.slotSteps ⟨i, e⟩ ⟨i, y⟩) :
    Crosses (⟨i, e, e', hn⟩ : D.Chord) ⟨i, x, y, hn'⟩ := by
  have := e.isLt
  have := e'.isLt
  have := x.isLt
  have := y.isLt
  simp only [slotSteps_eq] at h₁ h₂ h₃
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_def, max_def] <;>
    split_ifs at * <;> omega

section Cell

variable {V : Set (Σ i, Fin (D.sides i))} {s t : Σ i, Fin (D.sides i)}

/-- A cell through an edge has further edges. -/
theorem nonempty_steps (hD : D.IsPrime) (hV : V ∈ D.cells) :
    (D.slotSteps s '' (V \ {s})).Nonempty := by
  refine Nonempty.image _ (nonempty_of_ncard_ne_zero ?_)
  have h2 := two_le_ncard_of_mem_cells hD hV
  have := pred_ncard_le_ncard_sdiff_singleton V s
  omega

/-- The first step leads to an edge of the cell. -/
theorem exists_slotSteps_eq_firstStep (hD : D.IsPrime) (hV : V ∈ D.cells) (s : Σ i, Fin (D.sides i)) :
    ∃ t ∈ V, t ≠ s ∧ D.slotSteps s t = D.firstStep V s := by
  obtain ⟨t, ⟨ht, hts⟩, he⟩ := Nat.sInf_mem (nonempty_steps (s := s) hD hV)
  exact ⟨t, ht, hts, he⟩

/-- The last step leads to an edge of the cell. -/
theorem exists_slotSteps_eq_lastStep (hD : D.IsPrime) (hV : V ∈ D.cells) (s : Σ i, Fin (D.sides i)) :
    ∃ t ∈ V, t ≠ s ∧ D.slotSteps s t = D.lastStep V s := by
  obtain ⟨t, ⟨ht, hts⟩, he⟩ := Nat.sSup_mem (nonempty_steps (s := s) hD hV)
    (toFinite _).bddAbove
  exact ⟨t, ht, hts, he⟩

/-- No edge of the cell comes before the first step. -/
theorem firstStep_le (ht : t ∈ V) (hts : t ≠ s) : D.firstStep V s ≤ D.slotSteps s t :=
  Nat.sInf_le ⟨t, ⟨ht, hts⟩, rfl⟩

/-- No edge of the cell comes after the last step. -/
theorem le_lastStep (ht : t ∈ V) (hts : t ≠ s) : D.slotSteps s t ≤ D.lastStep V s :=
  le_csSup (toFinite _).bddAbove ⟨t, ⟨ht, hts⟩, rfl⟩

/-- Bounds of the key of a cell at one of its edges. -/
theorem cellKey_bounds (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) :
    2 ≤ D.cellKey V s ∧ D.cellKey V s + 2 ≤ 2 * D.sides s.1 := by
  obtain ⟨t, ht, hts, he⟩ := exists_slotSteps_eq_firstStep hD hV s
  obtain ⟨u, hu, hus, he'⟩ := exists_slotSteps_eq_lastStep hD hV s
  have hle := le_lastStep ht hts (s := s)
  have hlt := slotSteps_lt s u
  obtain ⟨i, f⟩ := s
  obtain ⟨i', g⟩ := t
  obtain rfl : i = i' := fst_eq_of_mem_cells hV hs ht
  have hpos := slotSteps_pos (D := D) (f := f) (g := g) (fun h => hts (h ▸ rfl))
  simp only [cellKey] at *
  omega

end Cell

/-- **A cell lies in one gap of another.**  Between the edge `e` and the next edge of the cell
`V` all the edges of `V'` are found, and shared ends are sorted by the keys. -/
theorem exists_gap_of_cells (hX : IsPared P) (hD : D.IsPrime)
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) (hV' : V' ∈ D.cells) (hne : V ≠ V')
    {i : Fin m} (hi : ∀ s ∈ V ∪ V', s.1 = i) :
    ∃ e ∈ V, ¬ D.HoldsGap V e ∧ ∀ x ∈ V', D.slotSteps e x ≤ D.firstStep V e ∧
      (x = e → D.cellKey V' x < D.cellKey V x) ∧
      (D.slotSteps e x = D.firstStep V e → D.cellKey V x < D.cellKey V' x) := by
  have mk : ∀ s ∈ V ∪ V', ∃ f : Fin (D.sides i), s = ⟨i, f⟩ := by
    rintro ⟨i', f⟩ hs
    obtain rfl : i' = i := hi _ hs
    exact ⟨f, rfl⟩
  -- a cell within one gap
  suffices hgap : ∃ e ∈ V, ∀ x ∈ V', D.slotSteps e x ≤ D.firstStep V e by
    obtain ⟨e, he, hin⟩ := hgap
    obtain ⟨f, rfl⟩ := mk e (Or.inl he)
    obtain ⟨y, hy, hye, hya⟩ := exists_slotSteps_eq_firstStep hD hV ⟨i, f⟩
    obtain ⟨g, rfl⟩ := mk y (Or.inl hy)
    have hfg : f ≠ g := fun h => hye (h ▸ rfl)
    have hapos := slotSteps_pos (D := D) hfg
    refine ⟨_, he, fun hh => ?_, fun x hx => ⟨hin x hx, ?_, fun hxa => ?_⟩⟩
    · have h1 : D.firstStep V ⟨i, f⟩ ≤ 1 := by
        rw [← slotSteps_nextSlot hD ⟨i, f⟩]
        refine firstStep_le hh.2.1 fun h => ?_
        have := slotSteps_nextSlot hD (⟨i, f⟩ : Σ i, Fin (D.sides i))
        rw [h, slotSteps_eq] at this
        simp at this
      have hsub : V' ⊆ {(⟨i, f⟩ : Σ i, Fin (D.sides i)), D.nextSlot ⟨i, f⟩} := by
        intro x hx
        obtain ⟨x', rfl⟩ := mk x (Or.inr hx)
        have hx1 := (hin _ hx).trans h1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx1 with h | h
        · left
          obtain rfl : x' = f := eq_of_slotSteps_eq (D := D) (e := f)
            (h.trans (by simp [slotSteps_eq]))
          rfl
        · right
          show _ = (⟨i, (D.nextSlot ⟨i, f⟩).2⟩ : Σ i, Fin (D.sides i))
          obtain rfl : x' = (D.nextSlot ⟨i, f⟩).2 := eq_of_slotSteps_eq (D := D) (e := f)
            (h.trans (slotSteps_nextSlot hD ⟨i, f⟩).symm)
          rfl
      have h2 := two_le_ncard_of_mem_cells hD hV'
      have hV'eq := eq_of_subset_of_ncard_le hsub
        ((ncard_insert_le _ _).trans (by rw [ncard_singleton]; omega)) (toFinite _)
      have hsubV : V' ⊆ V := hV'eq ▸ pair_subset hh.1 hh.2.1
      rcases hh.2.2 with hcard | hpure
      · exact hne (eq_of_subset_of_ncard_le hsubV (by omega) (toFinite _)).symm
      · obtain ⟨c, hc⟩ := exists_chord_ends hD (⟨i, f⟩ : Σ i, Fin (D.sides i))
        rcases hV with ⟨d, -, -, rfl⟩ | ⟨γ, n, hγ, rfl⟩
        · exact hne (eq_of_subset_of_ncard_le hsubV (by rw [d.ncard_ends]; omega) (toFinite _)).symm
        have hca : D.Absorbed c := ⟨hpure c hc, γ, n, hγ, hc ▸ pair_subset hh.1 hh.2.1⟩
        exact hne (eq_of_absorbed hD hV' (Or.inr ⟨γ, n, hγ, rfl⟩) hca (by rw [hc, hV'eq])
          (by rw [hc]; exact pair_subset hh.1 hh.2.1)).symm
    · rintro rfl
      obtain ⟨u, hu, hux, hua⟩ := exists_slotSteps_eq_lastStep hD hV' ⟨i, f⟩
      obtain ⟨v, hv, hvx, hvb⟩ := exists_slotSteps_eq_firstStep hD hV' ⟨i, f⟩
      obtain ⟨w, hw, hwx, hwb⟩ := exists_slotSteps_eq_lastStep hD hV ⟨i, f⟩
      have h1 := le_lastStep hy hye (s := ⟨i, f⟩)
      have h2 := hin u hu
      have h3 := hin v hv
      have h4 := le_lastStep hv hvx (s := ⟨i, f⟩)
      refine lt_of_le_of_ne (by simp only [cellKey] at *; omega) fun heq => ?_
      -- equal keys make both cells the same pair
      have hVsub : V ⊆ {(⟨i, f⟩ : Σ i, Fin (D.sides i)), ⟨i, g⟩} := by
        intro z hz
        obtain ⟨z', rfl⟩ := mk z (Or.inl hz)
        rcases eq_or_ne z' f with rfl | hzf
        · exact Or.inl rfl
        refine Or.inr ?_
        have h5 := firstStep_le hz (s := ⟨i, f⟩) fun h => hzf (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        have h6 := le_lastStep hz (s := ⟨i, f⟩) fun h => hzf (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        simp only [cellKey] at heq
        obtain rfl : z' = g := eq_of_slotSteps_eq (D := D) (e := f) (by omega)
        rfl
      have hV'sub : V' ⊆ {(⟨i, f⟩ : Σ i, Fin (D.sides i)), ⟨i, g⟩} := by
        intro z hz
        obtain ⟨z', rfl⟩ := mk z (Or.inr hz)
        rcases eq_or_ne z' f with rfl | hzf
        · exact Or.inl rfl
        refine Or.inr ?_
        have h5 := firstStep_le hz (s := ⟨i, f⟩) fun h => hzf (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        have h6 := hin _ hz
        simp only [cellKey] at heq
        obtain rfl : z' = g := eq_of_slotSteps_eq (D := D) (e := f) (by omega)
        rfl
      have hle : ({(⟨i, f⟩ : Σ i, Fin (D.sides i)), ⟨i, g⟩} : Set _).ncard ≤ 2 :=
        (ncard_insert_le _ _).trans (by rw [ncard_singleton])
      exact hne ((eq_of_subset_of_ncard_le hVsub
          (hle.trans (two_le_ncard_of_mem_cells hD hV)) (toFinite _)).trans
        (eq_of_subset_of_ncard_le hV'sub
          (hle.trans (two_le_ncard_of_mem_cells hD hV')) (toFinite _)).symm)
    · obtain ⟨x', rfl⟩ := mk x (Or.inr hx)
      obtain rfl : x' = g := eq_of_slotSteps_eq (D := D) (e := f) (hxa.trans hya.symm)
      -- seen from the far end the other edges of `V` come first
      have hVle : ∀ z ∈ V, z ≠ ⟨i, x'⟩ →
          D.slotSteps ⟨i, x'⟩ z ≤ D.sides i - D.firstStep V ⟨i, f⟩ := by
        intro z hz hzx
        obtain ⟨z', rfl⟩ := mk z (Or.inl hz)
        rw [slotSteps_sub f, hya]
        have hlt := slotSteps_lt (⟨i, f⟩ : Σ i, Fin (D.sides i)) ⟨i, z'⟩
        rcases eq_or_ne z' f with rfl | hzf
        · rw [if_neg (by simp [slotSteps_eq]; omega)]
          simp [slotSteps_eq]
        · have h5 := firstStep_le hz (s := ⟨i, f⟩) fun h => hzf (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
          rw [if_pos h5]
          simp only at hlt
          omega
      have hV'ge : ∀ z ∈ V', z ≠ ⟨i, x'⟩ →
          D.sides i - D.firstStep V ⟨i, f⟩ ≤ D.slotSteps ⟨i, x'⟩ z := by
        intro z hz hzx
        obtain ⟨z', rfl⟩ := mk z (Or.inr hz)
        have h6 := hin _ hz
        have hne' : D.slotSteps ⟨i, f⟩ ⟨i, z'⟩ ≠ D.firstStep V ⟨i, f⟩ := fun h =>
          hzx (congrArg (Sigma.mk i) (eq_of_slotSteps_eq (D := D) (e := f) (h.trans hya.symm)))
        rw [slotSteps_sub f, hya, if_neg (by omega)]
        omega
      have hVf : D.slotSteps ⟨i, x'⟩ ⟨i, f⟩ = D.sides i - D.firstStep V ⟨i, f⟩ := by
        rw [slotSteps_sub f, hya, if_neg (by simp [slotSteps_eq]; omega)]
        simp [slotSteps_eq]
      obtain ⟨u, hu, hux, hua⟩ := exists_slotSteps_eq_lastStep hD hV ⟨i, x'⟩
      obtain ⟨v, hv, hvx, hvb⟩ := exists_slotSteps_eq_firstStep hD hV ⟨i, x'⟩
      obtain ⟨w, hw, hwx, hwb⟩ := exists_slotSteps_eq_firstStep hD hV' ⟨i, x'⟩
      obtain ⟨r, hr, hrx, hra⟩ := exists_slotSteps_eq_lastStep hD hV' ⟨i, x'⟩
      have b₁ := hVle u hu hux
      have b₂ := hVle v hv hvx
      have b₃ := hV'ge w hw hwx
      have b₄ := hV'ge r hr hrx
      refine lt_of_le_of_ne (by simp only [cellKey]; omega) fun heq => ?_
      simp only [cellKey] at heq
      have hsub : ∀ W, W = V ∨ W = V' → W ⊆ {(⟨i, f⟩ : Σ i, Fin (D.sides i)), ⟨i, x'⟩} := by
        rintro W hW z hz
        obtain ⟨z', rfl⟩ := mk z (hW.elim (fun h => Or.inl (h ▸ hz)) fun h => Or.inr (h ▸ hz))
        rcases eq_or_ne z' x' with rfl | hzx
        · exact Or.inr rfl
        have hzx' : (⟨i, z'⟩ : Σ i, Fin (D.sides i)) ≠ ⟨i, x'⟩ := fun h => hzx (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        refine Or.inl (congrArg (Sigma.mk i) (eq_of_slotSteps_eq (D := D) (e := x') ?_))
        rw [hVf]
        rcases hW with rfl | rfl
        · have c₁ := hVle _ hz hzx'
          have c₂ := firstStep_le hz hzx'
          omega
        · have c₁ := hV'ge _ hz hzx'
          have c₂ := le_lastStep hz hzx'
          omega
      have hle : ({(⟨i, f⟩ : Σ i, Fin (D.sides i)), ⟨i, x'⟩} : Set _).ncard ≤ 2 :=
        (ncard_insert_le _ _).trans (by rw [ncard_singleton])
      exact hne ((eq_of_subset_of_ncard_le (hsub V (Or.inl rfl))
          (hle.trans (two_le_ncard_of_mem_cells hD hV)) (toFinite _)).trans
        (eq_of_subset_of_ncard_le (hsub V' (Or.inr rfl))
          (hle.trans (two_le_ncard_of_mem_cells hD hV')) (toFinite _)).symm)
  by_cases hsub : V' ⊆ V
  · -- a pair of edges of `V`, not separated in it
    have h2 : V'.ncard = 2 := le_antisymm
      (inter_eq_right.2 hsub ▸ ncard_inter_le_two hX hD hV hV' hne)
      (two_le_ncard_of_mem_cells hD hV')
    obtain ⟨u, v, huv, rfl⟩ := ncard_eq_two.1 h2
    obtain ⟨u', rfl⟩ := mk u (Or.inr (Or.inl rfl))
    obtain ⟨v', rfl⟩ := mk v (Or.inr (Or.inr rfl))
    have huv' : u' ≠ v' := fun h => huv (h ▸ rfl)
    have hu := hsub (Or.inl rfl)
    have hv := hsub (Or.inr rfl)
    have h0 : ∀ f : Fin (D.sides i), D.slotSteps ⟨i, f⟩ ⟨i, f⟩ = 0 := fun f => by simp [slotSteps_eq]
    rcases eq_or_ne (D.firstStep V ⟨i, u'⟩) (D.slotSteps ⟨i, u'⟩ ⟨i, v'⟩) with he | he
    · exact ⟨_, hu, by rintro x (rfl | rfl) <;> simp [h0, he]⟩
    rcases eq_or_ne (D.firstStep V ⟨i, v'⟩) (D.slotSteps ⟨i, v'⟩ ⟨i, u'⟩) with he' | he'
    · exact ⟨_, hv, by rintro x (rfl | rfl) <;> simp [h0, he']⟩
    exfalso
    have l1 := firstStep_le hv (s := ⟨i, u'⟩) (Ne.symm huv)
    have l2 := firstStep_le hu (s := ⟨i, v'⟩) huv
    obtain ⟨a, ha, hau, haa⟩ := exists_slotSteps_eq_firstStep hD hV ⟨i, u'⟩
    obtain ⟨b, hb, hbv, hbb⟩ := exists_slotSteps_eq_firstStep hD hV ⟨i, v'⟩
    obtain ⟨a', rfl⟩ := mk a (Or.inl ha)
    obtain ⟨b', rfl⟩ := mk b (Or.inl hb)
    have ha0 := slotSteps_pos (D := D) (f := u') (g := a') fun h => hau (h ▸ rfl)
    have hb0 := slotSteps_pos (D := D) (f := v') (g := b') fun h => hbv (h ▸ rfl)
    have hlt := slotSteps_lt (⟨i, v'⟩ : Σ i, Fin (D.sides i)) ⟨i, u'⟩
    have hlt' := slotSteps_lt (⟨i, u'⟩ : Σ i, Fin (D.sides i)) ⟨i, b'⟩
    have e1 := slotSteps_sub (D := D) u' v' u'
    have e2 := slotSteps_sub (D := D) u' v' b'
    have hb' : D.slotSteps ⟨i, u'⟩ ⟨i, v'⟩ < D.slotSteps ⟨i, u'⟩ ⟨i, b'⟩ := by
      rw [h0] at e1
      simp only at hlt hlt'
      split_ifs at e1 e2 <;> omega
    have hab : a' ≠ b' := fun h => by subst h; omega
    refine not_crosses_of_cells hX hD hV' hV hne.symm (c := ⟨i, u', v', huv'⟩)
      (d := ⟨i, a', b', hab⟩) subset_rfl (pair_subset ha hb)
      (crosses_of_slotSteps huv' hab ha0 ?_ hb')
    omega
  · obtain ⟨x0, hx0, hx0V⟩ := not_subset.1 hsub
    obtain ⟨e, he, hmin⟩ := exists_min_image V (fun s => D.slotSteps s x0) (toFinite _)
      (nonempty_of_ncard_ne_zero (by have := two_le_ncard_of_mem_cells hD hV; omega))
    refine ⟨e, he, fun x hx => ?_⟩
    obtain ⟨f, rfl⟩ := mk e (Or.inl he)
    obtain ⟨x0', rfl⟩ := mk x0 (Or.inr hx0)
    obtain ⟨x', rfl⟩ := mk x (Or.inr hx)
    obtain ⟨y, hy, hye, hya⟩ := exists_slotSteps_eq_firstStep hD hV ⟨i, f⟩
    obtain ⟨g, rfl⟩ := mk y (Or.inl hy)
    have hfg : f ≠ g := fun h => hye (h ▸ rfl)
    have hx0pos := slotSteps_pos (D := D) (f := f) (g := x0') fun h => hx0V (h ▸ he)
    have hlt : D.slotSteps ⟨i, f⟩ ⟨i, x0'⟩ < D.slotSteps ⟨i, f⟩ ⟨i, g⟩ := by
      by_contra! hle
      have hne0 : D.slotSteps ⟨i, f⟩ ⟨i, g⟩ ≠ D.slotSteps ⟨i, f⟩ ⟨i, x0'⟩ := fun h =>
        hx0V ((eq_of_slotSteps_eq h : g = x0') ▸ hy)
      have := hmin _ hy
      have hg := slotSteps_pos (D := D) hfg
      rw [slotSteps_sub f g x0', if_pos hle] at this
      omega
    by_contra! hgt
    have hxx0 : x0' ≠ x' := fun h => by subst h; omega
    exact not_crosses_of_cells hX hD hV hV' hne (c := ⟨i, f, g, hfg⟩)
      (d := ⟨i, x0', x', hxx0⟩) (pair_subset he hy) (pair_subset hx0 hx)
      (crosses_of_slotSteps hfg hxx0 hx0pos hlt (by omega))

end SkeinStructure.Guts.DiscSystem

end
