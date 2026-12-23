/-
The positions of the cells on the rims of the discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.CellOrder
import Canon.Lemmas.SkeinStructure.Guts.ChordHalves

/-!
# Positions of cells

The rim of a disc with `k` edges is read in the coordinate that puts the edge `j` on
`[2j, 2j + 1]`.  At each of its edges a cell has a position given by its key, and a width that a
parameter in `[-1, 1]` moves.  The section of a cell is cut from the disc by the chords from the
end of its interval at one edge to the start of that at the next, one for each gap it does not
hold.  Sections of different cells are disjoint.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.rimAt`, `SkeinStructure.Guts.DiscSystem.gapStart`,
  `SkeinStructure.Guts.DiscSystem.gapStop`, `SkeinStructure.Guts.DiscSystem.cellSection`.

## Main results

* `SkeinStructure.Guts.DiscSystem.disjoint_cellSection`: different cells have disjoint sections.
-/

open Set Metric Topology

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The point of the rim of the disc `i` at the coordinate `u`. -/
def rimAt (i : Fin m) (u : ℝ) : ℂ :=
  Circle.exp (Real.pi * u / D.sides i)

/-- The rim repeats after twice the number of edges. -/
theorem rimAt_add_period (i : Fin m) (u : ℝ) (l : ℤ) :
    D.rimAt i (u + l * (2 * D.sides i)) = D.rimAt i u := by
  rcases Nat.eq_zero_or_pos (D.sides i) with h | h
  · simp [rimAt, h]
  · have hk : (D.sides i : ℝ) ≠ 0 := by positivity
    refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨l, ?_⟩)
    field_simp

/-- Points of the rim have norm one. -/
theorem norm_rimAt (i : Fin m) (u : ℝ) : ‖D.rimAt i u‖ = 1 :=
  Circle.norm_coe _

/-- Points of the rim less than a turn apart differ. -/
theorem rimAt_ne {i : Fin m} {u v : ℝ} (h : u < v) (h' : v < u + 2 * D.sides i) :
    D.rimAt i u ≠ D.rimAt i v := by
  have hk : (0 : ℝ) < D.sides i := by linarith
  have hπ := Real.pi_pos
  have hd : Real.pi * v / D.sides i - Real.pi * u / D.sides i = Real.pi * (v - u) / D.sides i := by
    ring
  have h1 : 0 < Real.pi * (v - u) / D.sides i := div_pos (by nlinarith) hk
  have h2 : Real.pi * (v - u) / D.sides i < 2 * Real.pi := by
    rw [div_lt_iff₀ hk]
    nlinarith
  intro e
  exact rimPoint_ne (x := Real.pi * v / D.sides i) (y := Real.pi * u / D.sides i) (by rw [hd]; exact h1)
    (by rw [hd]; exact h2) (Subtype.ext e.symm)

/-- The sign of the function of a chord on the rim. -/
theorem chordMap_rimAt_neg_iff {i : Fin m} {a b c : ℝ} (hab : a < b)
    (hb : b < a + 2 * D.sides i) (hac : a ≤ c) (hc : c < a + 2 * D.sides i) :
    chordMap (D.rimAt i a) (D.rimAt i b) (D.rimAt i c) < 0 ↔ a < c ∧ c < b := by
  have hk : (0 : ℝ) < D.sides i := by linarith
  have hπ := Real.pi_pos
  have mono : ∀ {x y : ℝ}, x < y → Real.pi * x / D.sides i < Real.pi * y / D.sides i :=
    fun h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hπ) hk
  have e : ∀ x : ℝ, Real.pi * (x + 2 * D.sides i) / D.sides i =
      Real.pi * x / D.sides i + 2 * Real.pi := fun x => by field_simp
  have hc' : Real.pi * a / D.sides i ≤ Real.pi * c / D.sides i :=
    hac.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (mono h).le
  rw [rimAt, rimAt, rimAt, chordMap_exp_neg_iff (mono hab) (e a ▸ mono hb) hc' (e a ▸ mono hc)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨?_, ?_⟩
  all_goals first
    | exact mono h₁
    | exact mono h₂
    | (by_contra! h; rcases h.eq_or_lt with h | h <;>
        first
          | exact h₁.ne' (h ▸ rfl)
          | exact h₂.ne' (h ▸ rfl)
          | exact h₁.not_gt (mono h)
          | exact h₂.not_gt (mono h))

open scoped Classical in
variable (D) in
/-- The edge of a cell that follows a given one. -/
def cellNext (V : Set (Σ i, Fin (D.sides i))) (s : Σ i, Fin (D.sides i)) : Σ i, Fin (D.sides i) :=
  if h : ∃ t ∈ V, t ≠ s ∧ D.slotSteps s t = D.firstStep V s then h.choose else s

/-- The next edge of a cell is the one at the fewest steps. -/
theorem cellNext_spec (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    (s : Σ i, Fin (D.sides i)) :
    D.cellNext V s ∈ V ∧ D.cellNext V s ≠ s ∧ D.slotSteps s (D.cellNext V s) = D.firstStep V s := by
  have h := exists_slotSteps_eq_firstStep hD hV s
  rw [cellNext, dif_pos h]
  exact h.choose_spec

variable (D) in
/-- The position of a cell along one of its edges, measured from the start of the edge. -/
def cellPos (V : Set (Σ i, Fin (D.sides i))) (s : Σ i, Fin (D.sides i)) : ℝ :=
  (2 * D.sides s.1 - (D.cellKey V s : ℝ)) / (2 * D.sides s.1)

variable (D) in
/-- Half the width of the intervals of the cells on the disc `i` at the parameter `t`. -/
def cellWidth (i : Fin m) (t : ℝ) : ℝ :=
  (2 + t) / (16 * D.sides i)

variable (D) in
/-- The start of the gap after an edge of a cell. -/
def gapStart (V : Set (Σ i, Fin (D.sides i))) (t : ℝ) (s : Σ i, Fin (D.sides i)) : ℝ :=
  2 * (s.2 : ℕ) + D.cellPos V s + D.cellWidth s.1 t

variable (D) in
/-- The end of the gap after an edge of a cell. -/
def gapStop (V : Set (Σ i, Fin (D.sides i))) (t : ℝ) (s : Σ i, Fin (D.sides i)) : ℝ :=
  2 * ((s.2 : ℕ) + (D.firstStep V s : ℝ)) + D.cellPos V (D.cellNext V s) - D.cellWidth s.1 t

variable (D) in
/-- The section of a cell in its disc `i`. -/
def cellSection (i : Fin m) (V : Set (Σ i, Fin (D.sides i))) (t : ℝ) : Set ℂ :=
  closedBall 0 1 ∩ {z | ∀ s ∈ V, ¬ D.HoldsGap V s →
    0 ≤ chordMap (D.rimAt i (D.gapStart V t s)) (D.rimAt i (D.gapStop V t s)) z}

section Bounds

variable {V V' : Set (Σ i, Fin (D.sides i))} {s : Σ i, Fin (D.sides i)} {t : ℝ}

/-- The positions lie inside the edges. -/
theorem cellPos_bounds (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) :
    1 / (D.sides s.1 : ℝ) ≤ D.cellPos V s ∧ D.cellPos V s ≤ 1 - 1 / (D.sides s.1 : ℝ) := by
  obtain ⟨h₁, h₂⟩ := cellKey_bounds hD hV hs
  have hk : (0 : ℝ) < D.sides s.1 := Nat.cast_pos.2 s.2.pos
  have h₁' : (2 : ℝ) ≤ D.cellKey V s := by exact_mod_cast h₁
  have h₂' : (D.cellKey V s : ℝ) + 2 ≤ 2 * D.sides s.1 := by exact_mod_cast h₂
  constructor
  · rw [cellPos, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  · rw [cellPos, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hk]
    field_simp
    nlinarith

/-- The widths are positive and small. -/
theorem cellWidth_bounds (i : Fin m) (hk : 0 < D.sides i) (ht : |t| ≤ 1) :
    0 < D.cellWidth i t ∧ D.cellWidth i t ≤ 3 / (16 * D.sides i) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  have : (0 : ℝ) < 16 * D.sides i := by positivity
  exact ⟨div_pos (by linarith) this, div_le_div_of_nonneg_right (by linarith) this.le⟩

/-- The first step stays within the turn. -/
theorem firstStep_bounds (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) :
    (1 : ℝ) ≤ D.firstStep V s ∧ (D.firstStep V s : ℝ) + 1 ≤ D.sides s.1 := by
  obtain ⟨hn, hne, he⟩ := cellNext_spec hD hV s
  have hlt := slotSteps_lt s (D.cellNext V s)
  obtain ⟨i, f⟩ := s
  generalize D.cellNext V ⟨i, f⟩ = u at hn hne he hlt
  obtain ⟨i', g⟩ := u
  obtain rfl : i = i' := fst_eq_of_mem_cells hV hs hn
  have hpos := slotSteps_pos (D := D) (f := f) (g := g) fun h => hne (h ▸ rfl)
  rw [← he]
  constructor
  · exact_mod_cast hpos
  · exact_mod_cast Nat.succ_le_of_lt hlt

/-- A gap runs from inside one edge to inside a later one, within a turn. -/
theorem gap_bounds (hD : D.IsPrime) (hV : V ∈ D.cells) (hs : s ∈ V) (ht : |t| ≤ 1) :
    2 * ((s.2 : ℕ) : ℝ) < D.gapStart V t s ∧ D.gapStart V t s < 2 * (s.2 : ℕ) + 1 ∧
      2 * ((s.2 : ℕ) + (D.firstStep V s : ℝ)) < D.gapStop V t s ∧
      D.gapStop V t s < 2 * ((s.2 : ℕ) + (D.firstStep V s : ℝ)) + 1 ∧
      D.gapStart V t s < D.gapStop V t s ∧
      D.gapStop V t s < D.gapStart V t s + 2 * D.sides s.1 := by
  obtain ⟨hn, -, -⟩ := cellNext_spec hD hV s
  obtain ⟨a₁, a₂⟩ := cellPos_bounds hD hV hs
  have hb := cellPos_bounds hD hV hn
  rw [← fst_eq_of_mem_cells hV hs hn] at hb
  obtain ⟨b₁, b₂⟩ := hb
  obtain ⟨c₁, c₂⟩ := firstStep_bounds hD hV hs
  have hk : (0 : ℝ) < D.sides s.1 := Nat.cast_pos.2 s.2.pos
  obtain ⟨d₁, d₂⟩ := cellWidth_bounds (D := D) s.1 s.2.pos ht
  have e : 3 / (16 * (D.sides s.1 : ℝ)) = 3 / 16 * (1 / D.sides s.1) := by ring
  have hk' : 0 < 1 / (D.sides s.1 : ℝ) := by positivity
  simp only [gapStart, gapStop]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A larger key gives an earlier position, by more than two widths. -/
theorem cellPos_add_width_lt (hs : D.cellKey V s < D.cellKey V' s) {t' : ℝ} (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) :
    D.cellPos V' s + D.cellWidth s.1 t' + D.cellWidth s.1 t < D.cellPos V s := by
  have hk : (0 : ℝ) < D.sides s.1 := Nat.cast_pos.2 s.2.pos
  have h : (D.cellKey V s : ℝ) + 1 ≤ D.cellKey V' s := by exact_mod_cast hs
  obtain ⟨-, d₂⟩ := cellWidth_bounds (D := D) s.1 s.2.pos ht
  obtain ⟨-, d₂'⟩ := cellWidth_bounds (D := D) s.1 s.2.pos ht'
  have e : D.cellPos V s - D.cellPos V' s =
      ((D.cellKey V' s : ℝ) - D.cellKey V s) / (2 * D.sides s.1) := by
    simp only [cellPos]
    ring
  have h2 : 1 / (2 * (D.sides s.1 : ℝ)) ≤
      ((D.cellKey V' s : ℝ) - D.cellKey V s) / (2 * D.sides s.1) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e1 : 3 / (16 * (D.sides s.1 : ℝ)) = 3 / 8 * (1 / (2 * D.sides s.1)) := by ring
  have : 0 < 1 / (2 * (D.sides s.1 : ℝ)) := by positivity
  linarith

end Bounds

/-- **Different cells have disjoint sections.** -/
theorem disjoint_cellSection (hX : IsPared P) (hD : D.IsPrime)
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) (hV' : V' ∈ D.cells) (hne : V ≠ V')
    {i : Fin m} (hi : ∀ s ∈ V ∪ V', s.1 = i) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    Disjoint (D.cellSection i V t) (D.cellSection i V' t') := by
  obtain ⟨e, he, hh, hin⟩ := exists_gap_of_cells hX hD hV hV' hne hi
  obtain ⟨e', he', hh', hin'⟩ :=
    exists_gap_of_cells hX hD hV' hV hne.symm (fun s hs => hi s hs.symm)
  obtain ⟨hy, hye, hya⟩ := cellNext_spec hD hV e
  obtain ⟨hz, hze, hza⟩ := cellNext_spec hD hV' e'
  obtain ⟨j, f⟩ := e
  obtain rfl : j = i := hi _ (Or.inl he)
  obtain ⟨j', f'⟩ := e'
  obtain rfl : j = j' := (hi _ (Or.inr he')).symm
  obtain ⟨g, hg⟩ : ∃ g, D.cellNext V ⟨j, f⟩ = ⟨j, g⟩ := by
    generalize D.cellNext V ⟨j, f⟩ = u at hy
    obtain ⟨l, g⟩ := u
    obtain rfl : l = j := fst_eq_of_mem_cells hV hy he
    exact ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g, D.cellNext V' ⟨j, f'⟩ = ⟨j, g⟩ := by
    generalize D.cellNext V' ⟨j, f'⟩ = u at hz
    obtain ⟨l, g⟩ := u
    obtain rfl : l = j := fst_eq_of_mem_cells hV' hz he'
    exact ⟨_, rfl⟩
  rw [hg] at hy hye hya
  rw [hg'] at hz hze hza
  set r := D.slotSteps ⟨j, f⟩ ⟨j, f'⟩ with hr
  set r' := D.slotSteps ⟨j, f⟩ ⟨j, g'⟩ with hr'
  obtain ⟨ha, hra, hrb⟩ := hin _ he'
  obtain ⟨hb, hr'a, hr'b⟩ := hin _ hz
  obtain ⟨hef, hek, -⟩ := hin' _ he
  obtain ⟨hey, -, -⟩ := hin' _ hy
  have hlt := slotSteps_lt (⟨j, f⟩ : Σ i, Fin (D.sides i)) ⟨j, g⟩
  have hrr : r ≠ r' := fun h => hze (congrArg (Sigma.mk j) (eq_of_slotSteps_eq h).symm)
  have hsteps := slotSteps_sub (D := D) f f' g'
  have hsteps' := slotSteps_sub (D := D) f f' f
  have hsteps'' := slotSteps_sub (D := D) f f' g
  have h0 : D.slotSteps (⟨j, f⟩ : Σ i, Fin (D.sides i)) ⟨j, f⟩ = 0 := by simp [slotSteps_eq]
  rw [← hr, hza, ← hr'] at hsteps
  rw [← hr, h0] at hsteps'
  rw [← hr, hya] at hsteps''
  simp only at hlt
  -- the gap of the second cell runs past the first
  have hr'r : r' < r := by
    by_contra hle
    rw [if_pos (by omega)] at hsteps
    rcases Nat.eq_zero_or_pos r with h | h
    · obtain rfl : f = f' := eq_of_slotSteps_eq (h0.trans (h.symm.trans hr))
      rw [h, if_pos (Nat.zero_le _)] at hsteps''
      have hk1 := hra rfl
      have hk2 := hek rfl
      omega
    · rw [if_neg (by omega)] at hsteps'
      rw [hsteps'] at hef
      omega
  rw [if_neg (by omega)] at hsteps
  -- unwrap the positions from the first edge
  obtain ⟨l, hl⟩ : ∃ l : ℤ, ((f' : ℕ) : ℝ) = (f : ℕ) + r + l * D.sides j := by
    rcases le_or_gt (f : ℕ) f' with h | h
    · refine ⟨0, ?_⟩
      rw [hr, slotSteps_eq, if_pos h, Nat.cast_sub h]
      simp
    · refine ⟨-1, ?_⟩
      rw [hr, slotSteps_eq, if_neg (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
  have hstart : D.rimAt j (D.gapStart V' t' ⟨j, f'⟩) =
      D.rimAt j
        (2 * ((f : ℕ) + (r : ℝ) - D.sides j) + D.cellPos V' ⟨j, f'⟩ + D.cellWidth j t') := by
    rw [← rimAt_add_period j
      (2 * ((f : ℕ) + (r : ℝ) - D.sides j) + D.cellPos V' ⟨j, f'⟩ + D.cellWidth j t') (l + 1)]
    congr 1
    simp only [gapStart, hl]
    push_cast
    ring
  have hstop : D.rimAt j (D.gapStop V' t' ⟨j, f'⟩) =
      D.rimAt j (2 * ((f : ℕ) + (r' : ℝ)) + D.cellPos V' ⟨j, g'⟩ - D.cellWidth j t') := by
    rw [← rimAt_add_period j
      (2 * ((f : ℕ) + (r' : ℝ)) + D.cellPos V' ⟨j, g'⟩ - D.cellWidth j t') (l + 1)]
    congr 1
    have hfs : (D.firstStep V' ⟨j, f'⟩ : ℝ) = D.sides j + r' - r := by
      rw [hsteps, Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [gapStop, hg', hl, hfs]
    push_cast
    ring
  obtain ⟨A₁, A₂, B₁, B₂, AB, BA⟩ := gap_bounds (t := t) hD hV he ht
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV' he'
  obtain ⟨q₁, q₂⟩ := cellPos_bounds hD hV' hz
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := t') j f.pos ht'
  have ek : 3 / (16 * (D.sides j : ℝ)) = 3 / 16 * (1 / D.sides j) := by ring
  have hk' : 0 < 1 / (D.sides j : ℝ) := div_pos one_pos (Nat.cast_pos.2 f.pos)
  simp only at A₁ A₂ B₁ B₂ AB BA p₁ p₂ q₁ q₂
  have hrk : r < D.sides j := lt_of_le_of_lt ha (hya ▸ hlt)
  have hrr' : (r' : ℝ) + 1 ≤ r := by exact_mod_cast hr'r
  have hrk' : (r : ℝ) + 1 ≤ D.sides j := by exact_mod_cast hrk
  have hr'0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have ha' : (r : ℝ) ≤ D.firstStep V ⟨j, f⟩ := by exact_mod_cast ha
  suffices key : Disjoint
      (closedBall (0 : ℂ) 1 ∩
        {z | 0 ≤ chordMap (D.rimAt j (D.gapStart V t ⟨j, f⟩)) (D.rimAt j (D.gapStop V t ⟨j, f⟩)) z})
      (closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ chordMap (D.rimAt j (D.gapStart V' t' ⟨j, f'⟩))
        (D.rimAt j (D.gapStop V' t' ⟨j, f'⟩)) z}) from
    key.mono (inter_subset_inter_right _ fun z hz' => hz' _ he hh)
      (inter_subset_inter_right _ fun z hz' => hz' _ he' hh')
  rw [hstart, hstop]
  have mono : ∀ {x y : ℝ}, x < y → Real.pi * x / D.sides j < Real.pi * y / D.sides j :=
    fun h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h Real.pi_pos)
      (Nat.cast_pos.2 f.pos)
  have e2 : ∀ x : ℝ, Real.pi * (x + 2 * D.sides j) / D.sides j =
      Real.pi * x / D.sides j + 2 * Real.pi := fun x => by
    have : (D.sides j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt f.isLt)
    field_simp
  refine disjoint_halves_of_angles (mono AB) (e2 _ ▸ mono BA) (mono ?_) (e2 _ ▸ mono ?_) (mono ?_)
    (e2 _ ▸ mono ?_)
  · linarith
  · linarith
  · -- before the far end of the second gap
    rcases Nat.eq_zero_or_pos r' with h | h
    · obtain rfl : g' = f := (eq_of_slotSteps_eq (h0.trans (h.symm.trans hr'))).symm
      have hkey := cellPos_add_width_lt (hr'a rfl) ht' ht
      simp only [gapStart, h, Nat.cast_zero] at *
      linarith
    · have : (1 : ℝ) ≤ r' := by exact_mod_cast h
      linarith
  · -- the near end of the second gap
    rcases ha.lt_or_eq with h | h
    · have : (r : ℝ) + 1 ≤ D.firstStep V ⟨j, f⟩ := by exact_mod_cast h
      linarith
    · obtain rfl : f' = g := eq_of_slotSteps_eq (h.trans hya.symm)
      have hkey := cellPos_add_width_lt (hrb h) ht ht'
      simp only [gapStop, hg] at *
      rw [← h]
      linarith

end SkeinStructure.Guts.DiscSystem

end
