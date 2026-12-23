/-
The sections that realise the chords, disc by disc.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Positions
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Sections

A cell holds the interval about its position at each of its edges and the gaps it holds, and
nothing of the other edges.  Its frontier in the disc is made of its chords, which are disjoint.
The section of the disc is the union of the sections of its cells, which are its components.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.cellsOn`, `SkeinStructure.Guts.DiscSystem.sectionSet`,
  `SkeinStructure.Guts.DiscSystem.cellChord`.

## Main results

* `SkeinStructure.Guts.DiscSystem.connectedComponentIn_sectionSet`: the cells are the components.
* `SkeinStructure.Guts.DiscSystem.rimAt_notMem_cellSection`: other edges are missed.
* `SkeinStructure.Guts.DiscSystem.frontier_sectionSet`: the frontier is made of the chords.
-/

open Set Metric Topology Filter

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {V : Set (Σ i, Fin (D.sides i))} {i : Fin m} {t : ℝ}

variable (D) in
/-- The chord of a cell over the gap after an edge. -/
def cellChord (i : Fin m) (V : Set (Σ i, Fin (D.sides i))) (t : ℝ) (s : Σ i, Fin (D.sides i)) :
    Set ℂ :=
  segment ℝ (D.rimAt i (D.gapStart V t s)) (D.rimAt i (D.gapStop V t s))

/-- The ends of the chord of a gap differ. -/
theorem rimAt_gapStart_ne (hD : D.IsPrime) (hV : V ∈ D.cells) {s : Σ i, Fin (D.sides i)}
    (hs : s ∈ V) (hi : s.1 = i) (ht : |t| ≤ 1) :
    D.rimAt i (D.gapStart V t s) ≠ D.rimAt i (D.gapStop V t s) := by
  subst hi
  obtain ⟨-, -, -, -, hab, hb⟩ := gap_bounds hD hV hs ht
  exact rimAt_ne hab hb

/-- The place of an edge counted from another edge. -/
theorem exists_steps_cast {s x : Σ i, Fin (D.sides i)} (h : s.1 = x.1) :
    ∃ l : ℤ, ((x.2 : ℕ) : ℝ) = (s.2 : ℕ) + D.slotSteps s x + l * D.sides s.1 := by
  obtain ⟨i, f⟩ := s
  obtain ⟨i', g⟩ := x
  obtain rfl : i = i' := h
  have := f.isLt
  rcases le_or_gt (f : ℕ) g with hle | hlt
  · refine ⟨0, ?_⟩
    rw [slotSteps_eq, if_pos hle, Nat.cast_sub hle]
    simp
  · refine ⟨-1, ?_⟩
    rw [slotSteps_eq, if_neg (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

/-- The next edge is the only one with so few steps. -/
theorem eq_cellNext (hD : D.IsPrime) (hV : V ∈ D.cells) {s x : Σ i, Fin (D.sides i)} (hs : s ∈ V)
    (hx : x.1 = s.1) (h : D.slotSteps s x = D.firstStep V s) : x = D.cellNext V s := by
  obtain ⟨hy, -, hya⟩ := cellNext_spec hD hV s
  generalize D.cellNext V s = y at hy hya ⊢
  obtain ⟨j, f⟩ := s
  obtain ⟨j', g⟩ := y
  obtain ⟨j'', g'⟩ := x
  obtain rfl : j = j' := fst_eq_of_mem_cells hV hs hy
  obtain rfl : j'' = j := hx
  rw [eq_of_slotSteps_eq (h.trans hya.symm)]

/-- The next edge of a held gap is one step on. -/
theorem firstStep_eq_one_of_holdsGap (hD : D.IsPrime) {s : Σ i, Fin (D.sides i)}
    (hV : V ∈ D.cells) (h : D.HoldsGap V s) :
    D.firstStep V s = 1 ∧ D.cellNext V s = D.nextSlot s := by
  obtain ⟨hy, hye, hya⟩ := cellNext_spec hD hV s
  have h1 := slotSteps_nextSlot hD s
  have hle : D.firstStep V s ≤ 1 := h1 ▸ firstStep_le h.2.1 fun e => by
    rw [e] at h1
    obtain ⟨j, f⟩ := s
    simp [slotSteps_eq] at h1
  have hpos : 0 < D.firstStep V s := by
    rw [← hya]
    generalize D.cellNext V s = y at hy hye
    obtain ⟨j, f⟩ := s
    obtain ⟨j', g⟩ := y
    obtain rfl : j = j' := fst_eq_of_mem_cells hV h.1 hy
    exact slotSteps_pos fun e => hye (e ▸ rfl)
  have heq : D.firstStep V s = 1 := by omega
  exact ⟨heq, (eq_cellNext (V := V) (x := D.nextSlot s) hD hV h.1 rfl (h1.trans heq.symm)).symm⟩

/-- A point of the rim near the position of an edge of the cell lies on the inner side of every
chord, and on none but at the ends. -/
theorem chordMap_edge (hD : D.IsPrime) (hV : V ∈ D.cells) {s x : Σ i, Fin (D.sides i)}
    (hs : s ∈ V) (hx : x ∈ V) (ht : |t| ≤ 1) {d : ℝ} (hd : |d| ≤ D.cellWidth s.1 t) :
    0 ≤ chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
        (D.rimAt s.1 (2 * (x.2 : ℕ) + D.cellPos V x + d)) ∧
      (¬ ((x = s ∧ d = D.cellWidth s.1 t) ∨ (x = D.cellNext V s ∧ d = -D.cellWidth s.1 t)) →
        0 < chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
          (D.rimAt s.1 (2 * (x.2 : ℕ) + D.cellPos V x + d))) := by
  have hxs : s.1 = x.1 := fst_eq_of_mem_cells hV hs hx
  obtain ⟨A₁, A₂, B₁, B₂, AB, BA⟩ := gap_bounds (t := t) hD hV hs ht
  obtain ⟨l, hl⟩ := exists_steps_cast hxs
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := t) s.1 s.2.pos ht
  have hp := cellPos_bounds hD hV hx
  rw [← hxs] at hp
  obtain ⟨p₁, p₂⟩ := hp
  obtain ⟨d₁, d₂⟩ := abs_le.1 hd
  obtain ⟨-, hc₂⟩ := firstStep_bounds hD hV hs
  have ek : 3 / (16 * (D.sides s.1 : ℝ)) = 3 / 16 * (1 / D.sides s.1) := by ring
  have hk : (0 : ℝ) < 1 / D.sides s.1 := div_pos one_pos (Nat.cast_pos.2 s.2.pos)
  have hr : (D.slotSteps s x : ℝ) + 1 ≤ D.sides s.1 := by
    exact_mod_cast Nat.succ_le_of_lt (slotSteps_lt s x)
  set r := D.slotSteps s x with hrdef
  have hu : ∀ z : ℤ, D.rimAt s.1 (2 * (x.2 : ℕ) + D.cellPos V x + d) =
      D.rimAt s.1 (2 * ((s.2 : ℕ) + (r : ℝ)) + D.cellPos V x + d + z * (2 * D.sides s.1)) :=
    fun z => by
      rw [← rimAt_add_period s.1
        (2 * ((s.2 : ℕ) + (r : ℝ)) + D.cellPos V x + d + z * (2 * D.sides s.1)) (l - z)]
      congr 1
      rw [hl]
      push_cast
      ring
  -- the point in the turn of the gap, past its end
  have key : ∀ c : ℝ, D.rimAt s.1 (2 * (x.2 : ℕ) + D.cellPos V x + d) = D.rimAt s.1 c →
      D.gapStop V t s ≤ c → c ≤ D.gapStart V t s + 2 * D.sides s.1 →
      0 ≤ chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
          (D.rimAt s.1 (2 * (x.2 : ℕ) + D.cellPos V x + d)) ∧
        (D.gapStop V t s < c → c < D.gapStart V t s + 2 * D.sides s.1 →
          0 < chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
            (D.rimAt s.1 (2 * (x.2 : ℕ) + D.cellPos V x + d))) := by
    intro c hc h1 h2
    rw [hc]
    rcases h2.eq_or_lt with h2 | h2
    · have e : D.rimAt s.1 c = D.rimAt s.1 (D.gapStart V t s) := by
        rw [h2]
        simpa using rimAt_add_period (D := D) s.1 (D.gapStart V t s) 1
      refine ⟨?_, fun _ h => absurd h2 h.ne⟩
      rw [e]
      simp [chordMap_apply]
    have hnn : ¬ chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
        (D.rimAt s.1 c) < 0 := fun h =>
      ((chordMap_rimAt_neg_iff AB BA (by linarith) h2).1 h).2.not_ge h1
    refine ⟨not_lt.1 hnn, fun h3 _ => (not_lt.1 hnn).lt_of_ne' ?_⟩
    refine chordMap_ne_zero (norm_rimAt _ _) (norm_rimAt _ _) (rimAt_ne AB BA) (norm_rimAt _ _) ?_ ?_
    · exact (rimAt_ne (by linarith) h2).symm
    · exact (rimAt_ne h3 (by linarith)).symm
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · obtain rfl : x = s := by
      obtain ⟨j, f⟩ := s
      obtain ⟨j', g⟩ := x
      obtain rfl : j = j' := hxs
      obtain rfl : g = f := eq_of_slotSteps_eq (hrdef.symm.trans (h0.trans (by simp [slotSteps_eq])))
      rfl
    obtain ⟨h1, h2⟩ := key _ (hu 1) (by simp only [h0, Nat.cast_zero, Int.cast_one]; linarith)
      (by simp only [h0, gapStart, Nat.cast_zero, Int.cast_one]; linarith)
    refine ⟨h1, fun hne => h2 (by simp only [h0, Nat.cast_zero, Int.cast_one]; linarith) ?_⟩
    have : d ≠ D.cellWidth x.1 t := fun h => hne (Or.inl ⟨rfl, h⟩)
    simp only [h0, gapStart, Nat.cast_zero, Int.cast_one]
    linarith [d₂.lt_of_ne this]
  · have hxne : x ≠ s := fun e => by
      have : r = 0 := by
        rw [hrdef, e]
        obtain ⟨j, f⟩ := s
        simp [slotSteps_eq]
      omega
    have hge := firstStep_le hx hxne
    rw [← hrdef] at hge
    rcases hge.eq_or_lt with h | h
    · obtain rfl : x = D.cellNext V s := eq_cellNext hD hV hs hxs.symm (hrdef ▸ h.symm)
      obtain ⟨h1, h2⟩ := key _ (hu 0)
        (by simp only [← h, gapStop, Int.cast_zero]; linarith)
        (by simp only [← h, Int.cast_zero]; linarith)
      refine ⟨h1, fun hne => h2 ?_ (by simp only [← h, Int.cast_zero]; linarith)⟩
      have : d ≠ -D.cellWidth s.1 t := fun h => hne (Or.inr ⟨rfl, h⟩)
      simp only [← h, gapStop, Int.cast_zero]
      linarith [d₁.lt_of_ne' this]
    · have h' : (D.firstStep V s : ℝ) + 1 ≤ r := by exact_mod_cast h
      obtain ⟨h1, h2⟩ := key _ (hu 0) (by simp only [Int.cast_zero]; linarith)
        (by simp only [Int.cast_zero]; linarith)
      exact ⟨h1, fun _ => h2 (by simp only [Int.cast_zero]; linarith)
        (by simp only [Int.cast_zero]; linarith)⟩

/-- The interval of a cell at one of its edges lies in its section. -/
theorem rimAt_mem_cellSection (hD : D.IsPrime) (hV : V ∈ D.cells) {x : Σ i, Fin (D.sides i)}
    (hx : x ∈ V) (hi : x.1 = i) (ht : |t| ≤ 1) {d : ℝ} (hd : |d| ≤ D.cellWidth i t) :
    D.rimAt i (2 * (x.2 : ℕ) + D.cellPos V x + d) ∈ D.cellSection i V t := by
  refine ⟨mem_closedBall_zero_iff.2 (norm_rimAt _ _).le, fun s hs _ => ?_⟩
  obtain rfl : s.1 = i := (fst_eq_of_mem_cells hV hs hx).trans hi
  exact (chordMap_edge hD hV hs hx ht hd).1

/-- The ends of a chord of a cell lie in its section. -/
theorem cellChord_subset (hD : D.IsPrime) (hV : V ∈ D.cells) {s : Σ i, Fin (D.sides i)}
    (hs : s ∈ V) (hi : s.1 = i) (ht : |t| ≤ 1) : D.cellChord i V t s ⊆ D.cellSection i V t := by
  subst hi
  obtain ⟨hy, -, hya⟩ := cellNext_spec hD hV s
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) (t := t) s.1 s.2.pos ht
  have hxs : s.1 = (D.cellNext V s).1 := fst_eq_of_mem_cells hV hs hy
  have hconv : Convex ℝ (D.cellSection s.1 V t) := by
    refine (convex_closedBall _ _).inter fun y hy z hz a b ha hb hab j hj hjh => ?_
    exact convex_half _ _ (hy j hj hjh) (hz j hj hjh) ha hb hab
  refine hconv.segment_subset
    (rimAt_mem_cellSection hD hV hs rfl ht (d := D.cellWidth s.1 t) (by rw [abs_of_pos w₁])) ?_
  obtain ⟨l, hl⟩ := exists_steps_cast hxs
  have he : D.rimAt s.1 (D.gapStop V t s) = D.rimAt s.1
      (2 * ((D.cellNext V s).2 : ℕ) + D.cellPos V (D.cellNext V s) + -D.cellWidth s.1 t) := by
    rw [← rimAt_add_period s.1 (D.gapStop V t s) l]
    congr 1
    rw [gapStop, hl, hya]
    ring
  rw [he]
  exact rimAt_mem_cellSection hD hV hy hxs.symm ht (by rw [abs_neg, abs_of_pos w₁])

/-- An edge outside a cell is missed by its section. -/
theorem rimAt_notMem_cellSection (hD : D.IsPrime) (hV : V ∈ D.cells) {x : Σ i, Fin (D.sides i)}
    (hx : x ∉ V) (hi : ∀ s ∈ V, s.1 = x.1) (ht : |t| ≤ 1) {u : ℝ}
    (hu : u ∈ Icc (2 * ((x.2 : ℕ) : ℝ)) (2 * (x.2 : ℕ) + 1)) :
    D.rimAt x.1 u ∉ D.cellSection x.1 V t := by
  obtain ⟨s, hs, hmin⟩ := exists_min_image V (fun s => D.slotSteps s x) (toFinite _)
    (nonempty_of_ncard_ne_zero (by have := two_le_ncard_of_mem_cells hD hV; omega))
  obtain ⟨hy, hye, hya⟩ := cellNext_spec hD hV s
  obtain ⟨A₁, A₂, B₁, B₂, AB, BA⟩ := gap_bounds (t := t) hD hV hs ht
  obtain ⟨j, f⟩ := x
  obtain ⟨j', e⟩ := s
  obtain rfl : j' = j := hi _ hs
  generalize D.cellNext V ⟨j', e⟩ = y at hy hye hya
  obtain ⟨j, g⟩ := y
  obtain rfl : j = j' := hi _ hy
  have hne : e ≠ f := fun h => hx (h ▸ hs)
  have hpos := slotSteps_pos (D := D) hne
  have hlt : D.slotSteps ⟨j, e⟩ ⟨j, f⟩ < D.firstStep V ⟨j, e⟩ := by
    rw [← hya]
    by_contra! hle
    have hne' : D.slotSteps ⟨j, e⟩ ⟨j, g⟩ ≠ D.slotSteps ⟨j, e⟩ ⟨j, f⟩ := fun h =>
      hx ((eq_of_slotSteps_eq h : g = f) ▸ hy)
    have h1 := hmin _ hy
    have h2 := slotSteps_pos (D := D) (f := e) (g := g) fun h => hye (h ▸ rfl)
    rw [slotSteps_sub e g f, if_pos hle] at h1
    omega
  have hheld : ¬ D.HoldsGap V ⟨j, e⟩ := fun h => by
    have := (firstStep_eq_one_of_holdsGap hD hV h).1
    omega
  intro hmem
  obtain ⟨l, hl⟩ := exists_steps_cast (s := (⟨j, e⟩ : Σ i, Fin (D.sides i))) (x := ⟨j, f⟩) rfl
  dsimp only at hl hu A₁ A₂ B₁ B₂
  have h1 : (D.slotSteps ⟨j, e⟩ ⟨j, f⟩ : ℝ) + 1 ≤ D.firstStep V ⟨j, e⟩ := by exact_mod_cast hlt
  have h2 : (1 : ℝ) ≤ D.slotSteps ⟨j, e⟩ ⟨j, f⟩ := by exact_mod_cast hpos
  have := hmem.2 _ hs hheld
  rw [show D.rimAt j u = D.rimAt j (u + (-l : ℤ) * (2 * D.sides j)) from (rimAt_add_period _ _ _).symm]
    at this
  refine this.not_gt ((chordMap_rimAt_neg_iff AB BA ?_ ?_).2 ⟨?_, ?_⟩)
  all_goals
    rw [hl] at hu
    push_cast
    linarith [hu.1, hu.2]

/-- A held gap lies in the section. -/
theorem rimAt_mem_cellSection_of_holdsGap (hD : D.IsPrime) (hV : V ∈ D.cells)
    {x : Σ i, Fin (D.sides i)} (hx : D.HoldsGap V x) (ht : |t| ≤ 1) {d : ℝ}
    (hd₁ : D.cellPos V x - D.cellWidth x.1 t ≤ d)
    (hd₂ : d ≤ 2 + D.cellPos V (D.nextSlot x) + D.cellWidth x.1 t) :
    D.rimAt x.1 (2 * (x.2 : ℕ) + d) ∈ D.cellSection x.1 V t := by
  obtain ⟨hx1, hxn⟩ := firstStep_eq_one_of_holdsGap hD hV hx
  refine ⟨mem_closedBall_zero_iff.2 (norm_rimAt _ _).le, fun s hs hsh => ?_⟩
  have hxs : s.1 = x.1 := fst_eq_of_mem_cells hV hs hx.1
  obtain ⟨A₁, A₂, B₁, B₂, AB, BA⟩ := gap_bounds (t := t) hD hV hs ht
  obtain ⟨l, hl⟩ := exists_steps_cast hxs
  obtain ⟨w₁, w₂⟩ := cellWidth_bounds (D := D) (t := t) x.1 x.2.pos ht
  obtain ⟨p₁, p₂⟩ := cellPos_bounds hD hV hx.1
  obtain ⟨q₁, q₂⟩ := cellPos_bounds hD hV hx.2.1
  have ek : 3 / (16 * (D.sides x.1 : ℝ)) = 3 / 16 * (1 / D.sides x.1) := by ring
  have hk : (0 : ℝ) < 1 / D.sides x.1 := div_pos one_pos (Nat.cast_pos.2 x.2.pos)
  have hne : x ≠ s := fun h => hsh (h ▸ hx)
  have hge := firstStep_le hx.1 hne
  set r := D.slotSteps s x with hr
  have hrk : r < D.sides s.1 := slotSteps_lt s x
  obtain ⟨j, f⟩ := x
  obtain ⟨j', e⟩ := s
  obtain rfl : j' = j := hxs
  rw [← rimAt_add_period j' (2 * (f : ℕ) + d) (-l)]
  simp only [show (D.nextSlot (⟨j', f⟩ : Σ i, Fin (D.sides i))).1 = j' from rfl] at q₁ q₂
  dsimp only at *
  have hge' : (D.firstStep V ⟨j', e⟩ : ℝ) ≤ r := by exact_mod_cast hge
  have hr1 : (r : ℝ) + 1 ≤ D.sides j' := by exact_mod_cast hrk
  have hstop : D.gapStop V t ⟨j', e⟩ ≤ 2 * ((e : ℕ) + (r : ℝ)) + d := by
    rcases hge.eq_or_lt with h | h
    · have hn : (⟨j', f⟩ : Σ i, Fin (D.sides i)) = D.cellNext V ⟨j', e⟩ :=
        eq_cellNext hD hV hs rfl h.symm
      simp only [gapStop, ← hn, h]
      linarith
    · have : (D.firstStep V ⟨j', e⟩ : ℝ) + 1 ≤ r := by exact_mod_cast h
      linarith
  have hstart : 2 * ((e : ℕ) + (r : ℝ)) + d ≤ D.gapStart V t ⟨j', e⟩ + 2 * D.sides j' := by
    rcases (show r + 1 ≤ D.sides j' from hrk).eq_or_lt with h | h
    · have hn : D.nextSlot (⟨j', f⟩ : Σ i, Fin (D.sides i)) = ⟨j', e⟩ := by
        have h1 := slotSteps_nextSlot hD (⟨j', f⟩ : Σ i, Fin (D.sides i))
        refine congrArg (Sigma.mk j') (eq_of_slotSteps_eq (D := D) (e := f) ?_)
        have := slotSteps_pos (D := D) (f := f) (g := e) fun e' => hne (e' ▸ rfl)
        have := slotSteps_pos (D := D) (f := e) (g := f) fun e' => hne (e' ▸ rfl)
        rw [slotSteps_sub e f e, show D.slotSteps (⟨j', e⟩ : Σ i, Fin (D.sides i)) ⟨j', e⟩ = 0 by
          simp [slotSteps_eq], ← hr]
        refine h1.trans ?_
        rw [if_neg (by omega)]
        omega
      have hrr : (r : ℝ) + 1 = D.sides j' := by exact_mod_cast h
      rw [hn] at hd₂
      simp only [gapStart]
      linarith
    · have : (r : ℝ) + 2 ≤ D.sides j' := by exact_mod_cast h
      linarith
  have heq : 2 * ((f : ℕ) : ℝ) + d + ((-l : ℤ) : ℝ) * (2 * D.sides j') =
      2 * ((e : ℕ) + (r : ℝ)) + d := by
    rw [hl]
    push_cast
    ring
  rw [heq]
  rcases hstart.eq_or_lt with h | h
  · rw [h, show D.rimAt j' (D.gapStart V t ⟨j', e⟩ + 2 * D.sides j') =
        D.rimAt j' (D.gapStart V t ⟨j', e⟩)
      by simpa using rimAt_add_period (D := D) j' (D.gapStart V t ⟨j', e⟩) 1]
    simp [chordMap_apply]
  · exact not_lt.1 fun hlt =>
      ((chordMap_rimAt_neg_iff AB BA (by linarith) h).1 hlt).2.not_ge hstop

/-- Chords of different gaps of one cell are disjoint. -/
theorem disjoint_cellChord (hD : D.IsPrime) (hV : V ∈ D.cells) {s s' : Σ i, Fin (D.sides i)}
    (hs : s ∈ V) (hs' : s' ∈ V) (hne : s ≠ s') (hi : s.1 = i) (ht : |t| ≤ 1) :
    Disjoint (D.cellChord i V t s) (D.cellChord i V t s') := by
  subst hi
  have hss : s.1 = s'.1 := fst_eq_of_mem_cells hV hs hs'
  obtain ⟨hy, hye, hya⟩ := cellNext_spec hD hV s'
  obtain ⟨-, hze, hza⟩ := cellNext_spec hD hV s
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) (t := t) s.1 s.2.pos ht
  have hinj : D.cellNext V s' ≠ D.cellNext V s := by
    intro he
    rw [he] at hya hy hye
    generalize D.cellNext V s = y at hy hye hze hya hza
    obtain ⟨j, e⟩ := s
    obtain ⟨j', e'⟩ := s'
    obtain rfl : j = j' := hss
    obtain ⟨j'', g⟩ := y
    obtain rfl : j'' = j := fst_eq_of_mem_cells hV hy hs
    have hpos := slotSteps_pos (D := D) (f := e) (g := e') fun h => hne (h ▸ rfl)
    have h1 := firstStep_le hs' (s := ⟨j'', e⟩) fun h => hne h.symm
    have h2 := firstStep_le hs (s := ⟨j'', e'⟩) hne
    have h3 := slotSteps_sub (D := D) e e' g
    have h4 := slotSteps_sub (D := D) e e' e
    have h0 : D.slotSteps (⟨j'', e⟩ : Σ i, Fin (D.sides i)) ⟨j'', e⟩ = 0 := by simp [slotSteps_eq]
    rw [h0] at h4
    have hlt := slotSteps_lt (⟨j'', e⟩ : Σ i, Fin (D.sides i)) ⟨j'', g⟩
    simp only at hlt
    have hpos' := slotSteps_pos (D := D) (f := e') (g := g) fun h => hye (h ▸ rfl)
    have hpos'' := slotSteps_pos (D := D) (f := e) (g := g) fun h => hze (h ▸ rfl)
    split_ifs at h3 h4 <;> omega
  obtain ⟨l, hl⟩ := exists_steps_cast (hss.symm.trans (hss.trans (fst_eq_of_mem_cells hV hs' hy)))
  have e1 : D.rimAt s.1 (D.gapStop V t s') = D.rimAt s.1
      (2 * ((D.cellNext V s').2 : ℕ) + D.cellPos V (D.cellNext V s') + -D.cellWidth s.1 t) := by
    rw [← rimAt_add_period s.1 (D.gapStop V t s') l, gapStop, hl, hya, hss]
    congr 1
    ring
  have e2 : D.rimAt s.1 (D.gapStart V t s') =
      D.rimAt s.1 (2 * (s'.2 : ℕ) + D.cellPos V s' + D.cellWidth s.1 t) := by
    rw [gapStart, hss]
  have hp : 0 < chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
      (D.rimAt s.1 (D.gapStart V t s')) := by
    rw [e2]
    refine (chordMap_edge hD hV hs hs' ht (by rw [abs_of_pos w₁])).2 ?_
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hne h.symm
    · linarith
  have hq : 0 < chordMap (D.rimAt s.1 (D.gapStart V t s)) (D.rimAt s.1 (D.gapStop V t s))
      (D.rimAt s.1 (D.gapStop V t s')) := by
    rw [e1]
    refine (chordMap_edge hD hV hs hy ht (by rw [abs_neg, abs_of_pos w₁])).2 ?_
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · exact hinj h
  refine disjoint_left.2 fun z hz ⟨a, b, ha, hb, hab, hz'⟩ => ?_
  have h0 := (setOf_chordMap_eq_zero (norm_rimAt _ _) (norm_rimAt _ _)
    (rimAt_gapStart_ne hD hV hs rfl ht)).ge hz
  have := h0.2
  simp only [mem_ofPred, ← hz', Convex.combo_affine_apply hab, smul_eq_mul] at this
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_add] at this
    nlinarith [show b = 1 by linarith]
  · nlinarith [mul_pos h hp, mul_nonneg hb hq.le]

variable (D) in
/-- The cells of one disc. -/
def cellsOn (i : Fin m) : Set (Set (Σ i, Fin (D.sides i))) :=
  {V ∈ D.cells | ∀ s ∈ V, s.1 = i}

variable (D) in
/-- The section of the disc `i`. -/
def sectionSet (t : ℝ) (i : Fin m) : Set (closedBall (0 : ℂ) 1) :=
  Subtype.val ⁻¹' ⋃ V ∈ D.cellsOn i, D.cellSection i V t

/-- The section of a cell is compact and convex. -/
theorem isCompact_cellSection (V : Set (Σ i, Fin (D.sides i))) :
    IsCompact (D.cellSection i V t) ∧ Convex ℝ (D.cellSection i V t) := by
  have e : D.cellSection i V t = closedBall 0 1 ∩ ⋂ s ∈ V, ⋂ (_ : ¬ D.HoldsGap V s),
      {z | 0 ≤ chordMap (D.rimAt i (D.gapStart V t s)) (D.rimAt i (D.gapStop V t s)) z} := by
    ext z
    simp [cellSection]
  rw [e]
  exact ⟨(isCompact_closedBall 0 1).inter_right (isClosed_biInter fun s _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_chordMap _ _)),
    (convex_closedBall _ _).inter (convex_iInter₂ fun s _ => convex_iInter fun _ => convex_half _ _)⟩

/-- The section of a cell in the disc is closed and connected. -/
theorem isClosed_preimage_cellSection (V : Set (Σ i, Fin (D.sides i))) :
    IsClosed ((↑) ⁻¹' D.cellSection i V t : Set (closedBall (0 : ℂ) 1)) ∧
      IsPreconnected ((↑) ⁻¹' D.cellSection i V t : Set (closedBall (0 : ℂ) 1)) := by
  obtain ⟨h1, h2⟩ := isCompact_cellSection (i := i) (t := t) V
  refine ⟨h1.isClosed.preimage continuous_subtype_val, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
  rw [Subtype.image_preimage_coe, inter_eq_right.2 fun z hz => hz.1]
  exact h2.isPreconnected

/-- The section of a disc is closed. -/
theorem isClosed_sectionSet : IsClosed (D.sectionSet t i) := by
  rw [sectionSet, preimage_iUnion₂]
  exact (toFinite _).isClosed_biUnion fun V _ => (isClosed_preimage_cellSection V).1

/-- **The cells are the components of the section.** -/
theorem connectedComponentIn_sectionSet (hX : IsPared P) (hD : D.IsPrime) (ht : |t| ≤ 1)
    (hV : V ∈ D.cellsOn i) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∈ D.cellSection i V t) :
    connectedComponentIn (D.sectionSet t i) z = (↑) ⁻¹' D.cellSection i V t := by
  let c : D.cellsOn i → Set (closedBall (0 : ℂ) 1) := fun W => (↑) ⁻¹' D.cellSection i W.1 t
  have hU : D.sectionSet t i = ⋃ W, c W := by
    ext y
    simp [sectionSet, c]
  have hd : Pairwise (Function.onFun Disjoint c) := fun W W' hne =>
    (disjoint_cellSection hX hD W.2.1 W'.2.1 (fun h => hne (Subtype.ext h))
      (fun s hs => hs.elim (W.2.2 s) (W'.2.2 s)) ht ht).preimage _
  have hzU : z ∈ ⋃ W, c W := mem_iUnion.2 ⟨⟨V, hV⟩, hz⟩
  rw [hU]
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_of_subset_iUnion_of_pairwise_disjoint
      (fun W => (isClosed_preimage_cellSection _).1) hd (connectedComponentIn_subset _ _)
      (i := (⟨V, hV⟩ : D.cellsOn i)) ⟨z, mem_connectedComponentIn hzU, hz⟩)
    ((isClosed_preimage_cellSection _).2.subset_connectedComponentIn hz
      (subset_iUnion c ⟨V, hV⟩))

/-- **The frontier of a section is made of the chords.** -/
theorem frontier_sectionSet (hX : IsPared P) (hD : D.IsPrime) (ht : |t| ≤ 1) :
    frontier (D.sectionSet t i) = (↑) ⁻¹' ⋃ V ∈ D.cellsOn i, ⋃ s ∈ {s ∈ V | ¬ D.HoldsGap V s},
      D.cellChord i V t s := by
  rw [isClosed_sectionSet.frontier_eq]
  refine Subset.antisymm (fun z ⟨hz, hzi⟩ => ?_) fun z hz => ?_
  · obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.1 hz
    by_contra hno
    simp only [mem_preimage, mem_iUnion, not_exists] at hno
    refine hzi (mem_interior_iff_mem_nhds.2 ?_)
    have hpos : ∀ s ∈ V, ¬ D.HoldsGap V s → ∀ᶠ y : closedBall (0 : ℂ) 1 in 𝓝 z, 0 ≤
        chordMap (D.rimAt i (D.gapStart V t s)) (D.rimAt i (D.gapStop V t s)) (y : ℂ) := by
      intro s hs hsh
      refine (((continuous_chordMap _ _).comp continuous_subtype_val).continuousAt.eventually
        (eventually_gt_nhds ((hzV.2 s hs hsh).lt_of_ne' fun h0 => hno V hV s ⟨hs, hsh⟩ ?_))).mono
        fun y hy => le_of_lt hy
      exact (setOf_chordMap_eq_zero (norm_rimAt _ _) (norm_rimAt _ _)
        (rimAt_gapStart_ne hD hV.1 hs (hV.2 s hs) ht)).le ⟨z.2, h0⟩
    have hall := ((toFinite {s ∈ V | ¬ D.HoldsGap V s}).eventually_all
      (p := fun s y => 0 ≤ chordMap (D.rimAt i (D.gapStart V t s)) (D.rimAt i (D.gapStop V t s))
        ((y : closedBall (0 : ℂ) 1) : ℂ))).2 fun s hs => hpos s hs.1 hs.2
    filter_upwards [hall] with y hy
    exact mem_iUnion₂.2 ⟨V, hV, y.2, fun s hs hsh => hy s ⟨hs, hsh⟩⟩
  · obtain ⟨V, hV, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨s, ⟨hs, hsh⟩, hz⟩ := mem_iUnion₂.1 hz
    have hzV := cellChord_subset hD hV.1 hs (hV.2 s hs) ht hz
    refine ⟨mem_iUnion₂.2 ⟨V, hV, hzV⟩, fun hint => ?_⟩
    have hne := rimAt_gapStart_ne hD hV.1 hs (hV.2 s hs) ht
    obtain rfl := hV.2 s hs
    -- towards the middle of the gap the chord's function is negative
    obtain ⟨-, -, -, -, AB, BA⟩ := gap_bounds (t := t) hD hV.1 hs ht
    set a := D.gapStart V t s
    set b := D.gapStop V t s
    let w : closedBall (0 : ℂ) 1 :=
      ⟨D.rimAt s.1 ((a + b) / 2), mem_closedBall_zero_iff.2 (norm_rimAt _ _).le⟩
    have hw : chordMap (D.rimAt s.1 a) (D.rimAt s.1 b) w < 0 :=
      (chordMap_rimAt_neg_iff AB BA (by linarith) (by linarith)).2 ⟨by linarith, by linarith⟩
    have hz0 : chordMap (D.rimAt s.1 a) (D.rimAt s.1 b) z = 0 :=
      ((setOf_chordMap_eq_zero (norm_rimAt _ _) (norm_rimAt _ _) hne).ge hz).2
    let path : ℝ → closedBall (0 : ℂ) 1 := fun r =>
      projIcc 0 1 zero_le_one r |> fun r : Icc (0 : ℝ) 1 => ⟨AffineMap.lineMap (z : ℂ) w (r : ℝ),
        (convex_closedBall (0 : ℂ) 1).lineMap_mem z.2 w.2 r.2⟩
    have hpath : Continuous path := by
      refine Continuous.subtype_mk ?_ _
      exact (AffineMap.lineMap (z : ℂ) w : ℝ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp continuous_projIcc)
    have hp0 : path 0 = z := Subtype.ext (by simp [path])
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), path r ∈ D.sectionSet t s.1 :=
      hpath.continuousAt.eventually (hp0.symm ▸ mem_interior_iff_mem_nhds.1 hint)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set r := min (δ / 2) 1 with hrdef
    have hr0 : 0 < r := lt_min (by linarith) one_pos
    have hmem := hball (y := r) (by
      rw [Real.dist_0_eq_abs, abs_of_pos hr0]
      linarith [min_le_left (δ / 2) 1])
    obtain ⟨W, hW, hrW⟩ := mem_iUnion₂.1 hmem
    rcases eq_or_ne W V with rfl | hWV
    · have := hrW.2 s hs hsh
      simp only [path, projIcc_of_mem _ (⟨hr0.le, min_le_right _ _⟩ : r ∈ Icc (0 : ℝ) 1),
        chordMap_lineMap] at this
      nlinarith [mul_neg_of_pos_of_neg hr0 hw]
    · -- the other cells are closed and miss `z`
      have hcl : IsClosed (⋃ W ∈ {W ∈ D.cellsOn s.1 | W ≠ V},
          ((↑) ⁻¹' D.cellSection s.1 W t : Set (closedBall (0 : ℂ) 1))) :=
        (toFinite _).isClosed_biUnion fun W _ => (isClosed_preimage_cellSection W).1
      have hzout : z ∉ ⋃ W ∈ {W ∈ D.cellsOn s.1 | W ≠ V},
          ((↑) ⁻¹' D.cellSection s.1 W t : Set (closedBall (0 : ℂ) 1)) := by
        simp only [mem_iUnion, not_exists]
        rintro W ⟨hW, hne⟩ hzW
        exact disjoint_left.1 (disjoint_cellSection hX hD hW.1 hV.1 hne
          (fun x hx => hx.elim (hW.2 x) (hV.2 x)) ht ht) hzW hzV
      have hev' : ∀ᶠ r in 𝓝 (0 : ℝ), path r ∈ D.sectionSet t s.1 ∧ path r ∉
          ⋃ W ∈ {W ∈ D.cellsOn s.1 | W ≠ V},
            ((↑) ⁻¹' D.cellSection s.1 W t : Set (closedBall (0 : ℂ) 1)) :=
        hev.and (hpath.continuousAt.eventually (hp0.symm ▸ hcl.isOpen_compl.mem_nhds hzout))
      obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.1 hev'
      set r' := min (δ' / 2) 1 with hr'def
      have hr'0 : 0 < r' := lt_min (by linarith) one_pos
      obtain ⟨hm, hn⟩ := hball' (y := r') (by
        rw [Real.dist_0_eq_abs, abs_of_pos hr'0]
        linarith [min_le_left (δ' / 2) 1])
      obtain ⟨W', hW', hrW'⟩ := mem_iUnion₂.1 hm
      obtain rfl : W' = V := by
        by_contra hne
        exact hn (mem_iUnion₂.2 ⟨W', ⟨hW', hne⟩, hrW'⟩)
      have := hrW'.2 s hs hsh
      simp only [path, projIcc_of_mem _ (⟨hr'0.le, min_le_right _ _⟩ : r' ∈ Icc (0 : ℝ) 1),
        chordMap_lineMap] at this
      nlinarith [mul_neg_of_pos_of_neg hr'0 hw]

end SkeinStructure.Guts.DiscSystem

end
