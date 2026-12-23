/-
The two regions at a crossing in the coordinates of its strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegions

/-!
# The regions at a crossing in coordinates

The two regions at a crossing lie over a box about the crossing, in which the only upper arc is
the stub after the gap and the only boundaries of discs are those of the two stubs on the over
strand.  Each of their pieces is convex and is bounded by the under strand, the stub after the gap,
the next lower arc on the over strand, and these boundaries.

## Main definitions

* `FloerAnalysis.BDC.StripModel.coreBox`: the box.
* `FloerAnalysis.BDC.StripModel.squareQuad`: the larger piece of the square, with the stub.

## Main results

* `FloerAnalysis.BDC.StripModel.mem_upperSet_iff_of_coreBox`: the upper arcs in the box.
* `FloerAnalysis.BDC.StripModel.closure_westInner_cases` and the like: the boundaries of the
  pieces.
-/

open Set Metric Bornology

noncomputable section

namespace FloerAnalysis.BDC.StripModel

variable {e : ℤˣ} {n : ℕ} {z : ℂ}

/-- A box about the crossing. -/
def coreBox : Set ℂ :=
  Ioo (-(9 / 10)) (23 / 10) ×ℂ Ioo (-(12 / 25)) (12 / 25)

/-- Before the under strand inside the disc of the stub after the crossing, below its bend. -/
def squareQuad : Set ℂ :=
  {z | -(3 / 4) < z.re ∧ z.re < 0 ∧ -(9 / 20) < z.im ∧ 40 * (z.im - 2 / 5) < z.re + 3 / 4}

theorem mem_coreBox :
    z ∈ coreBox ↔ z.re ∈ Ioo (-(9 / 10)) (23 / 10) ∧ z.im ∈ Ioo (-(12 / 25)) (12 / 25) :=
  Iff.rfl

theorem isBounded_coreBox : IsBounded coreBox :=
  ((Metric.isBounded_Icc _ _).subset Ioo_subset_Icc_self).reProdIm
    ((Metric.isBounded_Icc _ _).subset Ioo_subset_Icc_self)

theorem coreBox_subset_strip : coreBox ⊆ strip e n := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_coreBox.1 hz
  refine mem_strip_of_small ?_
  have : |z.re| ≤ 23 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have : |z.im| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

theorem notMem_gapRim_of_coreBox (hz : z ∈ coreBox) : z ∉ gapRim := fun h => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_coreBox.1 hz
  rcases (mem_gapRim.1 h).2 with e | e | e | e <;> linarith

theorem lowerArc_coreBox_cases {r : LowerRole n} (hr : r ≠ .gap) (hz : z ∈ coreBox)
    (h : z ∈ lowerArc e r) : z.re = 0 ∨ z.im = 0 ∧ 2 ≤ z.re := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_coreBox.1 hz
  cases r with
  | gap => exact absurd rfl hr
  | cross => exact Or.inl (mem_lowerArc_cross.1 h).1
  | leg i =>
    have a := mem_lowerArc_leg.1 h
    fin_cases i
    · exact Or.inr ⟨a.1, a.2.1⟩
    all_goals obtain ⟨a0, a1, a2⟩ := a; exfalso; linarith
  | hit j side =>
    obtain ⟨a0, -⟩ := mem_lowerArc_hit.1 h
    have := le_level (j : ℕ)
    rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> exfalso <;> linarith

theorem notMem_south_of_coreBox (hz : z ∈ coreBox) : z ∉ upperArc e (.south : UpperRole n) :=
  fun h => by
    obtain ⟨-, h3, -⟩ := mem_coreBox.1 hz
    obtain ⟨-, -, a2⟩ := mem_upperArc_south.1 h
    linarith

theorem notMem_stem_of_coreBox (hz : z ∈ coreBox) (r : OuterRole n) : z ∉ stem e r := fun h => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_coreBox.1 hz
  cases r with
  | leg i =>
    have a := mem_stem_leg.1 h
    fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;> linarith
  | hit j side =>
    obtain ⟨a0, -⟩ := mem_stem_hit.1 h
    have := le_level (j : ℕ)
    rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith

/-- **The upper arcs in the box.**  Only the stub after the gap meets the box. -/
theorem mem_upperSet_iff_of_coreBox (hz : z ∈ coreBox) :
    z ∈ upperSet e n ↔ z.im = 0 ∧ z.re ∈ Icc (-(1 / 2)) 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_coreBox.1 hz
  refine ⟨fun h => ?_, fun h => mem_upperSet.2 (Or.inl ⟨.east, mem_upperArc_east.2 h⟩)⟩
  rcases mem_upperSet.1 h with ⟨r, hr⟩ | ⟨r, hr⟩
  · cases r with
    | east => exact mem_upperArc_east.1 hr
    | west => obtain ⟨a0, a1, a2⟩ := mem_upperArc_west.1 hr; linarith
    | south => exact absurd hr (notMem_south_of_coreBox hz)
    | north => obtain ⟨a0, a1, a2⟩ := mem_upperArc_north.1 hr; linarith
    | mid j =>
      obtain ⟨a0, -⟩ := mem_upperArc_mid.1 hr
      have := le_level (j : ℕ)
      rcases across_along_cases e z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
  · exact absurd hr (notMem_stem_of_coreBox hz r)

/-- The ends of lower arcs in the box. -/
theorem lowerEnd_mem_coreBox {r : LowerRole n} {b : Bool} (h : lowerEnd e r b ∈ coreBox) :
    lowerEnd e r b = ⟨-(1 / 2), 0⟩ ∨ (lowerEnd e r b).re = 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_coreBox.1 h
  obtain ⟨h0, hr1, hr2⟩ := (mem_upperSet_iff_of_coreBox h).1 (lowerEnd_mem_upperSet r b)
  have hmem : lowerEnd e r b ∈ lowerArc e r := by
    cases b
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  cases r with
  | gap =>
    cases b
    · norm_num [lowerEnd] at h1
    · exact Or.inl rfl
  | cross => cases b <;> norm_num [lowerEnd] at h0
  | leg i =>
    have a := mem_lowerArc_leg.1 hmem
    fin_cases i
    · cases b
      · exact Or.inr (by simp [lowerEnd])
      · norm_num [lowerEnd] at h2
    all_goals obtain ⟨a0, a1, a2⟩ := a; exfalso; linarith
  | hit j side =>
    obtain ⟨a0, -⟩ := mem_lowerArc_hit.1 hmem
    have := le_level (j : ℕ)
    rcases across_along_cases e (lowerEnd e (LowerRole.hit j side) b) with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
      exfalso <;> linarith

theorem upperRim_coreBox_cases {r : UpperRole n} (hz : z ∈ coreBox) (h : z ∈ upperRim e r) :
    r = .east ∨ r = .north := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_coreBox.1 hz
  have hw : z ∈ upperInside e (.west : UpperRole n) :=
    mem_upperInside_west.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  cases r with
  | east => exact Or.inl rfl
  | north => exact Or.inr rfl
  | south => exact absurd h.1 (by simp [upperDisc_south])
  | west => exact absurd hw h.2
  | mid j =>
    exact absurd (upperDisc_subset_inside (r := .west) (by simp) (by simp) (by simp [rank]; omega)
      (preimage_mono openRectangle_subset_rectangle hw)) h.2

theorem mem_westInner :
    z ∈ westInner ↔ z.re ∈ Ioo (-(7 / 10)) 0 ∧ z.im ∈ Ioo (-(2 / 5)) (7 / 20) := by
  show (_ ∧ z ∈ openRectangle _) ↔ _
  simp only [mem_openRectangle, discSides, mem_Ioo]
  constructor
  · rintro ⟨h, ⟨h1, -⟩, h3⟩
    exact ⟨⟨h1, h⟩, h3⟩
  · rintro ⟨⟨h1, h⟩, h3⟩
    exact ⟨h, ⟨h1, by linarith⟩, h3⟩

theorem westInner_subset_squareQuad : westInner ⊆ squareQuad := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_westInner.1 hz
  exact ⟨by linarith, h2, by linarith, by linarith⟩

theorem squareQuad_subset_coreBox : squareQuad ⊆ coreBox := fun z hz => by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem isOpen_westInner : IsOpen westInner := by
  rw [show westInner = Ioo (-(7 / 10)) 0 ×ℂ Ioo (-(2 / 5)) (7 / 20) from
    Set.ext fun _ => mem_westInner]
  exact isOpen_Ioo.reProdIm isOpen_Ioo

theorem convex_westInner : Convex ℝ westInner := by
  rw [show westInner = Ioo (-(7 / 10)) 0 ×ℂ Ioo (-(2 / 5)) (7 / 20) from
    Set.ext fun _ => mem_westInner]
  exact ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

theorem isOpen_squareQuad : IsOpen squareQuad :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (f := fun z : ℂ => 40 * (z.im - 2 / 5)) (g := fun z => z.re + 3 / 4)
          (by fun_prop) (by fun_prop))))

theorem convex_squareQuad : Convex ℝ squareQuad := by
  refine convex_iff_forall_pos.2 fun a ha b hb s t hs ht hst => ?_
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  show _ ∧ _ ∧ _ ∧ _
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [mul_lt_mul_of_pos_left a1 hs, mul_lt_mul_of_pos_left b1 ht,
      mul_lt_mul_of_pos_left a2 hs, mul_lt_mul_of_pos_left b2 ht,
      mul_lt_mul_of_pos_left a3 hs, mul_lt_mul_of_pos_left b3 ht,
      mul_lt_mul_of_pos_left a4 hs, mul_lt_mul_of_pos_left b4 ht]

theorem mem_squareQuad_iff :
    z ∈ squareQuad ↔ z.re < 0 ∧ z.im < 21 / 50 ∧ z ∈ upperInside e (.north : UpperRole n) := by
  rw [mem_upperInside_north]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have him : z.im < 21 / 50 := by linarith
    refine ⟨h2, him, ?_, h3, by linarith⟩
    rcases le_or_gt z.im (2 / 5) with h | h
    · obtain ⟨e1, e2⟩ := bend_of_le h
      rw [e1, e2]
      exact ⟨h1, by linarith⟩
    · obtain ⟨e1, e2⟩ := bend_of_mid h.le him.le
      rw [e1, e2]
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, him, ⟨hl, -⟩, h3, -⟩
    rcases le_or_gt z.im (2 / 5) with h | h
    · rw [(bend_of_le h).1] at hl
      exact ⟨hl, h2, h3, by linarith⟩
    · rw [(bend_of_mid h.le him.le).1] at hl
      exact ⟨by linarith, h2, h3, by linarith⟩

theorem westOuter_eq : westOuter e n = squareQuad \ upperSet e n := by
  ext z
  show _ ∧ _ ∧ _ ∧ _ ↔ z ∈ squareQuad ∧ _
  rw [mem_squareQuad_iff (e := e) (n := n)]
  tauto

theorem squareQuad_subset_inside : squareQuad ⊆ upperInside e (.north : UpperRole n) :=
  fun _ hz => (mem_squareQuad_iff.1 hz).2.2

theorem westInner_subset_inside : westInner ⊆ upperInside e (.east : UpperRole n) :=
  fun _ hz => hz.2

theorem mem_eastHigh :
    z ∈ eastHigh ↔ z.re ∈ Ioo 0 (11 / 5) ∧ z.im ∈ Ioo 0 (7 / 20) := by
  show (_ ∧ _ ∧ z ∈ openRectangle _) ↔ _
  simp only [mem_openRectangle, discSides, mem_Ioo]
  constructor
  · rintro ⟨h1, h3, ⟨-, h2⟩, -, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, ⟨by linarith, h2⟩, by linarith, h4⟩

theorem eastHigh_eq : eastHigh = Ioo 0 (11 / 5) ×ℂ Ioo 0 (7 / 20) :=
  Set.ext fun _ => mem_eastHigh

theorem mem_eastLow :
    z ∈ eastLow e n ↔ z.re ∈ Ioo 0 (23 / 10) ∧ z.im ∈ Ioo (-(9 / 20)) 0 := by
  show _ ∧ _ ∧ z ∈ upperInside e (.north : UpperRole n) ↔ _
  rw [mem_upperInside_north]
  constructor
  · rintro ⟨h1, h4, ⟨-, h2⟩, h3, -⟩
    rw [(bend_of_le (by linarith : z.im ≤ 2 / 5)).2] at h2
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨e1, e2⟩ := bend_of_le (by linarith : z.im ≤ 2 / 5)
    rw [e1, e2]
    exact ⟨h1, h4, ⟨by linarith, h2⟩, h3, by linarith⟩

theorem eastLow_eq : eastLow e n = Ioo 0 (23 / 10) ×ℂ Ioo (-(9 / 20)) 0 :=
  Set.ext fun _ => mem_eastLow

theorem eastHigh_subset_coreBox : eastHigh ⊆ coreBox := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_eastHigh.1 hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem eastLow_subset_coreBox : eastLow e n ⊆ coreBox := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_eastLow.1 hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **The boundary of the smaller piece of the square.** -/
theorem closure_westInner_cases (hz : z ∈ closure westInner) :
    z ∈ westInner ∨ z ∈ lowerArc e (.cross : LowerRole n) ∨
      z ∈ upperRim e (.east : UpperRole n) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :
      z ∈ Icc (-(7 / 10) : ℝ) 0 ×ℂ Icc (-(2 / 5) : ℝ) (7 / 20) :=
    closure_minimal (fun w hw => (mem_westInner.1 hw).imp (fun h => Ioo_subset_Icc_self h)
      fun h => Ioo_subset_Icc_self h) (isClosed_Icc.reProdIm isClosed_Icc) hz
  rcases h2.eq_or_lt with h | h
  · exact Or.inr (Or.inl (mem_lowerArc_cross.2 ⟨h, by linarith, by linarith⟩))
  by_cases hm : z ∈ westInner
  · exact Or.inl hm
  refine Or.inr (Or.inr ⟨mem_upperDisc_east.2 ⟨⟨h1, by linarith⟩, h3, h4⟩, fun hi => hm ⟨h, hi⟩⟩)

/-- **The boundary of the larger piece of the square.** -/
theorem closure_squareQuad_cases (hz : z ∈ closure squareQuad) :
    z ∈ squareQuad ∨ z ∈ lowerArc e (.cross : LowerRole n) ∨
      z ∈ upperRim e (.north : UpperRole n) := by
  have hsub : closure squareQuad ⊆ {z : ℂ | -(3 / 4) ≤ z.re ∧ z.re ≤ 0 ∧ -(9 / 20) ≤ z.im ∧
      40 * (z.im - 2 / 5) ≤ z.re + 3 / 4} := by
    refine closure_minimal (fun w hw => ?_)
      ((isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le (f := fun z : ℂ => 40 * (z.im - 2 / 5)) (g := fun z => z.re + 3 / 4)
              (by fun_prop) (by fun_prop)))))
    exact ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  obtain ⟨h1, h2, h3, h4⟩ := hsub hz
  rcases h2.eq_or_lt with h | h
  · exact Or.inr (Or.inl (mem_lowerArc_cross.2 ⟨h, by linarith, by linarith⟩))
  by_cases hm : z ∈ squareQuad
  · exact Or.inl hm
  have him : z.im < 21 / 50 := by linarith
  refine Or.inr (Or.inr ⟨mem_upperDisc_north.2 ⟨?_, h3, by linarith⟩,
    fun hi => hm (mem_squareQuad_iff.2 ⟨h, him, hi⟩)⟩)
  rcases le_or_gt z.im (2 / 5) with h' | h'
  · obtain ⟨e1, e2⟩ := bend_of_le h'
    rw [e1, e2]
    exact ⟨h1, by linarith⟩
  · obtain ⟨e1, e2⟩ := bend_of_mid h'.le him.le
    rw [e1, e2]
    exact ⟨by linarith, by linarith⟩

/-- **The boundary of the piece above the over strand.** -/
theorem closure_eastHigh_cases (hz : z ∈ closure eastHigh) :
    z ∈ eastHigh ∨ z ∈ lowerArc e (.cross : LowerRole n) ∨
      z ∈ upperRim e (.east : UpperRole n) ∨ (z.im = 0 ∧ z.re ∈ Ioo 0 2) ∨
      z ∈ lowerArc e (.leg 0 : LowerRole n) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :
      z ∈ Icc (0 : ℝ) (11 / 5) ×ℂ Icc (0 : ℝ) (7 / 20) :=
    closure_minimal (fun w hw => (mem_eastHigh.1 hw).imp (fun h => Ioo_subset_Icc_self h)
      fun h => Ioo_subset_Icc_self h) (isClosed_Icc.reProdIm isClosed_Icc) hz
  rcases h1.eq_or_lt with h | h
  · exact Or.inr (Or.inl (mem_lowerArc_cross.2 ⟨h.symm, by linarith, by linarith⟩))
  rcases h3.eq_or_lt with h' | h'
  · rcases lt_or_ge z.re 2 with h'' | h''
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h'.symm, h, h''⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (mem_lowerArc_leg.2 (show _ ∧ _ from ⟨h'.symm, h'', by linarith⟩)))))
  by_cases hm : z ∈ eastHigh
  · exact Or.inl hm
  exact Or.inr (Or.inr (Or.inl ⟨mem_upperDisc_east.2 ⟨⟨by linarith, h2⟩, by linarith, h4⟩,
    fun hi => hm ⟨h, h', hi⟩⟩))

/-- **The boundary of the piece below the over strand.** -/
theorem closure_eastLow_cases (hz : z ∈ closure (eastLow e n)) :
    z ∈ eastLow e n ∨ z ∈ lowerArc e (.cross : LowerRole n) ∨
      z ∈ upperRim e (.north : UpperRole n) ∨ (z.im = 0 ∧ z.re ∈ Ioo 0 2) ∨
      z ∈ lowerArc e (.leg 0 : LowerRole n) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ :
      z ∈ Icc (0 : ℝ) (23 / 10) ×ℂ Icc (-(9 / 20) : ℝ) 0 :=
    closure_minimal (fun w hw => (mem_eastLow.1 hw).imp (fun h => Ioo_subset_Icc_self h)
      fun h => Ioo_subset_Icc_self h) (isClosed_Icc.reProdIm isClosed_Icc) hz
  rcases h1.eq_or_lt with h | h
  · exact Or.inr (Or.inl (mem_lowerArc_cross.2 ⟨h.symm, by linarith, by linarith⟩))
  rcases h4.eq_or_lt with h' | h'
  · rcases lt_or_ge z.re 2 with h'' | h''
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h', h, h''⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (mem_lowerArc_leg.2 (show _ ∧ _ from ⟨h', h'', by linarith⟩)))))
  by_cases hm : z ∈ eastLow e n
  · exact Or.inl hm
  refine Or.inr (Or.inr (Or.inl ⟨mem_upperDisc_north.2 ⟨?_, h3, by linarith⟩,
    fun hi => hm ⟨h, h', hi⟩⟩))
  obtain ⟨e1, e2⟩ := bend_of_le (by linarith : z.im ≤ 2 / 5)
  rw [e1, e2]
  exact ⟨by linarith, h2⟩

end FloerAnalysis.BDC.StripModel

end
