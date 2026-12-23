/-
The arcs of the two diagrams on two strands in a square.
-/
import Canon.Lemmas.Export.Skein.BoxClosure.Drawings

/-!
# The arcs of the two diagrams on two strands

The two vertical strands, and the cup with its mirror image, as systems of arcs in the square
`[-1, 1]²`: each arc runs from one end to its partner, inside the open square except for its ends.

## Main results

* `Export.BoxClosure.strandArc_spec`, `Export.BoxClosure.iUnion_strandArc`: the vertical strands.
* `Export.BoxClosure.turnArc_spec`, `Export.BoxClosure.iUnion_turnArc`: the cup and the cap.
-/

noncomputable section

open Set

namespace Export.BoxClosure

/-- The points on the two rows. -/
def rowEnd : Fin 2 ⊕ Fin 2 → ℝ × ℝ :=
  Sum.elim (fun i => (ends i, -1)) fun j => (ends j, 1)

/-- The half-lines below the lower and above the upper row. -/
def halfLines : Set (ℝ × ℝ) :=
  {w | w.2 ≤ -1 ∧ ∃ i, w.1 = ends i} ∪ {w | 1 ≤ w.2 ∧ ∃ i, w.1 = ends i}

theorem abs_ends (i : Fin 2) : |ends i| = 13 / 20 := by
  fin_cases i <;> simp [ends, side, abs_of_pos] <;> norm_num

theorem ends_strictMono : StrictMono ends := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp [ends, side] at h ⊢
  norm_num

/-- The vertical strand from an end, upwards from a lower one and downwards from an upper one. -/
def strandArc : Fin 2 ⊕ Fin 2 → ℝ → ℝ × ℝ :=
  Sum.elim (fun i u => (ends i, 2 * u - 1)) fun i u => (ends i, 1 - 2 * u)

theorem image_strandArc (i : Fin 2) :
    strandArc (.inl i) '' Icc 0 1 = {w | w.1 = ends i ∧ |w.2| ≤ 1} ∧
      strandArc (.inr i) '' Icc 0 1 = {w | w.1 = ends i ∧ |w.2| ≤ 1} := by
  constructor <;> ext ⟨x, y⟩ <;> constructor
  · rintro ⟨u, ⟨h0, h1⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨rfl, abs_le.2 ⟨by show -1 ≤ 2 * u - 1; linarith, by show 2 * u - 1 ≤ 1; linarith⟩⟩
  · rintro ⟨rfl, h⟩
    rw [abs_le] at h
    exact ⟨(y + 1) / 2, ⟨by linarith [h.1], by linarith [h.2]⟩, Prod.ext rfl (by
      show 2 * ((y + 1) / 2) - 1 = y; ring)⟩
  · rintro ⟨u, ⟨h0, h1⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨rfl, abs_le.2 ⟨by show -1 ≤ 1 - 2 * u; linarith, by show 1 - 2 * u ≤ 1; linarith⟩⟩
  · rintro ⟨rfl, h⟩
    rw [abs_le] at h
    exact ⟨(1 - y) / 2, ⟨by linarith [h.2], by linarith [h.1]⟩, Prod.ext rfl (by
      show 1 - 2 * ((1 - y) / 2) = y; ring)⟩

/-- The vertical strands join the ends in opposite places. -/
theorem strandArc_spec (p : Fin 2 ⊕ Fin 2) :
    ContinuousOn (strandArc p) (Icc 0 1) ∧ InjOn (strandArc p) (Icc 0 1) ∧
      strandArc p 0 = rowEnd p ∧ strandArc p 1 = rowEnd p.swap ∧
      MapsTo (strandArc p) (Ioo 0 1) (Ioo (-1) 1 ×ˢ Ioo (-1) 1) := by
  have hlt : ∀ i, ends i ∈ Ioo (-1 : ℝ) 1 := fun i =>
    abs_lt.1 ((abs_ends i).trans_lt (by norm_num))
  rcases p with i | i
  · refine ⟨(by fun_prop : Continuous fun u : ℝ => (ends i, 2 * u - 1)).continuousOn,
      fun u _ v _ h => ?_, ?_, ?_, fun u hu => ⟨hlt i, ?_, ?_⟩⟩
    · have := congrArg Prod.snd h
      simp only [strandArc, Sum.elim_inl] at this
      linarith
    · simp [strandArc, rowEnd]
    · simp [strandArc, rowEnd]
      norm_num
    · show -1 < 2 * u - 1
      linarith [hu.1]
    · show 2 * u - 1 < 1
      linarith [hu.2]
  · refine ⟨(by fun_prop : Continuous fun u : ℝ => (ends i, 1 - 2 * u)).continuousOn,
      fun u _ v _ h => ?_, ?_, ?_, fun u hu => ⟨hlt i, ?_, ?_⟩⟩
    · have := congrArg Prod.snd h
      simp only [strandArc, Sum.elim_inr] at this
      linarith
    · simp [strandArc, rowEnd]
    · simp [strandArc, rowEnd]
      norm_num
    · show -1 < 1 - 2 * u
      linarith [hu.2]
    · show 1 - 2 * u < 1
      linarith [hu.1]

/-- Strands through different ends are disjoint. -/
theorem disjoint_strandArc {p q : Fin 2 ⊕ Fin 2} (h : q ≠ p) (h' : q ≠ p.swap) :
    Disjoint (strandArc p '' Icc 0 1) (strandArc q '' Icc 0 1) := by
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [image_strandArc, ne_eq, Sum.inl.injEq, Sum.inr.injEq, Sum.swap_inl, Sum.swap_inr,
      reduceCtorEq, not_false_eq_true] at h h' ⊢ <;>
    exact disjoint_left.2 fun w hw hw' => by
      first
        | exact h (ends_strictMono.injective (hw'.1.symm.trans hw.1))
        | exact h' (ends_strictMono.injective (hw'.1.symm.trans hw.1))

/-- The two strands with the half-lines are two vertical lines. -/
theorem iUnion_strandArc :
    (⋃ p, strandArc p '' Icc 0 1) ∪ halfLines = {w | ∃ i, w.1 = ends i} := by
  ext w
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
    · obtain ⟨p | p, h⟩ := mem_iUnion.1 h
      · rw [(image_strandArc p).1] at h
        exact ⟨p, h.1⟩
      · rw [(image_strandArc p).2] at h
        exact ⟨p, h.1⟩
    · exact h
    · exact h
  · rintro ⟨i, h⟩
    rcases le_or_gt |w.2| 1 with h1 | h1
    · refine Or.inl (mem_iUnion.2 ⟨.inl i, ?_⟩)
      rw [(image_strandArc i).1]
      exact ⟨h, h1⟩
    · rcases lt_abs.1 h1 with h1 | h1
      · exact Or.inr (Or.inr ⟨h1.le, i, h⟩)
      · exact Or.inr (Or.inl ⟨by linarith, i, h⟩)

/-- The cup from a lower end to the other one, and the cap from an upper end to the other one. -/
def turnArc : Fin 2 ⊕ Fin 2 → ℝ → ℝ × ℝ :=
  Sum.elim (fun i u => cup (![2 * u - 1, 1 - 2 * u] i * corner))
    fun i u => ((cup (![2 * u - 1, 1 - 2 * u] i * corner)).1,
      -(cup (![2 * u - 1, 1 - 2 * u] i * corner)).2)

private theorem abs_mul_corner_le {i : Fin 2} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |![2 * u - 1, 1 - 2 * u] i * corner| ≤ corner := by
  rw [abs_mul, abs_of_pos corner_pos]
  refine mul_le_of_le_one_left corner_pos.le (abs_le.2 ?_)
  fin_cases i <;> constructor <;> simp <;> linarith [hu.1, hu.2]

theorem image_turnArc (i : Fin 2) :
    turnArc (.inl i) '' Icc 0 1 = {w | ∃ c, |c| ≤ corner ∧ cup c = w} ∧
      turnArc (.inr i) '' Icc 0 1 = {w | ∃ c, |c| ≤ corner ∧ cup c = (w.1, -w.2)} := by
  have hsurj : ∀ c, |c| ≤ corner →
      ∃ u ∈ Icc (0 : ℝ) 1, ![2 * u - 1, 1 - 2 * u] i * corner = c := fun c hc => by
    have h0 := corner_pos
    have h1 : |c / corner| ≤ 1 := by
      rw [abs_div, abs_of_pos h0]
      exact (div_le_one h0).2 hc
    rw [abs_le] at h1
    fin_cases i
    · refine ⟨(c / corner + 1) / 2, ⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
      show (2 * ((c / corner + 1) / 2) - 1) * corner = c
      field_simp
      ring
    · refine ⟨(1 - c / corner) / 2, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
      show (1 - 2 * ((1 - c / corner) / 2)) * corner = c
      field_simp
      ring
  constructor <;> ext w <;> constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, abs_mul_corner_le hu, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hsurj c hc
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, abs_mul_corner_le hu, Prod.ext rfl (neg_neg _).symm⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨u, hu, rfl⟩ := hsurj c hc
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun v : ℝ × ℝ => -v.2) h
    exact ⟨u, hu, Prod.ext h1 (h2.trans (neg_neg _))⟩

/-- The cup joins the lower ends and the cap the upper ones. -/
theorem turnArc_spec (p : Fin 2 ⊕ Fin 2) :
    ContinuousOn (turnArc p) (Icc 0 1) ∧ InjOn (turnArc p) (Icc 0 1) ∧
      turnArc p 0 = rowEnd p ∧ turnArc p 1 = rowEnd (Sum.map Fin.rev Fin.rev p) ∧
      MapsTo (turnArc p) (Ioo 0 1) (Ioo (-1) 1 ×ˢ Ioo (-1) 1) := by
  have h0 := corner_pos
  have hc : ∀ i : Fin 2, ContinuousOn (fun u : ℝ => cup (![2 * u - 1, 1 - 2 * u] i * corner))
      (Icc 0 1) := fun i => by
    refine continuousOn_cup.comp (Continuous.continuousOn ?_) fun u hu => abs_mul_corner_le hu
    fin_cases i
    · show Continuous fun u : ℝ => (2 * u - 1) * corner
      fun_prop
    · show Continuous fun u : ℝ => (1 - 2 * u) * corner
      fun_prop
  have hi : ∀ i : Fin 2, InjOn (fun u : ℝ => cup (![2 * u - 1, 1 - 2 * u] i * corner))
      (Icc 0 1) := fun i u hu v hv h => by
    have h1 := mul_right_cancel₀ h0.ne' (injOn_cup (abs_mul_corner_le hu) (abs_mul_corner_le hv) h)
    fin_cases i <;> simp at h1 <;> linarith
  have he : ∀ i : Fin 2, cup (![2 * 0 - 1, 1 - 2 * 0] i * corner) = (ends i, -1) ∧
      cup (![2 * 1 - 1, 1 - 2 * 1] i * corner) = (ends i.rev, -1) := fun i => by
    obtain ⟨h1, h2⟩ := cup_corner
    have h3 : ends 0 = -(13 / 20) ∧ ends 1 = 13 / 20 := by
      simp only [ends, side]
      constructor <;> norm_num
    fin_cases i
    · show cup ((2 * 0 - 1) * corner) = (ends 0, -1) ∧ cup ((2 * 1 - 1) * corner) = (ends 1, -1)
      rw [h3.1, h3.2, ← h1, ← h2]
      constructor <;> congr 1 <;> ring
    · show cup ((1 - 2 * 0) * corner) = (ends 1, -1) ∧ cup ((1 - 2 * 1) * corner) = (ends 0, -1)
      rw [h3.1, h3.2, ← h1, ← h2]
      constructor <;> congr 1 <;> ring
  have hm : ∀ (i : Fin 2) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 →
      |(cup (![2 * u - 1, 1 - 2 * u] i * corner)).1| < 1 ∧
        -1 < (cup (![2 * u - 1, 1 - 2 * u] i * corner)).2 ∧
          (cup (![2 * u - 1, 1 - 2 * u] i * corner)).2 < 0 := fun i u hu => by
    have h1 : |![2 * u - 1, 1 - 2 * u] i * corner| < corner := by
      rw [abs_mul, abs_of_pos h0]
      refine mul_lt_of_lt_one_left h0 (abs_lt.2 ?_)
      fin_cases i <;> constructor <;> simp <;> linarith [hu.1, hu.2]
    obtain ⟨h2, -, h3, h4⟩ := cup_mem h1.le
    exact ⟨h2, h4 h1, h3⟩
  rcases p with i | i
  · refine ⟨hc i, hi i, (he i).1, (he i).2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hm i u hu
    exact ⟨abs_lt.1 h1, h2, h3.trans one_pos⟩
  · refine ⟨(continuous_fst.comp_continuousOn (hc i)).prodMk
      (continuous_snd.comp_continuousOn (hc i)).neg, fun u hu v hv h => hi i hu hv ?_, ?_, ?_,
      fun u hu => ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h1 (neg_injective h2)
    · show ((cup _).1, -(cup _).2) = _
      rw [(he i).1, neg_neg]
      rfl
    · show ((cup _).1, -(cup _).2) = _
      rw [(he i).2, neg_neg]
      rfl
    · obtain ⟨h1, h2, h3⟩ := hm i u hu
      exact ⟨abs_lt.1 h1, by show -1 < -_; linarith, by show -_ < 1; linarith⟩

/-- The cup and the cap are disjoint. -/
theorem disjoint_turnArc {p q : Fin 2 ⊕ Fin 2} (h : q ≠ p)
    (h' : q ≠ Sum.map Fin.rev Fin.rev p) :
    Disjoint (turnArc p '' Icc 0 1) (turnArc q '' Icc 0 1) := by
  have key : Disjoint {w : ℝ × ℝ | ∃ c, |c| ≤ corner ∧ cup c = w}
      {w | ∃ c, |c| ≤ corner ∧ cup c = (w.1, -w.2)} := by
    refine disjoint_left.2 ?_
    rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
    have h1 := (cup_mem hc).2.2.1
    have h2 := (cup_mem hc').2.2.1
    rw [h] at h2
    simp at h2
    linarith
  have hne : ∀ i j : Fin 2, j ≠ i → j ≠ i.rev → False := by decide
  rcases p with i | i <;> rcases q with j | j
  · exact (hne i j (fun e => h (congrArg _ e)) fun e => h' (congrArg _ e)).elim
  · rw [(image_turnArc i).1, (image_turnArc j).2]
    exact key
  · rw [(image_turnArc i).2, (image_turnArc j).1]
    exact key.symm
  · exact (hne i j (fun e => h (congrArg _ e)) fun e => h' (congrArg _ e)).elim

/-- The cup and the cap with the half-lines are the two halves of the stadium. -/
theorem iUnion_turnArc :
    (⋃ p, turnArc p '' Icc 0 1) ∪ halfLines = lowerHalf ∪ {w | (w.1, -w.2) ∈ lowerHalf} := by
  ext w
  constructor
  · rintro (h | ⟨h, hi⟩ | ⟨h, hi⟩)
    · obtain ⟨p | p, h⟩ := mem_iUnion.1 h
      · rw [(image_turnArc p).1] at h
        exact Or.inl (Or.inl h)
      · rw [(image_turnArc p).2] at h
        exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨h, hi⟩)
    · exact Or.inr (Or.inr ⟨neg_le_neg h, hi⟩)
  · rintro ((h | ⟨h, hi⟩) | (h | ⟨h, hi⟩))
    · refine Or.inl (mem_iUnion.2 ⟨.inl 0, ?_⟩)
      rw [(image_turnArc 0).1]
      exact h
    · exact Or.inr (Or.inl ⟨h, hi⟩)
    · refine Or.inl (mem_iUnion.2 ⟨.inr 0, ?_⟩)
      rw [(image_turnArc 0).2]
      exact h
    · exact Or.inr (Or.inr ⟨neg_le_neg_iff.1 h, hi⟩)

end Export.BoxClosure
