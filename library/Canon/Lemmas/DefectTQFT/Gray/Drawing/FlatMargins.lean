import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins

/-!
# Drawings are straight near the sides of the square

The surfaces and the point of a step stay away from the two ends of the first coordinate and a
sequence is straight in its first and last quarter of a step, so a drawing only sees both
coordinates clamped to a slightly smaller interval.

## Main results

* `DefectTQFT.StepSequence.exists_margin`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The nearest point of the interval `[η, 1 - η]`. -/
def marginClamp (η x : ℝ) : ℝ := max η (min (1 - η) x)

/-- Evenly spaced positions of at most `M` points keep the distance `(M + 1)⁻¹` from the ends. -/
theorem spot_natCast_mem_margin {N M i : ℕ} (h : i < N) (hM : N ≤ M) :
    spot N i ∈ Icc ((M : ℝ) + 1)⁻¹ (1 - ((M : ℝ) + 1)⁻¹) := by
  have h0 : (0 : ℝ) < N + 1 := by positivity
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast h
  have hNM : ((M : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
    inv_anti₀ h0 (by exact_mod_cast Nat.succ_le_succ hM)
  have h1 : ((N : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1) / (N + 1) := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) (by linarith [i.cast_nonneg (α := ℝ)])
  have h2 : ((i : ℝ) + 1) / (N + 1) ≤ 1 - ((N : ℝ) + 1)⁻¹ := by
    rw [div_le_iff₀ h0, sub_mul, inv_mul_cancel₀ h0.ne']
    linarith
  simp only [spot, mem_Icc]
  constructor <;> linarith

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}

/-- Positions inside an interval are seen as bulk from above and from below it. -/
theorem stackMark_placed_margin {f : SurfaceWord A.data a b} {h : ℕ → ℝ} {η : ℝ}
    (hh : ∀ i < f.letters.length, h i ∈ Icc η (1 - η)) (x : ℝ) :
    (1 - η < x → stackMark A.source A.target a (placed f.letters h) x = .bulk a) ∧
      (x < η → stackMark A.source A.target a (placed f.letters h) x = .bulk b) := by
  refine ⟨fun hx => stackMark_of_above a _ fun p hp => ?_, fun hx => ?_⟩
  · obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
    exact e ▸ (hh i hi).2.trans_lt hx
  · erw [stackMark_of_below a _ fun p hp => ?_, map_fst_placed, length_placed,
      IsChainFrom.bulkAfter_length f.isChain]
    obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
    exact e ▸ hx.trans_le (hh i hi).1

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

/-- Near the two ends of the first coordinate a word shows the outer bulks. -/
theorem SurfaceWord.exists_bulkMargin (f : SurfaceWord A.data a b) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ x, (1 - η < x → f.drawing x = .bulk a) ∧
      (x < η → f.drawing x = .bulk b) :=
  ⟨((f.letters.length : ℝ) + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp),
    stackMark_placed_margin fun _ hi => spot_natCast_mem_margin hi le_rfl⟩

/-- Near the two ends of the first coordinate a step shows the outer bulks at all times. -/
theorem Step.exists_bulkMargin (s : Step G f g) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ t x, (1 - η < x → s.drawing glyph t x = .bulk a) ∧
      (x < η → s.drawing glyph t x = .bulk b) := by
  obtain ⟨hf, hg⟩ := s.length_letters
  set M := f.letters.length + g.letters.length + 1
  refine ⟨((M : ℝ) + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp), fun t x => ?_⟩
  have hp : spot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length ∈
      Icc ((M : ℝ) + 1)⁻¹ (1 - ((M : ℝ) + 1)⁻¹) := spot_natCast_mem_margin (by lia) (by lia)
  have hmem : ∀ {m N : ℕ}, s.left.letters.length + m + s.right.letters.length = N → N < M →
      ∀ i < N, convergeSpot (meetShare t) s.left.letters.length m N i ∈
        Icc ((M : ℝ) + 1)⁻¹ (1 - ((M : ℝ) + 1)⁻¹) := by
    intro m N hN hM i hi
    have h₁ := spot_natCast_mem_margin hi hM.le
    have h₂ : spot (N - m + 1) (convergeIndex s.left.letters.length m i) ∈
        Icc ((M : ℝ) + 1)⁻¹ (1 - ((M : ℝ) + 1)⁻¹) :=
      spot_natCast_mem_margin (by simp only [convergeIndex]; split_ifs <;> lia) (by lia)
    have hm := meetShare_mem t
    simp only [convergeSpot, converge, mem_Icc] at h₁ h₂ ⊢
    constructor <;> nlinarith [hm.1, hm.2]
  have h₁ := stackMark_placed_margin (f := f) (fun i hi => hmem hf.symm (by lia) i hi) x
  have h₂ := stackMark_placed_margin (f := g) (fun i hi => hmem hg.symm (by lia) i hi) x
  erw [← converging_eq] at h₁ h₂
  simp only [Step.drawing, slot_eq_spot]
  by_cases h : t = 1 / 2 ∧
      x = spot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length
  · exact ⟨fun hx => absurd (h.2 ▸ hp.2) hx.not_ge, fun hx => absurd (h.2 ▸ hp.1) hx.not_ge⟩
  · simp only [h, if_false]
    by_cases h' : t ≤ 1 / 2 <;> simp only [h', if_true, if_false]
    exacts [h₁, h₂]

namespace StepSequence

/-- Near the two ends of the first coordinate a sequence shows the outer bulks at all times. -/
theorem exists_bulkMargin : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g),
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ τ x, (1 - η < x → X.drawingAt glyph τ x = .bulk a) ∧
      (x < η → X.drawingAt glyph τ x = .bulk b)
  | _, .nil => by
    obtain ⟨η, h0, h1, h⟩ := f.exists_bulkMargin
    exact ⟨η, h0, h1, fun _ => h⟩
  | _, .cons p s => by
    obtain ⟨η, h0, h1, h⟩ := exists_bulkMargin p
    obtain ⟨η', h0', -, h'⟩ := s.exists_bulkMargin glyph
    refine ⟨min η η', lt_min h0 h0', (min_le_left _ _).trans h1, fun τ x => ?_⟩
    simp only [drawingAt]
    split_ifs
    · exact ⟨fun hx => (h τ x).1 (lt_of_le_of_lt (by linarith [min_le_left η η']) hx),
        fun hx => (h τ x).2 (hx.trans_le (min_le_left _ _))⟩
    · exact ⟨fun hx => (h' _ x).1 (lt_of_le_of_lt (by linarith [min_le_right η η']) hx),
        fun hx => (h' _ x).2 (hx.trans_le (min_le_right _ _))⟩

/-- A drawing only sees its point clamped to a smaller square. -/
theorem exists_margin (X : StepSequence G f g) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 4 ∧ ∀ η, η ≤ η₀ → ∀ x y,
      X.drawing glyph x y = X.drawing glyph (marginClamp η x) (marginClamp η y) := by
  obtain ⟨ξ, h0, -, h⟩ := X.exists_bulkMargin glyph
  set n := X.gens.length
  refine ⟨min (ξ / 2) (1 / (4 * (n + 1))), lt_min (half_pos h0) (by positivity),
    (min_le_right _ _).trans ?_, fun η hη x y => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hξ : η < ξ := (hη.trans (min_le_left _ _)).trans_lt (half_lt_self h0)
  have hn : η * n ≤ 1 / 4 ∧ η ≤ 1 / 4 := by
    have h' : η ≤ 1 / (4 * ((n : ℝ) + 1)) := hη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h'
    constructor <;> nlinarith [n.cast_nonneg (α := ℝ)]
  have hx : ∀ τ, X.drawingAt glyph τ (marginClamp η x) = X.drawingAt glyph τ x := fun τ => by
    rcases lt_trichotomy x η with hlt | rfl | hgt
    · rw [marginClamp, max_eq_left ((min_le_right _ _).trans hlt.le), (h τ η).2 hξ,
        (h τ x).2 (hlt.trans hξ)]
    · rw [marginClamp, min_eq_right (by linarith [hn.2]), max_self]
    · rcases le_or_gt x (1 - η) with hle | hlt'
      · rw [marginClamp, min_eq_right hle, max_eq_right hgt.le]
      · rw [marginClamp, min_eq_left hlt'.le, max_eq_right (by linarith [hn.2]),
          (h τ _).1 (by linarith), (h τ x).1 (by linarith)]
  show X.drawingAt glyph _ x = X.drawingAt glyph _ _
  rw [hx]
  rcases lt_trichotomy y η with hlt | rfl | hgt
  · rw [marginClamp, max_eq_left ((min_le_right _ _).trans hlt.le),
      X.drawingAt_of_quarter_le glyph (by nlinarith [hn.1, n.cast_nonneg (α := ℝ)]),
      X.drawingAt_of_quarter_le glyph (by nlinarith [hn.1, n.cast_nonneg (α := ℝ)])]
  · rw [marginClamp, min_eq_right (by linarith [hn.2]), max_self]
  · rcases le_or_gt y (1 - η) with hle | hlt'
    · rw [marginClamp, min_eq_right hle, max_eq_right hgt.le]
    · rw [marginClamp, min_eq_left hlt'.le, max_eq_right (by linarith [hn.2]),
        X.drawingAt_of_le_quarter glyph (by nlinarith [hn.1, n.cast_nonneg (α := ℝ)]),
        X.drawingAt_of_le_quarter glyph (by nlinarith [hn.1, n.cast_nonneg (α := ℝ)])]

end StepSequence

end DefectTQFT

end
