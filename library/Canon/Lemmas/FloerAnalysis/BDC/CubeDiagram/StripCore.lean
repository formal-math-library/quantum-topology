/-
The lines of a strip and where its arcs lie on them.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripModel
import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The core of a strip

All arcs in a strip lie on its two axes and its levels.  The lower arcs and the short upper arcs
fill the core, the points at distance at most eight along these lines; the stems go on to ten.

## Main definitions

* `FloerAnalysis.BDC.StripModel.linePoint`: the points of the axes and levels.
* `FloerAnalysis.BDC.StripModel.drawn`, `FloerAnalysis.BDC.StripModel.openCore`: the points of
  these lines within a distance.
* `FloerAnalysis.BDC.StripModel.ends`: the ends of the lower arcs.
-/

open Set

noncomputable section

namespace FloerAnalysis.BDC.StripModel

/-- The lines of a strip: the two axes, the imaginary one being vertical, and the levels. -/
inductive Line (n : ℕ)
  | axis (vertical : Bool)
  | level (j : Fin n)

variable (e : ℤˣ) {n : ℕ}

/-- The points of a line. -/
def linePoint : Line n → ℝ → ℂ
  | .axis v, t => bif v then ⟨0, t⟩ else ⟨t, 0⟩
  | .level j, t => point e t (level j)

/-- The points of the lines within the distance `R`. -/
def drawn (n : ℕ) (R : ℝ) : Set ℂ :=
  {z | ∃ l : Line n, ∃ t, |t| ≤ R ∧ linePoint e l t = z}

/-- The inner points of the core. -/
def openCore (n : ℕ) : Set ℂ :=
  {z | ∃ l : Line n, ∃ t, |t| < 8 ∧ linePoint e l t = z}

/-- The ends of the lower arcs. -/
def ends (n : ℕ) : Set ℂ :=
  range fun p : LowerRole n × Bool => lowerEnd e p.1 p.2

theorem forty_le_level (j : ℕ) : 40 ≤ level j := by
  simp only [level]
  linarith [j.cast_nonneg (α := ℝ)]

theorem linePoint_eq {l l' : Line n} {t t' : ℝ} (ht : |t| ≤ 10) (ht' : |t'| ≤ 10)
    (h : linePoint e l t = linePoint e l' t') :
    l = l' ∧ t = t' ∨ t = 0 ∧ t' = 0 ∧ ∃ v v', l = .axis v ∧ l' = .axis v' := by
  have key : ∀ (v : Bool) (j : Fin n) (t t' : ℝ), |t| ≤ 10 →
      linePoint e (.axis v : Line n) t ≠ linePoint e (.level j) t' := by
    intro v j t t' ht h
    have h2 := congrArg (along e) h
    simp only [linePoint, along_point] at h2
    have := forty_le_level j
    rcases abs_le.1 ht with ⟨h3, h4⟩
    cases v <;> rcases Int.units_eq_one_or e with rfl | rfl <;> simp [along] at h2 <;> linarith
  match l, l' with
  | .axis false, .axis false => exact Or.inl ⟨rfl, congrArg Complex.re h⟩
  | .axis true, .axis true => exact Or.inl ⟨rfl, congrArg Complex.im h⟩
  | .axis false, .axis true =>
    exact Or.inr ⟨congrArg Complex.re h, (congrArg Complex.im h).symm, false, true, rfl, rfl⟩
  | .axis true, .axis false =>
    exact Or.inr ⟨congrArg Complex.im h, (congrArg Complex.re h).symm, true, false, rfl, rfl⟩
  | .axis v, .level j => exact absurd h (key v j t t' ht)
  | .level j, .axis v => exact absurd h.symm (key v j t' t ht')
  | .level j, .level j' =>
    have h1 := congrArg (across e) h
    have h2 := congrArg (along e) h
    simp only [linePoint, across_point, along_point, level] at h1 h2
    exact Or.inl ⟨by rw [show j = j' from Fin.ext (by exact_mod_cast (by linarith :
      ((j : ℕ) : ℝ) = (j' : ℕ)))], h1⟩

/-- The segment between two points of a line. -/
theorem segment_linePoint (l : Line n) (a b : ℝ) :
    segment ℝ (linePoint e l a) (linePoint e l b) = linePoint e l '' uIcc a b := by
  have h : linePoint e l = ⇑(AffineMap.lineMap (k := ℝ) (linePoint e l 0) (linePoint e l 1)) := by
    funext t
    rw [AffineMap.lineMap_apply_module]
    rcases l with (v | v) | j <;> refine Complex.ext ?_ ?_ <;> simp [linePoint, point] <;> ring
  rw [← segment_eq_uIcc, h, image_segment]

/-- The span of a lower arc on its line. -/
def lowerSpan : LowerRole n → Line n × ℝ × ℝ
  | .cross => (.axis true, -1, 1 / 2)
  | .gap => (.axis false, -1, -(1 / 2))
  | .leg 0 => (.axis false, 2, 8)
  | .leg 1 => (.axis true, 2, 8)
  | .leg 2 => (.axis false, -8, -2)
  | .leg 3 => (.axis true, -8, -2)
  | .hit j true => (.level j, 4, 8)
  | .hit j false => (.level j, -8, -4)

/-- The span of a short upper arc on its line. -/
def upperSpan : UpperRole n → Line n × ℝ × ℝ
  | .west => (.axis false, -2, -1)
  | .east => (.axis false, -(1 / 2), 2)
  | .south => (.axis true, -2, -1)
  | .north => (.axis true, 1 / 2, 2)
  | .mid j => (.level j, -4, 4)

/-- The span of a stem on its line. -/
def stemSpan : OuterRole n → Line n × ℝ × ℝ
  | .leg 0 => (.axis false, 8, 10)
  | .leg 1 => (.axis true, 8, 10)
  | .leg 2 => (.axis false, -10, -8)
  | .leg 3 => (.axis true, -10, -8)
  | .hit j true => (.level j, 8, 10)
  | .hit j false => (.level j, -10, -8)

theorem lowerArc_eq (r : LowerRole n) : lowerArc e r =
    linePoint e (lowerSpan r).1 '' Icc (lowerSpan r).2.1 (lowerSpan r).2.2 := by
  rcases r with _ | _ | i | ⟨j, _ | _⟩
  all_goals first | fin_cases i | skip
  all_goals
    simp only [lowerArc, lowerSpan]
    rw [← uIcc_of_le (by norm_num), ← segment_linePoint]
    solve
      | (rw [segment_symm]; congr 1 <;>
          norm_num [lowerEnd, linePoint, point, sideSign, pow_succ, Complex.ext_iff])
      | (congr 1 <;>
          norm_num [lowerEnd, linePoint, point, sideSign, pow_succ, Complex.ext_iff])

theorem upperArc_eq (r : UpperRole n) : upperArc e r =
    linePoint e (upperSpan r).1 '' Icc (upperSpan r).2.1 (upperSpan r).2.2 := by
  cases r
  all_goals
    simp only [upperArc, upperSpan]
    rw [← uIcc_of_le (by norm_num), ← segment_linePoint]
    solve
      | (rw [segment_symm]; congr 1 <;>
          norm_num [upperEnd, linePoint, point, Complex.ext_iff])
      | congr 1

theorem stem_eq (r : OuterRole n) : stem e r =
    linePoint e (stemSpan r).1 '' Icc (stemSpan r).2.1 (stemSpan r).2.2 := by
  rcases r with i | ⟨j, _ | _⟩
  all_goals first | fin_cases i | skip
  all_goals
    simp only [stem, stemSpan]
    rw [← uIcc_of_le (by norm_num), ← segment_linePoint]
    solve
      | (rw [segment_symm]; congr 1 <;>
          norm_num [stemEnd, linePoint, point, sideSign, pow_succ, Complex.ext_iff])
      | (congr 1 <;>
          norm_num [stemEnd, linePoint, point, sideSign, pow_succ, Complex.ext_iff])

/-- The point at distance `r` on a leg. -/
theorem exists_leg {v : Bool} {t : ℝ} : ∃ i : Fin 4,
    linePoint e (.axis v : Line n) t = ((|t| : ℝ) : ℂ) * Complex.I ^ (i : ℕ) := by
  cases v <;> rcases le_total 0 t with h | h
  · exact ⟨0, by simp [linePoint, abs_of_nonneg h, Complex.ext_iff]⟩
  · exact ⟨2, by simp [linePoint, abs_of_nonpos h, pow_succ, Complex.ext_iff]⟩
  · exact ⟨1, by simp [linePoint, abs_of_nonneg h, Complex.ext_iff]⟩
  · exact ⟨3, by simp [linePoint, abs_of_nonpos h, pow_succ, Complex.ext_iff]⟩

theorem lowerSpan_abs (r : LowerRole n) {t : ℝ}
    (ht : t ∈ Icc (lowerSpan r).2.1 (lowerSpan r).2.2) : |t| ≤ 8 := by
  rw [abs_le]
  rcases r with _ | _ | i | ⟨j, _ | _⟩
  all_goals first | fin_cases i | skip
  all_goals
    simp [lowerSpan] at ht
    constructor <;> linarith

theorem upperSpan_abs (r : UpperRole n) {t : ℝ}
    (ht : t ∈ Icc (upperSpan r).2.1 (upperSpan r).2.2) : |t| < 8 := by
  rw [abs_lt]
  cases r
  all_goals
    simp [upperSpan] at ht
    constructor <;> linarith

theorem stemSpan_abs (r : OuterRole n) {t : ℝ}
    (ht : t ∈ Icc (stemSpan r).2.1 (stemSpan r).2.2) : |t| ≤ 10 ∧ 8 ≤ |t| := by
  rcases r with i | ⟨j, _ | _⟩
  all_goals first | fin_cases i | skip
  all_goals
    simp [stemSpan] at ht
    rcases abs_cases t with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] <;> constructor <;> linarith

theorem lowerArc_subset (r : LowerRole n) : lowerArc e r ⊆ drawn e n 8 := by
  rw [lowerArc_eq]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, t, lowerSpan_abs r ht, rfl⟩

theorem upperArc_subset (r : UpperRole n) : upperArc e r ⊆ openCore e n := by
  rw [upperArc_eq]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, t, upperSpan_abs r ht, rfl⟩

theorem stem_subset_drawn (r : OuterRole n) : stem e r ⊆ drawn e n 10 := by
  rw [stem_eq]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, t, (stemSpan_abs r ht).1, rfl⟩

theorem drawn_mono {R R' : ℝ} (h : R ≤ R') : drawn e n R ⊆ drawn e n R' :=
  fun _ ⟨l, t, ht, hz⟩ => ⟨l, t, ht.trans h, hz⟩

theorem openCore_subset_drawn : openCore e n ⊆ drawn e n 8 :=
  fun _ ⟨l, t, ht, hz⟩ => ⟨l, t, ht.le, hz⟩

theorem disjoint_stem_openCore (r : OuterRole n) : Disjoint (stem e r) (openCore e n) := by
  rw [stem_eq]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨l, t', ht', h⟩
  obtain ⟨h1, h2⟩ := stemSpan_abs r ht
  rcases linePoint_eq e (ht'.le.trans (by norm_num)) h1 h with ⟨-, rfl⟩ | ⟨-, rfl, -⟩
  · linarith
  · simp at h2; linarith

theorem drawn_subset_strip : drawn e n 10 ⊆ strip e n := by
  rintro _ ⟨l, t, ht, rfl⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rcases l with (v | v) | j
  · refine ⟨?_, ?_⟩ <;> simp [linePoint, across, along]
    · exact ht
    · linarith
  · rcases Int.units_eq_one_or e with rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
      simp [linePoint, across, along] <;> first | exact ht | linarith
  · refine ⟨by simpa [linePoint] using ht, ?_⟩
    simp [linePoint]
    linarith [forty_le_level j]

/-- The lower arcs and the short upper arcs fill the core. -/
theorem drawn_subset_arcs : drawn e n 8 ⊆
    (⋃ r : LowerRole n, lowerArc e r) ∪ ⋃ r : UpperRole n, upperArc e r := by
  rintro _ ⟨l, t, ht, rfl⟩
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have low : ∀ r, (lowerSpan r).1 = l → (lowerSpan r).2.1 ≤ t → t ≤ (lowerSpan r).2.2 →
      linePoint e l t ∈ (⋃ r : LowerRole n, lowerArc e r) ∪ ⋃ r : UpperRole n, upperArc e r :=
    fun r h ha hb => Or.inl (mem_iUnion.2 ⟨r, by rw [lowerArc_eq, h]; exact ⟨t, ⟨ha, hb⟩, rfl⟩⟩)
  have up : ∀ r, (upperSpan r).1 = l → (upperSpan r).2.1 ≤ t → t ≤ (upperSpan r).2.2 →
      linePoint e l t ∈ (⋃ r : LowerRole n, lowerArc e r) ∪ ⋃ r : UpperRole n, upperArc e r :=
    fun r h ha hb => Or.inr (mem_iUnion.2 ⟨r, by rw [upperArc_eq, h]; exact ⟨t, ⟨ha, hb⟩, rfl⟩⟩)
  rcases l with (v | v) | j
  · rcases le_total t (-2) with a | a
    · exact low (.leg 2) rfl h1 a
    rcases le_total t (-1) with b | b
    · exact up .west rfl a b
    rcases le_total t (-(1 / 2)) with c | c
    · exact low .gap rfl b c
    rcases le_total t 2 with d | d
    · exact up .east rfl c d
    exact low (.leg 0) rfl d h2
  · rcases le_total t (-2) with a | a
    · exact low (.leg 3) rfl h1 a
    rcases le_total t (-1) with b | b
    · exact up .south rfl a b
    rcases le_total t (1 / 2) with c | c
    · exact low .cross rfl b c
    rcases le_total t 2 with d | d
    · exact up .north rfl c d
    exact low (.leg 1) rfl d h2
  · rcases le_total t (-4) with a | a
    · exact low (.hit j false) rfl h1 a
    rcases le_total t 4 with b | b
    · exact up (.mid j) rfl a b
    exact low (.hit j true) rfl b h2

/-- What is drawn outside the inside of the core lies in the stems. -/
theorem exists_stem {z : ℂ} (hz : z ∈ drawn e n 10) (hcore : z ∉ openCore e n) :
    ∃ r : OuterRole n, z ∈ stem e r := by
  obtain ⟨l, t, ht, rfl⟩ := hz
  have h8 : 8 ≤ |t| := not_lt.1 fun h => hcore ⟨l, t, h, rfl⟩
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have st : ∀ r, (stemSpan r).1 = l → (stemSpan r).2.1 ≤ t → t ≤ (stemSpan r).2.2 →
      ∃ r : OuterRole n, linePoint e l t ∈ stem e r :=
    fun r h ha hb => ⟨r, by rw [stem_eq, h]; exact ⟨t, ⟨ha, hb⟩, rfl⟩⟩
  rcases le_abs'.1 h8 with a | a <;> rcases l with (v | v) | j
  · exact st (.leg 2) rfl h1 a
  · exact st (.leg 3) rfl h1 a
  · exact st (.hit j false) rfl h1 a
  · exact st (.leg 0) rfl a h2
  · exact st (.leg 1) rfl a h2
  · exact st (.hit j true) rfl a h2

/-- The core outside its inside consists of the inner ends of the stems. -/
theorem exists_stemEnd {z : ℂ} (hz : z ∈ drawn e n 8) (hcore : z ∉ openCore e n) :
    ∃ r : OuterRole n, z = stemEnd e r false := by
  obtain ⟨l, t, ht, rfl⟩ := hz
  have h8 : |t| = 8 := le_antisymm ht (not_lt.1 fun h => hcore ⟨l, t, h, rfl⟩)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 8)).1 h8 with rfl | rfl <;> rcases l with (v | v) | j
  · exact ⟨.leg 0, by simp [linePoint, stemEnd, Complex.ext_iff]⟩
  · exact ⟨.leg 1, by simp [linePoint, stemEnd, Complex.ext_iff]⟩
  · exact ⟨.hit j true, by simp [linePoint, stemEnd, sideSign]⟩
  · exact ⟨.leg 2, by simp [linePoint, stemEnd, pow_succ, Complex.ext_iff]⟩
  · exact ⟨.leg 3, by simp [linePoint, stemEnd, pow_succ, Complex.ext_iff]⟩
  · exact ⟨.hit j false, by simp [linePoint, stemEnd, sideSign]⟩

theorem lowerSpan_inter {r r' : LowerRole n} {t : ℝ}
    (ht : t ∈ Icc (lowerSpan r).2.1 (lowerSpan r).2.2)
    (ht' : t ∈ Icc (lowerSpan r').2.1 (lowerSpan r').2.2)
    (h : (lowerSpan r).1 = (lowerSpan r').1 ∨ t = 0) : r = r' := by
  rcases r with _ | _ | i | ⟨j, _ | _⟩ <;> rcases r' with _ | _ | i' | ⟨j', _ | _⟩
  all_goals first | fin_cases i | skip
  all_goals first | fin_cases i' | skip
  all_goals
    simp [lowerSpan] at ht ht' h ⊢
  all_goals first | linarith | (rcases h with h | h <;> first | exact h | linarith)

theorem upperSpan_inter {r r' : UpperRole n} {t : ℝ}
    (ht : t ∈ Icc (upperSpan r).2.1 (upperSpan r).2.2)
    (ht' : t ∈ Icc (upperSpan r').2.1 (upperSpan r').2.2)
    (h : (upperSpan r).1 = (upperSpan r').1 ∨
      t = 0 ∧ ∃ v v', (upperSpan r).1 = .axis v ∧ (upperSpan r').1 = .axis v') :
    r = r' := by
  cases r <;> cases r'
  all_goals simp [upperSpan] at ht ht' h ⊢
  all_goals first | linarith | exact h

theorem disjoint_lowerArc {r r' : LowerRole n} (hne : r ≠ r') :
    Disjoint (lowerArc e r) (lowerArc e r') := by
  rw [lowerArc_eq, lowerArc_eq]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
  have a := lowerSpan_abs r ht
  have b := lowerSpan_abs r' ht'
  rcases linePoint_eq e (b.trans (by norm_num)) (a.trans (by norm_num)) h with
    ⟨h1, rfl⟩ | ⟨rfl, rfl, -⟩
  · exact hne (lowerSpan_inter ht ht' (Or.inl h1.symm))
  · exact hne (lowerSpan_inter ht ht' (Or.inr rfl))

theorem disjoint_upperArc {r r' : UpperRole n} (hne : r ≠ r') :
    Disjoint (upperArc e r) (upperArc e r') := by
  rw [upperArc_eq, upperArc_eq]
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
  have a := upperSpan_abs r ht
  have b := upperSpan_abs r' ht'
  rcases linePoint_eq e (b.le.trans (by norm_num)) (a.le.trans (by norm_num)) h with
    ⟨h1, rfl⟩ | ⟨rfl, rfl, v, v', hv, hv'⟩
  · exact hne (upperSpan_inter ht ht' (Or.inl h1.symm))
  · exact hne (upperSpan_inter ht ht' (Or.inr ⟨rfl, v', v, hv', hv⟩))

theorem linePoint_lowerSpan_mem_ends (r : LowerRole n) :
    linePoint e (lowerSpan r).1 (lowerSpan r).2.1 ∈ ends e n ∧
      linePoint e (lowerSpan r).1 (lowerSpan r).2.2 ∈ ends e n := by
  have key : ∀ z, z = lowerEnd e r false ∨ z = lowerEnd e r true → z ∈ ends e n := by
    rintro z (rfl | rfl)
    · exact ⟨(r, false), rfl⟩
    · exact ⟨(r, true), rfl⟩
  refine ⟨key _ ?_, key _ ?_⟩
  all_goals rcases r with _ | _ | i | ⟨j, _ | _⟩
  all_goals first | fin_cases i | skip
  all_goals solve
    | (left; simp [lowerSpan, lowerEnd, linePoint, point, sideSign, pow_succ, Complex.ext_iff])
    | (right; simp [lowerSpan, lowerEnd, linePoint, point, sideSign, pow_succ, Complex.ext_iff])

/-- A lower arc meets a short upper arc in an end or at the crossing. -/
theorem lowerArc_inter_upperArc (r : LowerRole n) (r' : UpperRole n) :
    lowerArc e r ∩ upperArc e r' ⊆ insert 0 (ends e n) := by
  rintro z ⟨hz, hz'⟩
  rw [lowerArc_eq] at hz
  rw [upperArc_eq] at hz'
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨t', ht', h⟩ := hz'
  rcases linePoint_eq e ((upperSpan_abs r' ht').le.trans (by norm_num))
    ((lowerSpan_abs r ht).trans (by norm_num)) h with ⟨h1, rfl⟩ | ⟨-, rfl, -, v, -, hv⟩
  · refine Or.inr ?_
    have hend : t' = (lowerSpan r).2.1 ∨ t' = (lowerSpan r).2.2 := by
      rcases r with _ | _ | i | ⟨j, _ | _⟩ <;> cases r'
      all_goals first | fin_cases i | skip
      all_goals simp [lowerSpan, upperSpan] at ht ht' h1 ⊢
      all_goals first | (left; linarith) | (right; linarith)
    rcases hend with rfl | rfl
    · exact (linePoint_lowerSpan_mem_ends e r).1
    · exact (linePoint_lowerSpan_mem_ends e r).2
  · refine Or.inl ?_
    rw [hv]
    cases v <;> rfl

theorem upperEnd_ne (r : UpperRole n) : upperEnd e r false ≠ upperEnd e r true := by
  cases r
  all_goals
    intro h
    first
      | (have h' := congrArg (across e) h
         simp only [upperEnd, across_point, cond_true, cond_false] at h'
         linarith)
      | (simp [upperEnd, Complex.ext_iff] at h <;> linarith)

theorem upperEnd_mem_ends (r : UpperRole n) (b : Bool) : upperEnd e r b ∈ ends e n := by
  cases r <;> cases b
  · exact ⟨(.gap, false), by simp [lowerEnd, upperEnd]⟩
  · exact ⟨(.leg 2, false), by simp [lowerEnd, upperEnd, pow_succ, Complex.ext_iff]⟩
  · exact ⟨(.gap, true), by simp [lowerEnd, upperEnd]⟩
  · exact ⟨(.leg 0, false), by simp [lowerEnd, upperEnd, Complex.ext_iff]⟩
  · exact ⟨(.cross, false), by simp [lowerEnd, upperEnd]⟩
  · exact ⟨(.leg 3, false), by simp [lowerEnd, upperEnd, pow_succ, Complex.ext_iff]⟩
  · exact ⟨(.cross, true), by simp [lowerEnd, upperEnd]⟩
  · exact ⟨(.leg 1, false), by simp [lowerEnd, upperEnd, Complex.ext_iff]⟩
  · exact ⟨(.hit _ false, false), by simp [lowerEnd, upperEnd, sideSign]; rfl⟩
  · exact ⟨(.hit _ true, false), by simp [lowerEnd, upperEnd, sideSign]; rfl⟩

theorem stemEnd_mem_ends (r : OuterRole n) : stemEnd e r false ∈ ends e n :=
  ⟨(r.lowerRole, true), (stemEnd_false e r).symm⟩

/-- An end of a lower arc is an end of a short upper arc or the inner end of a stem. -/
theorem lowerEnd_cases (r : LowerRole n) (b : Bool) :
    (∃ (r' : UpperRole n) (b' : Bool), upperEnd e r' b' = lowerEnd e r b) ∨
      ∃ r' : OuterRole n, stemEnd e r' false = lowerEnd e r b := by
  rcases r with _ | _ | i | ⟨j, side⟩ <;> cases b
  · exact Or.inl ⟨.south, false, by simp [lowerEnd, upperEnd]⟩
  · exact Or.inl ⟨.north, false, by simp [lowerEnd, upperEnd]⟩
  · exact Or.inl ⟨.west, false, by simp [lowerEnd, upperEnd]⟩
  · exact Or.inl ⟨.east, false, by simp [lowerEnd, upperEnd]⟩
  · fin_cases i
    · exact Or.inl ⟨.east, true, by simp [lowerEnd, upperEnd, Complex.ext_iff]⟩
    · exact Or.inl ⟨.north, true, by simp [lowerEnd, upperEnd, Complex.ext_iff]⟩
    · exact Or.inl ⟨.west, true, by simp [lowerEnd, upperEnd, pow_succ, Complex.ext_iff]⟩
    · exact Or.inl ⟨.south, true, by simp [lowerEnd, upperEnd, pow_succ, Complex.ext_iff]⟩
  · exact Or.inr ⟨.leg i, rfl⟩
  · exact Or.inl ⟨.mid j, side, by cases side <;> simp [lowerEnd, upperEnd, sideSign]⟩
  · exact Or.inr ⟨.hit j side, rfl⟩

theorem zero_mem_cross : (0 : ℂ) ∈ lowerArc e (.cross : LowerRole n) := by
  rw [lowerArc_eq]
  exact ⟨0, by norm_num [lowerSpan], rfl⟩

theorem zero_mem_east : (0 : ℂ) ∈ upperArc e (.east : UpperRole n) := by
  rw [upperArc_eq]
  exact ⟨0, by norm_num [upperSpan], rfl⟩

end FloerAnalysis.BDC.StripModel
