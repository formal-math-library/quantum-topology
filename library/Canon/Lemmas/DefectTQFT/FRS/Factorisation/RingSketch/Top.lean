/-
The flat top of the ring column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Target
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.GridPieces

/-!
# The top of the ring column

Above the last level of the sketch of the ring the column is flat: the line of `V` enters the
coupon of the handle, the line of `V'` turns down to it from the right, and two lines of `A` rise
beside them.  The heights from the level `259 / 16` to the top are stretched to forty units.

## Main definitions

* `DefectTQFT.FRS.ringTop`: the top, a flat diagram over the row of the sketch.

## Main results

* `DefectTQFT.FRS.ringTop_isGridDrawing`: it is drawn on the grid.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
  Autonomous.WordCat
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The legs of the coupon of the handle in the top. -/
def ringTopLegs : Fin 1 → Bool → List (Fin 4 × Bool) :=
  ![fun top => bif top then [(1, true)] else [(0, true)]]

/-- The graph of the top. -/
def ringTopGraph : RibbonGraphB where
  ribbons := 4
  coupons := 1
  dir _ := true
  annular _ := false
  legs := ringTopLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ ringTopLegs c top, b ∉ ringTopLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

/-- The sideways coordinates in the top, in fortieths. -/
def ringTopAcross : Fin 4 → ℝ → ℝ
  | 0 => fun _ => 16
  | 1 => fun t => 20 - 4 * smoothStep (3 / 10) (9 / 10) t
  | 2 => fun _ => 10
  | 3 => fun _ => 30

/-- The heights in the top, in fortieths. -/
def ringTopHeight : Fin 4 → ℝ → ℝ
  | 0 => quadHeight 0 (680 / 77) 0
  | 1 => quadHeight 0 (6000 / 77) (-5000 / 77)
  | 2 => quadHeight 0 40 0
  | 3 => quadHeight 0 40 0

/-- The rectangle of the coupon of the handle. -/
def ringTopBox : Fin 1 → GridBox
  | 0 => ⟨14, 680 / 77, 18 / 5, 320 / 77⟩

theorem contDiff_ringTopAcross (r : Fin 4) : ContDiff ℝ ∞ (ringTopAcross r) := by
  fin_cases r
  exacts [contDiff_const, contDiff_const.sub (contDiff_const.mul (contDiff_smoothStep _ _)),
    contDiff_const, contDiff_const]

theorem contDiff_ringTopHeight (r : Fin 4) : ContDiff ℝ ∞ (ringTopHeight r) := by
  fin_cases r <;> exact contDiff_quadHeight _ _ _

theorem deriv_ringTopHeight_eq_zero {r : Fin 4} {t : ℝ} (h : deriv (ringTopHeight r) t = 0) :
    r = 1 ∧ t = 3 / 5 ∧ ringTopHeight r t = 1800 / 77 := by
  fin_cases r <;> simp only [ringTopHeight, deriv_quadHeight] at h ⊢
  · norm_num at h
  · obtain rfl : t = 3 / 5 := by linarith
    exact ⟨rfl, rfl, by norm_num [quadHeight]⟩
  · norm_num at h
  · norm_num at h

/-- The bounds which keep the ribbons of the top apart. -/
theorem ringTop_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ringTopHeight 0 t = 680 / 77 * t ∧ ringTopHeight 2 t = 40 * t ∧ ringTopHeight 3 t = 40 * t) ∧
      ringTopHeight 1 t ∈ Icc (0 : ℝ) (1800 / 77) ∧ ringTopAcross 1 t ∈ Icc (16 : ℝ) 20 ∧
      (ringTopHeight 1 t ≤ 680 / 77 → ringTopAcross 1 t = 20) ∧
      (ringTopHeight 1 t = 0 → t = 0) ∧
      (ringTopHeight 1 t ≤ 1000 / 77 → ringTopAcross 1 t = 20 ∨ t = 1) := by
  simp only [ringTopHeight, ringTopAcross, quadHeight, mem_Icc]
  obtain ⟨h0, h1⟩ := ht
  have a := smoothStep_nonneg (3 / 10) (9 / 10) t
  have a' := smoothStep_le_one (3 / 10) (9 / 10) t
  have low : t ≤ 3 / 10 → 20 - 4 * smoothStep (3 / 10) (9 / 10) t = 20 := fun h => by
    rw [smoothStep_of_le (by norm_num) h]
    norm_num
  refine ⟨⟨by ring, by ring, by ring⟩, ⟨by nlinarith, by nlinarith [sq_nonneg (5 * t - 3)]⟩,
    ⟨by linarith, by linarith⟩, fun h => low ?_, fun h => ?_, fun h => ?_⟩
  · nlinarith
  · have : t * (6000 / 77 + -5000 / 77 * t) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  · rcases le_or_gt t (3 / 10) with h3 | h3
    · exact Or.inl (low h3)
    · exact Or.inr (by nlinarith)

theorem ringTop_regular (r : Fin 4) {t : ℝ} (_ : t ∈ Icc (0 : ℝ) 1)
    (h : deriv (ringTopHeight r) t = 0) : deriv (ringTopAcross r) t ≠ 0 := by
  obtain ⟨rfl, rfl, -⟩ := deriv_ringTopHeight_eq_zero h
  simp only [ringTopAcross]
  rw [deriv_const_sub, deriv_const_mul _ ((contDiff_smoothStep _ _).differentiable (by simp) _)]
  linarith [deriv_smoothStep_pos (a := 3 / 10) (b := 9 / 10) (t := 3 / 5) (by norm_num)
    (by norm_num)]

theorem ringTop_injective (r r' : Fin 4) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (e1 : ringTopAcross r t = ringTopAcross r' t')
    (e2 : ringTopHeight r t = ringTopHeight r' t') : r = r' ∧ t = t' := by
  obtain ⟨⟨a0, a2, a3⟩, -, a4, a5, -, -⟩ := ringTop_bounds ht
  obtain ⟨⟨b0, b2, b3⟩, -, b4, b5, -, -⟩ := ringTop_bounds ht'
  simp only [mem_Icc] at a4 b4
  have o : ∀ s, ringTopAcross 0 s = 16 ∧ ringTopAcross 2 s = 10 ∧ ringTopAcross 3 s = 30 :=
    fun _ => ⟨rfl, rfl, rfl⟩
  obtain ⟨o0, o2, o3⟩ := o t
  obtain ⟨p0, p2, p3⟩ := o t'
  fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e1 e2 ⊢
  on_goal 6 =>
    refine ⟨trivial, ?_⟩
    simp only [ringTopAcross, ringTopHeight, quadHeight] at e1 e2
    rcases lt_trichotomy t t' with h | h | h
    · have hs : t + t' = 6 / 5 := by nlinarith
      linarith [smoothStep_lt (a := 3 / 10) (b := 9 / 10) (c := 3 / 5) (s := t) (t := t')
        (by norm_num) (by norm_num) (by linarith) (by linarith)]
    · exact h
    · have hs : t + t' = 6 / 5 := by nlinarith
      linarith [smoothStep_lt (a := 3 / 10) (b := 9 / 10) (c := 3 / 5) (s := t') (t := t)
        (by norm_num) (by norm_num) (by linarith) (by linarith)]
  all_goals first
    | exact ⟨trivial, by linarith⟩
    | (exfalso; linarith)
    | (exfalso; have := a5 (by linarith [ht'.2]); linarith)
    | (exfalso; have := b5 (by linarith [ht.2]); linarith)

theorem ringTop_isFree_iff (b : Fin 4 × Bool) :
    ringTopGraph.IsFree b ↔
      b = (0, false) ∨ b = (1, false) ∨ b = (2, false) ∨ b = (2, true) ∨ b = (3, false) ∨
        b = (3, true) := by
  have key : ∀ b : Fin 4 × Bool, (∀ c top, b ∉ ringTopLegs c top) ↔
      b = (0, false) ∨ b = (1, false) ∨ b = (2, false) ∨ b = (2, true) ∨ b = (3, false) ∨
        b = (3, true) := by decide
  exact (and_iff_right rfl).trans (key b)

theorem ringTop_mem (r : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ringTopAcross r t ∈ Ioo (0 : ℝ) 40 ∧
      (ringTopHeight r t ∈ Ioo (0 : ℝ) 40 ∨ ∃ e, ringTopGraph.IsFree (r, e) ∧ t = level e) := by
  obtain ⟨⟨a0, a2, a3⟩, a4, a5, -, a6, -⟩ := ringTop_bounds ht
  obtain ⟨h0, h1⟩ := ht
  simp only [mem_Icc] at a4 a5
  have hacross : ringTopAcross r t ∈ Ioo (0 : ℝ) 40 := by
    fin_cases r
    · norm_num [ringTopAcross]
    · exact ⟨show (0 : ℝ) < ringTopAcross 1 t by linarith,
        show ringTopAcross 1 t < 40 by linarith⟩
    · norm_num [ringTopAcross]
    · norm_num [ringTopAcross]
  refine ⟨hacross, ?_⟩
  rcases h0.eq_or_lt with h0 | h0
  · refine Or.inr ⟨false, (ringTop_isFree_iff _).2 ?_, by simp [level, ← h0]⟩
    have key : ∀ r : Fin 4, ((r, false) : Fin 4 × Bool) = (0, false) ∨ (r, false) = (1, false) ∨
        (r, false) = (2, false) ∨ (r, false) = (2, true) ∨ (r, false) = (3, false) ∨
          (r, false) = (3, true) := by decide
    exact key r
  have htop : ∀ r : Fin 4, r = 2 ∨ r = 3 → ringTopHeight r t = 40 * t →
      ringTopHeight r t ∈ Ioo (0 : ℝ) 40 ∨ ∃ e, ringTopGraph.IsFree (r, e) ∧ t = level e := by
    intro r hr e
    rcases h1.eq_or_lt with h1 | h1
    · refine Or.inr ⟨true, (ringTop_isFree_iff _).2 ?_, by simp [level, h1]⟩
      rcases hr with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
    · exact Or.inl ⟨by linarith, by linarith⟩
  fin_cases r
  · exact Or.inl ⟨show 0 < ringTopHeight 0 t by linarith,
      show ringTopHeight 0 t < 40 by linarith⟩
  · exact Or.inl ⟨lt_of_le_of_ne (show 0 ≤ ringTopHeight 1 t from a4.1)
      fun e => h0.ne' (a6 e.symm), show ringTopHeight 1 t < 40 by linarith⟩
  · exact htop 2 (Or.inl rfl) a2
  · exact htop 3 (Or.inr rfl) a3

theorem ringTop_level_mem : (259 / 16 : ℝ) ∈ ringLevels := by simp [ringLevels]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] (V V' : C)

/-- The colour of a ribbon of the sketch. -/
theorem colour_ringSketch :
    (ringSketch A V V').colour .line = V ∧ (ringSketch A V V').colour .core = V' ∧
      (ringSketch A V V').colour .middle = A ∧ (ringSketch A V V').colour .exit = A :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The bottom row of the top. -/
def ringTopRow : Boundary C :=
  (ringSketch A V V').row (259 / 16) (isCut_ringSketch A V V' ringTop_level_mem)

theorem mem_ringTopRow {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (ringTopRow A V V').pts ↔
      a = ((1 / 2, 1 / 4), (1, 0), A, true) ∨ a = ((1 / 2, 2 / 5), (1, 0), V, true) ∨
        a = ((1 / 2, 1 / 2), (1, 0), V', true) ∨ a = ((1 / 2, 3 / 4), (1, 0), A, true) := by
  have e1 : ringPlace (RingRibbon.middle.place (259 / 16)) = 1 / 4 := by
    rw [RingRibbon.middle_place_of_ge (by norm_num)]
    norm_num [ringPlace]
  have e2 : ringPlace (RingRibbon.line.place (259 / 16)) = 2 / 5 := by
    simp only [RingRibbon.place,
      smoothStep_of_ge (show (1 / 2 : ℝ) < 9 / 10 by norm_num)
        (show (9 / 10 : ℝ) ≤ 259 / 16 by norm_num)]
    norm_num [ringPlace]
  have e3 : ringPlace (RingRibbon.core.place (259 / 16)) = 1 / 2 := by
    rw [RingRibbon.core_place_of_ge (by norm_num)]
    norm_num [ringPlace]
  have e4 : ringPlace (RingRibbon.exit.place (259 / 16)) = 3 / 4 := by
    norm_num [ringPlace, RingRibbon.place]
  constructor
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    change (r : RingRibbon).levels.1 < _ at h1
    change _ < (r : RingRibbon).levels.2 at h2
    cases r <;> simp only [RingRibbon.levels] at h1 h2 <;>
      first
        | (exfalso; linarith)
        | exact Or.inr (Or.inl (Prod.ext (Prod.ext rfl e2) rfl))
        | exact Or.inr (Or.inr (Or.inl (Prod.ext (Prod.ext rfl e3) rfl)))
        | exact Or.inl (Prod.ext (Prod.ext rfl e1) rfl)
        | exact Or.inr (Or.inr (Or.inr (Prod.ext (Prod.ext rfl e4) rfl)))
  · have key : ∀ r : RingRibbon, r.levels.1 < 259 / 16 → 259 / 16 < r.levels.2 →
        (((1 / 2 : ℝ), ringPlace (r.place (259 / 16))), ((1 : ℝ), (0 : ℝ)),
          (ringSketch A V V').colour r, true) ∈ (ringTopRow A V V').pts :=
      fun r h1 h2 => ⟨⟨r, h1, h2⟩, rfl⟩
    rintro (rfl | rfl | rfl | rfl)
    · simpa [e1, colour_ringSketch] using
        key .middle (by norm_num [RingRibbon.levels]) (by norm_num [RingRibbon.levels])
    · simpa [e2, colour_ringSketch] using
        key .line (by norm_num [RingRibbon.levels]) (by norm_num [RingRibbon.levels])
    · simpa [e3, colour_ringSketch] using
        key .core (by norm_num [RingRibbon.levels]) (by norm_num [RingRibbon.levels])
    · simpa [e4, colour_ringSketch] using
        key .exit (by norm_num [RingRibbon.levels]) (by norm_num [RingRibbon.levels])

theorem isCentred_ringTopRow : (ringTopRow A V V').IsCentred :=
  (ringSketch A V V').isCentred_row _ _

variable [RightRigidCategory C]

open FrobeniusNetwork.Standard (up)

/-- The colours of the top. -/
def ringTopColouring (h : V ⟶ (V'ᘁ : C)) : ringTopGraph.Colouring C where
  ribbon := ![V, V', A, A]
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => h

/-- The curves and the rectangle of the top. -/
def ringTopCurves : PlanarCurves ringTopGraph :=
  gridCurves ringTopGraph ringTopAcross ringTopHeight ringTopBox

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [FrobeniusObj A] in
theorem mem_ringTopRow_out {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} :
    a ∈ (RibbonDiagramB.boundary (up A ⊗ up A)).pts ↔
      a = ((1 / 2, 1 / 4), (1, 0), A, true) ∨ a = ((1 / 2, 3 / 4), (1, 0), A, true) := by
  show a ∈ (RibbonDiagramB.boundary (up A ⊗ up A)).pts ↔ _
  rw [show (RibbonDiagramB.boundary (up A ⊗ up A)).pts = _ from IsLaned.boundary_pair A A]
  simp

theorem ringTopCurves_isGood (h : V ⟶ (V'ᘁ : C)) :
    ringTopCurves.IsGood (ringTopColouring A V V' h) (ringTopRow A V V')
      (RibbonDiagramB.boundary (up A ⊗ up A)) := by
  have hu := contDiff_ringTopAcross
  have hlow : ∀ r : Fin 4, ringTopHeight r 0 = 0 := fun r => by
    fin_cases r <;> norm_num [ringTopHeight, quadHeight]
  have hstill : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), ringTopAcross 1 s = 20 := by
    refine eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds
      (show (0 : ℝ) < 3 / 10 by norm_num)).mono fun s hs => ?_)
    simp only [ringTopAcross, smoothStep_of_le (show (3 / 10 : ℝ) < 9 / 10 by norm_num) hs.le]
    norm_num
  refine isGood_gridCurves (fun _ => rfl) hu contDiff_ringTopHeight
    (fun r t ht => ringTop_regular r ht) (fun r r' t ht t' ht' => ringTop_injective r r' ht ht')
    ?_ ?_ ?_ ?_ (fun r t ht => ?_) (fun b hb => ?_) ?_
  · show ∀ c : Fin 1, _
    intro c
    fin_cases c
    norm_num [ringTopBox]
  · show ∀ c c' : Fin 1, _
    intro c c' hne
    exact absurd (Subsingleton.elim c c') hne
  · show ∀ (r : Fin 4) (c : Fin 1), _
    intro r c t ht h1 h2
    obtain ⟨⟨a0, -, -⟩, -, -, -, -, a7⟩ := ringTop_bounds ht
    fin_cases c
    fin_cases r <;> simp [ringTopBox] at h1 h2
    · obtain rfl : t = 1 := le_antisymm ht.2 (by
        have e : ringTopHeight 0 t = 680 / 77 * t := a0
        linarith [h2.1])
      exact ⟨true, false, by decide, by simp [level],
        by norm_num [ringTopHeight, quadHeight, GridBox.base, ringTopBox, level]⟩
    · rcases a7 (by linarith [h2.2]) with e | rfl
      · exfalso
        linarith [h1.2]
      · exact ⟨true, true, by decide, by simp [level],
          by norm_num [ringTopHeight, quadHeight, GridBox.base, ringTopBox, level]⟩
    · exfalso
      norm_num [ringTopAcross] at h1
    · exfalso
      norm_num [ringTopAcross] at h1
  · show ∀ (c : Fin 1) (top : Bool), _
    intro c top
    fin_cases c
    cases top
    · refine ⟨[16], List.Pairwise.sortedLT (by simp), by norm_num [ringTopBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [ringTopAcross, ringTopBox, GridBox.base, level, outward, ringTopHeight,
          deriv_quadHeight, quadHeight]
    · refine ⟨[16], List.Pairwise.sortedLT (by simp), by norm_num [ringTopBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [ringTopAcross, ringTopBox, GridBox.base, level, outward, ringTopHeight,
          deriv_quadHeight, quadHeight, smoothStep_of_ge]
  · exact ringTop_mem r ht
  · rcases (ringTop_isFree_iff b).1 hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨false, _, (mem_ringTopRow A V V').2 (Or.inr (Or.inl rfl)), rfl, rfl,
        by norm_num [ringTopAcross], by norm_num [hlow, level],
        Eventually.of_forall fun _ => by norm_num [ringTopAcross]⟩
    · refine ⟨false, _, (mem_ringTopRow A V V').2 (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl,
        by norm_num [ringTopAcross, level, smoothStep_of_le], by norm_num [hlow, level], ?_⟩
      simpa [level] using hstill.mono fun s hs => hs.trans (by norm_num)
    · exact ⟨false, _, (mem_ringTopRow A V V').2 (Or.inl rfl), rfl, rfl,
        by norm_num [ringTopAcross], by norm_num [hlow, level],
        Eventually.of_forall fun _ => by norm_num [ringTopAcross]⟩
    · exact ⟨true, _, (mem_ringTopRow_out A).2 (Or.inl rfl), rfl, rfl,
        by norm_num [ringTopAcross], by norm_num [ringTopHeight, quadHeight, level],
        Eventually.of_forall fun _ => by norm_num [ringTopAcross]⟩
    · exact ⟨false, _, (mem_ringTopRow A V V').2 (Or.inr (Or.inr (Or.inr rfl))), rfl, rfl,
        by norm_num [ringTopAcross], by norm_num [hlow, level],
        Eventually.of_forall fun _ => by norm_num [ringTopAcross]⟩
    · exact ⟨true, _, (mem_ringTopRow_out A).2 (Or.inr rfl), rfl, rfl,
        by norm_num [ringTopAcross], by norm_num [ringTopHeight, quadHeight, level],
        Eventually.of_forall fun _ => by norm_num [ringTopAcross]⟩
  · intro top a ha
    cases top
    · rcases (mem_ringTopRow A V V').1 ha with rfl | rfl | rfl | rfl
      · exact ⟨((2 : Fin 4), false), (ringTop_isFree_iff _).2 (Or.inr (Or.inr (Or.inl rfl))),
          by norm_num [ringTopAcross], by norm_num [hlow, level]⟩
      · exact ⟨((0 : Fin 4), false), (ringTop_isFree_iff _).2 (Or.inl rfl),
          by norm_num [ringTopAcross], by norm_num [hlow, level]⟩
      · exact ⟨((1 : Fin 4), false), (ringTop_isFree_iff _).2 (Or.inr (Or.inl rfl)),
          by norm_num [ringTopAcross, level, smoothStep_of_le], by norm_num [hlow, level]⟩
      · exact ⟨((3 : Fin 4), false),
          (ringTop_isFree_iff _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
          by norm_num [ringTopAcross], by norm_num [hlow, level]⟩
    · rcases (mem_ringTopRow_out A).1 ha with rfl | rfl
      · exact ⟨((2 : Fin 4), true),
          (ringTop_isFree_iff _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          by norm_num [ringTopAcross], by norm_num [ringTopHeight, quadHeight, level]⟩
      · exact ⟨((3 : Fin 4), true),
          (ringTop_isFree_iff _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
          by norm_num [ringTopAcross], by norm_num [ringTopHeight, quadHeight, level]⟩

/-- **The top.** -/
def ringTop (h : V ⟶ (V'ᘁ : C)) :
    Diagram (ringTopRow A V V') (RibbonDiagramB.boundary (up A ⊗ up A)) :=
  ((ringTopCurves_isGood A V V' h).exists_diagram (isCentred_ringTopRow A V V')
    (RibbonDiagramB.isCentred_boundary _)).choose.ofShape _
      ((ringTopCurves_isGood A V V' h).exists_diagram (isCentred_ringTopRow A V V')
        (RibbonDiagramB.isCentred_boundary _)).choose_spec

theorem ringTop_isFlat (h : V ⟶ (V'ᘁ : C)) : (ringTop A V V' h).IsFlat where
  strand_fst _ _ := rfl
  framing _ _ := rfl
  dir _ := rfl
  annular _ := rfl
  plaque_fst _ _ _ := rfl

theorem ringTop_isGridDrawing (h : V ⟶ (V'ᘁ : C)) :
    (ringTop A V V' h).IsGridDrawing ringTopAcross ringTopHeight ringTopBox where
  isFlat := ringTop_isFlat A V V' h
  strand_eq _ _ := rfl
  contDiff_height := contDiff_ringTopHeight
  plaque_eq c _ := Prod.ext rfl (square_gridCurves c _)
  box_pos := by
    show ∀ c : Fin 1, _
    intro c
    fin_cases c
    norm_num [ringTopBox]

/-- The crossings of the bottom of the top. -/
theorem isCrossingList_ringTop (h : V ⟶ (V'ᘁ : C)) :
    (ringTop A V V' h).IsCrossingList 0
        [((2 : Fin 4), 0), ((0 : Fin 4), 0), ((1 : Fin 4), 0), ((3 : Fin 4), 0)] ∧
      (ringTopRow A V V').pointList =
        [((2 : Fin 4), (0 : ℝ)), ((0 : Fin 4), 0), ((1 : Fin 4), 0), ((3 : Fin 4), 0)].map
          (fun p => (((1 / 2 : ℝ), ((ringTop A V V' h).strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)),
            (ringTop A V V' h).crossEnd p)) ∧
      (ringTopRow A V V').colWord = [(A, true), (V, true), (V', true), (A, true)] := by
  have G := ringTop_isGridDrawing A V V' h
  have hlow : ∀ r : Fin 4, ringTopHeight r 0 = 0 ∧ 0 < deriv (ringTopHeight r) 0 := fun r => by
    fin_cases r <;> norm_num [ringTopHeight, quadHeight, deriv_quadHeight]
  have hu : ringTopAcross 0 0 = 16 ∧ ringTopAcross 1 0 = 20 ∧ ringTopAcross 2 0 = 10 ∧
      ringTopAcross 3 0 = 30 := by
    norm_num [ringTopAcross, smoothStep_of_le]
  have hend : ∀ r : Fin 4, (ringTop A V V' h).crossEnd (r, 0) =
      ((ringTopColouring A V V' h).ribbon r, true) := fun r =>
    Prod.ext rfl (decide_eq_true (by rw [G.deriv_height]; exact div_pos (hlow r).2 (by norm_num)))
  have hst : ∀ r : Fin 4, ((ringTop A V V' h).strand r 0).2.1 = ringTopAcross r 0 / 40 :=
    fun _ => rfl
  have hl : (ringTopRow A V V').pointList =
      [((((1 : ℝ) / 2), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), A, true),
        (((1 / 2), 2 / 5), (1, 0), V, true), (((1 / 2), 1 / 2), (1, 0), V', true),
        (((1 / 2), 3 / 4), (1, 0), A, true)] :=
    ((ringTopRow A V V').eq_pointList (by simp [Boundary.Before]; norm_num) fun a => by
      simp [mem_ringTopRow]).symm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have key : ∀ r : Fin 4, ∀ᶠ s in 𝓝 (0 : ℝ), ringTopAcross r s = ringTopAcross r 0 := fun r => by
      fin_cases r <;> first
        | exact Eventually.of_forall fun _ => rfl
        | exact (eventually_lt_nhds (show (0 : ℝ) < 3 / 10 by norm_num)).mono fun s hs => by
            simp only [ringTopAcross, smoothStep_of_le (show (3 / 10 : ℝ) < 9 / 10 by norm_num)
              hs.le, smoothStep_of_le (show (3 / 10 : ℝ) < 9 / 10 by norm_num)
              (show (0 : ℝ) ≤ 3 / 10 by norm_num)]
    intro p hp
    obtain ⟨r, rfl⟩ : ∃ r, p = (r, 0) := by rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_, eventually_nhdsWithin_of_eventually_nhds
      ((key r).mono fun s hs => ?_)⟩
    · show ringTopHeight r 0 / 40 = 0
      simp [(hlow r).1]
    · erw [G.deriv_height]
      exact (div_pos (hlow r).2 (by norm_num)).ne'
    · show ringTopAcross r s / 40 = ringTopAcross r 0 / 40
      rw [hs]
  · show ∀ r : Fin 4, _
    intro r t ht e
    change ringTopHeight r t / 40 = 0 at e
    have e' : ringTopHeight r t = 0 := by simpa using e
    obtain ⟨⟨a0, a2, a3⟩, -, -, -, a6, -⟩ := ringTop_bounds ht
    obtain rfl : t = 0 := by
      fin_cases r <;> first | exact a6 e' | (simp at e'; linarith)
    fin_cases r <;> simp
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
      forall_eq_or_imp, forall_eq, hst, hu]
    norm_num
  · intro c q hq
    have := G.avoid (a := 0) (by show ∀ c : Fin 1, _; intro c; fin_cases c; norm_num [ringTopBox])
      c q hq
    simpa using this
  · obtain ⟨hu0, hu1, hu2, hu3⟩ := hu
    refine hl.trans (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
      (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))))
    · refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (hend 2).symm)
      show (1 / 4 : ℝ) = ringTopAcross 2 0 / 40
      rw [hu2]
      norm_num
    · refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (hend 0).symm)
      show (2 / 5 : ℝ) = ringTopAcross 0 0 / 40
      rw [hu0]
      norm_num
    · refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (hend 1).symm)
      show (1 / 2 : ℝ) = ringTopAcross 1 0 / 40
      rw [hu1]
      norm_num
    · refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (hend 3).symm)
      show (3 / 4 : ℝ) = ringTopAcross 3 0 / 40
      rw [hu3]
      norm_num
  · rw [Boundary.colWord, hl]
    rfl

end DefectTQFT.FRS

end
