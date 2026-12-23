/-
The valley below two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.GridPieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsSketch.Models
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripShape

/-!
# The valley

Between the lines of `V` and `V'`, at given feet, the line of `U'` comes down from its foot, turns
once and rises into the coupon of the handle from below; from the top of the coupon the line of
`U` rises to its foot.

## Main definitions

* `DefectTQFT.FRS.valleyBottom`, `DefectTQFT.FRS.valleyTop`: the two boundaries.
* `DefectTQFT.FRS.valleyGraph`, `DefectTQFT.FRS.valleyColouring`: the graph.
* `DefectTQFT.FRS.valleyDrawing`: the diagram.

## Main results

* `DefectTQFT.FRS.valleyCurves_isGood`: the curves form a diagram.
* `DefectTQFT.FRS.valleyDrawing_isGridDrawing`: it is drawn on the grid.
-/

open CategoryTheory Set RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.FRS

/-- The places of the outer lines. -/
def Feet.outer (F : Feet) : Fin 2 → ℝ :=
  ![F.v, F.v']

/-- The places of all four lines. -/
def Feet.all (F : Feet) : Fin 4 → ℝ :=
  ![F.v, F.u, F.u', F.v']

theorem Feet.strictMono_outer (F : Feet) : StrictMono F.outer := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  simp [Feet.outer]
  linarith [F.lt_u, F.lt_u', F.lt_v']

theorem Feet.strictMono_all (F : Feet) : StrictMono F.all := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> simp [Feet.all] <;> linarith [F.lt_u, F.lt_u', F.lt_v']

theorem Feet.all_mem (F : Feet) (i : Fin 4) : F.all i ∈ Ioo (0 : ℝ) 1 := by
  have := F.pos
  have := F.lt_u
  have := F.lt_u'
  have := F.lt_v'
  have := F.lt_one
  fin_cases i <;> simp [Feet.all] <;> constructor <;> linarith

theorem Feet.outer_mem (F : Feet) (i : Fin 2) : F.outer i ∈ Ioo (0 : ℝ) 1 := by
  fin_cases i
  exacts [F.all_mem 0, F.all_mem 3]

variable {C : Type u}

/-- The boundary below the valley. -/
def valleyBottom (F : Feet) (V V' : C) : Boundary C :=
  placeBoundary F.strictMono_outer.injective F.outer_mem ![V, V'] fun _ => true

/-- The boundary above the valley. -/
def valleyTop (F : Feet) (U V U' V' : C) : Boundary C :=
  placeBoundary F.strictMono_all.injective F.all_mem ![V, U, U', V'] fun _ => true

theorem colWord_valleyBottom (F : Feet) (V V' : C) :
    (valleyBottom F V V').colWord = [(V, true), (V', true)] := by
  rw [valleyBottom, colWord_placeBoundary _ _ _ _ F.strictMono_outer]
  rfl

theorem colWord_valleyTop (F : Feet) (U V U' V' : C) :
    (valleyTop F U V U' V').colWord = [(V, true), (U, true), (U', true), (V', true)] := by
  rw [valleyTop, colWord_placeBoundary _ _ _ _ F.strictMono_all]
  rfl

theorem isCentred_valleyBottom (F : Feet) (V V' : C) : (valleyBottom F V V').IsCentred :=
  isCentred_placeBoundary _ _ _ _

theorem isCentred_valleyTop (F : Feet) (U V U' V' : C) : (valleyTop F U V U' V').IsCentred :=
  isCentred_placeBoundary _ _ _ _

/-- The legs of the coupon of the handle. -/
def valleyLegs : Fin 1 → Bool → List (Fin 4 × Bool) :=
  ![fun top => bif top then [(1, false)] else [(2, false)]]

/-- The graph of the valley. -/
def valleyGraph : RibbonGraphB where
  ribbons := 4
  coupons := 1
  dir _ := true
  annular _ := false
  legs := valleyLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ valleyLegs c top, b ∉ valleyLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U V U' V' : C}

/-- The colours of the valley. -/
def valleyColouring (V V' : C) (h : (U'ᘁ : C) ⟶ U) : valleyGraph.Colouring C where
  ribbon := ![V, U, U', V']
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => h

/-- The sideways coordinates along the ribbons of the valley. -/
def valleyAcross (F : Feet) : Fin 4 → ℝ → ℝ
  | 0 => fun _ => 40 * F.v
  | 1 => fun _ => 40 * F.u
  | 2 => fun s => 40 * F.u + 40 * (F.u' - F.u) * smoothStep (1 / 12) (7 / 12) s
  | 3 => fun _ => 40 * F.v'

/-- The heights along the ribbons of the valley. -/
def valleyHeight : Fin 4 → ℝ → ℝ
  | 0 => quadHeight 0 40 0
  | 1 => quadHeight 25 15 0
  | 2 => quadHeight 20 (-60) 80
  | 3 => quadHeight 0 40 0

/-- Half the width of the coupon of the handle. -/
def valleyWidth (F : Feet) : ℝ :=
  20 * min (F.u - F.v) (F.u' - F.u)

/-- The rectangle of the coupon of the handle. -/
def valleyBox (F : Feet) : Fin 1 → GridBox :=
  fun _ => ⟨40 * F.u - valleyWidth F, 20, 2 * valleyWidth F, 5⟩

/-- The curves and the square of the valley. -/
def valleyCurves (F : Feet) : PlanarCurves valleyGraph :=
  gridCurves valleyGraph (valleyAcross F) valleyHeight (valleyBox F)

theorem valleyWidth_bounds (F : Feet) :
    0 < valleyWidth F ∧ valleyWidth F ≤ 20 * (F.u - F.v) ∧ valleyWidth F ≤ 20 * (F.u' - F.u) := by
  have h1 := min_le_left (F.u - F.v) (F.u' - F.u)
  have h2 := min_le_right (F.u - F.v) (F.u' - F.u)
  have h3 : 0 < min (F.u - F.v) (F.u' - F.u) :=
    lt_min (sub_pos.2 F.lt_u) (sub_pos.2 F.lt_u')
  simp only [valleyWidth]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The line of `U'` in the valley. -/
theorem valley_turn_bounds (F : Feet) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    valleyHeight 2 s ∈ Icc (35 / 4 : ℝ) 40 ∧
      valleyAcross F 2 s ∈ Icc (40 * F.u) (40 * F.u') ∧
      (s = 0 ∨ valleyAcross F 2 s = 40 * F.u' ∨ valleyHeight 2 s < 20) ∧
      (valleyHeight 2 s = 40 → s = 1) := by
  simp only [valleyHeight, valleyAcross, quadHeight, mem_Icc]
  obtain ⟨h0, h1⟩ := hs
  have a := smoothStep_nonneg (1 / 12) (7 / 12) s
  have a' := smoothStep_le_one (1 / 12) (7 / 12) s
  have := F.lt_u'
  refine ⟨⟨by nlinarith [sq_nonneg (8 * s - 3)], by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩, ?_, fun h => ?_⟩
  · rcases h0.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases lt_or_ge s (7 / 12) with h' | h'
    · exact Or.inr (Or.inr (by nlinarith))
    · refine Or.inr (Or.inl ?_)
      rw [smoothStep_of_ge (by norm_num) h']
      ring
  · have h2 : (s - 1) * (4 * s + 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_right (by linarith)]

theorem contDiff_valleyAcross (F : Feet) (r : Fin 4) : ContDiff ℝ ∞ (valleyAcross F r) := by
  fin_cases r <;> first
    | exact contDiff_const
    | exact contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))

theorem contDiff_valleyHeight (r : Fin 4) : ContDiff ℝ ∞ (valleyHeight r) := by
  fin_cases r <;> exact contDiff_quadHeight _ _ _

/-- Only the line of `U'` turns. -/
theorem valley_critical {r : Fin 4} {s : ℝ} (h : deriv (valleyHeight r) s = 0) :
    r = 2 ∧ s = 3 / 8 ∧ valleyHeight r s = 35 / 4 := by
  fin_cases r <;> simp only [valleyHeight, deriv_quadHeight] at h ⊢
  · norm_num at h
  · norm_num at h
  · obtain rfl : s = 3 / 8 := by linarith
    exact ⟨rfl, rfl, by norm_num [quadHeight]⟩
  · norm_num at h

theorem valley_regular (F : Feet) (r : Fin 4) {s : ℝ}
    (h : deriv (valleyHeight r) s = 0) : deriv (valleyAcross F r) s ≠ 0 := by
  obtain ⟨rfl, rfl, -⟩ := valley_critical h
  show deriv (fun s => 40 * F.u + 40 * (F.u' - F.u) * smoothStep (1 / 12) (7 / 12) s) (3 / 8) ≠ 0
  rw [deriv_const_add, deriv_const_mul _ ((contDiff_smoothStep _ _).differentiable (by simp) _)]
  refine mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 F.lt_u'.ne')) ?_
  exact (deriv_smoothStep_pos (by norm_num) (by norm_num)).ne'

/-- The heights of the straight lines. -/
theorem valley_straight (s : ℝ) :
    valleyHeight 0 s = 40 * s ∧ valleyHeight 1 s = 25 + 15 * s ∧ valleyHeight 3 s = 40 * s := by
  simp [valleyHeight, quadHeight]

theorem valley_injective (F : Feet) (r r' : Fin 4) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e1 : valleyAcross F r s = valleyAcross F r' s')
    (e2 : valleyHeight r s = valleyHeight r' s') : r = r' ∧ s = s' := by
  have huv := F.lt_u
  have huu := F.lt_u'
  have huv' := F.lt_v'
  obtain ⟨o1, o2, o3⟩ := valley_straight s
  obtain ⟨o1', o2', o3'⟩ := valley_straight s'
  obtain ⟨⟨-, -⟩, ⟨a3, a4⟩, a5, -⟩ := valley_turn_bounds F hs
  obtain ⟨⟨-, -⟩, ⟨b3, b4⟩, b5, -⟩ := valley_turn_bounds F hs'
  have key : ∀ t t' : ℝ, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → t < t' →
      valleyHeight 2 t = valleyHeight 2 t' → valleyAcross F 2 t < valleyAcross F 2 t' := by
    intro t t' _ _ hlt h
    simp only [valleyHeight, quadHeight] at h
    have hsum : t + t' = 3 / 4 := by
      have : (t - t') * (4 * (t + t') - 3) = 0 := by linarith
      rcases mul_eq_zero.1 this with e | e <;> linarith
    have := smoothStep_lt (a := 1 / 12) (b := 7 / 12) (c := 3 / 8) (s := t) (t := t')
      (by norm_num) (by norm_num) (by linarith) (by linarith)
    simp only [valleyAcross]
    nlinarith
  by_cases h22 : r = 2 ∧ r' = 2
  · obtain ⟨rfl, rfl⟩ := h22
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy s s' with h | h | h
    · exact absurd e1 (key s s' hs hs' h e2).ne
    · exact h
    · exact absurd e1.symm (key s' s hs' hs h e2.symm).ne
  fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e1 e2 ⊢
  all_goals first
    | exact absurd ⟨rfl, rfl⟩ h22
    | exact ⟨trivial, by linarith⟩
    | (exfalso; simp only [valleyAcross] at e1 a3 a4 b3 b4; linarith)
    | (exfalso
       rcases a5 with rfl | h | h
       · simp only [valleyHeight, quadHeight] at e2
         linarith [hs'.1]
       · simp only [valleyAcross] at e1 h
         linarith
       · linarith [hs'.1])
    | (exfalso
       rcases b5 with rfl | h | h
       · simp only [valleyHeight, quadHeight] at e2
         linarith [hs.1]
       · simp only [valleyAcross] at e1 h
         linarith
       · linarith [hs.1])

theorem valley_avoids (F : Feet) (r : Fin 4) (c : Fin 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : valleyAcross F r s ∈
      Icc (valleyBox F c).left ((valleyBox F c).left + (valleyBox F c).width))
    (hw : valleyHeight r s ∈
      Icc (valleyBox F c).bottom ((valleyBox F c).bottom + (valleyBox F c).height)) :
    ∃ e top, (r, e) ∈ valleyLegs c top ∧ s = level e ∧
      valleyHeight r s = (valleyBox F c).base top := by
  obtain ⟨p, p1, p2⟩ := valleyWidth_bounds F
  have := F.lt_v'
  obtain ⟨o1, o2, o3⟩ := valley_straight s
  obtain ⟨-, -, a5, -⟩ := valley_turn_bounds F hs
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨w1, w2⟩ := hw
  simp only [valleyBox] at u1 u2 w1 w2
  fin_cases c
  fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at u1 u2 w1 w2 ⊢
  · exfalso
    simp only [valleyAcross] at u1
    linarith [F.lt_u]
  · refine ⟨false, true, by decide, ?_, ?_⟩ <;>
      simp only [level, valleyBox, GridBox.base, Bool.false_eq_true, if_false, if_true] <;>
      linarith [hs.1]
  · rcases a5 with rfl | h | h
    · exact ⟨false, false, by decide, by simp [level], by
        simp [valleyHeight, quadHeight, valleyBox, GridBox.base, level]⟩
    · exfalso
      rw [h] at u2
      linarith [F.lt_u']
    · linarith
  · exfalso
    simp only [valleyAcross] at u2
    linarith

/-- The ribbons of the valley. -/
theorem valleyFin_cases (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  revert r
  decide

/-- The bases at the two levels are free. -/
theorem valley_isFree_end (r : Fin 4) :
    valleyGraph.IsFree (r, true) ∧ (r = 0 ∨ r = 3 → valleyGraph.IsFree (r, false)) := by
  have key : ∀ r : Fin 4, (∀ c top, (r, true) ∉ valleyLegs c top) ∧
      (r = 0 ∨ r = 3 → ∀ c top, (r, false) ∉ valleyLegs c top) := by decide
  exact ⟨⟨rfl, (key r).1⟩, fun h => ⟨rfl, (key r).2 h⟩⟩

/-- The free bases of the valley. -/
theorem valley_isFree_iff (b : Fin 4 × Bool) :
    valleyGraph.IsFree b ↔ b = (0, false) ∨ b = (3, false) ∨ b = (0, true) ∨ b = (1, true) ∨
      b = (2, true) ∨ b = (3, true) := by
  have key : ∀ b : Fin 4 × Bool, (∀ c top, b ∉ valleyLegs c top) ↔
      b = (0, false) ∨ b = (3, false) ∨ b = (0, true) ∨ b = (1, true) ∨ b = (2, true) ∨
        b = (3, true) := by decide
  exact (and_iff_right rfl).trans (key b)

/-- The place at which a free base stands. -/
theorem valleyAcross_end (F : Feet) (r : Fin 4) :
    valleyAcross F r 1 = 40 * F.all r ∧
      ∀ᶠ s in 𝓝 (1 : ℝ), valleyAcross F r s = 40 * F.all r := by
  have h : ∀ s : ℝ, 7 / 12 ≤ s → valleyAcross F r s = 40 * F.all r := fun s hs => by
    have e := smoothStep_of_ge (show (1 / 12 : ℝ) < 7 / 12 by norm_num) hs
    fin_cases r <;> first
      | rfl
      | (show 40 * F.u + 40 * (F.u' - F.u) * smoothStep (1 / 12) (7 / 12) s = 40 * F.u'
         rw [e]
         ring)
  exact ⟨h 1 (by norm_num),
    (eventually_ge_nhds (show (7 / 12 : ℝ) < 1 by norm_num)).mono fun s hs => h s hs⟩

/-- **The curves and the square of the valley form a diagram.** -/
theorem valleyCurves_isGood (F : Feet) (V V' : C) (h : (U'ᘁ : C) ⟶ U) :
    (valleyCurves F).IsGood (valleyColouring V V' h) (valleyBottom F V V')
      (valleyTop F U V U' V') := by
  obtain ⟨p, p1, p2⟩ := valleyWidth_bounds F
  have hall := F.all_mem
  refine isGood_gridCurves (fun _ => rfl) (contDiff_valleyAcross F) contDiff_valleyHeight
    (fun r s _ => valley_regular F r) (fun r r' s hs s' hs' => valley_injective F r r' hs hs')
    (fun c => ?_) (fun c c' hne => absurd (Subsingleton.elim (α := Fin 1) c c') hne)
    (fun r c s hs => valley_avoids F r c hs) ?_ (fun r s hs => ?_) ?_ ?_
  · have := F.pos
    have := F.lt_one
    have := F.lt_v'
    have := F.lt_u'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [valleyBox] <;> linarith
  · show ∀ (c : Fin 1) (top : Bool), _
    intro c top
    fin_cases c
    have e : valleyAcross F 2 0 = 40 * F.u := by
      simp only [valleyAcross, smoothStep_of_le (show (1 / 12 : ℝ) < 7 / 12 by norm_num)
        (show (0 : ℝ) ≤ 1 / 12 by norm_num), mul_zero, add_zero]
    cases top <;>
      refine ⟨[40 * F.u], List.Pairwise.sortedLT (by simp), ?_, .cons ⟨?_, ?_, ?_⟩ .nil⟩
    all_goals first
      | exact e
      | rfl
      | norm_num [valleyBox, valleyHeight, GridBox.base, level, outward, deriv_quadHeight,
          quadHeight, p]
    all_goals linarith
  · refine ⟨?_, ?_⟩
    · show valleyAcross F r s ∈ _
      obtain ⟨-, ⟨a3, a4⟩, -, -⟩ := valley_turn_bounds F hs
      have := hall 0; have := hall 1; have := hall 2; have := hall 3
      fin_cases r <;> simp [valleyAcross, Feet.all] at * <;> constructor <;> linarith
    · show valleyHeight r s ∈ _ ∨ _
      obtain ⟨o1, o2, o3⟩ := valley_straight s
      obtain ⟨⟨a1, a2⟩, -, -, a6⟩ := valley_turn_bounds F hs
      obtain ⟨h0, h1⟩ := hs
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact Or.inr ⟨true, (valley_isFree_end r).1, rfl⟩
      by_cases hw : valleyHeight r s ∈ Ioo (0 : ℝ) 40
      · exact Or.inl hw
      refine Or.inr ⟨false, ?_⟩
      rcases valleyFin_cases r with rfl | rfl | rfl | rfl
      · exact ⟨(valley_isFree_iff _).2 (Or.inl rfl), le_antisymm
          (le_of_not_gt fun h => hw ⟨by simp [level] at h; linarith, by linarith⟩)
          (by simpa [level] using h0)⟩
      · exact absurd ⟨by linarith, by linarith⟩ hw
      · exact absurd ⟨by linarith, lt_of_le_of_ne a2 fun h => h1.ne (a6 h)⟩ hw
      · exact ⟨(valley_isFree_iff _).2 (Or.inr (Or.inl rfl)), le_antisymm
          (le_of_not_gt fun h => hw ⟨by simp [level] at h; linarith, by linarith⟩)
          (by simpa [level] using h0)⟩
  · intro b hb
    rcases (valley_isFree_iff b).1 hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨false, _, ⟨(0 : Fin 2), rfl⟩, rfl, rfl, rfl, by
        norm_num [valleyHeight, quadHeight, level], Filter.Eventually.of_forall fun _ => rfl⟩
    · exact ⟨false, _, ⟨(1 : Fin 2), rfl⟩, rfl, rfl, rfl, by
        norm_num [valleyHeight, quadHeight, level], Filter.Eventually.of_forall fun _ => rfl⟩
    all_goals
      refine ⟨true, _, ⟨?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
      rotate_left
      · rfl
      · rfl
      · exact (valleyAcross_end F _).1
      · norm_num [valleyHeight, quadHeight, level]
      · exact mem_nhdsWithin_of_mem_nhds (valleyAcross_end F _).2
  · intro top a ha
    cases top
    · obtain ⟨i, rfl⟩ := ha
      refine ⟨((![0, 3] : Fin 2 → Fin 4) i, false), (valley_isFree_end _).2 ?_, ?_, ?_⟩ <;>
        fin_cases i <;> norm_num [valleyAcross, valleyHeight, quadHeight, Feet.outer, level]
    · obtain ⟨i, rfl⟩ := ha
      refine ⟨(i, true), (valley_isFree_end i).1, (valleyAcross_end F i).1, ?_⟩
      fin_cases i <;> norm_num [valleyHeight, quadHeight, level]

variable (V V') in
/-- **The valley below two fields.** -/
def valleyDrawing (F : Feet) (h : (U'ᘁ : C) ⟶ U) :
    Diagram (valleyBottom F V V') (valleyTop F U V U' V') :=
  ((valleyCurves_isGood F V V' h).exists_diagram (isCentred_valleyBottom F V V')
    (isCentred_valleyTop F U V U' V')).choose.ofShape _
      ((valleyCurves_isGood F V V' h).exists_diagram (isCentred_valleyBottom F V V')
        (isCentred_valleyTop F U V U' V')).choose_spec

/-- The valley is drawn on the grid. -/
theorem valleyDrawing_isGridDrawing (F : Feet) (h : (U'ᘁ : C) ⟶ U) :
    (valleyDrawing V V' F h).IsGridDrawing (valleyAcross F) valleyHeight (valleyBox F) where
  isFlat := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  strand_eq _ _ := rfl
  contDiff_height := contDiff_valleyHeight
  plaque_eq c _ := Prod.ext rfl (square_gridCurves c _)
  box_pos _ := ⟨mul_pos two_pos (valleyWidth_bounds F).1, by norm_num [valleyBox]⟩

end DefectTQFT.FRS

end
