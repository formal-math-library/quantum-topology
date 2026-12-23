/-
The closed loop of one arc ball in the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.GridPieces

/-!
# The loop of an arc ball

A coupon at the bottom has two ribbons leaving it upwards.  The left one ends at a second coupon;
the right one has one maximum and comes down into the second coupon from above.

## Main definitions

* `DefectTQFT.FRS.ballLoopGraph`, `DefectTQFT.FRS.ballLoopColouring`.
* `DefectTQFT.FRS.IsLoopTurn`: admissible sideways coordinates of the turning ribbon.
* `DefectTQFT.FRS.ballLoopDrawing`: the drawing on the grid.

## Main results

* `DefectTQFT.FRS.ballLoopCurves_isGood`: the curves form a diagram.
* `DefectTQFT.FRS.ballLoopDrawing_isGridDrawing`: it is drawn on the grid.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace DefectTQFT.FRS

/-- The legs of the bottom coupon and of the coupon on the left ribbon. -/
def ballLoopLegs : Fin 2 → Bool → List (Fin 2 × Bool) :=
  ![fun top => bif top then [(0, false), (1, false)] else [],
    fun top => bif top then [(1, true)] else [(0, true)]]

/-- The graph of the loop. -/
def ballLoopGraph : RibbonGraphB where
  ribbons := 2
  coupons := 2
  dir _ := true
  annular _ := false
  legs := ballLoopLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ ballLoopLegs c top, b ∉ ballLoopLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

/-- The sideways coordinates along the two ribbons, in fortieths, `f` along the turning one. -/
def ballLoopAcross (f : ℝ → ℝ) : Fin 2 → ℝ → ℝ
  | 0 => fun _ => 14
  | 1 => f

/-- A sideways coordinate along the turning ribbon which keeps clear of the upper rectangle and
separates the two sides of the turn. -/
structure IsLoopTurn (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  start : f 0 = 22
  finish : f 1 = 14
  mem : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ Icc (14 : ℝ) 22
  clear : ∀ s ∈ Icc (0 : ℝ) (1 / 3), 17 < f s
  turn : deriv f (2 / 3) < 0
  straddle : ∀ s s' : ℝ, s < 2 / 3 → 2 / 3 < s' → f s' < f s

/-- The turn straight outside an interval. -/
def ballLoopTurn (s : ℝ) : ℝ :=
  22 - 8 * smoothStep (1 / 2) (5 / 6) s

theorem ballLoopTurn_isLoopTurn : IsLoopTurn ballLoopTurn where
  smooth := contDiff_const.sub (contDiff_const.mul (contDiff_smoothStep _ _))
  start := by norm_num [ballLoopTurn, smoothStep_of_le]
  finish := by norm_num [ballLoopTurn, smoothStep_of_ge]
  mem s _ := by
    constructor <;> simp only [ballLoopTurn] <;>
      linarith [smoothStep_nonneg (1 / 2) (5 / 6) s, smoothStep_le_one (1 / 2) (5 / 6) s]
  clear s hs := by
    simp only [ballLoopTurn]
    rw [smoothStep_of_le (by norm_num) (by linarith [hs.2])]
    norm_num
  turn := by
    rw [show ballLoopTurn = fun s => 22 - 8 * smoothStep (1 / 2) (5 / 6) s from rfl,
      deriv_const_sub, deriv_const_mul _ ((contDiff_smoothStep _ _).differentiable (by simp) _)]
    linarith [deriv_smoothStep_pos (a := 1 / 2) (b := 5 / 6) (t := 2 / 3) (by norm_num)
      (by norm_num)]
  straddle s s' h h' := by
    simp only [ballLoopTurn]
    linarith [smoothStep_lt (a := 1 / 2) (b := 5 / 6) (c := 2 / 3) (s := s) (t := s')
      (by norm_num) (by norm_num) h h'.le]

/-- The heights along the two ribbons, in fortieths. -/
def ballLoopHeight : Fin 2 → ℝ → ℝ
  | 0 => quadHeight 5 9 0
  | 1 => quadHeight 5 52 (-39)

/-- The rectangles of the two coupons. -/
def ballLoopBox : Fin 2 → GridBox
  | 0 => ⟨8, 2, 20, 3⟩
  | 1 => ⟨11, 14, 6, 4⟩

theorem contDiff_ballLoopAcross {f : ℝ → ℝ} (hf : IsLoopTurn f) (r : Fin 2) :
    ContDiff ℝ ∞ (ballLoopAcross f r) := by
  fin_cases r
  exacts [contDiff_const, hf.smooth]

theorem contDiff_ballLoopHeight (r : Fin 2) : ContDiff ℝ ∞ (ballLoopHeight r) := by
  fin_cases r <;> exact contDiff_quadHeight _ _ _

/-- The turn is the only horizontal point. -/
theorem ballLoop_critical {r : Fin 2} {s : ℝ} (h : deriv (ballLoopHeight r) s = 0) :
    r = 1 ∧ s = 2 / 3 ∧ ballLoopHeight r s = 67 / 3 := by
  fin_cases r <;> simp only [ballLoopHeight, deriv_quadHeight] at h ⊢
  · norm_num at h
  · obtain rfl : s = 2 / 3 := by linarith
    exact ⟨rfl, rfl, by norm_num [quadHeight]⟩

/-- Where the two ribbons run. -/
theorem ballLoop_bounds {f : ℝ → ℝ} (hf : IsLoopTurn f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (ballLoopAcross f 0 s = 14 ∧ ballLoopHeight 0 s = 5 + 9 * s) ∧
      ballLoopAcross f 1 s ∈ Icc (14 : ℝ) 22 ∧ ballLoopHeight 1 s ∈ Icc (5 : ℝ) (67 / 3) ∧
      (ballLoopHeight 1 s = 5 → s = 0) ∧
      (ballLoopHeight 1 s ≤ 18 → 17 < ballLoopAcross f 1 s ∨ s = 1) := by
  simp only [ballLoopHeight, ballLoopAcross, quadHeight, mem_Icc]
  refine ⟨⟨trivial, by ring⟩, hf.mem s hs,
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [sq_nonneg (3 * s - 2)]⟩, fun h => ?_, fun h => ?_⟩
  · have : s * (52 - 39 * s) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [hs.2])
  · rcases le_or_gt s (1 / 3) with h' | h'
    · exact Or.inl (hf.clear s ⟨hs.1, h'⟩)
    · exact Or.inr (by nlinarith [hs.2])

theorem ballLoop_injective {f : ℝ → ℝ} (hf : IsLoopTurn f) (r r' : Fin 2) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e1 : ballLoopAcross f r s = ballLoopAcross f r' s')
    (e2 : ballLoopHeight r s = ballLoopHeight r' s') : r = r' ∧ s = s' := by
  obtain ⟨⟨a0, a1⟩, -, -, -, a5⟩ := ballLoop_bounds hf hs
  obtain ⟨⟨b0, b1⟩, -, -, -, b5⟩ := ballLoop_bounds hf hs'
  fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one] at e1 e2 ⊢
  · exact ⟨trivial, by linarith⟩
  · rcases b5 (by linarith [hs.2]) with h | rfl
    · linarith
    · simp [ballLoopHeight, quadHeight] at e2
      linarith [hs.2]
  · rcases a5 (by linarith [hs'.2]) with h | rfl
    · linarith
    · simp [ballLoopHeight, quadHeight] at e2
      linarith [hs'.2]
  · refine ⟨trivial, ?_⟩
    simp only [ballLoopAcross, ballLoopHeight, quadHeight] at e1 e2
    rcases lt_trichotomy s s' with h | h | h
    · have : s + s' = 4 / 3 := by nlinarith
      linarith [hf.straddle s s' (by linarith) (by linarith)]
    · exact h
    · have : s + s' = 4 / 3 := by nlinarith
      linarith [hf.straddle s' s (by linarith) (by linarith)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : C}

/-- The empty row. -/
abbrev ballLoopRow : Boundary C :=
  RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))

/-- The colours of the loop. -/
def ballLoopColouring (a : 𝟙_ C ⟶ X ⊗ Y) (e : X ⟶ (Yᘁ : C)) :
    ballLoopGraph.Colouring C where
  ribbon := ![X, Y]
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => a
    | 1, _ => e

/-- The curves and rectangles of the loop. -/
def ballLoopCurves (f : ℝ → ℝ) : PlanarCurves ballLoopGraph :=
  gridCurves ballLoopGraph (ballLoopAcross f) ballLoopHeight ballLoopBox

/-- Every base of the loop is a leg. -/
theorem not_isFree_ballLoop (b : Fin 2 × Bool) : ¬ ballLoopGraph.IsFree b := by
  rintro ⟨-, h⟩
  have key : ∀ b : Fin 2 × Bool, ∃ c top, b ∈ ballLoopLegs c top := by decide
  obtain ⟨c, top, hb⟩ := key b
  exact h c top hb

/-- **The curves form a diagram.** -/
theorem ballLoopCurves_isGood {f : ℝ → ℝ} (hf : IsLoopTurn f) (a : 𝟙_ C ⟶ X ⊗ Y)
    (e : X ⟶ (Yᘁ : C)) :
    (ballLoopCurves f).IsGood (ballLoopColouring a e) ballLoopRow ballLoopRow := by
  refine isGood_gridCurves (fun _ => rfl) (contDiff_ballLoopAcross hf) contDiff_ballLoopHeight
    (fun r s _ h => ?_) (fun r r' s hs s' hs' => ballLoop_injective hf r r' hs hs') ?_ ?_
    ?_ ?_ (fun r s hs => ?_) (fun b hb => (not_isFree_ballLoop b hb).elim)
    (fun top p hp => False.elim (by cases top <;> exact hp))
  · obtain ⟨rfl, rfl, -⟩ := ballLoop_critical h
    exact hf.turn.ne
  · show ∀ c : Fin 2, _
    intro c
    fin_cases c <;> norm_num [ballLoopBox]
  · show ∀ c c' : Fin 2, _
    intro c c' hne
    fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hne | norm_num [ballLoopBox]
  · show ∀ (r : Fin 2) (c : Fin 2), _
    intro r c s hs hu hw
    obtain ⟨⟨b0, b1⟩, -, b3, b4, b5⟩ := ballLoop_bounds hf hs
    simp only [mem_Icc] at b3 hu hw hs
    fin_cases r <;> fin_cases c <;> simp only [Fin.mk_zero, Fin.mk_one, ballLoopBox] at hu hw ⊢
    · obtain rfl : s = 0 := by linarith
      exact ⟨false, true, by decide, by simp [level],
        by norm_num [GridBox.base, level, ballLoopHeight, quadHeight, ballLoopBox]⟩
    · obtain rfl : s = 1 := by linarith
      exact ⟨true, false, by decide, by simp [level],
        by norm_num [GridBox.base, level, ballLoopHeight, quadHeight, ballLoopBox]⟩
    · obtain rfl : s = 0 := b4 (by linarith)
      exact ⟨false, true, by decide, by simp [level],
        by norm_num [GridBox.base, level, ballLoopHeight, quadHeight, ballLoopBox]⟩
    · obtain rfl : s = 1 := (b5 (by linarith)).resolve_left (by linarith)
      exact ⟨true, true, by decide, by simp [level],
        by norm_num [GridBox.base, level, ballLoopHeight, quadHeight, ballLoopBox]⟩
  · show ∀ (c : Fin 2) (top : Bool), _
    intro c top
    have e1 : ballLoopAcross f 1 0 = 22 ∧ ballLoopAcross f 1 1 = 14 := ⟨hf.start, hf.finish⟩
    fin_cases c <;> cases top
    · exact ⟨[], List.Pairwise.sortedLT (by simp), by simp, .nil⟩
    · refine ⟨[14, 22], List.Pairwise.sortedLT (by norm_num), by norm_num [ballLoopBox],
        .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil)⟩ <;>
        norm_num [ballLoopBox, GridBox.base, level, outward, ballLoopHeight, deriv_quadHeight,
          e1.1] <;>
        norm_num [quadHeight, ballLoopAcross]
    · refine ⟨[14], List.Pairwise.sortedLT (by simp), by norm_num [ballLoopBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [ballLoopBox, GridBox.base, level, outward, ballLoopHeight, deriv_quadHeight] <;>
        norm_num [quadHeight, ballLoopAcross]
    · refine ⟨[14], List.Pairwise.sortedLT (by simp), by norm_num [ballLoopBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [ballLoopBox, GridBox.base, level, outward, ballLoopHeight, deriv_quadHeight,
          quadHeight, e1.2]
  · obtain ⟨⟨b0, b1⟩, b2, b3, -, -⟩ := ballLoop_bounds hf hs
    simp only [mem_Icc] at b2 b3 hs
    have key : ∀ r : Fin 2, (14 ≤ ballLoopAcross f r s ∧ ballLoopAcross f r s ≤ 22) ∧
        (5 ≤ ballLoopHeight r s ∧ ballLoopHeight r s ≤ 67 / 3) := by
      refine Fin.forall_fin_two.2 ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, b2, b3⟩ <;> linarith
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := key r
    exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩

/-- **The loop on the grid.** -/
def ballLoopDrawing {f : ℝ → ℝ} (hf : IsLoopTurn f) (a : 𝟙_ C ⟶ X ⊗ Y) (e : X ⟶ (Yᘁ : C)) :
    Diagram (ballLoopRow (C := C)) ballLoopRow :=
  ((ballLoopCurves_isGood hf a e).exists_diagram (RibbonDiagramB.isCentred_boundary _)
    (RibbonDiagramB.isCentred_boundary _)).choose.ofShape _
      ((ballLoopCurves_isGood hf a e).exists_diagram (RibbonDiagramB.isCentred_boundary _)
        (RibbonDiagramB.isCentred_boundary _)).choose_spec

/-- The loop is drawn on the grid. -/
theorem ballLoopDrawing_isGridDrawing {f : ℝ → ℝ} (hf : IsLoopTurn f) (a : 𝟙_ C ⟶ X ⊗ Y)
    (e : X ⟶ (Yᘁ : C)) :
    (ballLoopDrawing hf a e).IsGridDrawing (ballLoopAcross f) ballLoopHeight ballLoopBox where
  isFlat := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  strand_eq _ _ := rfl
  contDiff_height := contDiff_ballLoopHeight
  plaque_eq c _ := Prod.ext rfl (square_gridCurves c _)
  box_pos := by
    show ∀ c : Fin 2, _
    intro c
    fin_cases c <;> norm_num [ballLoopBox]

end DefectTQFT.FRS

end
