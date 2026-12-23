/-
The picture of a handle at a cut along an interval, drawn in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Curves
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Ends

/-!
# The handle in the column

When the two insertions of a cut along an interval are glued, the column shows two coupons of
fields on the side of the line of `N`, the coupon of the handle between them, and the two lines of
the boundary turning back through the fields. All coupons are upright.

## Main definitions

* `DefectTQFT.FRS.handleGraph`, `DefectTQFT.FRS.handleColouring`, `DefectTQFT.FRS.handleCurves`.
* `DefectTQFT.FRS.handleDrawing`: the diagram.

## Main results

* `DefectTQFT.FRS.handleCurves_isGood`: the curves form a diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.FRS

/-- The legs of the three coupons: the lower field, the coupon of the handle, the upper field. -/
def handleLegs : Fin 3 → Bool → List (Fin 6 × Bool) :=
  ![fun top => bif top then [(2, false)] else [(0, true), (1, true)],
    fun top => bif top then [(3, false)] else [(1, false)],
    fun top => bif top then [(5, false)] else [(4, true), (3, true)]]

/-- The graph of the handle in the column. -/
def handleGraph : RibbonGraphB where
  ribbons := 6
  coupons := 3
  dir _ := true
  annular _ := false
  legs := handleLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ handleLegs c top, b ∉ handleLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N U U' : C}

/-- The colours of the handle: the two fields and the coupon between the arcs. -/
def handleColouring (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N) :
    handleGraph.Colouring C where
  ribbon := ![N, U', M, U, M, N]
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => f'
    | 1, _ => h
    | 2, _ => f

/-- The sideways coordinates along the ribbons of the handle. -/
def handleAcross : Fin 6 → ℝ → ℝ
  | 0 => fun _ => 30
  | 1 => fun s => 20 + 16 * smoothStep (1 / 30) (1 / 16) s
      - 4 * smoothStep (20 / 29 - 1 / 10) (20 / 29 + 1 / 10) s
  | 2 => fun s => 30 - 20 * smoothStep (4 / 13 - 1 / 5) (4 / 13 + 1 / 5) s
  | 3 => fun s => 20 + 12 * smoothStep (1 / 6) (2 / 5) s
  | 4 => fun s => 10 + 20 * smoothStep (1 / 2) (7 / 8) s
  | 5 => fun _ => 30

/-- The heights along the ribbons of the handle. -/
def handleHeight : Fin 6 → ℝ → ℝ
  | 0 => quadHeight 0 8 0
  | 1 => quadHeight 19 (-40) 29
  | 2 => quadHeight 10 16 (-26)
  | 3 => quadHeight 21 7 0
  | 4 => quadHeight 40 (-44) 32
  | 5 => quadHeight 30 10 0

/-- The rectangles of the coupons of the handle. -/
def handleBox : Fin 3 → GridBox
  | 0 => ⟨28, 8, 6, 2⟩
  | 1 => ⟨18, 19, 4, 2⟩
  | 2 => ⟨28, 28, 6, 2⟩

/-- The curves and squares of the handle. -/
def handleCurves : PlanarCurves handleGraph :=
  gridCurves handleGraph handleAcross handleHeight handleBox

/-- The step of the lower arc at its turn. -/
theorem handle_lower_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    handleHeight 1 s ∈ Icc (5 : ℝ) 19 ∧ handleAcross 1 s ∈ Icc (20 : ℝ) 36 ∧
      (32 ≤ handleAcross 1 s ∨ 33 / 2 ≤ handleHeight 1 s) ∧
      (34 < handleAcross 1 s ∨ 33 / 2 ≤ handleHeight 1 s ∨ handleHeight 1 s < 8 ∨ s = 1) ∧
      (handleHeight 1 s = 19 → s = 0) := by
  simp only [handleHeight, handleAcross, quadHeight, mem_Icc]
  have a := smoothStep_nonneg (1 / 30) (1 / 16) s
  have a' := smoothStep_le_one (1 / 30) (1 / 16) s
  have b := smoothStep_nonneg (20 / 29 - 1 / 10) (20 / 29 + 1 / 10) s
  have b' := smoothStep_le_one (20 / 29 - 1 / 10) (20 / 29 + 1 / 10) s
  refine ⟨⟨by nlinarith [sq_nonneg (29 * s - 20)], by nlinarith [hs.1, hs.2]⟩,
    ?_, ?_, ?_, fun h => ?_⟩
  · rcases le_total s (1 / 16) with h | h
    · rw [smoothStep_of_le (a := 20 / 29 - 1 / 10) (by norm_num) (by linarith)]
      constructor <;> linarith
    · rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) h]
      constructor <;> linarith
  · rcases le_total s (1 / 16) with h | h
    · right
      nlinarith [hs.1]
    · left
      rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) h]
      linarith
  · rcases le_total s (1 / 16) with h | h
    · exact Or.inr (Or.inl (by nlinarith [hs.1]))
    rcases le_total s (20 / 29 - 1 / 10) with h' | h'
    · left
      rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) h,
        smoothStep_of_le (a := 20 / 29 - 1 / 10) (by norm_num) h']
      norm_num
    rcases hs.2.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inr (Or.inl (by nlinarith)))
  · have : s * (29 * s - 40) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [hs.2])

/-- The bottom line, from the lower field to the bottom. -/
theorem handle_bottom_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    handleHeight 2 s ∈ Icc (0 : ℝ) (25 / 2) ∧ handleAcross 2 s ∈ Icc (10 : ℝ) 30 ∧
      (handleAcross 2 s = 10 ∨ 10 < handleHeight 2 s ∨ (s = 0 ∧ handleHeight 2 s = 10)) ∧
      (handleHeight 2 s = 0 → s = 1) := by
  simp only [handleHeight, handleAcross, quadHeight, mem_Icc]
  have a := smoothStep_nonneg (4 / 13 - 1 / 5) (4 / 13 + 1 / 5) s
  have a' := smoothStep_le_one (4 / 13 - 1 / 5) (4 / 13 + 1 / 5) s
  refine ⟨⟨by nlinarith [hs.1, hs.2], by nlinarith [sq_nonneg (13 * s - 4)]⟩,
    ⟨by linarith, by linarith⟩, ?_, fun h => ?_⟩
  · rcases le_total (4 / 13 + 1 / 5) s with h | h
    · left
      rw [smoothStep_of_ge (by norm_num) h]
      norm_num
    rcases hs.1.eq_or_lt with h0 | h0
    · subst h0
      exact Or.inr (Or.inr ⟨rfl, by norm_num⟩)
    · exact Or.inr (Or.inl (by nlinarith))
  · have : (1 - s) * (26 * s + 10) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith [hs.1])]

/-- The upper arc. -/
theorem handle_upper_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    handleHeight 3 s ∈ Icc (21 : ℝ) 28 ∧ handleAcross 3 s ∈ Icc (20 : ℝ) 32 ∧
      (handleAcross 3 s = 32 ∨ handleHeight 3 s ≤ 119 / 5) ∧
      (handleHeight 3 s = 21 → s = 0) ∧ (handleHeight 3 s = 28 → s = 1) := by
  simp only [handleHeight, handleAcross, quadHeight, mem_Icc]
  have a := smoothStep_nonneg (1 / 6) (2 / 5) s
  have a' := smoothStep_le_one (1 / 6) (2 / 5) s
  refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith, by linarith⟩, ?_,
    fun h => by linarith, fun h => by linarith⟩
  rcases le_total (2 / 5) s with h | h
  · left
    rw [smoothStep_of_ge (by norm_num) h]
    norm_num
  · right
    linarith

/-- The top line, from the top to the upper field. -/
theorem handle_top_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    handleHeight 4 s ∈ Icc (99 / 4 : ℝ) 40 ∧ handleAcross 4 s ∈ Icc (10 : ℝ) 30 ∧
      (handleAcross 4 s = 10 ∨ handleHeight 4 s < 28 ∨ (s = 1 ∧ handleHeight 4 s = 28)) ∧
      (handleHeight 4 s = 40 → s = 0) := by
  simp only [handleHeight, handleAcross, quadHeight, mem_Icc]
  have a := smoothStep_nonneg (1 / 2) (7 / 8) s
  have a' := smoothStep_le_one (1 / 2) (7 / 8) s
  refine ⟨⟨by nlinarith [sq_nonneg (16 * s - 11)], by nlinarith [hs.1, hs.2]⟩,
    ⟨by linarith, by linarith⟩, ?_, fun h => ?_⟩
  · rcases le_total s (1 / 2) with h | h
    · left
      rw [smoothStep_of_le (by norm_num) h]
      norm_num
    rcases hs.2.eq_or_lt with h1 | h1
    · subst h1
      exact Or.inr (Or.inr ⟨rfl, by norm_num⟩)
    · exact Or.inr (Or.inl (by nlinarith))
  · have : s * (32 * s - 44) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [hs.2])

theorem contDiff_handleAcross (r : Fin 6) : ContDiff ℝ ∞ (handleAcross r) := by
  have h := fun a b : ℝ => contDiff_smoothStep a b
  fin_cases r
  · exact contDiff_const
  · exact (contDiff_const.add (contDiff_const.mul (h _ _))).sub (contDiff_const.mul (h _ _))
  · exact contDiff_const.sub (contDiff_const.mul (h _ _))
  · exact contDiff_const.add (contDiff_const.mul (h _ _))
  · exact contDiff_const.add (contDiff_const.mul (h _ _))
  · exact contDiff_const

theorem contDiff_handleHeight (r : Fin 6) : ContDiff ℝ ∞ (handleHeight r) := by
  fin_cases r <;> exact contDiff_quadHeight _ _ _

theorem handle_regular (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : deriv (handleHeight r) s = 0) : deriv (handleAcross r) s ≠ 0 := by
  have hd : ∀ {a b : ℝ}, DifferentiableAt ℝ (smoothStep a b) s := fun {a b} =>
    (contDiff_smoothStep a b).differentiable (by simp) s
  fin_cases r <;>
    simp only [handleHeight, handleAcross, deriv_quadHeight] at h ⊢
  · norm_num at h
  · have h' : s = 20 / 29 := by linarith
    subst h'
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_add, deriv_const_mul _ hd,
      deriv_const_mul _ hd, deriv_smoothStep_of_gt (by norm_num) (by norm_num)]
    linarith [deriv_smoothStep_pos (a := 20 / 29 - 1 / 10) (b := 20 / 29 + 1 / 10)
      (t := 20 / 29) (by norm_num) (by norm_num)]
  · have h' : s = 4 / 13 := by linarith
    subst h'
    rw [deriv_const_sub, deriv_const_mul _ hd]
    linarith [deriv_smoothStep_pos (a := 4 / 13 - 1 / 5) (b := 4 / 13 + 1 / 5)
      (t := 4 / 13) (by norm_num) (by norm_num)]
  · norm_num at h
  · have h' : s = 11 / 16 := by linarith
    subst h'
    rw [deriv_const_add, deriv_const_mul _ hd]
    linarith [deriv_smoothStep_pos (a := 1 / 2) (b := 7 / 8)
      (t := 11 / 16) (by norm_num) (by norm_num)]
  · norm_num at h

theorem handle_injOn (r : Fin 6) :
    InjOn (fun s => (handleAcross r s, handleHeight r s)) (Icc (0 : ℝ) 1) := by
  intro s hs s' hs' e
  by_contra hne
  wlog hlt : s < s' generalizing s s'
  · exact this hs' hs e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  fin_cases r <;>
    simp only [handleHeight, handleAcross, quadHeight] at e1 e2
  · linarith
  · have h : s + s' = 40 / 29 := by nlinarith
    rw [smoothStep_of_ge (a := 1 / 30) (by norm_num) (by linarith [hs'.2]),
      smoothStep_of_ge (a := 1 / 30) (by norm_num) (by linarith [hs'.2])] at e1
    linarith [smoothStep_lt (a := 20 / 29 - 1 / 10) (b := 20 / 29 + 1 / 10) (c := 20 / 29)
      (s := s) (t := s') (by norm_num) (by norm_num) (by linarith) (by linarith)]
  · have h : s + s' = 8 / 13 := by nlinarith
    linarith [smoothStep_lt (a := 4 / 13 - 1 / 5) (b := 4 / 13 + 1 / 5) (c := 4 / 13)
      (s := s) (t := s') (by norm_num) (by norm_num) (by linarith) (by linarith)]
  · linarith
  · have h : s + s' = 11 / 8 := by nlinarith
    linarith [smoothStep_lt (a := 1 / 2) (b := 7 / 8) (c := 11 / 16)
      (s := s) (t := s') (by norm_num) (by norm_num) (by linarith) (by linarith)]
  · linarith

theorem handle_injective (r r' : Fin 6) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e1 : handleAcross r s = handleAcross r' s')
    (e2 : handleHeight r s = handleHeight r' s') : r = r' ∧ s = s' := by
  suffices h : r = r' from ⟨h, handle_injOn r hs hs' (by subst h; exact Prod.ext e1 e2)⟩
  have a := handle_lower_bounds hs
  have a' := handle_lower_bounds hs'
  have b := handle_bottom_bounds hs
  have b' := handle_bottom_bounds hs'
  have c := handle_upper_bounds hs
  have c' := handle_upper_bounds hs'
  have d := handle_top_bounds hs
  have d' := handle_top_bounds hs'
  have o : ∀ t ∈ Icc (0 : ℝ) 1, handleAcross 0 t = 30 ∧ handleHeight 0 t ≤ 8 ∧
      handleAcross 5 t = 30 ∧ 30 ≤ handleHeight 5 t := fun t ht =>
    ⟨rfl, by simp [handleHeight, quadHeight]; linarith [ht.2], rfl,
      by simp [handleHeight, quadHeight]; linarith [ht.1]⟩
  obtain ⟨o1, o2, o3, o4⟩ := o s hs
  obtain ⟨o1', o2', o3', o4'⟩ := o s' hs'
  simp only [mem_Icc] at a a' b b' c c' d d'
  fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e1 e2 ⊢
  all_goals exfalso
  -- two different ribbons lie apart
  all_goals grind

theorem handle_mem (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    handleAcross r s ∈ Ioo (0 : ℝ) 40 ∧
      (handleHeight r s ∈ Ioo (0 : ℝ) 40 ∨ (r = 0 ∧ s = 0) ∨ (r = 2 ∧ s = 1) ∨ (r = 4 ∧ s = 0) ∨
        (r = 5 ∧ s = 1)) := by
  have a := handle_lower_bounds hs
  have b := handle_bottom_bounds hs
  have c := handle_upper_bounds hs
  have d := handle_top_bounds hs
  have o : handleAcross 0 s = 30 ∧ handleHeight 0 s = 8 * s ∧
      handleAcross 5 s = 30 ∧ handleHeight 5 s = 30 + 10 * s :=
    ⟨rfl, by simp [handleHeight, quadHeight], rfl, by simp [handleHeight, quadHeight]⟩
  simp only [mem_Icc] at a b c d hs
  fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, mem_Ioo] <;>
    constructor <;> grind

theorem handle_avoids (r : Fin 6) (c : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : handleAcross r s ∈ Icc (handleBox c).left ((handleBox c).left + (handleBox c).width))
    (hw : handleHeight r s ∈
      Icc (handleBox c).bottom ((handleBox c).bottom + (handleBox c).height)) :
    ∃ e top, (r, e) ∈ handleLegs c top ∧ s = level e ∧
      handleHeight r s = (handleBox c).base top := by
  have a := handle_lower_bounds hs
  have b := handle_bottom_bounds hs
  have c' := handle_upper_bounds hs
  have d := handle_top_bounds hs
  have o : handleAcross 0 s = 30 ∧ handleHeight 0 s = 8 * s ∧
      handleAcross 5 s = 30 ∧ handleHeight 5 s = 30 + 10 * s :=
    ⟨rfl, by simp [handleHeight, quadHeight], rfl, by simp [handleHeight, quadHeight]⟩
  simp only [mem_Icc, handleBox, GridBox.base] at a b c' d hs hu hw ⊢
  have e0 : handleHeight 1 0 = 19 ∧ handleHeight 3 0 = 21 ∧ handleHeight 3 1 = 28 ∧
      handleHeight 1 1 = 8 ∧ handleHeight 2 0 = 10 ∧ handleHeight 4 1 = 28 := by
    norm_num [handleHeight, quadHeight]
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hu hw ⊢
  all_goals first
    | grind
    | (refine ⟨true, false, by decide, ?_, ?_⟩ <;> simp only [level, if_true, if_false,
        Bool.false_eq_true] <;> grind)
    | (refine ⟨false, true, by decide, ?_, ?_⟩ <;> simp only [level, if_true, if_false,
        Bool.false_eq_true] <;> grind)
    | (refine ⟨false, false, by decide, ?_, ?_⟩ <;> simp only [level, if_true, if_false,
        Bool.false_eq_true] <;> grind)

/-- The free bases of the handle are the outer ends of the two lines. -/
theorem handle_isFree_iff (b : Fin 6 × Bool) :
    handleGraph.IsFree b ↔
      b = (0, false) ∨ b = (2, true) ∨ b = (4, false) ∨ b = (5, true) := by
  have key : ∀ b : Fin 6 × Bool, (∀ c top, b ∉ handleLegs c top) ↔
      b = (0, false) ∨ b = (2, true) ∨ b = (4, false) ∨ b = (5, true) := by decide
  exact (and_iff_right rfl).trans (key b)

variable (M N U U') in
/-- The ends of the free bases of the handle, as points of its boundary. -/
theorem handle_free (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N) (b : Fin 6 × Bool)
    (hb : handleGraph.IsFree b) :
    ∃ top, ∃ a ∈ (if top then stripEnds M N else stripEnds M N).pts,
      (handleColouring f' h f).ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = handleGraph.upward b top ∧
        handleAcross b.1 (level b.2) = 40 * a.1.2 ∧
          handleHeight b.1 (level b.2) = 40 * level top ∧
            ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), handleAcross b.1 s = 40 * a.1.2 := by
  rcases (handle_isFree_iff b).1 hb with rfl | rfl | rfl | rfl
  · refine ⟨false, ((1 / 2, 3 / 4), (1, 0), N, true), mem_stripEnds_iff.2 (Or.inr rfl), rfl, rfl,
      ?_, ?_, Filter.Eventually.of_forall fun s => ?_⟩ <;>
      norm_num [handleAcross, handleHeight, quadHeight, level]
  · have key : ∀ s : ℝ, 4 / 13 + 1 / 5 ≤ s → handleAcross 2 s = 10 := fun s h => by
      simp only [handleAcross, smoothStep_of_ge (a := 4 / 13 - 1 / 5)
        (by norm_num) h]
      norm_num
    refine ⟨false, ((1 / 2, 1 / 4), (1, 0), M, false), mem_stripEnds_iff.2 (Or.inl rfl), rfl, rfl,
      ?_, ?_, ?_⟩
    · rw [key _ (by norm_num [level])]
      norm_num
    · norm_num [handleHeight, quadHeight, level]
    · refine eventually_nhdsWithin_of_eventually_nhds
        ((eventually_ge_nhds (by norm_num [level] : 4 / 13 + 1 / 5 < level true)).mono
          fun s h => ?_)
      rw [key s h]
      norm_num
  · have key : ∀ s : ℝ, s ≤ 1 / 2 → handleAcross 4 s = 10 := fun s h => by
      simp only [handleAcross, smoothStep_of_le (b := 7 / 8) (by norm_num) h]
      norm_num
    refine ⟨true, ((1 / 2, 1 / 4), (1, 0), M, false), mem_stripEnds_iff.2 (Or.inl rfl), rfl, rfl,
      ?_, ?_, ?_⟩
    · rw [key _ (by norm_num [level])]
      norm_num
    · norm_num [handleHeight, quadHeight, level]
    · refine eventually_nhdsWithin_of_eventually_nhds
        ((eventually_le_nhds (by norm_num [level] : level false < (1 / 2 : ℝ))).mono fun s h => ?_)
      rw [key s h]
      norm_num
  · refine ⟨true, ((1 / 2, 3 / 4), (1, 0), N, true), mem_stripEnds_iff.2 (Or.inr rfl), rfl, rfl,
      ?_, ?_, Filter.Eventually.of_forall fun s => ?_⟩ <;>
      norm_num [handleAcross, handleHeight, quadHeight, level]

/-- **The curves and squares of the handle form a diagram.** -/
theorem handleCurves_isGood (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N) :
    handleCurves.IsGood (handleColouring f' h f) (stripEnds M N) (stripEnds M N) := by
  refine isGood_gridCurves (fun _ => rfl) contDiff_handleAcross contDiff_handleHeight
    (fun r s hs => handle_regular r hs) (fun r r' s hs s' hs' => handle_injective r r' hs hs')
    ?_ ?_ (fun r c s hs => handle_avoids r c hs) ?_ (fun r s hs => ?_) (handle_free M N U U' f' h f)
    ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [handleBox]
  · show ∀ c c' : Fin 3, _
    intro c c' hne
    fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hne | norm_num [handleBox]
  · show ∀ (c : Fin 3) (top : Bool), _
    intro c top
    have e : handleAcross 1 0 = 20 ∧ handleAcross 3 0 = 20 ∧ handleAcross 1 1 = 32 ∧
        handleAcross 3 1 = 32 ∧ handleAcross 2 0 = 30 ∧ handleAcross 4 1 = 30 := by
      simp only [handleAcross]
      norm_num [smoothStep_of_le, smoothStep_of_ge]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
    fin_cases c <;> cases top
    · refine ⟨[30, 32], List.Pairwise.sortedLT (by norm_num), by norm_num [handleBox], ?_⟩
      refine .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil) <;>
        norm_num [handleBox, GridBox.base, level, outward, handleHeight, deriv_quadHeight, e3] <;>
        norm_num [quadHeight, handleAcross]
    · refine ⟨[30], List.Pairwise.sortedLT (by simp), by norm_num [handleBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [handleBox, GridBox.base, level, outward, handleHeight, deriv_quadHeight, e5] <;>
        norm_num [quadHeight, handleAcross]
    · refine ⟨[20], List.Pairwise.sortedLT (by simp), by norm_num [handleBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [handleBox, GridBox.base, level, outward, handleHeight, deriv_quadHeight, e1] <;>
        norm_num [quadHeight, handleAcross]
    · refine ⟨[20], List.Pairwise.sortedLT (by simp), by norm_num [handleBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [handleBox, GridBox.base, level, outward, handleHeight, deriv_quadHeight, e2] <;>
        norm_num [quadHeight, handleAcross]
    · refine ⟨[30, 32], List.Pairwise.sortedLT (by norm_num), by norm_num [handleBox], ?_⟩
      refine .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil) <;>
        norm_num [handleBox, GridBox.base, level, outward, handleHeight, deriv_quadHeight, e4, e6]
          <;> norm_num [quadHeight, handleAcross]
    · refine ⟨[30], List.Pairwise.sortedLT (by simp), by norm_num [handleBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [handleBox, GridBox.base, level, outward, handleHeight, deriv_quadHeight] <;>
        norm_num [quadHeight, handleAcross]
  · obtain ⟨h1, h2⟩ := handle_mem r hs
    refine ⟨h1, h2.imp_right ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨false, (handle_isFree_iff _).2 (Or.inl rfl), rfl⟩
    · exact ⟨true, (handle_isFree_iff _).2 (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨false, (handle_isFree_iff _).2 (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨true, (handle_isFree_iff _).2 (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  · intro top a ha
    have ha' : a ∈ (stripEnds M N).pts := by cases top <;> exact ha
    rcases mem_stripEnds_iff.1 ha' with rfl | rfl <;> cases top
    · refine ⟨((2 : Fin 6), true), (handle_isFree_iff _).2 (Or.inr (Or.inl rfl)), ?_, ?_⟩ <;>
        norm_num [handleAcross, handleHeight, quadHeight, level, smoothStep_of_ge]
    · refine ⟨((4 : Fin 6), false),
        (handle_isFree_iff _).2 (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩ <;>
        norm_num [handleAcross, handleHeight, quadHeight, level, smoothStep_of_le]
    · refine ⟨((0 : Fin 6), false), (handle_isFree_iff _).2 (Or.inl rfl), ?_, ?_⟩ <;>
        norm_num [handleAcross, handleHeight, quadHeight, level]
    · refine ⟨((5 : Fin 6), true),
        (handle_isFree_iff _).2 (Or.inr (Or.inr (Or.inr rfl))), ?_, ?_⟩ <;>
        norm_num [handleAcross, handleHeight, quadHeight, level]

/-- **The handle in the column.** -/
def handleDrawing (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N) :
    Diagram (stripEnds M N) (stripEnds M N) :=
  ((handleCurves_isGood f' h f).exists_diagram (isCentred_stripEnds M N)
    (isCentred_stripEnds M N)).choose.ofShape _
      ((handleCurves_isGood f' h f).exists_diagram (isCentred_stripEnds M N)
        (isCentred_stripEnds M N)).choose_spec

end DefectTQFT.FRS

end
