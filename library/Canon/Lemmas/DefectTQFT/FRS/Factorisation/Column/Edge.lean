/-
The picture of an edge between the two lines at a cut along an interval, drawn in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Curves
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Ends

/-!
# The edge in the column

Across a cut along an interval a network of the sheet shows the two lines of the boundary and one
edge of the algebra between them. As every vertex is upright with the boundary on its right, the
line of `M` makes an S.

## Main definitions

* `DefectTQFT.FRS.edgeGraph`, `DefectTQFT.FRS.edgeColouring`, `DefectTQFT.FRS.edgeCurves`.
* `DefectTQFT.FRS.edgeDrawing`: the diagram.

## Main results

* `DefectTQFT.FRS.edgeCurves_isGood`: the curves form a diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.FRS

/-- The legs of the vertex on `N`, of that on `M` and of the pairing of the edge. -/
def edgeLegs : Fin 3 → Bool → List (Fin 6 × Bool) :=
  ![fun top => bif top then [(2, false), (1, false)] else [(0, true)],
    fun top => bif top then [(4, false), (5, false)] else [(3, true)],
    fun top => bif top then [] else [(4, true), (2, true)]]

/-- The graph of the edge in the column. -/
def edgeGraph : RibbonGraphB where
  ribbons := 6
  coupons := 3
  dir _ := true
  annular _ := false
  legs := edgeLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ edgeLegs c top, b ∉ edgeLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A M N : C}

/-- The colours of the edge: the two vertices and the pairing. -/
def edgeColouring (vM : M ⟶ A ⊗ M) (vN : N ⟶ A ⊗ N) (p : A ⊗ A ⟶ 𝟙_ C) :
    edgeGraph.Colouring C where
  ribbon := ![N, N, A, M, A, M]
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => vN
    | 1, _ => vM
    | 2, _ => p

/-- The sideways coordinates along the ribbons of the edge. -/
def edgeAcross : Fin 6 → ℝ → ℝ
  | 0 => fun _ => 30
  | 1 => fun _ => 30
  | 2 => fun s => 28 - 2 * smoothStep (3 / 4) (11 / 12) s
  | 3 => fun s => 10 + 5 * smoothStep (5 / 7 - 1 / 7) (5 / 7 + 1 / 7) s
  | 4 => fun s => 13 + 11 * smoothStep (5 / 8) (7 / 8) s
  | 5 => fun s => 15 + 5 * smoothStep (1 / 7) (3 / 7) s - 10 * smoothStep (9 / 10) (24 / 25) s

/-- The heights along the ribbons of the edge. -/
def edgeHeight : Fin 6 → ℝ → ℝ
  | 0 => quadHeight 0 8 0
  | 1 => quadHeight 10 30 0
  | 2 => quadHeight 10 24 0
  | 3 => quadHeight 40 (-80) 56
  | 4 => quadHeight 18 16 0
  | 5 => quadHeight 18 24 (-42)

/-- The rectangles of the coupons of the edge. -/
def edgeBox : Fin 3 → GridBox
  | 0 => ⟨26, 8, 6, 2⟩
  | 1 => ⟨12, 16, 4, 2⟩
  | 2 => ⟨22, 34, 6, 2⟩

/-- The curves and squares of the edge. -/
def edgeCurves : PlanarCurves edgeGraph :=
  gridCurves edgeGraph edgeAcross edgeHeight edgeBox

/-- The edge from the vertex on `N`. -/
theorem edge_right_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeHeight 2 s ∈ Icc (10 : ℝ) 34 ∧ edgeAcross 2 s ∈ Icc (26 : ℝ) 28 ∧
      (edgeHeight 2 s = 10 → s = 0) ∧ (edgeHeight 2 s = 34 → s = 1) := by
  simp only [edgeHeight, edgeAcross, quadHeight, mem_Icc]
  have a := smoothStep_nonneg (3 / 4) (11 / 12) s
  have a' := smoothStep_le_one (3 / 4) (11 / 12) s
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith, by linarith⟩,
    fun h => by linarith, fun h => by linarith⟩

/-- The top line, from the top to the vertex on `M`. -/
theorem edge_top_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeHeight 3 s ∈ Icc (11 : ℝ) 40 ∧ edgeAcross 3 s ∈ Icc (10 : ℝ) 15 ∧
      (edgeAcross 3 s = 10 ∨ edgeHeight 3 s < 16 ∨ (s = 1 ∧ edgeHeight 3 s = 16)) ∧
      (edgeHeight 3 s = 40 → s = 0) := by
  simp only [edgeHeight, edgeAcross, quadHeight, mem_Icc]
  have a := smoothStep_nonneg (5 / 7 - 1 / 7) (5 / 7 + 1 / 7) s
  have a' := smoothStep_le_one (5 / 7 - 1 / 7) (5 / 7 + 1 / 7) s
  refine ⟨⟨by nlinarith [sq_nonneg (7 * s - 5)], by nlinarith [hs.1, hs.2]⟩,
    ⟨by linarith, by linarith⟩, ?_, fun h => ?_⟩
  · rcases le_total s (5 / 7 - 1 / 7) with h | h
    · left
      rw [smoothStep_of_le (by norm_num) h]
      norm_num
    rcases hs.2.eq_or_lt with h1 | h1
    · subst h1
      exact Or.inr (Or.inr ⟨rfl, by norm_num⟩)
    · exact Or.inr (Or.inl (by nlinarith))
  · have : s * (56 * s - 80) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith [hs.2])

/-- The edge from the vertex on `M`. -/
theorem edge_left_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeHeight 4 s ∈ Icc (18 : ℝ) 34 ∧ edgeAcross 4 s ∈ Icc (13 : ℝ) 24 ∧
      (edgeAcross 4 s = 13 ∨ 28 ≤ edgeHeight 4 s) ∧
      (edgeHeight 4 s = 18 → s = 0) ∧ (edgeHeight 4 s = 34 → s = 1) := by
  simp only [edgeHeight, edgeAcross, quadHeight, mem_Icc]
  have a := smoothStep_nonneg (5 / 8) (7 / 8) s
  have a' := smoothStep_le_one (5 / 8) (7 / 8) s
  refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith, by linarith⟩, ?_,
    fun h => by linarith, fun h => by linarith⟩
  rcases le_total s (5 / 8) with h | h
  · left
    rw [smoothStep_of_le (by norm_num) h]
    norm_num
  · right
    linarith

/-- The bottom line, from the vertex on `M` to the bottom. -/
theorem edge_bottom_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeHeight 5 s ∈ Icc (0 : ℝ) (43 / 2) ∧ edgeAcross 5 s ∈ Icc (10 : ℝ) 20 ∧
      ((15 ≤ edgeAcross 5 s ∧ (18 ≤ edgeHeight 5 s ∨ 15 < edgeAcross 5 s)) ∨
        edgeHeight 5 s ≤ 6) ∧
      ((s = 0 ∧ edgeHeight 5 s = 18) ∨ 18 < edgeHeight 5 s ∨ 16 < edgeAcross 5 s ∨
        edgeHeight 5 s < 16) ∧
      (edgeHeight 5 s = 0 → s = 1) := by
  simp only [edgeHeight, edgeAcross, quadHeight, mem_Icc]
  have a := smoothStep_nonneg (1 / 7) (3 / 7) s
  have a' := smoothStep_le_one (1 / 7) (3 / 7) s
  have b := smoothStep_nonneg (9 / 10) (24 / 25) s
  have b' := smoothStep_le_one (9 / 10) (24 / 25) s
  refine ⟨⟨by nlinarith [hs.1, hs.2], by nlinarith [sq_nonneg (7 * s - 2)]⟩, ?_, ?_, ?_,
    fun h => ?_⟩
  · rcases le_total s (9 / 10) with h | h
    · rw [smoothStep_of_le (a := 9 / 10) (by norm_num) h]
      constructor <;> linarith
    · rw [smoothStep_of_ge (a := 1 / 7) (by norm_num) (by linarith)]
      constructor <;> linarith
  · rcases le_total s (9 / 10) with h | h
    · left
      rw [smoothStep_of_le (a := 9 / 10) (by norm_num) h]
      refine ⟨by linarith, ?_⟩
      rcases lt_or_ge s (2 / 7) with h' | h'
      · exact Or.inl (by nlinarith [hs.1])
      · have := smoothStep_lt (a := 1 / 7) (b := 3 / 7) (c := 2 / 7) (s := 0) (t := s)
          (by norm_num) (by norm_num) (by norm_num) h'
        rw [smoothStep_of_le (a := 1 / 7) (t := 0) (by norm_num) (by norm_num)] at this
        exact Or.inr (by linarith)
    · right
      nlinarith [hs.2]
  · rcases hs.1.eq_or_lt with h0 | h0
    · subst h0
      exact Or.inl ⟨rfl, by norm_num⟩
    rcases lt_or_ge s (3 / 7) with h | h
    · exact Or.inr (Or.inl (by nlinarith))
    rcases le_total s (9 / 10) with h' | h'
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [smoothStep_of_le (a := 9 / 10) (by norm_num) h',
        smoothStep_of_ge (a := 1 / 7) (by norm_num) h]
      norm_num
    · exact Or.inr (Or.inr (Or.inr (by nlinarith [hs.2])))
  · have : (1 - s) * (42 * s + 18) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith [hs.1])]

theorem contDiff_edgeAcross (r : Fin 6) : ContDiff ℝ ∞ (edgeAcross r) := by
  have h := fun a b : ℝ => contDiff_smoothStep a b
  fin_cases r
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.sub (contDiff_const.mul (h _ _))
  · exact contDiff_const.add (contDiff_const.mul (h _ _))
  · exact contDiff_const.add (contDiff_const.mul (h _ _))
  · exact (contDiff_const.add (contDiff_const.mul (h _ _))).sub (contDiff_const.mul (h _ _))

theorem contDiff_edgeHeight (r : Fin 6) : ContDiff ℝ ∞ (edgeHeight r) := by
  fin_cases r <;> exact contDiff_quadHeight _ _ _

theorem edge_regular (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : deriv (edgeHeight r) s = 0) : deriv (edgeAcross r) s ≠ 0 := by
  have hd : ∀ {a b : ℝ}, DifferentiableAt ℝ (smoothStep a b) s := fun {a b} =>
    (contDiff_smoothStep a b).differentiable (by simp) s
  fin_cases r <;> simp only [edgeHeight, edgeAcross, deriv_quadHeight] at h ⊢
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · have h' : s = 5 / 7 := by linarith
    subst h'
    rw [deriv_const_add, deriv_const_mul _ hd]
    linarith [deriv_smoothStep_pos (a := 5 / 7 - 1 / 7) (b := 5 / 7 + 1 / 7)
      (t := 5 / 7) (by norm_num) (by norm_num)]
  · norm_num at h
  · have h' : s = 2 / 7 := by linarith
    subst h'
    rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_add, deriv_const_mul _ hd,
      deriv_const_mul _ hd, deriv_smoothStep_of_lt (a := 9 / 10) (by norm_num) (by norm_num)]
    linarith [deriv_smoothStep_pos (a := 1 / 7) (b := 3 / 7) (t := 2 / 7) (by norm_num)
      (by norm_num)]

theorem edge_injOn (r : Fin 6) :
    InjOn (fun s => (edgeAcross r s, edgeHeight r s)) (Icc (0 : ℝ) 1) := by
  intro s hs s' hs' e
  by_contra hne
  wlog hlt : s < s' generalizing s s'
  · exact this hs' hs e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  fin_cases r <;> simp only [edgeHeight, edgeAcross, quadHeight] at e1 e2
  · linarith
  · linarith
  · linarith
  · have h : s + s' = 10 / 7 := by nlinarith
    linarith [smoothStep_lt (a := 5 / 7 - 1 / 7) (b := 5 / 7 + 1 / 7) (c := 5 / 7)
      (s := s) (t := s') (by norm_num) (by norm_num) (by linarith) (by linarith)]
  · linarith
  · have h : s + s' = 4 / 7 := by nlinarith
    rw [smoothStep_of_le (a := 9 / 10) (by norm_num) (by linarith [hs.1]),
      smoothStep_of_le (a := 9 / 10) (by norm_num) (by linarith [hs.1])] at e1
    linarith [smoothStep_lt (a := 1 / 7) (b := 3 / 7) (c := 2 / 7)
      (s := s) (t := s') (by norm_num) (by norm_num) (by linarith) (by linarith)]

/-- The two straight pieces of the line of `N`. -/
theorem edge_line_bounds {s : ℝ} :
    edgeAcross 0 s = 30 ∧ edgeHeight 0 s = 8 * s ∧
      edgeAcross 1 s = 30 ∧ edgeHeight 1 s = 10 + 30 * s :=
  ⟨rfl, by simp [edgeHeight, quadHeight], rfl, by simp [edgeHeight, quadHeight]⟩

theorem edge_injective (r r' : Fin 6) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e1 : edgeAcross r s = edgeAcross r' s')
    (e2 : edgeHeight r s = edgeHeight r' s') : r = r' ∧ s = s' := by
  suffices h : r = r' from ⟨h, edge_injOn r hs hs' (by subst h; exact Prod.ext e1 e2)⟩
  have a := edge_right_bounds hs
  have a' := edge_right_bounds hs'
  have b := edge_top_bounds hs
  have b' := edge_top_bounds hs'
  have c := edge_left_bounds hs
  have c' := edge_left_bounds hs'
  have d := edge_bottom_bounds hs
  have d' := edge_bottom_bounds hs'
  have o := edge_line_bounds (s := s)
  have o' := edge_line_bounds (s := s')
  simp only [mem_Icc] at a a' b b' c c' d d' hs hs'
  fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at e1 e2 ⊢
  all_goals exfalso
  all_goals grind (splits := 30)

theorem edge_mem (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeAcross r s ∈ Ioo (0 : ℝ) 40 ∧
      (edgeHeight r s ∈ Ioo (0 : ℝ) 40 ∨ (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 1) ∨ (r = 3 ∧ s = 0) ∨
        (r = 5 ∧ s = 1)) := by
  have a := edge_right_bounds hs
  have b := edge_top_bounds hs
  have c := edge_left_bounds hs
  have d := edge_bottom_bounds hs
  have o := edge_line_bounds (s := s)
  simp only [mem_Icc] at a b c d hs
  fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, mem_Ioo] <;>
    constructor <;> grind

theorem edge_avoids (r : Fin 6) (c : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : edgeAcross r s ∈ Icc (edgeBox c).left ((edgeBox c).left + (edgeBox c).width))
    (hw : edgeHeight r s ∈ Icc (edgeBox c).bottom ((edgeBox c).bottom + (edgeBox c).height)) :
    ∃ e top, (r, e) ∈ edgeLegs c top ∧ s = level e ∧
      edgeHeight r s = (edgeBox c).base top := by
  have a := edge_right_bounds hs
  have b := edge_top_bounds hs
  have c' := edge_left_bounds hs
  have d := edge_bottom_bounds hs
  have o := edge_line_bounds (s := s)
  simp only [mem_Icc, edgeBox, GridBox.base] at a b c' d hs hu hw ⊢
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hu hw ⊢
  all_goals first
    | grind
    | (refine ⟨true, false, by decide, ?_, ?_⟩ <;> simp only [level, if_true, if_false,
        Bool.false_eq_true] <;> grind)
    | (refine ⟨false, true, by decide, ?_, ?_⟩ <;> simp only [level, if_true, if_false,
        Bool.false_eq_true] <;> grind)

/-- The free bases of the edge are the outer ends of the two lines. -/
theorem edge_isFree_iff (b : Fin 6 × Bool) :
    edgeGraph.IsFree b ↔
      b = (0, false) ∨ b = (1, true) ∨ b = (3, false) ∨ b = (5, true) := by
  have key : ∀ b : Fin 6 × Bool, (∀ c top, b ∉ edgeLegs c top) ↔
      b = (0, false) ∨ b = (1, true) ∨ b = (3, false) ∨ b = (5, true) := by decide
  exact (and_iff_right rfl).trans (key b)

/-- The ends of the free bases of the edge, as points of its boundary. -/
theorem edge_free (vM : M ⟶ A ⊗ M) (vN : N ⟶ A ⊗ N) (p : A ⊗ A ⟶ 𝟙_ C) (b : Fin 6 × Bool)
    (hb : edgeGraph.IsFree b) :
    ∃ top, ∃ a ∈ (if top then stripEnds M N else stripEnds M N).pts,
      (edgeColouring vM vN p).ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = edgeGraph.upward b top ∧
        edgeAcross b.1 (level b.2) = 40 * a.1.2 ∧
          edgeHeight b.1 (level b.2) = 40 * level top ∧
            ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), edgeAcross b.1 s = 40 * a.1.2 := by
  rcases (edge_isFree_iff b).1 hb with rfl | rfl | rfl | rfl
  · refine ⟨false, ((1 / 2, 3 / 4), (1, 0), N, true), mem_stripEnds_iff.2 (Or.inr rfl), rfl, rfl,
      ?_, ?_, Filter.Eventually.of_forall fun s => ?_⟩ <;>
      norm_num [edgeAcross, edgeHeight, quadHeight, level]
  · refine ⟨true, ((1 / 2, 3 / 4), (1, 0), N, true), mem_stripEnds_iff.2 (Or.inr rfl), rfl, rfl,
      ?_, ?_, Filter.Eventually.of_forall fun s => ?_⟩ <;>
      norm_num [edgeAcross, edgeHeight, quadHeight, level]
  · have key : ∀ s : ℝ, s ≤ 5 / 7 - 1 / 7 → edgeAcross 3 s = 10 := fun s h => by
      simp only [edgeAcross, smoothStep_of_le (b := 5 / 7 + 1 / 7) (by norm_num) h]
      norm_num
    refine ⟨true, ((1 / 2, 1 / 4), (1, 0), M, false), mem_stripEnds_iff.2 (Or.inl rfl), rfl, rfl,
      ?_, ?_, ?_⟩
    · rw [key _ (by norm_num [level])]
      norm_num
    · norm_num [edgeHeight, quadHeight, level]
    · refine eventually_nhdsWithin_of_eventually_nhds
        ((eventually_le_nhds (by norm_num [level] : level false < (5 / 7 - 1 / 7 : ℝ))).mono
          fun s h => ?_)
      rw [key s h]
      norm_num
  · have key : ∀ s : ℝ, 24 / 25 ≤ s → edgeAcross 5 s = 10 := fun s h => by
      simp only [edgeAcross, smoothStep_of_ge (a := 9 / 10) (by norm_num) h,
        smoothStep_of_ge (a := 1 / 7) (b := 3 / 7) (by norm_num) (le_trans (by norm_num) h)]
      norm_num
    refine ⟨false, ((1 / 2, 1 / 4), (1, 0), M, false), mem_stripEnds_iff.2 (Or.inl rfl), rfl, rfl,
      ?_, ?_, ?_⟩
    · rw [key _ (by norm_num [level])]
      norm_num
    · norm_num [edgeHeight, quadHeight, level]
    · refine eventually_nhdsWithin_of_eventually_nhds
        ((eventually_ge_nhds (by norm_num [level] : (24 / 25 : ℝ) < level true)).mono fun s h => ?_)
      rw [key s h]
      norm_num

/-- **The curves and squares of the edge form a diagram.** -/
theorem edgeCurves_isGood (vM : M ⟶ A ⊗ M) (vN : N ⟶ A ⊗ N) (p : A ⊗ A ⟶ 𝟙_ C) :
    edgeCurves.IsGood (edgeColouring vM vN p) (stripEnds M N) (stripEnds M N) := by
  refine isGood_gridCurves (fun _ => rfl) contDiff_edgeAcross contDiff_edgeHeight
    (fun r s hs => edge_regular r hs) (fun r r' s hs s' hs' => edge_injective r r' hs hs')
    ?_ ?_ (fun r c s hs => edge_avoids r c hs) ?_ (fun r s hs => ?_) (edge_free vM vN p) ?_
  · show ∀ c : Fin 3, _
    intro c
    fin_cases c <;> norm_num [edgeBox]
  · show ∀ c c' : Fin 3, _
    intro c c' hne
    fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hne | norm_num [edgeBox]
  · show ∀ (c : Fin 3) (top : Bool), _
    intro c top
    have e : edgeAcross 2 0 = 28 ∧ edgeAcross 2 1 = 26 ∧ edgeAcross 3 1 = 15 ∧
        edgeAcross 4 0 = 13 ∧ edgeAcross 4 1 = 24 ∧ edgeAcross 5 0 = 15 := by
      simp only [edgeAcross]
      norm_num [smoothStep_of_le, smoothStep_of_ge]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
    fin_cases c <;> cases top
    · refine ⟨[30], List.Pairwise.sortedLT (by simp), by norm_num [edgeBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [edgeBox, GridBox.base, level, outward, edgeHeight, deriv_quadHeight] <;>
        norm_num [quadHeight, edgeAcross]
    · refine ⟨[28, 30], List.Pairwise.sortedLT (by norm_num), by norm_num [edgeBox], ?_⟩
      refine .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil) <;>
        norm_num [edgeBox, GridBox.base, level, outward, edgeHeight, deriv_quadHeight, e1] <;>
        norm_num [quadHeight, edgeAcross]
    · refine ⟨[15], List.Pairwise.sortedLT (by simp), by norm_num [edgeBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        norm_num [edgeBox, GridBox.base, level, outward, edgeHeight, deriv_quadHeight, e3] <;>
        norm_num [quadHeight]
    · refine ⟨[13, 15], List.Pairwise.sortedLT (by norm_num), by norm_num [edgeBox], ?_⟩
      refine .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil) <;>
        norm_num [edgeBox, GridBox.base, level, outward, edgeHeight, deriv_quadHeight, e4, e6] <;>
        norm_num [quadHeight]
    · refine ⟨[24, 26], List.Pairwise.sortedLT (by norm_num), by norm_num [edgeBox], ?_⟩
      refine .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil) <;>
        norm_num [edgeBox, GridBox.base, level, outward, edgeHeight, deriv_quadHeight, e2, e5] <;>
        norm_num [quadHeight]
    · exact ⟨[], List.Pairwise.sortedLT (by simp), by simp, .nil⟩
  · obtain ⟨h1, h2⟩ := edge_mem r hs
    refine ⟨h1, h2.imp_right ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨false, (edge_isFree_iff _).2 (Or.inl rfl), rfl⟩
    · exact ⟨true, (edge_isFree_iff _).2 (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨false, (edge_isFree_iff _).2 (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨true, (edge_isFree_iff _).2 (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  · intro top a ha
    have ha' : a ∈ (stripEnds M N).pts := by cases top <;> exact ha
    rcases mem_stripEnds_iff.1 ha' with rfl | rfl <;> cases top
    · refine ⟨((5 : Fin 6), true), (edge_isFree_iff _).2 (Or.inr (Or.inr (Or.inr rfl))), ?_, ?_⟩ <;>
        norm_num [edgeAcross, edgeHeight, quadHeight, level, smoothStep_of_ge]
    · refine ⟨((3 : Fin 6), false), (edge_isFree_iff _).2 (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
        <;> norm_num [edgeAcross, edgeHeight, quadHeight, level, smoothStep_of_le]
    · refine ⟨((0 : Fin 6), false), (edge_isFree_iff _).2 (Or.inl rfl), ?_, ?_⟩ <;>
        norm_num [edgeAcross, edgeHeight, quadHeight, level]
    · refine ⟨((1 : Fin 6), true), (edge_isFree_iff _).2 (Or.inr (Or.inl rfl)), ?_, ?_⟩ <;>
        norm_num [edgeAcross, edgeHeight, quadHeight, level]

/-- **The edge in the column.** -/
def edgeDrawing (vM : M ⟶ A ⊗ M) (vN : N ⟶ A ⊗ N) (p : A ⊗ A ⟶ 𝟙_ C) :
    Diagram (stripEnds M N) (stripEnds M N) :=
  ((edgeCurves_isGood vM vN p).exists_diagram (isCentred_stripEnds M N)
    (isCentred_stripEnds M N)).choose.ofShape _
      ((edgeCurves_isGood vM vN p).exists_diagram (isCentred_stripEnds M N)
        (isCentred_stripEnds M N)).choose_spec

end DefectTQFT.FRS

end
