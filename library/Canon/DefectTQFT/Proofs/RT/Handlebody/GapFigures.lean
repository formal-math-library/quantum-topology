/-
The straight and the turned drawing in the column round the coupon.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Layers
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapChart
import Canon.DefectTQFT.Proofs.RT.Handlebody.PairTurn

/-!
# The drawings in the column round the coupon

In the column the filling shows the coupon with straight ribbons over it. The filling turned at a
gap shows the stack of the coupon and a layer in which the two feet beside the gap turn once.

## Main definitions

* `DefectTQFT.HandlebodyModel.gapBoundary`: the feet, cut before and after the two that turn.
* `DefectTQFT.HandlebodyModel.footSegments`: straight ribbons over all feet.

## Main results

* `DefectTQFT.HandlebodyModel.fst_map_turnLayer`: the turning layer is the straight one, turned.
* `DefectTQFT.HandlebodyModel.fst_drawingColumn_gap`: the ribbons of the drawing in the column.
-/

open scoped ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DefectTQFT.RT (IsRestingAngle drawingColumn)

noncomputable section

universe w v u

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ} {C : Type u}

/-- The colour and direction of the foot `n`. -/
def footLabel (X : Fin (g + 1) → C) (n : ℕ) : C × Bool :=
  (X ⟨min (n / 2) g, by omega⟩, decide (n % 2 = 1))

theorem footLabel_two_mul (X : Fin (g + 1) → C) (i : Fin (g + 1)) :
    footLabel X (2 * i) = (X i, false) ∧ footLabel X (2 * i + 1) = (X i, true) := by
  have h1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
  have h2 : (i : ℕ) ≤ g := Nat.lt_succ_iff.1 i.2
  constructor <;> simp [footLabel, h1, h2, Nat.add_mod]

theorem pairRow_eq_map : ∀ {n : ℕ} (X : Fin n → C) (f : ℕ → C × Bool),
    (∀ i : Fin n, f (2 * i) = (X i, false) ∧ f (2 * i + 1) = (X i, true)) →
      pairRow X = (List.range (2 * n)).map f
  | 0, _, _, _ => rfl
  | n + 1, X, f, h => by
    rw [pairRow_succ, pairRow_eq_map (fun j : Fin n => X j.castSucc) f fun i => h i.castSucc,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ]
    obtain ⟨h1, h2⟩ := h (Fin.last n)
    simp only [Fin.val_last] at h1 h2
    simp [h1, h2]

theorem footRow_eq_map (X : Fin (g + 1) → C) :
    footRow g X = (List.range (2 * (g + 1))).map (footLabel X) :=
  (footRow_eq_pairRow g X).trans (pairRow_eq_map X _ (footLabel_two_mul X))

/-- The place in the column of the foot `n`. -/
def gapFoot (g j n : ℕ) : ℝ :=
  gapPreimage g j (footAbscissa n)

theorem gapFoot_spec (j : Fin g) {n : ℕ} (hn : n < 2 * (g + 1)) :
    gapAbscissa g j (gapFoot g j n) = footAbscissa n ∧ gapFoot g j n ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := footAbscissa_mem hn
  obtain ⟨e, -⟩ := gapAbscissa_place j (x := footAbscissa n) ⟨by linarith, by linarith⟩
  refine ⟨e, (strictMono_gapAbscissa j).lt_iff_lt.1 ?_, (strictMono_gapAbscissa j).lt_iff_lt.1 ?_⟩
  · rw [gapFoot, e, gapAbscissa_zero]; linarith
  · rw [gapFoot, e, gapAbscissa_one]; linarith

theorem gapFoot_lt (j : Fin g) {a b : ℕ} (hb : b < 2 * (g + 1)) (h : a < b) :
    gapFoot g j a < gapFoot g j b := by
  rw [← (strictMono_gapAbscissa j).lt_iff_lt, (gapFoot_spec j (h.trans hb)).1,
    (gapFoot_spec j hb).1]
  exact footAbscissa_lt h

theorem gapFoot_left (j : Fin g) : gapFoot g j (2 * j + 1) = 23 / 40 := by
  refine (congrArg (gapPreimage g j) ?_).trans (gapPreimage_abscissa j (23 / 40))
  rw [footAbscissa_two_mul_add_one, gapAbscissa_of_mem ⟨by norm_num, by norm_num⟩, gapMiddle]
  ring

theorem gapFoot_right (j : Fin g) : gapFoot g j (2 * j + 2) = 27 / 40 := by
  refine (congrArg (gapPreimage g j) ?_).trans (gapPreimage_abscissa j (27 / 40))
  rw [show 2 * (j : ℕ) + 2 = 2 * ((j : ℕ) + 1) by ring, footAbscissa_two_mul,
    gapAbscissa_of_mem ⟨by norm_num, by norm_num⟩, gapMiddle]
  push_cast
  ring

theorem gapFoot_lt_half (j : Fin g) {n : ℕ} (h : n < 2 * j + 1) : gapFoot g j n < 1 / 2 := by
  have hn : n < 2 * (g + 1) := by have := j.2; omega
  rw [← (strictMono_gapAbscissa j).lt_iff_lt, (gapFoot_spec j hn).1,
    gapAbscissa_of_mem ⟨le_rfl, by norm_num⟩, gapMiddle]
  have : footAbscissa n ≤ footAbscissa (2 * j) := by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with rfl | h'
    · exact le_rfl
    · exact (footAbscissa_lt h').le
  rw [footAbscissa_two_mul] at this
  linarith

theorem gapFoot_gt_three_quarters (j : Fin g) {n : ℕ} (h : 2 * (j : ℕ) + 3 ≤ n)
    (hn : n < 2 * (g + 1)) : 3 / 4 < gapFoot g j n := by
  rw [← (strictMono_gapAbscissa j).lt_iff_lt, (gapFoot_spec j hn).1,
    gapAbscissa_of_mem ⟨by norm_num, le_rfl⟩, gapMiddle]
  have : footAbscissa (2 * ((j : ℕ) + 1) + 1) ≤ footAbscissa n := by
    rcases eq_or_lt_of_le (show 2 * ((j : ℕ) + 1) + 1 ≤ n by omega) with rfl | h'
    · exact le_rfl
    · exact (footAbscissa_lt h').le
  rw [footAbscissa_two_mul_add_one] at this
  push_cast at this
  linarith

/-- Away from the two feet of the gap the feet are away from the turned part of the column. -/
theorem gapFoot_cases (j : Fin g) {n : ℕ} (hn : n < 2 * (g + 1)) :
    |gapFoot g j n - 5 / 8| = 1 / 20 ∨ 1 / 10 < |gapFoot g j n - 5 / 8| := by
  rcases lt_trichotomy n (2 * (j : ℕ) + 1) with h | rfl | h
  · refine Or.inr (lt_abs.2 (Or.inr ?_))
    linarith [gapFoot_lt_half j h]
  · exact Or.inl (by rw [gapFoot_left]; norm_num)
  rcases eq_or_lt_of_le (show 2 * (j : ℕ) + 2 ≤ n by omega) with rfl | h'
  · exact Or.inl (by rw [gapFoot_right]; norm_num)
  · refine Or.inr (lt_abs.2 (Or.inl ?_))
    linarith [gapFoot_gt_three_quarters j (show 2 * (j : ℕ) + 3 ≤ n by omega) hn]

/-- The feet after the gap. -/
def gapRight (g j : ℕ) : List ℕ :=
  List.range' (2 * j + 3) (2 * (g + 1) - (2 * j + 3))

theorem mem_gapRight {j n : ℕ} : n ∈ gapRight g j → 2 * j + 3 ≤ n ∧ n < 2 * (g + 1) := fun h => by
  rw [gapRight, List.mem_range'_1] at h
  omega

theorem pairwise_gapFoot (j : Fin g) {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hl' : ∀ n ∈ l, n < 2 * (g + 1)) : l.Pairwise fun a b => gapFoot g j a < gapFoot g j b :=
  hl.imp_of_mem fun _ hb h => gapFoot_lt j (hl' _ hb) h

/-- The feet, cut before and after the two that turn. -/
def gapBoundary (X : Fin (g + 1) → C) (j : Fin g) : Boundary C :=
  (labelBoundary (footLabel X) (fun n => 2 * gapFoot g j n) (List.range (2 * j + 1))
    (fun n hn => by
      have h := List.mem_range.1 hn
      have hn' : n < 2 * (g + 1) := by have := j.2; omega
      exact ⟨by linarith [(gapFoot_spec j hn').2.1], by linarith [gapFoot_lt_half j h]⟩)
    ((pairwise_gapFoot j List.pairwise_lt_range fun n hn => by
      have := List.mem_range.1 hn; have := j.2; omega).imp fun h => by linarith)).tensor
  ((pairBoundary ![footLabel X (2 * j + 1), footLabel X (2 * j + 2)]).tensor
    (labelBoundary (footLabel X) (fun n => 4 * gapFoot g j n - 3) (gapRight g j)
      (fun n hn => by
        obtain ⟨h1, h2⟩ := mem_gapRight hn
        exact ⟨by linarith [gapFoot_gt_three_quarters j h1 h2],
          by linarith [(gapFoot_spec j h2).2.2]⟩)
      ((pairwise_gapFoot j List.pairwise_lt_range' fun _ hn => (mem_gapRight hn).2).imp
        fun h => by linarith)))

theorem isCentred_gapBoundary (X : Fin (g + 1) → C) (j : Fin g) :
    (gapBoundary X j).IsCentred :=
  isCentred_labelBoundary.tensor (isCentred_labelBoundary.tensor isCentred_labelBoundary)

theorem pts_gapBoundary (X : Fin (g + 1) → C) (j : Fin g) :
    (gapBoundary X j).pts =
      (fun n => ((1 / 2, gapFoot g j n), (1, 0), footLabel X n)) '' {n | n < 2 * (g + 1)} := by
  ext z
  simp only [gapBoundary, pairBoundary, labelBoundary, Boundary.tensor, mem_union, mem_image,
    mem_ofPred_eq, Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect]
  constructor
  · rintro (⟨_, ⟨n, hn, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨n, hn, rfl⟩, rfl⟩ | ⟨_, ⟨n, hn, rfl⟩, rfl⟩, rfl⟩)
    · have h := List.mem_range.1 hn
      exact ⟨n, by have := j.2; omega, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact ⟨2 * j + 1, by have := j.2; omega, by simp [gapFoot_left]; norm_num⟩
      · exact ⟨2 * j + 2, by have := j.2; omega, by simp [gapFoot_right]; norm_num⟩
    · exact ⟨n, (mem_gapRight hn).2, by simp; ring⟩
  · rintro ⟨n, hn, rfl⟩
    rcases lt_trichotomy n (2 * (j : ℕ) + 1) with h | rfl | h
    · exact Or.inl ⟨_, ⟨n, List.mem_range.2 h, rfl⟩, by simp⟩
    · exact Or.inr ⟨_, Or.inl ⟨_, ⟨0, List.mem_cons_self, rfl⟩, rfl⟩, by
        simp [gapFoot_left]; norm_num⟩
    rcases eq_or_lt_of_le (show 2 * (j : ℕ) + 2 ≤ n by omega) with rfl | h'
    · exact Or.inr ⟨_, Or.inl ⟨_, ⟨1, by simp, rfl⟩, rfl⟩, by simp [gapFoot_right]; norm_num⟩
    · refine Or.inr ⟨_, Or.inr ⟨_, ⟨n, ?_, rfl⟩, rfl⟩, by simp; ring⟩
      rw [gapRight, List.mem_range'_1]
      omega

section Objects

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem map_ptObj_gapBoundary (X : Fin (g + 1) → C) (j : Fin g) :
    (gapBoundary X j).pointList.map Boundary.ptObj = (footRow g X).map endColour := by
  rw [Boundary.eq_of_pts_eq (B := labelBoundary (footLabel X) (gapFoot g j)
      (List.range (2 * (g + 1))) (fun n hn => (gapFoot_spec j (List.mem_range.1 hn)).2)
      (pairwise_gapFoot j List.pairwise_lt_range fun _ => List.mem_range.1))
      ((pts_gapBoundary X j).trans (by simp [labelBoundary])),
    map_ptObj_labelBoundary, footRow_eq_map]

theorem evalObj_gapBoundary (X : Fin (g + 1) → C) (j : Fin g) :
    (gapBoundary X j).evalObj = rowObj (footRow g X) :=
  congrArg RibbonGraphB.tensorList (map_ptObj_gapBoundary X j)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem footRow_segments (X : Fin (g + 1) → C) (j : Fin g) :
    (footRow g X).take (2 * j + 1) = (List.range (2 * j + 1)).map (footLabel X) ∧
      ((footRow g X).drop (2 * j + 1)).take 2 =
        [footLabel X (2 * j + 1), footLabel X (2 * j + 2)] ∧
      ((footRow g X).drop (2 * j + 1)).drop 2 = (gapRight g j).map (footLabel X) := by
  have hN : 2 * (g + 1) =
      2 * (j : ℕ) + 1 + (2 + (2 * (g + 1) - (2 * (j : ℕ) + 3))) := by have := j.2; omega
  have e : List.range (2 * (g + 1)) = List.range (2 * j + 1) ++
      ([2 * (j : ℕ) + 1, 2 * (j : ℕ) + 2] ++ gapRight g j) := by
    rw [gapRight, List.range_eq_range', List.range_eq_range']
    conv_lhs => rw [hN]
    have e1 : List.range' (2 * (j : ℕ) + 1) 2 ++
        List.range' (2 * j + 3) (2 * (g + 1) - (2 * (j : ℕ) + 3)) =
          List.range' (2 * j + 1) (2 + (2 * (g + 1) - (2 * (j : ℕ) + 3))) :=
      List.range'_append_1
    show _ = _ ++ (List.range' (2 * (j : ℕ) + 1) 2 ++ _)
    rw [e1]
    simpa using (List.range'_append_1 (s := 0) (m := 2 * (j : ℕ) + 1)
      (n := 2 + (2 * (g + 1) - (2 * (j : ℕ) + 3)))).symm
  have hl : ((List.range (2 * (j : ℕ) + 1)).map (footLabel X)).length = 2 * j + 1 := by simp
  rw [footRow_eq_map, e, List.map_append, List.map_append, List.take_left' hl,
    List.drop_left' hl]
  exact ⟨rfl, List.take_left' rfl, List.drop_left' rfl⟩

end Objects

/-! ### Straight ribbons over the feet -/

/-- Straight ribbons over all feet at the heights in `I`, framed towards the viewer. -/
def footSegments (X : Fin (g + 1) → C) (j : Fin g) (I : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ n < 2 * (g + 1), ∃ t ∈ I, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((1 / 2, gapFoot g j n, t), (0, 0, x * outward (footLabel X n).2), (y, 0, w),
      (footLabel X n).1)}

variable {X : Fin (g + 1) → C} {j : Fin g}

theorem footSegments_union (I J : Set ℝ) :
    footSegments X j (I ∪ J) = footSegments X j I ∪ footSegments X j J := by
  ext z
  simp only [footSegments, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, t, ht | ht, h⟩
    · exact Or.inl ⟨n, hn, t, ht, h⟩
    · exact Or.inr ⟨n, hn, t, ht, h⟩
  · rintro (⟨n, hn, t, ht, h⟩ | ⟨n, hn, t, ht, h⟩)
    · exact ⟨n, hn, t, Or.inl ht, h⟩
    · exact ⟨n, hn, t, Or.inr ht, h⟩

variable [Category.{v} C]

/-- A map of the cube which only moves the heights, affinely, moves straight ribbons to straight
ribbons. -/
theorem map_footSegments {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c₀ c₁ : ℝ} (h₁ : 0 < c₁)
    (hm : ∀ p, m p = (p.1, p.2.1, c₀ + c₁ * p.2.2)) {F : Figure C} {I : Set ℝ}
    (hF : F.1 = footSegments X j I) :
    (F.map m).1 = footSegments X j ((fun t => c₀ + c₁ * t) '' I) := by
  have hd : ∀ p v, fderiv ℝ m p v = (v.1, v.2.1, c₁ * v.2.2) := fun p v => by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).prodMk
        ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p
          (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).const_mul c₁).const_add c₀))
    rw [(h.congr_of_eventuallyEq (f₁ := m) (Eventually.of_forall fun q => hm q)).fderiv]
    simp
  ext z
  simp only [Figure.map, hF, mem_image]
  constructor
  · rintro ⟨_, ⟨n, hn, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨n, hn, _, ⟨t, ht, rfl⟩, c₁ * x, mul_pos h₁ hx, y, hy, c₁ * w, ?_⟩
    simp only [hd, hm, mul_assoc]
  · rintro ⟨n, hn, _, ⟨t, ht, rfl⟩, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨n, hn, t, ht, x / c₁, div_pos hx h₁, y, hy, w / c₁, rfl⟩, ?_⟩
    simp only [hd, hm]
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_))
      (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl))
    · show c₁ * (x / c₁ * _) = _
      field_simp
    · show c₁ * (w / c₁) = _
      field_simp

theorem fst_cylinder_gapBoundary :
    (gapBoundary X j).cylinder.1 = footSegments X j (Icc 0 1) := by
  ext z
  simp only [Boundary.cylinder, pts_gapBoundary, footSegments, mem_ofPred_eq, mem_image,
    exists_exists_and_eq_and, mul_one, mul_zero]

omit [Category.{v} C] in
theorem differentiableAt_gapSpin {p : ℝ × ℝ × ℝ}
    (h : |p.2.1 - 5 / 8| < 1 / 10 ∨ 1 / 10 < |p.2.1 - 5 / 8|) :
    DifferentiableAt ℝ gapSpin p := by
  rcases h with h | h
  · have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.snd
    have hc := Real.contDiff_cos.comp (contDiff_gapPhase.comp hh)
    have hs := Real.contDiff_sin.comp (contDiff_gapPhase.comp hh)
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 - 1 / 2 := contDiff_fst.sub contDiff_const
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 - 5 / 8 :=
      contDiff_snd.fst.sub contDiff_const
    refine (((contDiff_const (c := (1 / 2 : ℝ))).add (ha.mul hc) |>.sub
      ((contDiff_const (c := (4 : ℝ))).mul hb |>.mul hs)).prodMk
      ((((contDiff_const (c := (5 / 8 : ℝ))).add (hb.mul hc)).add
        ((ha.div_const 4).mul hs)).prodMk contDiff_snd.snd)).differentiable
      (by simp) p |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1 - 5 / 8|)
      continuous_const).mem_nhds h] with q hq
    exact if_pos hq
  · exact differentiableAt_id.congr_of_eventuallyEq (gapSpin_eq_id (Or.inl h))

/-- The image of a figure under two maps that are differentiable at its points. -/
theorem figureMap_map {f f' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T : Figure C}
    (h : ∀ z ∈ T.1, DifferentiableAt ℝ f z.1 ∧ DifferentiableAt ℝ f' (f z.1)) :
    (T.map f).map f' = T.map (f' ∘ f) := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' T.1) = _ '' T.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    rw [fderiv_comp z.1 (h z hz).2 (h z hz).1]
    rfl
  · show _ '' (_ '' T.2) = _ '' T.2
    rw [image_image]
    rfl

/-- Where the turn of the column is the identity the straight ribbons are kept. -/
theorem map_gapSpin_of_heights {F : Figure C} {I : Set ℝ} (hF : F.1 = footSegments X j I)
    (hI : ∀ t ∈ I, t < 5 / 8 ∨ 7 / 8 < t) : (F.map gapSpin).1 = F.1 := by
  refine (image_congr fun z hz => ?_).trans (image_id _)
  rw [hF] at hz
  obtain ⟨n, -, t, ht, x, -, y, -, w, rfl⟩ := hz
  have e := gapSpin_eq_id (p := (1 / 2, gapFoot g j n, t)) (Or.inr (hI t ht))
  rw [e.eq_of_nhds, e.fderiv_eq, fderiv_id]
  rfl

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The straight ribbons over the coupon in the window. -/
theorem fst_figure_windowCoupon {a w t h : ℝ} (hw : 0 < w) (hh : 0 < h) (ha : 0 < a)
    (haw : a + w < 1) (ht : 0 < t) (hth : t + h < 1)
    (hwin : ∀ b ∈ (gapBoundary X j).pts, b.1.2 ∈ Ioo a (a + w))
    (f : (Boundary.empty : Boundary C).evalObj ⟶ (gapBoundary X j).evalObj) :
    (windowCoupon (isCentred_gapBoundary X j) f hw hh ha haw ht hth hwin).figure.1 =
      footSegments X j (Icc (t + h) 1) := by
  set B := gapBoundary X j
  have h1 : 0 < 1 - (t + h) := sub_pos.2 hth
  ext z
  constructor
  · rintro ⟨r, s, hs, x, hx, y, hy, c, rfl⟩
    obtain ⟨n, hn, e⟩ := (pts_gapBoundary X j ▸ B.mem_pointList.1 (List.get_mem _ r) :)
    refine ⟨n, hn, t + h + (1 - (t + h)) * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩,
      x * (1 - (t + h)), mul_pos hx h1, y, hy, c * (1 - (t + h)), ?_⟩
    have e1 : B.pointList.get r = ((1 / 2, gapFoot g j n), (1, 0), footLabel X n) := e.symm
    simp only [windowCoupon, crownGraph, deriv_vsegment, vsegment, Prod.smul_mk, smul_eq_mul,
      mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add]
    erw [e1]
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl)
    show _ = (_ : ℝ)
    ring
  · rintro ⟨n, hn, u, ⟨hu1, hu2⟩, x, hx, y, hy, c, rfl⟩
    obtain ⟨r, hr⟩ := List.get_of_mem (B.mem_pointList.2
      (show ((1 / 2, gapFoot g j n), (1, 0), footLabel X n) ∈ B.pts by
        rw [pts_gapBoundary]; exact ⟨n, hn, rfl⟩))
    refine ⟨r, (u - (t + h)) / (1 - (t + h)), ⟨div_nonneg (by linarith) h1.le,
      (div_le_one h1).2 (by linarith)⟩, x / (1 - (t + h)), div_pos hx h1, y, hy,
      c / (1 - (t + h)), ?_⟩
    simp only [windowCoupon, crownGraph, deriv_vsegment, vsegment, Prod.smul_mk, smul_eq_mul,
      mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add]
    erw [hr]
    have hne := h1.ne'
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_))
      (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl)) <;>
    · show _ = (_ : ℝ)
      field_simp
      try ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over a juxtaposition. -/
theorem cylinder_tensor (A B : Boundary C) :
    (A.tensor B).cylinder = A.cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
      B.cylinder.map (Block.tube fun _ => Block.rHalf) := by
  have h := Boundary.cylinder_eq_iSup ![A, B] ![Block.lHalf, Block.rHalf]
    (Boundary.tensor_pts_eq_iUnion A B)
  rw [iSup_fin_two] at h
  exact h

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The turning layer in the upper half of the column is the straight one, turned. -/
theorem fst_map_turnLayer :
    ∃ φ : ℝ → ℝ, IsRestingAngle φ ∧ φ 0 = 0 ∧ φ 1 = 2 * Real.pi ∧
      ∀ {A D : Boundary C} {col : Fin 2 → C × Bool} (_ : gapBoundary X j =
        A.tensor ((pairBoundary col).tensor D)),
      ((A.cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
        (((pairBoundary col).tubeFigure fun t => Block.spin 1 (φ t)).map
            (Block.tube fun _ => Block.lHalf) ⊔
          D.cylinder.map (Block.tube fun _ => Block.rHalf)).map
            (Block.tube fun _ => Block.rHalf)).map (squeeze true)).1 =
      (((gapBoundary X j).cylinder.map (squeeze true)).map gapSpin).1 := by
  set φ : ℝ → ℝ := fun t => gapPhase ((level true + t) / 2)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_gapPhase.comp ((contDiff_const.add contDiff_id).div_const 2)
  have hl : ∀ t ≤ (1 / 4 : ℝ), φ t = 0 := fun t ht =>
    gapPhase_of_le (by simp only [level, if_true]; linarith)
  have hu : ∀ t ≥ (3 / 4 : ℝ), φ t = 2 * Real.pi := fun t ht =>
    gapPhase_of_ge (by simp only [level, if_true]; linarith)
  refine ⟨φ, ⟨hφ, 1 / 4, by norm_num, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩, hl 0 (by norm_num),
    hu 1 (by norm_num), fun {A D col} hB => ?_⟩
  · simp [hl t ht, hl 0 (by norm_num)]
  · simp [hu t (by linarith), hu 1 (by norm_num)]
  have hcst : ∀ m : Block, Differentiable ℝ (Block.tube fun _ => m) := fun m =>
    (Block.contDiff_tube_const m).differentiable (by simp)
  have hsq : Differentiable ℝ (squeeze true) := (contDiff_squeeze true).differentiable (by simp)
  have hQ : ContDiff ℝ ∞ fun t => Block.spin 1 (φ t) := by
    have hc := Real.contDiff_cos.comp hφ
    have hs := Real.contDiff_sin.comp hφ
    exact ((contDiff_const.sub ((contDiff_const.mul (hc.sub hs)).div_const 2)).prodMk
      (contDiff_const.sub ((contDiff_const.mul (hs.add hc)).div_const 2))).prodMk
        (((contDiff_const.mul hc).prodMk (contDiff_const.mul hs)).prodMk
          ((contDiff_const.mul hs).neg.prodMk (contDiff_const.mul hc)))
  have hpts : ∀ F : Figure C, (∀ z ∈ F.1, 1 / 10 < |z.1.2.1 - 5 / 8|) →
      (F.map gapSpin).1 = F.1 := fun F h => by
    refine (image_congr fun z hz => ?_).trans (image_id _)
    have e := gapSpin_eq_id (Or.inl (h z hz))
    rw [e.eq_of_nhds, e.fderiv_eq, fderiv_id]
    rfl
  have hsquare : ∀ (F : Boundary C) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      z ∈ F.cylinder.1 → z.1.2.1 ∈ Ioo (0 : ℝ) 1 := by
    rintro F _ ⟨a, ha, t, -, x, -, y, -, w, rfl⟩
    exact (F.mem_openSquare a ha).2
  have hP : ∀ z ∈ (pairBoundary col).cylinder.1, z.1.1 = 1 / 2 ∧
      |z.1.2.1 - 1 / 2| = 1 / 5 := by
    rintro _ ⟨_, ⟨n, hn, rfl⟩, t, -, x, -, y, -, w, rfl⟩
    refine ⟨rfl, ?_⟩
    dsimp only
    split_ifs <;> norm_num
  rw [hB, cylinder_tensor, cylinder_tensor, Figure.map_sup, Figure.map_sup, Figure.map_sup,
    Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup]
  simp only [Prod.fst_sup]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · refine (hpts _ ?_).symm
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hsquare A z hz
    show 1 / 10 < |(Block.tube (fun _ => Block.lHalf) z.1).2.1 - 5 / 8|
    simp only [Block.tube, Block.lHalf, Block.app_rect]
    rw [lt_abs]; right; linarith
  · show ((((((pairBoundary col).cylinder.map (Block.tube fun t => Block.spin 1 (φ t))).map
      (Block.tube fun _ => Block.lHalf)).map (Block.tube fun _ => Block.rHalf)).map
        (squeeze true)).1) = _
    rw [Figure.map_map ((Block.contDiff_tube hQ).differentiable (by simp)) (hcst _),
      Figure.map_map ((hcst _).comp ((Block.contDiff_tube hQ).differentiable (by simp))) (hcst _),
      Figure.map_map ((hcst _).comp ((hcst _).comp
        ((Block.contDiff_tube hQ).differentiable (by simp)))) hsq,
      Figure.map_map (hcst _) (hcst _), Figure.map_map ((hcst _).comp (hcst _)) hsq,
      figureMap_map]
    swap
    · intro z hz
      refine ⟨hsq.comp ((hcst _).comp (hcst _)) _, differentiableAt_gapSpin (Or.inl ?_)⟩
      simp only [Function.comp_apply, squeeze, Block.tube, Block.lHalf, Block.rHalf,
        Block.app_rect]
      obtain ⟨-, h2⟩ := hP z hz
      rw [show 1 / 2 + 1 / 2 * (0 + 1 / 2 * z.1.2.1) - 5 / 8 = (z.1.2.1 - 1 / 2) / 4 by ring,
        abs_div, h2]
      norm_num
    refine congrArg Prod.fst (Figure.map_congr (fun z hz => ?_) (fun w hw => hw.elim))
    have ho : IsOpen {p : ℝ × ℝ × ℝ | |p.2.1 - 1 / 2| < 2 / 5} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds (show |z.1.2.1 - 1 / 2| < 2 / 5 by rw [(hP z hz).2]; norm_num)]
      with p hp
    have hq : |1 / 2 + 1 / 2 * (0 + 1 / 2 * p.2.1) - 5 / 8| < 1 / 10 := by
      rw [show 1 / 2 + 1 / 2 * (0 + 1 / 2 * p.2.1) - 5 / 8 = (p.2.1 - 1 / 2) / 4 by ring, abs_div]
      norm_num
      linarith [show |p.2.1 - 1 / 2| < 2 / 5 from hp]
    have hq' : |((squeeze true ∘ (Block.tube fun _ => Block.rHalf) ∘
        Block.tube fun _ => Block.lHalf) p).2.1 - 5 / 8| < 1 / 10 := by
      simpa [squeeze, Block.tube, Block.lHalf, Block.rHalf, Block.app_rect] using hq
    show _ = gapSpin _
    rw [gapSpin, if_pos hq']
    simp only [Function.comp_apply, squeeze, Block.tube, Block.lHalf, Block.rHalf, Block.app_rect]
    simp only [Block.app, Block.spin]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [φ] <;> ring
  · refine (hpts _ ?_).symm
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hsquare D z hz
    show 1 / 10 < |(Block.tube (fun _ => Block.rHalf)
      (Block.tube (fun _ => Block.rHalf) z.1)).2.1 - 5 / 8|
    simp only [Block.tube, Block.rHalf, Block.app_rect]
    rw [lt_abs]; left; linarith

/-- The column of a stack of a coupon in a window and an upper half. -/
theorem fst_drawingColumn_gap {a w t h : ℝ} (hw : 0 < w) (hh : 0 < h) (ha : 0 < a)
    (haw : a + w < 1) (ht : 0 < t) (hth : t + h < 1)
    (hwin : ∀ b ∈ (gapBoundary X j).pts, b.1.2 ∈ Ioo a (a + w))
    (f : (Boundary.empty : Boundary C).evalObj ⟶ (gapBoundary X j).evalObj)
    {U : Diagram (gapBoundary X j) (gapBoundary X j)}
    {H : Diagram Boundary.empty (gapBoundary X j)}
    (hH : (windowCoupon (isCentred_gapBoundary X j) f hw hh ha haw ht hth hwin).IsStack U H)
    {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hS : ∀ (F : Figure C) (I : Set ℝ), F.1 = footSegments X j I →
      (∀ s ∈ I, s < 5 / 8 ∨ 7 / 8 < s) → (F.map S).1 = F.1)
    (hmem : ∀ n < 2 * (g + 1), ∀ s ∈ Ioc (-1 : ℝ) 2, (S (1 / 2, gapFoot g j n, s)).2.2 = s ∧
      ((S (1 / 2, gapFoot g j n, s)).1, (S (1 / 2, gapFoot g j n, s)).2.1) ∈ unitSquare)
    (hU : (U.figure.map (squeeze true)).1 =
      (((gapBoundary X j).cylinder.map (squeeze true)).map S).1) :
    (drawingColumn Boundary.empty (gapBoundary X j) H.figure).1 =
      (Figure.map S ((footSegments X j (Ico ((t + h) / 2) 2), ∅) : Figure C)).1 := by
  have hlow : (((windowCoupon (isCentred_gapBoundary X j) f hw hh ha haw ht hth hwin).figure.map
      (squeeze false)).1 : Set _) = footSegments X j (Icc ((t + h) / 2) (1 / 2)) := by
    rw [map_footSegments (c₀ := 0) (c₁ := 1 / 2) (by norm_num)
      (fun p => by simp [squeeze, level]; ring)
      (fst_figure_windowCoupon hw hh ha haw ht hth hwin f)]
    congr 1
    rw [show (fun s : ℝ => 0 + 1 / 2 * s) = fun s => (1 / 2 : ℝ) * s from
        funext fun s => zero_add _,
      image_mul_left_Icc (by norm_num) hth.le]
    congr 1 <;> ring
  have hmid : (((gapBoundary X j).cylinder.map (squeeze true)).1 : Set _) =
      footSegments X j (Icc (1 / 2) 1) := by
    rw [map_footSegments (c₀ := 1 / 2) (c₁ := 1 / 2) (by norm_num)
      (fun p => by simp [squeeze, level]; ring) fst_cylinder_gapBoundary]
    congr 1
    rw [show (fun s : ℝ => 1 / 2 + 1 / 2 * s) =
      (fun s => 1 / 2 + s) ∘ fun s => (1 / 2 : ℝ) * s from rfl, image_comp,
      image_mul_left_Icc (by norm_num) zero_le_one, image_const_add_Icc]
    norm_num
  have htop : (((gapBoundary X j).cylinder.map (shift 1)).1 : Set _) =
      footSegments X j (Icc 1 2) := by
    rw [map_footSegments (c₀ := 1) (c₁ := 1) one_pos
      (fun p => by simp [shift]; ring) fst_cylinder_gapBoundary]
    congr 1
    simp only [one_mul, image_const_add_Icc]
    norm_num
  have hbot : ((Boundary.empty : Boundary C).cylinder.map (shift (-1))).1 = ∅ := by
    simp [Boundary.cylinder, Boundary.empty, Figure.map]
  have h2 : (t + h) / 2 ≤ 1 / 2 := by linarith
  have hS' : ∀ s, s ∈ Icc ((t + h) / 2) (1 / 2) → s < 5 / 8 ∨ 7 / 8 < s := fun s hs =>
    Or.inl (by linarith [hs.2])
  have e1 := hS ((windowCoupon (isCentred_gapBoundary X j) f hw hh ha haw ht hth hwin).figure.map
    (squeeze false)) _ hlow hS'
  have e3 := hS ((gapBoundary X j).cylinder.map (shift 1)) _ htop fun s hs =>
    Or.inr (by linarith [hs.1])
  have hall : ((Boundary.empty : Boundary C).cylinder.map (shift (-1))).1 ∪ H.figure.1 ∪
      ((gapBoundary X j).cylinder.map (shift 1)).1 =
      (Figure.map S ((footSegments X j (Icc ((t + h) / 2) 2), ∅) : Figure C)).1 := by
    rw [hbot, empty_union, hH.1, hU, ← e1, ← e3]
    simp only [Figure.map] at hlow hmid htop ⊢
    rw [hlow, hmid, htop, ← image_union, ← image_union, ← footSegments_union,
      ← footSegments_union, Icc_union_Icc_eq_Icc h2 (by norm_num : (1 / 2 : ℝ) ≤ 1),
      Icc_union_Icc_eq_Icc (h2.trans (by norm_num)) (by norm_num : (1 : ℝ) ≤ 2)]
  show {z ∈ _ | _} = _
  rw [hall]
  ext z
  simp only [mem_ofPred_eq, Figure.map, mem_image]
  constructor
  · rintro ⟨⟨_, ⟨n, hn, s, hs, x, hx, y, hy, c, rfl⟩, rfl⟩, hz⟩
    refine ⟨_, ⟨n, hn, s, ⟨hs.1, ?_⟩, x, hx, y, hy, c, rfl⟩, rfl⟩
    have := hz.2.2
    rwa [(hmem n hn s ⟨by linarith [hs.1], hs.2⟩).1] at this
  · rintro ⟨_, ⟨n, hn, s, hs, x, hx, y, hy, c, rfl⟩, rfl⟩
    have hs' : s ∈ Ioc (-1 : ℝ) 2 := ⟨by linarith [hs.1], hs.2.le⟩
    refine ⟨⟨_, ⟨n, hn, s, ⟨hs.1, hs.2.le⟩, x, hx, y, hy, c, rfl⟩, rfl⟩, (hmem n hn s hs').2, ?_⟩
    rw [(hmem n hn s hs').1]
    exact ⟨hs'.1, hs.2⟩

theorem gapSpin_foot {n : ℕ} (hn : n < 2 * (g + 1)) (s : ℝ) :
    (gapSpin (1 / 2, gapFoot g j n, s)).2.2 = s ∧
      ((gapSpin (1 / 2, gapFoot g j n, s)).1, (gapSpin (1 / 2, gapFoot g j n, s)).2.1) ∈
        unitSquare := by
  obtain ⟨h0, h1⟩ := (gapFoot_spec j hn).2
  simp only [unitSquare, mem_prod, mem_Icc, gapSpin]
  split_ifs with h
  · obtain ⟨ha, hb⟩ := abs_lt.1 h
    have hs := abs_le.1 (Real.abs_sin_le_one (gapPhase s))
    have hc := abs_le.1 (Real.abs_cos_le_one (gapPhase s))
    refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith
  · exact ⟨rfl, ⟨by norm_num, by norm_num⟩, h0.le, h1.le⟩

end DefectTQFT.HandlebodyModel

end
