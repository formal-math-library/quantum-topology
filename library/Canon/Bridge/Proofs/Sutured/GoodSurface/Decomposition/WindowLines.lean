/-
The lines of a window on the boundary of the cut.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.CutBoundary
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Gaps
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Shear

/-!
# Windows on the boundary of the cut

In a window the boundary of the cut is ruled by lines, one through each gap between neighbouring
levels: from depth on the lower copy, up the boundary of `M`, into depth on the upper copy.  On a
line the annuli and the parts that are to become `R±` are given by thresholds in the parameter,
before and after a shear.

## Main definitions

* `Sutured.GoodSurface.Window.IsGap`, `Sutured.GoodSurface.gapPoint`
* `Sutured.GoodSurface.Window.Bend.movedPart`: the parts seen before the shear.

## Main results

* `Sutured.GoodSurface.Window.exists_gapPoint_eq`: the lines fill the boundary of the cut there.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.GoodSurface

/-- The point of the line through the gap `[lo, hi]`. -/
def gapPoint (lo hi : ℝ) (q : ℝ × ℝ) : EuclideanHalfSpace 3 :=
  point (gapDepth (hi - lo) (decide (lo ≠ -100)) (decide (hi ≠ 100)) q.2) q.1
    (lo + gapRise (hi - lo) (decide (lo ≠ -100)) (decide (hi ≠ 100)) q.2)

theorem gapPoint_coords {lo hi : ℝ} (h : lo < hi) (q : ℝ × ℝ) :
    (gapPoint lo hi q).1 0 = gapDepth (hi - lo) (decide (lo ≠ -100)) (decide (hi ≠ 100)) q.2 ∧
      (gapPoint lo hi q).1 1 = q.1 ∧ (gapPoint lo hi q).1 2 =
        lo + gapRise (hi - lo) (decide (lo ≠ -100)) (decide (hi ≠ 100)) q.2 := by
  simp [gapPoint, max_eq_left (gapDepth_nonneg _ _ (sub_pos.2 h) q.2)]

theorem continuous_gapPoint (lo hi : ℝ) : Continuous (gapPoint lo hi) := by
  refine (𝓡∂ 3).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  exacts [((continuous_gapDepth _ _ _).comp continuous_snd).max continuous_const, continuous_fst,
    continuous_const.add ((continuous_gapRise _ _ _).comp continuous_snd)]

theorem injective_gapPoint {lo hi : ℝ} (h : lo < hi) : Injective (gapPoint lo hi) := by
  intro q q' e
  obtain ⟨a₀, a₁, a₂⟩ := gapPoint_coords h q
  obtain ⟨b₀, b₁, b₂⟩ := gapPoint_coords h q'
  rw [e] at a₀ a₁ a₂
  exact Prod.ext (a₁.symm.trans b₁) (gap_injective _ _ (sub_pos.2 h)
    (Prod.ext (a₀.symm.trans b₀) (add_left_cancel (a₂.symm.trans b₂))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

namespace Window

variable (W : Window S)

theorem levels_apart {c c' : ℝ} (hc : c ∈ W.levels) (hc' : c' ∈ W.levels) (h : c ≠ c') :
    4 * W.width < |c - c'| :=
  lt_trans (by nlinarith [W.width_pos, W.one_lt_margin]) (W.separated hc hc' h)

theorem level_apart_stratum {c b : ℝ} (hc : c ∈ W.levels) (hb : b ∈ ({-1, 0, 1} : Set ℝ)) :
    4 * W.width < |c - b| :=
  lt_trans (by nlinarith [W.width_pos, W.one_lt_margin]) (W.separated_strata c hc b hb)

theorem width_lt_one {c : ℝ} (hc : c ∈ W.levels) : W.width < 1 := by
  have h := W.level_apart_stratum hc (b := 0) (by simp)
  rw [sub_zero] at h
  linarith [W.abs_level_le c hc]

/-- The product neighbourhood in the window. -/
theorem exists_tube_iff (x : EuclideanHalfSpace 3) {t : ℝ} (ht : |t| < W.margin) :
    (∃ p, S.tube (p, t) = W.chart x) ↔ ∃ c ∈ W.levels, x.1 2 = c + W.width * t := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨x₀, hx₀⟩ := (W.tube_mem_iff p t ht).1 (hp ▸ mem_range_self x)
    refine ⟨x₀.1 2, (W.mem_carrier_iff x₀).1 (hx₀ ▸ ⟨(p, 0), rfl, rfl⟩), ?_⟩
    rw [W.tube_eq p x₀ t ht hx₀] at hp
    rw [← W.isOpenEmbedding.injective hp]
    simp [raise, max_eq_left x₀.2]
  · rintro ⟨c, hc, he⟩
    obtain ⟨⟨p, t'⟩, ht' : t' = 0, hp⟩ := (W.mem_carrier_iff (raise x (-(W.width * t)))).2
      (show (raise x (-(W.width * t))).1 2 ∈ W.levels by simpa [raise, he] using hc)
    subst ht'
    refine ⟨p, ?_⟩
    rw [W.tube_eq p _ t ht hp.symm, raise_raise, neg_add_cancel, raise_zero]

theorem chart_mem_side_iff (x : EuclideanHalfSpace 3) (σ : ℤˣ) :
    W.chart x ∈ S.side σ ↔ ∃ c ∈ W.levels, x.1 2 = c - ((σ : ℤ) : ℝ) * W.width := by
  rw [S.mem_side_iff, W.exists_tube_iff x]
  · simp [mul_comm W.width, sub_eq_add_neg]
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using W.one_lt_margin

theorem chart_mem_cut_iff (x : EuclideanHalfSpace 3) :
    W.chart x ∈ S.cut ↔ ∀ c ∈ W.levels, W.width ≤ |x.1 2 - c| := by
  rw [DecomposingSurface.cut, mem_compl_iff, ← not_iff_not]
  simp only [not_not, not_forall, not_le, exists_prop, mem_image, Prod.exists, mem_ofPred_eq]
  constructor
  · rintro ⟨p, t, ht, hp⟩
    have ht' : |t| < 1 := abs_lt.2 ht
    obtain ⟨c, hc, e⟩ := (W.exists_tube_iff x (ht'.trans W.one_lt_margin)).1 ⟨p, hp⟩
    refine ⟨c, hc, ?_⟩
    rw [e, add_sub_cancel_left, abs_mul, abs_of_pos W.width_pos]
    exact mul_lt_of_lt_one_right W.width_pos ht'
  · rintro ⟨c, hc, h⟩
    have ht : |(x.1 2 - c) / W.width| < 1 := by
      rwa [abs_div, abs_of_pos W.width_pos, div_lt_one W.width_pos]
    obtain ⟨p, hp⟩ := (W.exists_tube_iff x (ht.trans W.one_lt_margin)).2
      ⟨c, hc, by rw [mul_div_cancel₀ _ W.width_pos.ne']; ring⟩
    exact ⟨p, _, abs_lt.1 ht, hp⟩

theorem chart_mem_boundary_iff (hT : γ.tori = ∅) (x : EuclideanHalfSpace 3) :
    W.chart x ∈ (𝓡∂ 3).boundary M ↔ x.1 0 = 0 := by
  constructor
  · intro h
    rw [γ.boundary_eq, hT, union_empty] at h
    rcases h with (h | h) | h
    · exact ((W.mem_rPlus_iff x).1 h).1
    · exact ((W.mem_rMinus_iff x).1 h).1
    · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
      exact ((W.mem_annuli_iff x).1 (mem_iUnion.2 ⟨i, q, Ioo_subset_Icc_self hq, e⟩)).1
  · intro h
    rcases le_total |x.1 2| 1 with h' | h'
    · obtain ⟨i, q, -, e⟩ := mem_iUnion.1 ((W.mem_annuli_iff x).2 ⟨h, h'⟩)
      exact e ▸ γ.collar_subset i (mem_range_self q)
    · rcases le_abs'.1 h' with h' | h'
      exacts [γ.boundary_eq.superset (.inl (.inl (.inr ((W.mem_rMinus_iff x).2 ⟨h, h'⟩)))),
        γ.boundary_eq.superset (.inl (.inl (.inl ((W.mem_rPlus_iff x).2 ⟨h, h'⟩))))]

/-- A gap between neighbouring levels, capped at `±100`. -/
structure IsGap (lo hi : ℝ) : Prop where
  lt : lo < hi
  low : lo = -100 ∨ ∃ c ∈ W.levels, lo = c + W.width
  high : hi = 100 ∨ ∃ c ∈ W.levels, hi = c - W.width
  free : ∀ c ∈ W.levels, c + W.width ≤ lo ∨ hi ≤ c - W.width

variable {W} {lo hi : ℝ} (g : W.IsGap lo hi) (q : ℝ × ℝ)
include g

theorem IsGap.bounds :
    (lo ≠ -100 → lo ≤ (gapPoint lo hi q).1 2) ∧ (hi ≠ 100 → (gapPoint lo hi q).1 2 ≤ hi) := by
  rw [(gapPoint_coords g.lt q).2.2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · linarith [le_gapRise (decide (lo ≠ -100)) (decide (hi ≠ 100)) (sub_pos.2 g.lt) q.2 (by simpa)]
  · linarith [gapRise_le (decide (lo ≠ -100)) (decide (hi ≠ 100)) (sub_pos.2 g.lt) q.2 (by simpa)]

theorem IsGap.mem_cut : W.chart (gapPoint lo hi q) ∈ S.cut := by
  refine (W.chart_mem_cut_iff _).2 fun c hc => ?_
  obtain ⟨h₁, h₂⟩ := g.bounds q
  have := abs_le.1 (W.abs_level_le c hc)
  have := W.width_lt_one hc
  have := W.width_pos
  rcases g.free c hc with h | h
  · have := h₁ fun e => by linarith
    exact le_trans (by linarith) (le_abs_self _)
  · have := h₂ fun e => by linarith
    exact le_trans (by linarith) (neg_le_abs _)

theorem IsGap.mem_side_one_iff : W.chart (gapPoint lo hi q) ∈ S.side 1 ↔
    decide (hi ≠ 100) = true ∧
      gapRise (hi - lo) (decide (lo ≠ -100)) (decide (hi ≠ 100)) q.2 = hi - lo := by
  rw [W.chart_mem_side_iff, decide_eq_true_eq]
  obtain ⟨h₁, h₂⟩ := g.bounds q
  simp only [Units.val_one, Int.cast_one, one_mul]
  constructor
  · rintro ⟨c, hc, e⟩
    have := abs_le.1 (W.abs_level_le c hc)
    have := W.width_lt_one hc
    have := W.width_pos
    rcases g.free c hc with h | h
    · have := h₁ fun e' => by linarith
      exfalso
      linarith
    · have hne : hi ≠ 100 := fun e' => by linarith
      refine ⟨hne, ?_⟩
      have := h₂ hne
      rw [(gapPoint_coords g.lt q).2.2] at this e
      linarith
  · rintro ⟨hne, e⟩
    obtain ⟨c, hc, ec⟩ := g.high.resolve_left hne
    refine ⟨c, hc, ?_⟩
    rw [(gapPoint_coords g.lt q).2.2, e]
    linarith

theorem IsGap.mem_side_neg_one_iff : W.chart (gapPoint lo hi q) ∈ S.side (-1) ↔
    decide (lo ≠ -100) = true ∧
      gapRise (hi - lo) (decide (lo ≠ -100)) (decide (hi ≠ 100)) q.2 = 0 := by
  rw [W.chart_mem_side_iff, decide_eq_true_eq]
  obtain ⟨h₁, h₂⟩ := g.bounds q
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
  constructor
  · rintro ⟨c, hc, e⟩
    have := abs_le.1 (W.abs_level_le c hc)
    have := W.width_lt_one hc
    have := W.width_pos
    rcases g.free c hc with h | h
    · have hne : lo ≠ -100 := fun e' => by linarith
      refine ⟨hne, ?_⟩
      have := h₁ hne
      rw [(gapPoint_coords g.lt q).2.2] at this e
      linarith
    · have := h₂ fun e' => by linarith
      exfalso
      linarith
  · rintro ⟨hne, e⟩
    obtain ⟨c, hc, ec⟩ := g.low.resolve_left hne
    refine ⟨c, hc, ?_⟩
    rw [(gapPoint_coords g.lt q).2.2, e]
    linarith

theorem IsGap.mem_cutBoundary (hT : γ.tori = ∅) : W.chart (gapPoint lo hi q) ∈ S.cutBoundary := by
  rcases gap_cases (decide (lo ≠ -100)) (decide (hi ≠ 100)) (sub_pos.2 g.lt) q.2 with
    ⟨h, -⟩ | ⟨hl, -, -, e⟩ | ⟨hh, -, -, e⟩
  · exact Or.inl ⟨g.mem_cut q,
      (W.chart_mem_boundary_iff hT _).2 ((gapPoint_coords g.lt q).1.trans h)⟩
  · exact Or.inr (Or.inr ((g.mem_side_neg_one_iff q).2 ⟨hl, e⟩))
  · exact Or.inr (Or.inl ((g.mem_side_one_iff q).2 ⟨hh, e⟩))

/-- The thresholds, shifted down by `G`, in the parameter of a line. -/
theorem IsGap.threshold_iffs {G : ℝ} (hG : |G| ≤ 5) :
    ((gapPoint lo hi q).1 0 = 0 ∧ (gapPoint lo hi q).1 2 ∈ Icc (-1 - G) (1 - G) ↔
      q.2 ∈ Icc 0 (hi - lo) ∧ q.2 ∈ Icc (1 - lo - G - 2) (1 - lo - G)) ∧
    (((gapPoint lo hi q).1 0 = 0 ∧ 1 - G ≤ (gapPoint lo hi q).1 2) ∨
        W.chart (gapPoint lo hi q) ∈ S.side 1 ↔ upperEnd (hi - lo) (1 - lo - G) ≤ q.2) ∧
    (((gapPoint lo hi q).1 0 = 0 ∧ (gapPoint lo hi q).1 2 ≤ -1 - G) ∨
        W.chart (gapPoint lo hi q) ∈ S.side (-1) ↔ q.2 ≤ lowerEnd (hi - lo) (1 - lo - G)) := by
  obtain ⟨e₀, -, e₂⟩ := gapPoint_coords g.lt q
  have hG' := abs_le.1 hG
  have hL := sub_pos.2 g.lt
  have hlow : decide (lo ≠ -100) = false → 2 < 1 - lo - G := fun h => by
    simp only [decide_eq_false_iff_not, not_not] at h
    linarith
  have hhigh : decide (hi ≠ 100) = false → 1 - lo - G < hi - lo := fun h => by
    simp only [decide_eq_false_iff_not, not_not] at h
    linarith
  rw [g.mem_side_one_iff, g.mem_side_neg_one_iff,
    ← gap_annulus_iff _ _ hL q.2 hlow hhigh, ← gap_plus_iff _ _ hL q.2 hlow hhigh,
    ← gap_minus_iff _ _ hL q.2 hlow hhigh, e₀, e₂]
  simp only [mem_Icc]
  refine ⟨and_congr_right fun _ => ?_, or_congr_left (and_congr_right fun _ => ?_),
    or_congr_left (and_congr_right fun _ => ?_)⟩ <;> constructor <;> intro h
  all_goals first
    | linarith
    | exact ⟨by linarith [h.1], by linarith [h.2]⟩

omit g q

variable (W) in
/-- The lines fill the boundary of the cut in the window. -/
theorem exists_gapPoint_eq (hT : γ.tori = ∅) {J : Type} {lo hi : J → ℝ}
    (hg : ∀ j, W.IsGap (lo j) (hi j))
    (hall : ∀ v, (∀ c ∈ W.levels, W.width ≤ |v - c|) →
      ∃ j, (lo j ≤ v ∨ lo j = -100) ∧ (v ≤ hi j ∨ hi j = 100))
    {x : EuclideanHalfSpace 3} (hx : W.chart x ∈ S.cutBoundary) :
    ∃ j q, gapPoint (lo j) (hi j) q = x ∧ q.1 = x.1 1 := by
  obtain ⟨j, hl, hh⟩ := hall _ ((W.chart_mem_cut_iff x).1 (S.cutBoundary_subset_cut hx))
  have g := hg j
  have hL := sub_pos.2 g.lt
  have key : ∀ s, gapDepth (hi j - lo j) (decide (lo j ≠ -100)) (decide (hi j ≠ 100)) s = x.1 0 →
      lo j + gapRise (hi j - lo j) (decide (lo j ≠ -100)) (decide (hi j ≠ 100)) s = x.1 2 →
      ∃ j q, gapPoint (lo j) (hi j) q = x ∧ q.1 = x.1 1 := fun s h₀ h₂ => by
    refine ⟨j, (x.1 1, s), ?_, rfl⟩
    rw [gapPoint, h₀, h₂, point_coords]
  rcases hx with ⟨-, hb⟩ | hs | hs
  · rw [W.chart_mem_boundary_iff hT] at hb
    have hcases := gap_cases (decide (lo j ≠ -100)) (decide (hi j ≠ 100)) hL (x.1 2 - lo j)
    rcases hcases with ⟨e, e', -⟩ | ⟨h, k, -⟩ | ⟨h, k, -⟩
    · exact key _ (e.trans hb.symm) (by rw [e']; ring)
    · linarith [hl.resolve_right (of_decide_eq_true h)]
    · linarith [hh.resolve_right (of_decide_eq_true h)]
  all_goals
    obtain ⟨c, hc, e⟩ := (W.chart_mem_side_iff x _).1 hs
    have := abs_le.1 (W.abs_level_le c hc)
    have := W.width_lt_one hc
    have := W.width_pos
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      sub_neg_eq_add, one_mul] at e
  · -- on the upper copy
    have hne : hi j ≠ 100 := fun h => by
      rcases g.free c hc with k | k <;> rcases hl with l | l <;> linarith
    have hle := hh.resolve_right hne
    have hhi : hi j = x.1 2 := by
      rcases g.free c hc with k | k <;> rcases hl with l | l <;> linarith
    have hr : 0 ≤ x.1 0 := x.2
    rcases hr.eq_or_lt with hr | hr
    · refine key (hi j - lo j) ?_ ?_
      all_goals
        rcases gap_cases (decide (lo j ≠ -100)) (decide (hi j ≠ 100)) hL (hi j - lo j) with
          ⟨a, b, -⟩ | ⟨-, k, -⟩ | ⟨-, k, -⟩
        · linarith
        all_goals linarith
    · refine key (hi j - lo j + x.1 0) ?_ ?_
      all_goals
        rcases gap_cases (decide (lo j ≠ -100)) (decide (hi j ≠ 100)) hL (hi j - lo j + x.1 0) with
          ⟨-, -, -, k⟩ | ⟨-, k, -⟩ | ⟨-, -, a, b⟩
        · linarith [k (decide_eq_true hne)]
        · linarith
        · linarith
  · -- on the lower copy
    have hne : lo j ≠ -100 := fun h => by
      rcases g.free c hc with k | k <;> rcases hh with l | l <;> linarith
    have hle := hl.resolve_right hne
    have hlo : lo j = x.1 2 := by
      rcases g.free c hc with k | k <;> rcases hh with l | l <;> linarith
    have hr : 0 ≤ x.1 0 := x.2
    rcases hr.eq_or_lt with hr | hr
    · refine key 0 ?_ ?_
      all_goals
        rcases gap_cases (decide (lo j ≠ -100)) (decide (hi j ≠ 100)) hL 0 with
          ⟨a, b, -⟩ | ⟨-, k, -⟩ | ⟨-, k, -⟩
        · linarith
        all_goals linarith
    · refine key (-x.1 0) ?_ ?_
      all_goals
        rcases gap_cases (decide (lo j ≠ -100)) (decide (hi j ≠ 100)) hL (-x.1 0) with
          ⟨-, -, k, -⟩ | ⟨-, -, a, b⟩ | ⟨-, k, -⟩
        · linarith [k (decide_eq_true hne)]
        · linarith
        · linarith

namespace Bend

variable (B : W.Bend)

/-- What becomes `R_σ` of the moved surface, seen before the shear. -/
def movedPart (σ : ℤˣ) : Set M :=
  (B.shear ⁻¹' (if σ = 1 then γ.rPlus else γ.rMinus) ∩ S.cut) ∪ S.side σ

theorem shear_chart_of_one_le {x : EuclideanHalfSpace 3} (h : 1 ≤ |x.1 1|) :
    B.shear (W.chart x) = W.chart x := by
  rw [B.shear_chart, shearMap, newHeight, B.height_eq_zero _ h, mul_zero, zero_mul, add_zero,
    point_coords]

/-- The strata seen before the shear. -/
theorem shear_mem_iffs (x : EuclideanHalfSpace 3) :
    (B.shear (W.chart x) ∈ γ.annuli ↔
        x.1 0 = 0 ∧ x.1 2 ∈ Icc (-1 - B.height (x.1 1)) (1 - B.height (x.1 1))) ∧
      (B.shear (W.chart x) ∈ γ.rPlus ↔ x.1 0 = 0 ∧ 1 - B.height (x.1 1) ≤ x.1 2) ∧
      (B.shear (W.chart x) ∈ γ.rMinus ↔ x.1 0 = 0 ∧ x.1 2 ≤ -1 - B.height (x.1 1)) := by
  have hG := abs_le.1 (B.abs_height_le (x.1 1))
  have hten := ten_le_reach
  have hm := B.strictMono_newHeight 0 (x.1 1)
  have ev : ∀ b : ℝ, |b| ≤ 1 → B.newHeight 0 (x.1 1) (b - B.height (x.1 1)) = b := fun b hb => by
    have := abs_le.1 hb
    rw [B.newHeight_eq_add (by simp) (abs_le.2 ⟨by linarith, by linarith⟩), sub_add_cancel]
  have e₁ : B.newHeight 0 (x.1 1) (1 - B.height (x.1 1)) = 1 := ev 1 (by simp)
  have e₂ : B.newHeight 0 (x.1 1) (-1 - B.height (x.1 1)) = -1 := ev (-1) (by simp)
  rw [B.shear_chart, W.mem_annuli_iff, W.mem_rPlus_iff, W.mem_rMinus_iff]
  simp only [shearMap, val_point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val,
    max_eq_left x.2, abs_le, mem_Icc]
  refine ⟨and_congr_right fun h => ?_, and_congr_right fun h => ?_, and_congr_right fun h => ?_⟩ <;>
    rw [h]
  · conv_lhs => rw [← e₂]; rhs; rw [← e₁]
    rw [hm.le_iff_le, hm.le_iff_le]
  · conv_lhs => rw [← e₁]
    rw [hm.le_iff_le]
  · conv_lhs => rw [← e₂]
    rw [hm.le_iff_le]

end Bend

end Window

end Sutured.GoodSurface
