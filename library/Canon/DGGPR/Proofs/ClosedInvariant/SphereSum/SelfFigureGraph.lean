/-
The points of graphs cut along a non-separating sphere crossed by a row.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.FigureCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.LegFigure
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PicturedAlong
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Points of a figure cut with the figures of a row

When the two balls of a figure cut show the coupons with radial legs on a row, the realised
drawings of the two graphs are a graph cut along a non-separating sphere at the places of the row.

## Main results

* `DGGPR.SphereSum.IsSelfFigureCut.centre_notMem`: the centres of the balls are off the graph.
* `DGGPR.SphereSum.IsSelfFigureCut.isSelfGraphCut`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB DGGPR.Spanning
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A point of a leg in Euclidean space. -/
private theorem norm_legPoint (n : ℕ) (j : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    ‖(s • !₂[legPlace n j - 1 / 2, -1, 0] : E3)‖ =
      s * √(1 + (legPlace n j - 1 / 2) ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, EuclideanSpace.norm_eq]
  congr 2
  simp [Fin.sum_univ_three]
  ring

private theorem ofCoords3_legRay (n : ℕ) (j : Fin n) (s : ℝ) :
    Skein.ofCoords3 (s • legRay n j) = s • (!₂[legPlace n j - 1 / 2, -1, 0] : E3) := by
  rw [map_smul]
  congr 1
  rw [Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp [legRay]

/-- The radius of a point of a coupon of a row is positive. -/
private theorem coupon_ne_zero (n : ℕ) (out : Bool) (q : unitSquare) :
    (coneRadius (coneTime out (couponHeight out q.1.2)) /
        √(1 + (couponMargin n + q.1.1 * (1 - 2 * couponMargin n) - 1 / 2) ^ 2)) •
      ((couponMargin n + q.1.1 * (1 - 2 * couponMargin n) - 1 / 2, -1, 0) : ℝ × ℝ × ℝ) ≠ 0 := by
  obtain ⟨-, h3, h4⟩ := q.2
  have ht : coneTime out (couponHeight out q.1.2) ∈ Ioo (0 : ℝ) 1 := by
    rw [coneTime_couponHeight]
    cases out <;> constructor <;> simp <;> linarith
  refine smul_ne_zero (div_ne_zero (coneRadius_pos ht).ne' (Real.sqrt_pos.2 (by positivity)).ne')
    fun h => ?_
  simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h

variable {row : List (C × Bool)} {hrow : row ≠ []} {u : rowObj row ⟶ 𝟙_ C}
  {v : 𝟙_ C ⟶ rowObj row} {M N : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → N.carrier}
  {e : N.carrier → M.carrier} {TX : InManifold C M.orientation} {T : InManifold C N.orientation}

/-- The collar is part of the closed collar. -/
private theorem collarShell_subset : Canon.collarShell ⊆ closedBall (0 : E3) 4 \ ball 0 1 :=
  fun _ hv => ⟨mem_closedBall_zero_iff.2 hv.2.le, fun hb =>
    (mem_ball_zero_iff.1 hb).not_gt hv.1⟩

/-- A coupon of the piece with a point in one of the open balls of radius four lies in that unit
ball. -/
private theorem range_subset_ball {F₁ F₂ : Figure C}
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T F₁ F₂) {w : (unitSquare → N.carrier) × Arrow C}
    (hw : w ∈ T.coupons) :
    (∀ {x}, x ∈ range w.1 → x ∈ φ₁ '' ball 0 4 → range w.1 ⊆ φ₁ '' closedBall 0 1) ∧
      ∀ {x}, x ∈ range w.1 → x ∈ φ₂ '' ball 0 4 → range w.1 ⊆ φ₂ '' closedBall 0 1 := by
  have h14 : ball (0 : E3) 1 ⊆ closedBall 0 4 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  rcases h.coupon_cases hw with h1 | h2 | h3
  · exact ⟨fun _ _ => h1.trans (image_mono ball_subset_closedBall), fun hx hx4 =>
      (disjoint_left.1 h.cut.disjoint (image_mono h14 (h1 hx))
        (image_mono ball_subset_closedBall hx4)).elim⟩
  · exact ⟨fun hx hx4 => (disjoint_left.1 h.cut.disjoint (image_mono ball_subset_closedBall hx4)
      (image_mono h14 (h2 hx))).elim, fun _ _ => h2.trans (image_mono ball_subset_closedBall)⟩
  · exact ⟨fun hx hx4 =>
      (disjoint_left.1 h3 hx (.inl (image_mono ball_subset_closedBall hx4))).elim,
      fun hx hx4 => (disjoint_left.1 h3 hx (.inr (image_mono ball_subset_closedBall hx4))).elim⟩

private theorem turnedPoint_legRay (n : ℕ) (j : Fin n) (s : ℝ) :
    turnedPoint (s • legRay n j) = s • (!₂[legPlace n j - 1 / 2, 1, 0] : E3) := by
  rw [turnedPoint, Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp [legRay]

/-- The turn carries the line of a leg to that of the mirrored leg. -/
private theorem exists_sphereTurn_line (x c : ℝ) (hc : c ^ 2 = 1) {s : ℝ} (hs : 0 < s) :
    ∃ s' : ℝ, 0 < s' ∧ Canon.sphereTurn (s • !₂[x, c, 0]) = s' • (!₂[x, -c, 0] : E3) := by
  have h1 : ‖(s • !₂[x, c, 0] : E3)‖ ^ 2 = s ^ 2 * (x ^ 2 + 1) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, hc]
  refine ⟨4 / (s * (x ^ 2 + 1)), by positivity, ?_⟩
  rw [Canon.sphereTurn, h1]
  ext i
  fin_cases i <;> simp [Canon.ModifiedStrand.mirror_apply_o] <;> field_simp

/-- **The centres of the balls are off the graph of the piece** when the balls show the figures
of a row. -/
theorem IsSelfFigureCut.centre_notMem
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u) (cupFigure row hrow v)) :
    φ₁ 0 ∉ T.support ∧ φ₂ 0 ∉ T.support := by
  have h14 : closedBall (0 : E3) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  constructor <;> rw [InManifold.support_eq_figure] <;> rintro (⟨z, hz, hz0⟩ | hx)
  · obtain ⟨z₀, hz₀, he⟩ := (congrArg Prod.fst h.ball₁).subset
      (show z ∈ {z ∈ T.strands | z.1 ∈ φ₁ '' closedBall 0 4} from
        ⟨hz, 0, mem_closedBall_self (by norm_num), hz0.symm⟩)
    obtain ⟨j, s, ρ, a, l, -, -, hs, rfl⟩ := (mem_capFigure_fst_iff u z₀).1 hz₀
    have he' : φ₁ (Skein.ofCoords3 (s • legRay row.length j)) = φ₁ 0 :=
      (congrArg Sigma.fst he).trans hz0
    have h0 := congrArg (fun p : E3 => p 1) (h.cut.injective.1 he')
    simp [Skein.ofCoords3_apply, legRay] at h0
    rw [h0, zero_mul] at hs
    exact absurd hs.1 (not_le.2 (coneRadius_pos ⟨by norm_num, by norm_num⟩))
  · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    have hsub := (range_subset_ball h hw).1 hxw ⟨0, mem_ball_self (by norm_num), rfl⟩
    obtain ⟨w₀, hw₀, -, hs⟩ := (congrArg Prod.snd h.ball₁).subset
      (show w ∈ {w ∈ T.coupons | ∀ q, w.1 q ∈ φ₁ '' closedBall 0 4} from
        ⟨hw, fun q => image_mono h14 (hsub (mem_range_self q))⟩)
    rw [capFigure_snd, mem_singleton_iff] at hw₀
    subst hw₀
    rw [hs.range_eq] at hxw
    obtain ⟨q, hq⟩ := hxw
    refine coupon_ne_zero row.length false q (RibbonGraphB.injective_ofCoords3 ?_)
    rw [map_zero]
    exact h.cut.injective.1 hq
  · obtain ⟨z₀, hz₀, he⟩ := (congrArg Prod.fst h.ball₂).subset
      (show z ∈ {z ∈ T.strands | z.1 ∈ φ₂ '' closedBall 0 4} from
        ⟨hz, 0, mem_closedBall_self (by norm_num), hz0.symm⟩)
    obtain ⟨j, s, ρ, a, l, -, -, hs, rfl⟩ := (mem_cupFigure_fst_iff v z₀).1 hz₀
    have he' : φ₂ (turnedPoint (s • legRay row.length j)) = φ₂ 0 :=
      (congrArg Sigma.fst he).trans hz0
    have h0 := congrArg (fun p : E3 => p 1) (h.cut.injective.2 he')
    simp [turnedPoint, Skein.ofCoords3_apply, legRay] at h0
    rw [h0, zero_mul] at hs
    exact absurd hs.1 (not_le.2 (coneRadius_pos ⟨by norm_num, by norm_num⟩))
  · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    have hsub := (range_subset_ball h hw).2 hxw ⟨0, mem_ball_self (by norm_num), rfl⟩
    obtain ⟨w₀, hw₀, -, hs⟩ := (congrArg Prod.snd h.ball₂).subset
      (show w ∈ {w ∈ T.coupons | ∀ q, w.1 q ∈ φ₂ '' closedBall 0 4} from
        ⟨hw, fun q => image_mono h14 (hsub (mem_range_self q))⟩)
    rw [cupFigure_snd, mem_singleton_iff] at hw₀
    subst hw₀
    rw [hs.range_eq] at hxw
    obtain ⟨q, hq⟩ := hxw
    refine coupon_ne_zero row.length true q ?_
    have h0 := h.cut.injective.2 hq
    simp only [turnedPoint] at h0
    rw [← map_zero Skein.ofCoords3] at h0
    have h0' := RibbonGraphB.injective_ofCoords3 h0
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h0'
    exact Prod.ext h0'.1 (Prod.ext h0'.2.1 h0'.2.2)

/-- **A figure cut with the figures of a row is a graph cut.** -/
theorem IsSelfFigureCut.isSelfGraphCut
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u) (cupFigure row hrow v))
    {Q : InManifold.Drawing C M.orientation} (RQ : Q.diagram.Realisation) (hQ : Q.graph = TX)
    {R : InManifold.Drawing C N.orientation} (RR : R.diagram.Realisation) (hR : R.graph = T) :
    IsSelfGraphCut M.toOther N.toOther φ₁ φ₂ e
      (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
        Q.diagram.not_isFree_empty)
      (RR.embedded R.diagram.colourLabelling R.isEmbeddingOn R.support_subset_nhd
        R.diagram.not_isFree_empty)
      fun j => legPlace row.length j - 1 / 2 := by
  have hX : (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
      Q.diagram.not_isFree_empty).1.image = TX.support := by
    rw [RQ.image_embedded, ← hQ, InManifold.Drawing.support_graph]
  have hT : (RR.embedded R.diagram.colourLabelling R.isEmbeddingOn R.support_subset_nhd
      R.diagram.not_isFree_empty).1.image = T.support := by
    rw [RR.image_embedded, ← hR, InManifold.Drawing.support_graph]
  have hc := fun (w : (unitSquare → N.carrier) × Arrow C) (hw : w ∈ T.coupons) =>
    range_subset_ball h hw
  have h14 : closedBall (0 : E3) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  have h1b : closedBall (0 : E3) 1 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  have hstr₁ : ∀ z ∈ T.strands, z.1 ∈ φ₁ '' closedBall 0 4 → ∃ (j : Fin row.length) (s : ℝ),
      0 < s ∧ z.1 = φ₁ (s • !₂[legPlace row.length j - 1 / 2, -1, 0]) := by
    intro z hz hzb
    obtain ⟨z₀, hz₀, he⟩ := (congrArg Prod.fst h.ball₁).subset
      (show z ∈ {z ∈ T.strands | z.1 ∈ φ₁ '' closedBall 0 4} from ⟨hz, hzb⟩)
    obtain ⟨j, s, ρ, a, l, -, -, hs, rfl⟩ := (mem_capFigure_fst_iff u z₀).1 hz₀
    refine ⟨j, s, ?_, ?_⟩
    · exact pos_of_mul_pos_left ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs.1)
        (Real.sqrt_nonneg _)
    · rw [← he, ← ofCoords3_legRay]
      rfl
  have hstr₂ : ∀ z ∈ T.strands, z.1 ∈ φ₂ '' closedBall 0 4 → ∃ (j : Fin row.length) (s : ℝ),
      0 < s ∧ z.1 = φ₂ (s • !₂[legPlace row.length j - 1 / 2, 1, 0]) := by
    intro z hz hzb
    obtain ⟨z₀, hz₀, he⟩ := (congrArg Prod.fst h.ball₂).subset
      (show z ∈ {z ∈ T.strands | z.1 ∈ φ₂ '' closedBall 0 4} from ⟨hz, hzb⟩)
    obtain ⟨j, s, ρ, a, l, -, -, hs, rfl⟩ := (mem_cupFigure_fst_iff v z₀).1 hz₀
    refine ⟨j, s, ?_, ?_⟩
    · exact pos_of_mul_pos_left ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs.1)
        (Real.sqrt_nonneg _)
    · rw [← he, ← turnedPoint_legRay]
      rfl
  have hcol₁ : ∀ w ∈ Canon.collarShell, φ₁ w ∈ T.support ↔
      ∃ (j : Fin row.length) (s : ℝ), 0 < s ∧ w = s • !₂[legPlace row.length j - 1 / 2, -1, 0] := by
    intro w hw
    rw [InManifold.support_eq_figure]
    constructor
    · rintro (⟨z, hz, hzw⟩ | hx)
      · obtain ⟨j, s, hs, he⟩ := hstr₁ z hz
          ⟨w, mem_closedBall_zero_iff.2 hw.2.le, hzw.symm⟩
        exact ⟨j, s, hs, h.cut.injective.1 (hzw.symm.trans he)⟩
      · obtain ⟨c, hcm, q, hq⟩ := mem_iUnion₂.1 hx
        exact absurd (Or.inl ⟨w, collarShell_subset hw, hq.symm⟩) (h.collars c hcm q)
    · rintro ⟨j, s, hs, rfl⟩
      obtain ⟨h1, h4⟩ := hw
      rw [norm_legPoint _ _ hs.le] at h1 h4
      obtain ⟨hz, -⟩ := (congrArg Prod.fst h.ball₁).superset (mem_image_of_mem _
        ((mem_capFigure_fst_iff (hrow := hrow) u _).2 ⟨j, s, 1, 1, 0, one_pos, one_pos,
          ⟨coneRadius_quarter_lt_one.le.trans h1.le, h4.le⟩, rfl⟩))
      refine Or.inl ⟨_, hz, ?_⟩
      show φ₁ (Skein.ofCoords3 _) = _
      rw [ofCoords3_legRay]
  have hcol₂ : ∀ w ∈ Canon.collarShell, φ₂ w ∈ T.support ↔
      ∃ (j : Fin row.length) (s : ℝ), 0 < s ∧ w = s • !₂[legPlace row.length j - 1 / 2, 1, 0] := by
    intro w hw
    rw [InManifold.support_eq_figure]
    constructor
    · rintro (⟨z, hz, hzw⟩ | hx)
      · obtain ⟨j, s, hs, he⟩ := hstr₂ z hz
          ⟨w, mem_closedBall_zero_iff.2 hw.2.le, hzw.symm⟩
        exact ⟨j, s, hs, h.cut.injective.2 (hzw.symm.trans he)⟩
      · obtain ⟨c, hcm, q, hq⟩ := mem_iUnion₂.1 hx
        exact absurd (Or.inr ⟨w, collarShell_subset hw, hq.symm⟩) (h.collars c hcm q)
    · rintro ⟨j, s, hs, rfl⟩
      obtain ⟨h1, h4⟩ := hw
      have hn : ‖(s • !₂[legPlace row.length j - 1 / 2, 1, 0] : E3)‖ =
          s * √(1 + (legPlace row.length j - 1 / 2) ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, EuclideanSpace.norm_eq]
        congr 2
        simp [Fin.sum_univ_three]
        ring
      rw [hn] at h1 h4
      obtain ⟨hz, -⟩ := (congrArg Prod.fst h.ball₂).superset (mem_image_of_mem _
        ((mem_cupFigure_fst_iff (hrow := hrow) v _).2 ⟨j, s, 1, 1, 0, one_pos, one_pos,
          ⟨coneRadius_quarter_lt_one.le.trans h1.le, h4.le⟩, rfl⟩))
      refine Or.inl ⟨_, hz, ?_⟩
      show φ₂ (turnedPoint _) = _
      rw [turnedPoint_legRay]
  refine ⟨h.cut, ?_, fun p hp hep => ?_, ⟨?_, ?_⟩, fun w hw => hT ▸ hcol₁ w hw⟩
  · rw [hX, hT, InManifold.support_eq_figure, InManifold.support_eq_figure]
    ext x
    constructor
    · rintro (⟨z, hz, rfl⟩ | hx)
      · rw [h.strands] at hz
        obtain ⟨z₀, ⟨hz₀, hB⟩, rfl⟩ := hz
        exact ⟨z₀.1, ⟨Or.inl ⟨z₀, hz₀, rfl⟩, hB⟩, rfl⟩
      · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
        rw [h.coupons] at hw
        obtain ⟨w₀, hw₀, hB, -, hs⟩ := hw
        rw [hs.range_eq] at hxw
        obtain ⟨q, rfl⟩ := hxw
        exact ⟨w₀.1 q, ⟨Or.inr (mem_iUnion₂.2 ⟨w₀, hw₀, q, rfl⟩), hB q⟩, rfl⟩
    · rintro ⟨y, ⟨⟨z, hz, rfl⟩ | hy, hB⟩, rfl⟩
      · exact Or.inl ⟨pushStrand e z, h.strands.symm ▸ ⟨z, ⟨hz, hB⟩, rfl⟩, rfl⟩
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hy
        refine Or.inr (mem_iUnion₂.2 ⟨(e ∘ w.1, w.2), ?_, q, rfl⟩)
        rw [h.coupons]
        refine ⟨w, hw, fun q' hq' => ?_, rfl, IsSameCoupon.refl _⟩
        rcases hq' with hq' | hq'
        · exact hB (Or.inl
            ((hc w hw).1 (mem_range_self q') (image_mono h1b hq') (mem_range_self q)))
        · exact hB (Or.inr
            ((hc w hw).2 (mem_range_self q') (image_mono h1b hq') (mem_range_self q)))
  · rw [hT]
    have hX' : TX.support ⊆ e '' (T.support \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)) := by
      rintro x hx
      rw [InManifold.support_eq_figure] at hx
      rcases hx with ⟨z, hz, rfl⟩ | hx
      · rw [h.strands] at hz
        obtain ⟨z₀, ⟨hz₀, hB⟩, rfl⟩ := hz
        exact ⟨z₀.1, ⟨T.support_eq_figure.ge (Or.inl ⟨z₀, hz₀, rfl⟩), hB⟩, rfl⟩
      · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
        rw [h.coupons] at hw
        obtain ⟨w₀, hw₀, hB, -, hs⟩ := hw
        rw [hs.range_eq] at hxw
        obtain ⟨q, rfl⟩ := hxw
        exact ⟨w₀.1 q,
          ⟨T.support_eq_figure.ge (Or.inr (mem_iUnion₂.2 ⟨w₀, hw₀, q, rfl⟩)), hB q⟩, rfl⟩
    obtain ⟨y, ⟨hy, hyB⟩, he⟩ := hX' (hX ▸ hep)
    rcases h.cut.eq_iff p hp y hyB he.symm with rfl | ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hy
    · obtain ⟨j, s, hs, hjs⟩ := (hcol₂ _ (Canon.sphereTurn_mem_collarShell hw)).1 hy
      obtain ⟨s', hs', hturn⟩ :=
        exists_sphereTurn_line (legPlace row.length j - 1 / 2) 1 (one_pow 2) hs
      refine (hcol₁ w hw).2 ⟨j, s', hs', ?_⟩
      rw [← Canon.sphereTurn_sphereTurn w, hjs, hturn]
    · obtain ⟨j, s, hs, rfl⟩ := (hcol₁ w hw).1 hy
      obtain ⟨s', hs', hturn⟩ :=
        exists_sphereTurn_line (legPlace row.length j - 1 / 2) (-1) (by norm_num) hs
      refine (hcol₂ _ (Canon.sphereTurn_mem_collarShell hw)).2 ⟨j, s', hs', ?_⟩
      rw [hturn, neg_neg]
  · rw [hT]
    exact h.centre_notMem.1
  · rw [hT]
    exact h.centre_notMem.2

end DGGPR.SphereSum

end
