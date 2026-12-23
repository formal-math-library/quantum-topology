import Canon.Lemmas.BordismPresentation.StringNet.Closed.StarPart
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowLoop
import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowValue

/-!
# Windows from a split of the right part

A graph that agrees off the right part with a graph with a loop beside a strand, and on the right
is two stars joined by one leg, is a window: above and below the band the star and the two
parallel strands on the left are one vertex.

## Main results

* `BordismPresentation.StringNets.IsLeftWindow.transfer`: the left of the new graph.
* `BordismPresentation.StringNets.isWindow_of_split`: the window.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {a : C × Bool} {j r : C}

/-- A box cut by a horizontal line. -/
theorem box_inter_sides_neg_I {a b c d e : ℝ} (hc : c ≤ e) (he : e ≤ d) :
    Icc a b ×ℂ Icc e d = (Icc a b ×ℂ Icc c d) ∩ lowerSide (-Complex.I) (-e) ∧
      Icc a b ×ℂ Icc c e = (Icc a b ×ℂ Icc c d) ∩ upperSide (-Complex.I) (-e) := by
  constructor <;> ext z <;>
    simp only [Complex.mem_reProdIm, mem_Icc, mem_inter_iff, mem_ofPred_eq]
  · exact ⟨fun h => ⟨⟨h.1, hc.trans h.2.1, h.2.2⟩, by simp; linarith [h.2.1]⟩,
      fun h => ⟨h.1.1, by have := h.2; simp at this; linarith, h.1.2.2⟩⟩
  · exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.trans he⟩, by simp; linarith [h.2.2]⟩,
      fun h => ⟨h.1.1, h.1.2.1, by have := h.2; simp at this; linarith⟩⟩

/-- A box cut by a vertical line. -/
theorem box_inter_sides_neg_one {a b c d e : ℝ} (ha : a ≤ e) (he : e ≤ b) :
    Icc e b ×ℂ Icc c d = (Icc a b ×ℂ Icc c d) ∩ lowerSide (-1) (-e) ∧
      Icc a e ×ℂ Icc c d = (Icc a b ×ℂ Icc c d) ∩ upperSide (-1) (-e) := by
  constructor <;> ext z <;>
    simp only [Complex.mem_reProdIm, mem_Icc, mem_inter_iff, mem_ofPred_eq]
  · exact ⟨fun h => ⟨⟨⟨ha.trans h.1.1, h.1.2⟩, h.2⟩, by simp; linarith [h.1.1]⟩,
      fun h => ⟨⟨by have := h.2; simp at this; linarith, h.1.1.2⟩, h.1.2⟩⟩
  · exact ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.trans he⟩, h.2⟩, by simp; linarith [h.1.2]⟩,
      fun h => ⟨⟨h.1.1.1, by have := h.2; simp at this; linarith⟩, h.1.2⟩⟩

/-- The legs of the right part on its left side. -/
noncomputable abbrev sideLegs (a : C × Bool) (j : C) : List (Leg C) :=
  [⟨⟨9 / 16, 3 / 8⟩, (j, false)⟩, ⟨⟨9 / 16, 1 / 12⟩, opposite a⟩, ⟨⟨9 / 16, 11 / 12⟩, a⟩,
    ⟨⟨9 / 16, 5 / 8⟩, (j, true)⟩]

omit [PivotalCategoryB C] in
/-- **A strand on the left of a graph that differs on the right.** -/
theorem IsStrand.transfer_left (hd : IsEmbeddedDisc σ univ h) (G₁ Γ : ColouredGraph C σ U)
    {Q : Set ℂ} {p m q : ℂ} {X : C} (hs : IsStrand G₁.toGraphData h Q p m q X) (hQ : IsPiece Q)
    (hQl : ∀ z ∈ Q, z.re ≤ 9 / 16) (hag : G₁.AgreeOutside Γ.toGraphData (h '' rightPart))
    (HR : HasLegs Γ.toGraphData h rightPart (sideLegs a j))
    (hend : ∀ z ∈ segment ℝ p m ∪ segment ℝ m q, z.re = 9 / 16 → z = p ∨ z = q)
    (hleg : ∀ x ∈ sideLegs a j, x.point ∈ Q → x.point ∈ segment ℝ p m ∪ segment ℝ m q) :
    IsStrand Γ.toGraphData h Q p m q X := by
  have hRp : IsPiece rightPart := isPiece_box (by norm_num) le_rfl le_rfl le_rfl
  have hcl := isClosed_image_piece hd hRp
  have hoff : ∀ z ∈ unitSquare, z.re < 9 / 16 → h z ∉ h '' rightPart := by
    rintro z hz hzr ⟨y, hy, e⟩
    rw [hd.injOn (hRp.subset hy) hz e] at hy
    linarith [hy.1.1]
  have hside : ∀ z ∈ Q, ¬ z.re < 9 / 16 → z ∈ frontier rightPart := fun z hz hzr =>
    mem_frontier_box ⟨not_lt.1 hzr, (hQl z hz).trans (by norm_num)⟩ (hQ.subset hz).2
      (.inl (le_antisymm (hQl z hz) (not_lt.1 hzr)))
  refine hs.transfer G₁ Γ hQ hag.1 (fun z hz h1 h2 => ?_) ?_ (disjoint_left.2 ?_)
  · refine hoff z (hQ.subset (hs.segments_subset hQ hz))
      (lt_of_le_of_ne (hQl z (hs.segments_subset hQ hz)) fun e => ?_)
    rcases hend z hz e with e | e
    exacts [h1 e, h2 e]
  · rintro _ ⟨hzs, z, hz, rfl⟩
    by_cases hzr : z.re < 9 / 16
    · exact hs.support_subset
        ⟨support_sdiff_subset hcl hag.2 ⟨hzs, hoff z (hQ.subset hz) hzr⟩, mem_image_of_mem h hz⟩
    · obtain ⟨x, hx, rfl⟩ := HR.exists_leg z (hside z hz hzr) hzs
      exact mem_image_of_mem h (hleg x hx hz)
  · rintro _ ⟨v, rfl⟩ ⟨z, hz, hzv⟩
    by_cases hzr : z.re < 9 / 16
    · obtain ⟨v', hv', -⟩ := hag.2.2 v (hzv ▸ hoff z (hQ.subset hz) hzr)
      exact disjoint_left.1 hs.disjoint_vertex ⟨v', rfl⟩ ⟨z, hz, hzv.trans hv'.symm⟩
    · exact HR.vertex_ne z (hside z hz hzr) v hzv.symm

omit [PivotalCategoryB C] in
/-- **The left of a graph that differs on the right.** -/
theorem IsLeftWindow.transfer (hd : IsEmbeddedDisc σ univ h) (G₁ Γ : ColouredGraph C σ U)
    (hL : IsLeftWindow G₁.toGraphData h a j)
    (hag : G₁.AgreeOutside Γ.toGraphData (h '' rightPart))
    (HR : HasLegs Γ.toGraphData h rightPart (sideLegs a j)) :
    IsLeftWindow Γ.toGraphData h a j := by
  have hRp : IsPiece rightPart := isPiece_box (by norm_num) le_rfl le_rfl le_rfl
  have hcl := isClosed_image_piece hd hRp
  have hoff : ∀ z ∈ unitSquare, z.re < 9 / 16 → h z ∉ h '' rightPart := by
    rintro z hz hzr ⟨y, hy, e⟩
    rw [hd.injOn (hRp.subset hy) hz e] at hy
    linarith [hy.1.1]
  obtain ⟨A, d⟩ := a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hL.strand_top.transfer_left hd G₁ Γ
      (isPiece_box le_rfl (by norm_num) (by norm_num) le_rfl) (fun z hz => hz.1.2) hag HR ?_ ?_
    · intro z hz e
      cases d <;> rcases hz with hz | hz <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;>
        rcases l0.eq_or_lt with rfl | l0' <;> (try rcases l1.eq_or_lt with rfl | l1') <;>
        simp at * <;> linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) hx <;> norm_num [Complex.mem_reProdIm] at hx
      cases d
      · exact .inr (right_mem_segment ℝ _ _)
      · exact .inl (left_mem_segment ℝ _ _)
  · refine hL.loop_top.transfer_left hd G₁ Γ
      (isPiece_box le_rfl (by norm_num) (by norm_num) (by norm_num)) (fun z hz => hz.1.2) hag HR
      ?_ ?_
    · intro z hz e
      rcases hz with hz | hz <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;>
        rcases l0.eq_or_lt with rfl | l0' <;> (try rcases l1.eq_or_lt with rfl | l1') <;>
        simp at * <;> linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) hx <;> norm_num [Complex.mem_reProdIm] at hx
      exact .inl (left_mem_segment ℝ _ _)
  · refine hL.loop_bottom.transfer_left hd G₁ Γ
      (isPiece_box le_rfl (by norm_num) (by norm_num) (by norm_num)) (fun z hz => hz.1.2) hag HR
      ?_ ?_
    · intro z hz e
      rcases hz with hz | hz <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;>
        rcases l0.eq_or_lt with rfl | l0' <;> (try rcases l1.eq_or_lt with rfl | l1') <;>
        simp at * <;> linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) hx <;> norm_num [Complex.mem_reProdIm] at hx
      exact .inr (right_mem_segment ℝ _ _)
  · refine hL.strand_bottom.transfer_left hd G₁ Γ
      (isPiece_box le_rfl (by norm_num) le_rfl (by norm_num)) (fun z hz => hz.1.2) hag HR ?_ ?_
    · intro z hz e
      cases d <;> rcases hz with hz | hz <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hz <;>
        rcases l0.eq_or_lt with rfl | l0' <;> (try rcases l1.eq_or_lt with rfl | l1') <;>
        simp at * <;> linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) hx <;> norm_num [Complex.mem_reProdIm] at hx
      cases d
      · exact .inl (left_mem_segment ℝ _ _)
      · exact .inr (right_mem_segment ℝ _ _)
  · rintro _ ⟨hzs, z, hz, rfl⟩
    have hzq : z ∈ unitSquare :=
      ⟨⟨hz.1.1, hz.1.2.trans (by norm_num)⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    by_cases hzr : z.re < 9 / 16
    · exact hL.band ⟨support_sdiff_subset hcl hag.2 ⟨hzs, hoff z hzq hzr⟩, mem_image_of_mem h hz⟩
    · obtain ⟨x, hx, rfl⟩ := HR.exists_leg z (mem_frontier_box ⟨not_lt.1 hzr, hzq.1.2⟩ hzq.2
        (.inl (le_antisymm hz.1.2 (not_lt.1 hzr)))) hzs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num [Complex.mem_reProdIm] at hz
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨z, hz, hzv⟩
    have hzq : z ∈ unitSquare :=
      ⟨⟨hz.1.1, hz.1.2.trans (by norm_num)⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    by_cases hzr : z.re < 9 / 16
    · obtain ⟨v', hv', -⟩ := hag.2.2 v (hzv ▸ hoff z hzq hzr)
      exact disjoint_left.1 hL.disjoint_band ⟨v', rfl⟩ ⟨z, hz, hzv.trans hv'.symm⟩
    · exact HR.vertex_ne z (mem_frontier_box ⟨not_lt.1 hzr, hzq.1.2⟩ hzq.2
        (.inl (le_antisymm hz.1.2 (not_lt.1 hzr)))) v hzv.symm
  · refine hL.run.transfer hag.1 fun t ht => hoff _ ?_ (by simp; linarith [ht.1])
    exact ⟨⟨by simp; linarith [ht.1], by simp; linarith [ht.1]⟩,
      by simp; linarith [ht.1, ht.2], by simp; linarith [ht.1, ht.2]⟩

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Parallel strands above the band on the left. -/
theorem hasValue_leftTop {H : GraphData C S} (hL : IsLeftWindow H h a j) :
    HasValue H h (Icc 0 (9 / 16) ×ℂ Icc (9 / 16) 1)
      [⟨⟨9 / 16, 5 / 8⟩, (j, false)⟩, ⟨⟨9 / 16, 11 / 12⟩, opposite a⟩, ⟨⟨1 / 2, 1⟩, a⟩,
        ⟨⟨3 / 8, 9 / 16⟩, (j, true)⟩] (linePairing.cup [a, (j, true)]) := by
  have hI : ∀ z : ℂ, (conj (-Complex.I) * z).re = -z.im ∧ (conj (-Complex.I) * z).im = z.re :=
    fun z => ⟨by simp, by simp⟩
  have e1 : (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (3 / 4 : ℝ) 1) =
      (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (9 / 16 : ℝ) 1) ∩ lowerSide (-Complex.I) (-(3 / 4)) :=
    (box_inter_sides_neg_I (by norm_num) (by norm_num)).1
  have e2 : (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (9 / 16 : ℝ) (3 / 4)) =
      (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (9 / 16 : ℝ) 1) ∩ upperSide (-Complex.I) (-(3 / 4)) :=
    (box_inter_sides_neg_I (by norm_num) (by norm_num)).2
  refine IsCutLegs.hasValue_nested (a := a) (c := (j, true))
    (isCutLegs_of_midpoint (neg_ne_zero.2 Complex.I_ne_zero) (s := ⟨9 / 16, 3 / 4⟩)
      (t := ⟨0, 3 / 4⟩) (by rw [interior_box]; constructor <;> norm_num)
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) (hI _).1 (hI _).1
      (by rw [(hI _).2, (hI _).2]; norm_num) (by simp) (by simp; norm_num) List.Pairwise.nil
      (by simp [cross]; norm_num) (by simp [cross]; norm_num)
      (by simp [cross]; norm_num) (by simp [cross]; norm_num))
    (e1 ▸ hL.strand_top.hasValue_cup)
    (e2 ▸ IsStrand.hasValue_cup (a := (j, true)) hL.loop_top)

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Parallel strands below the band on the left. -/
theorem hasValue_leftBottom {H : GraphData C S} {A : C} {d : Bool}
    (hL : IsLeftWindow H h (A, d) j) :
    HasValue H h (Icc 0 (9 / 16) ×ℂ Icc 0 (7 / 16))
      [⟨⟨9 / 16, 1 / 12⟩, opposite (opposite (A, d))⟩, ⟨⟨9 / 16, 3 / 8⟩, (j, true)⟩,
        ⟨⟨3 / 8, 7 / 16⟩, (j, false)⟩, ⟨⟨1 / 2, 0⟩, opposite (A, d)⟩]
      (linePairing.cup [(j, false), opposite (A, d)]) := by
  have hI : ∀ z : ℂ, (conj (-Complex.I) * z).re = -z.im ∧ (conj (-Complex.I) * z).im = z.re :=
    fun z => ⟨by simp, by simp⟩
  have e1 : (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (1 / 4 : ℝ) (7 / 16)) =
      (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (0 : ℝ) (7 / 16)) ∩ lowerSide (-Complex.I) (-(1 / 4)) :=
    (box_inter_sides_neg_I (by norm_num) (by norm_num)).1
  have e2 : (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (0 : ℝ) (1 / 4)) =
      (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (0 : ℝ) (7 / 16)) ∩ upperSide (-Complex.I) (-(1 / 4)) :=
    (box_inter_sides_neg_I (by norm_num) (by norm_num)).2
  have v2 : HasValue H h (Icc 0 (9 / 16) ×ℂ Icc 0 (1 / 4))
      [⟨⟨9 / 16, 1 / 12⟩, opposite (opposite (A, d))⟩, ⟨⟨1 / 2, 0⟩, opposite (A, d)⟩]
      (linePairing.cup [opposite (A, d)]) := by
    refine IsStrand.hasValue_cup (m := ⟨17 / 32, 1 / 24⟩) ?_
    have := hL.strand_bottom
    cases d <;> exact this
  refine IsCutLegs.hasValue_nested (a := (j, false)) (c := opposite (A, d))
    (isCutLegs_of_midpoint (neg_ne_zero.2 Complex.I_ne_zero) (s := ⟨9 / 16, 1 / 4⟩)
      (t := ⟨0, 1 / 4⟩) (by rw [interior_box]; constructor <;> norm_num)
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
      (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) (hI _).1 (hI _).1
      (by rw [(hI _).2, (hI _).2]; norm_num) (by simp) (by simp; norm_num) List.Pairwise.nil
      (by simp [cross]; norm_num) (by simp [cross]; norm_num)
      (by simp [cross]; norm_num) (by simp [cross]; norm_num))
    (e1 ▸ IsStrand.hasValue_cup (a := (j, false)) hL.loop_bottom) (e2 ▸ v2)

/-- The legs of the star below in the chart of the right part. -/
noncomputable abbrev lowerStarLegs (a : C × Bool) (j r : C) : List (Leg C) :=
  [⟨⟨0, 3 / 8⟩, (j, false)⟩, ⟨⟨0, 1 / 12⟩, opposite a⟩, ⟨⟨1 / 7, 1 / 2⟩, (r, true)⟩]

/-- The legs of the star above in the chart of the right part. -/
noncomputable abbrev upperStarLegs (a : C × Bool) (j r : C) : List (Leg C) :=
  [⟨⟨1 / 7, 1 / 2⟩, (r, false)⟩, ⟨⟨0, 11 / 12⟩, a⟩, ⟨⟨0, 5 / 8⟩, (j, true)⟩]

omit [T2Space S] in
/-- **A window from a split**: two stars on the right joined by one leg, with the left of a graph
with the loop. -/
theorem isWindow_of_split (E : ℂ ≃ᵃ[ℝ] ℂ)
    (hdet : 0 < LinearMap.det (E.linear : ℂ →ₗ[ℝ] ℂ))
    (hE : ∀ z, E z = ⟨9 / 16 + 7 / 16 * z.re, z.im⟩) (hdE : IsEmbeddedDisc σ U (h ∘ E))
    (Γ : ColouredGraph C σ U) (hL : IsLeftWindow Γ.toGraphData h a j)
    {u : 𝟙_ C ⟶ lineObj [(r, false), a, (j, true)]}
    {w : 𝟙_ C ⟶ lineObj [(j, false), opposite a, (r, true)]} {v₁ v₂ : Fin Γ.numVertices}
    (he₁ : Γ.ends v₁ = (lowerStarLegs a j r).map Leg.colour)
    (hc₁ : Γ.vertexColour v₁ ≫ castLine he₁ = w)
    (he₂ : Γ.ends v₂ = (upperStarLegs a j r).map Leg.colour)
    (hc₂ : Γ.vertexColour v₂ ≫ castLine he₂ = u)
    (hs₁ : Γ.toGraphData.IsStar (h ∘ E) (unitSquare ∩ lowerSide Complex.I (1 / 2)) v₁
      ⟨1 / 7, 1 / 6⟩ ((lowerStarLegs a j r).map Leg.point))
    (hs₂ : Γ.toGraphData.IsStar (h ∘ E) (unitSquare ∩ upperSide Complex.I (1 / 2)) v₂
      ⟨1 / 7, 5 / 6⟩ ((upperStarLegs a j r).map Leg.point)) :
    IsWindow Γ.toGraphData h a (opposite a) j r u w := by
  have hone : ∀ z : ℂ, (conj (-1 : ℂ) * z).re = -z.re ∧ (conj (-1 : ℂ) * z).im = -z.im :=
    fun z => ⟨by simp, by simp⟩
  have hlow : IsPiece (unitSquare ∩ lowerSide Complex.I (1 / 2)) :=
    isPiece_unitSquare.inter_lowerSide _ _
  have hupp : IsPiece (unitSquare ∩ upperSide Complex.I (1 / 2)) :=
    isPiece_unitSquare.inter_upperSide _ _
  have himg : ∀ b₁ b₂ : ℝ, E '' (Icc 0 1 ×ℂ Icc b₁ b₂) = Icc (9 / 16) 1 ×ℂ Icc b₁ b₂ := by
    intro b₁ b₂
    ext z
    constructor
    · rintro ⟨y, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      rw [hE]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨(z.re - 9 / 16) * (16 / 7), z.im⟩, ⟨⟨?_, ?_⟩, h3, h4⟩, ?_⟩
      · simp; linarith
      · simp; linarith
      · rw [hE]
        apply Complex.ext <;> simp
        ring
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- above the band
    have hQ' : IsPiece (Icc (0 : ℝ) 1 ×ℂ Icc (9 / 16 : ℝ) 1) :=
      isPiece_box le_rfl le_rfl (by norm_num) le_rfl
    have hs' : Γ.toGraphData.IsStar (h ∘ E) (Icc 0 1 ×ℂ Icc (9 / 16) 1) v₂ ⟨1 / 7, 5 / 6⟩
        [⟨1 / 7, 9 / 16⟩, ⟨0, 11 / 12⟩, ⟨0, 5 / 8⟩] := by
      refine IsStar.part hdE.injOn hupp hQ' ?_ hs₂ (by rw [interior_box]; constructor <;> norm_num)
        rfl ?_
      · rintro z ⟨hzr, hz1, hz2⟩
        exact ⟨⟨hzr, by linarith, hz2⟩, by simp; linarith⟩
      · intro k z z' hz hz'
        rcases k with - | - | - | k <;> simp at hz hz'
        · subst hz hz'
          exact ⟨mem_frontier_box (by norm_num) (by norm_num) (by norm_num),
            mem_segment_of_coords (13 / 16) (by norm_num) (by norm_num) (by norm_num)⟩
        · subst hz hz'
          exact ⟨mem_frontier_box (by norm_num) (by norm_num) (by norm_num),
            right_mem_segment ℝ _ _⟩
        · subst hz hz'
          exact ⟨mem_frontier_box (by norm_num) (by norm_num) (by norm_num),
            right_mem_segment ℝ _ _⟩
    have v2 := HasValue.vertex (G := Γ.toGraphData) (h := h ∘ E)
      (L := [⟨⟨1 / 7, 9 / 16⟩, (r, false)⟩, ⟨⟨0, 11 / 12⟩, a⟩, ⟨⟨0, 5 / 8⟩, (j, true)⟩])
      v₂ _ he₂ hs'
    rw [show Γ.vertexColour v₂ ≫ castLine he₂ = u from hc₂] at v2
    have v3 := hasValue_congr (hasValue_image_affine E hdet v2)
      (L' := [⟨⟨5 / 8, 9 / 16⟩, (r, false)⟩, ⟨⟨9 / 16, 11 / 12⟩, a⟩,
        ⟨⟨9 / 16, 5 / 8⟩, (j, true)⟩])
      (by simp [moveLeg, hE]; norm_num) u rfl (comp_castLine_heq _ _)
    rw [himg, show (u ≫ castLine rfl) = u from Category.comp_id u] at v3
    have e1 : (Icc (9 / 16 : ℝ) 1 ×ℂ Icc (9 / 16 : ℝ) 1) =
        topBand ∩ lowerSide (-1 : ℂ) (-(9 / 16)) :=
      (box_inter_sides_neg_one (by norm_num) (by norm_num)).1
    have e2 : (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (9 / 16 : ℝ) 1) =
        topBand ∩ upperSide (-1 : ℂ) (-(9 / 16)) :=
      (box_inter_sides_neg_one (by norm_num) (by norm_num)).2
    have hcut : IsCutLegs topBand (-1 : ℂ) (-(9 / 16)) [⟨⟨5 / 8, 9 / 16⟩, (r, false)⟩]
        [⟨⟨9 / 16, 11 / 12⟩, a⟩, ⟨⟨9 / 16, 5 / 8⟩, (j, true)⟩]
        [⟨⟨1 / 2, 1⟩, a⟩, ⟨⟨3 / 8, 9 / 16⟩, (j, true)⟩] := by
      refine isCutLegs_of_midpoint (by norm_num) (s := ⟨9 / 16, 9 / 16⟩) (t := ⟨9 / 16, 1⟩)
        (by rw [interior_box]; constructor <;> norm_num)
        (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
        (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) (hone _).1 (hone _).1
        (by rw [(hone _).2, (hone _).2]; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true, interior_box]
        exact ⟨⟨⟨by norm_num, by norm_num⟩, (hone _).1⟩, ⟨by norm_num, by norm_num⟩, (hone _).1⟩
      · simp; norm_num
      · simp; norm_num
      all_goals simp [cross] <;> norm_num
    refine Eq.mp ?_ (hcut.hasValue_parallel (G := Γ.toGraphData) (h := h) (uc := [(r, false)])
      (Z := [a, (j, true)]) rfl rfl rfl u ?_ ?_)
    · congr 1
      exact Category.comp_id _
    · erw [Category.comp_id]
      exact e1 ▸ v3
    · erw [Category.comp_id]
      exact e2 ▸ hasValue_leftTop hL
  · -- below the band
    have hQ' : IsPiece (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) (7 / 16)) :=
      isPiece_box le_rfl le_rfl le_rfl (by norm_num)
    have hs' : Γ.toGraphData.IsStar (h ∘ E) (Icc 0 1 ×ℂ Icc 0 (7 / 16)) v₁ ⟨1 / 7, 1 / 6⟩
        [⟨0, 3 / 8⟩, ⟨0, 1 / 12⟩, ⟨1 / 7, 7 / 16⟩] := by
      refine IsStar.part hdE.injOn hlow hQ' ?_ hs₁ (by rw [interior_box]; constructor <;> norm_num)
        rfl ?_
      · rintro z ⟨hzr, hz1, hz2⟩
        exact ⟨⟨hzr, hz1, by linarith⟩, by simp; linarith⟩
      · intro k z z' hz hz'
        rcases k with - | - | - | k <;> simp at hz hz'
        · subst hz hz'
          exact ⟨mem_frontier_box (by norm_num) (by norm_num) (by norm_num),
            right_mem_segment ℝ _ _⟩
        · subst hz hz'
          exact ⟨mem_frontier_box (by norm_num) (by norm_num) (by norm_num),
            right_mem_segment ℝ _ _⟩
        · subst hz hz'
          exact ⟨mem_frontier_box (by norm_num) (by norm_num) (by norm_num),
            mem_segment_of_coords (13 / 16) (by norm_num) (by norm_num) (by norm_num)⟩
    have v1 := HasValue.vertex (G := Γ.toGraphData) (h := h ∘ E)
      (L := [⟨⟨0, 3 / 8⟩, (j, false)⟩, ⟨⟨0, 1 / 12⟩, opposite a⟩, ⟨⟨1 / 7, 7 / 16⟩, (r, true)⟩])
      v₁ _ he₁ hs'
    rw [show Γ.vertexColour v₁ ≫ castLine he₁ = w from hc₁] at v1
    have v3 := hasValue_congr (hasValue_image_affine E hdet v1)
      (L' := [⟨⟨9 / 16, 3 / 8⟩, (j, false)⟩, ⟨⟨9 / 16, 1 / 12⟩, opposite a⟩,
        ⟨⟨5 / 8, 7 / 16⟩, (r, true)⟩])
      (by simp [moveLeg, hE]; norm_num) w rfl (comp_castLine_heq _ _)
    rw [himg] at v3
    obtain ⟨A, d⟩ := a
    have v4 := hasValue_turn (G := Γ.toGraphData) (h := h)
      (U := [⟨⟨9 / 16, 3 / 8⟩, (j, false)⟩, ⟨⟨9 / 16, 1 / 12⟩, opposite (A, d)⟩])
      (V := [⟨⟨5 / 8, 7 / 16⟩, (r, true)⟩]) (a := [(j, false), opposite (A, d)])
      (b := [(r, true)]) rfl rfl (x := w) v3
    set x := linePairing.turn [(j, false), opposite (A, d)] [(r, true)] rfl rfl w with hx
    have e1 : (Icc (9 / 16 : ℝ) 1 ×ℂ Icc (0 : ℝ) (7 / 16)) =
        bottomBand ∩ lowerSide (-1 : ℂ) (-(9 / 16)) :=
      (box_inter_sides_neg_one (by norm_num) (by norm_num)).1
    have e2 : (Icc (0 : ℝ) (9 / 16) ×ℂ Icc (0 : ℝ) (7 / 16)) =
        bottomBand ∩ upperSide (-1 : ℂ) (-(9 / 16)) :=
      (box_inter_sides_neg_one (by norm_num) (by norm_num)).2
    have hcut : IsCutLegs bottomBand (-1 : ℂ) (-(9 / 16)) [⟨⟨5 / 8, 7 / 16⟩, (r, true)⟩]
        [⟨⟨9 / 16, 3 / 8⟩, (j, false)⟩, ⟨⟨9 / 16, 1 / 12⟩, opposite (A, d)⟩]
        [⟨⟨3 / 8, 7 / 16⟩, (j, false)⟩, ⟨⟨1 / 2, 0⟩, opposite (A, d)⟩] := by
      refine isCutLegs_of_midpoint (by norm_num) (s := ⟨9 / 16, 0⟩) (t := ⟨9 / 16, 7 / 16⟩)
        (by rw [interior_box]; constructor <;> norm_num)
        (mem_frontier_box (by norm_num) (by norm_num) (by norm_num))
        (mem_frontier_box (by norm_num) (by norm_num) (by norm_num)) (hone _).1 (hone _).1
        (by rw [(hone _).2, (hone _).2]; norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true, interior_box]
        exact ⟨⟨⟨by norm_num, by norm_num⟩, (hone _).1⟩, ⟨by norm_num, by norm_num⟩, (hone _).1⟩
      · simp; norm_num
      · simp; norm_num
      all_goals simp [cross] <;> norm_num
    have v5 := hcut.hasValue_parallel (G := Γ.toGraphData) (h := h) (uc := [(r, true)])
      (Z := [(j, false), opposite (A, d)]) rfl rfl rfl x (e1 ▸ v4)
      (by
        erw [Category.comp_id]
        exact e2 ▸ hasValue_leftBottom hL)
    have v6 := hasValue_turn (G := Γ.toGraphData) (h := h)
      (U := [⟨⟨5 / 8, 7 / 16⟩, (r, true)⟩])
      (V := [⟨⟨3 / 8, 7 / 16⟩, (j, false)⟩, ⟨⟨1 / 2, 0⟩, opposite (A, d)⟩]) (a := [(r, true)])
      (b := [(j, false), opposite (A, d)]) rfl rfl (x := x) v5
    refine Eq.mp ?_ v6
    congr 1
    refine (Category.comp_id _).trans ?_
    exact linePairing_isCyclic [(j, false), opposite (A, d)] [(r, true)] rfl rfl w
  · -- the band
    rintro _ ⟨hzs, z, hz, rfl⟩
    rcases le_total z.re (9 / 16) with hzr | hzr
    · exact image_mono subset_union_left
        (hL.band ⟨hzs, z, ⟨⟨hz.1.1, hzr⟩, hz.2.1, hz.2.2⟩, rfl⟩)
    refine mem_image_of_mem h (.inr ?_)
    obtain ⟨y, hy, rfl⟩ := (himg (7 / 16) (9 / 16)).superset ⟨⟨hzr, hz.1.2⟩, hz.2⟩
    obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hy
    have hmem := hzs
    rcases hmem with ⟨v, hv⟩ | hmem
    · rcases le_total y.im (1 / 2) with hh | hh
      · have hv' := hs₁.2.2.2.2.2.1 v ⟨y, ⟨⟨⟨y1, y2⟩, by linarith, by linarith⟩, by simp; linarith⟩,
          hv.symm⟩
        have e := hdE.injOn ⟨⟨y1, y2⟩, by linarith, by linarith⟩
          (by constructor <;> constructor <;> norm_num)
          ((hv.symm.trans (congrArg _ hv')).trans hs₁.2.2.2.1)
        rw [e] at y3
        norm_num at y3
      · have hv' := hs₂.2.2.2.2.2.1 v ⟨y, ⟨⟨⟨y1, y2⟩, by linarith, by linarith⟩, by simp; linarith⟩,
          hv.symm⟩
        have e := hdE.injOn ⟨⟨y1, y2⟩, by linarith, by linarith⟩
          (by constructor <;> constructor <;> norm_num)
          ((hv.symm.trans (congrArg _ hv')).trans hs₂.2.2.2.1)
        rw [e] at y4
        norm_num at y4
    obtain ⟨e, t, ht, het⟩ := mem_iUnion.1 hmem
    rcases le_total y.im (1 / 2) with hh | hh
    · obtain ⟨q, hq, y', hy', e'⟩ := hs₁.2.2.2.2.2.2 e t ht
        ⟨y, ⟨⟨⟨y1, y2⟩, by linarith, by linarith⟩, by simp; linarith⟩, het.symm⟩
      have hy'q : y' ∈ unitSquare := (hlow.subset (hlow.segment_subset hs₁.1 (hs₁.2.1 q hq) hy'))
      obtain rfl := hdE.injOn hy'q ⟨⟨y1, y2⟩, by linarith, by linarith⟩ (e'.trans het)
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hy' <;> simp at y3 y4 <;>
        try linarith
      rw [hE]
      exact mem_segment_of_coords ((1 / 6 + l * (1 / 3) - 7 / 16) * 8)
        ⟨by linarith, by linarith⟩ (by simp; ring) (by simp; ring)
    · obtain ⟨q, hq, y', hy', e'⟩ := hs₂.2.2.2.2.2.2 e t ht
        ⟨y, ⟨⟨⟨y1, y2⟩, by linarith, by linarith⟩, by simp; linarith⟩, het.symm⟩
      have hy'q : y' ∈ unitSquare := (hupp.subset (hupp.segment_subset hs₂.1 (hs₂.2.1 q hq) hy'))
      obtain rfl := hdE.injOn hy'q ⟨⟨y1, y2⟩, by linarith, by linarith⟩ (e'.trans het)
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        obtain ⟨l, ⟨l0, l1⟩, rfl⟩ := mem_segment_iff_exists.1 hy' <;> simp at y3 y4 <;>
        try linarith
      rw [hE]
      exact mem_segment_of_coords ((5 / 6 - l * (1 / 3) - 7 / 16) * 8)
        ⟨by linarith, by linarith⟩ (by simp; ring) (by simp; ring)
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨z, hz, hzv⟩
    rcases le_total z.re (9 / 16) with hzr | hzr
    · exact disjoint_left.1 hL.disjoint_band ⟨v, rfl⟩
        ⟨z, ⟨⟨hz.1.1, hzr⟩, hz.2.1, hz.2.2⟩, hzv⟩
    obtain ⟨y, hy, rfl⟩ := (himg (7 / 16) (9 / 16)).superset ⟨⟨hzr, hz.1.2⟩, hz.2⟩
    obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hy
    rcases le_total y.im (1 / 2) with hh | hh
    · have hv' := hs₁.2.2.2.2.2.1 v
        ⟨y, ⟨⟨⟨y1, y2⟩, by linarith, by linarith⟩, by simp; linarith⟩, hzv⟩
      have e := hdE.injOn ⟨⟨y1, y2⟩, by linarith, by linarith⟩
        (by constructor <;> constructor <;> norm_num)
        ((hzv.trans (congrArg _ hv')).trans hs₁.2.2.2.1)
      rw [e] at y3
      norm_num at y3
    · have hv' := hs₂.2.2.2.2.2.1 v
        ⟨y, ⟨⟨⟨y1, y2⟩, by linarith, by linarith⟩, by simp; linarith⟩, hzv⟩
      have e := hdE.injOn ⟨⟨y1, y2⟩, by linarith, by linarith⟩
        (by constructor <;> constructor <;> norm_num)
        ((hzv.trans (congrArg _ hv')).trans hs₂.2.2.2.1)
      rw [e] at y4
      norm_num at y4
  · exact hL.run.sub (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by apply Complex.ext <;> norm_num) (by apply Complex.ext <;> norm_num)
  · exact hL.run.sub (a := 1 / 2) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by apply Complex.ext <;> norm_num) (by apply Complex.ext <;> norm_num)
  · exact (isRun_comp_affine_iff E).1 (IsRun.of_isStar_out hs₁ (i := 2) rfl (by rw [he₁]; rfl))
      |>.sub (a := 13 / 16) (b := 1) (by norm_num) (by norm_num) le_rfl
      (by rw [hE, hE]; apply Complex.ext <;> norm_num)
      (by rw [hE, hE]; apply Complex.ext <;> norm_num)
  · exact (isRun_comp_affine_iff E).1 (IsRun.of_isStar_in hs₂ (i := 0) rfl (by rw [he₂]; rfl))
      |>.sub (a := 0) (b := 3 / 16) le_rfl (by norm_num) (by norm_num)
      (by rw [hE, hE]; apply Complex.ext <;> norm_num)
      (by rw [hE, hE]; apply Complex.ext <;> norm_num)

end BordismPresentation.StringNets
