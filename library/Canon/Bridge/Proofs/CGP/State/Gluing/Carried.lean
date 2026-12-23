/-
The identity carries the graph of a gluing onto the graph that covers the pieces.
-/
import Canon.Bridge.Proofs.CGP.State.CoresExtend
import Canon.Bridge.Proofs.CGP.State.Gluing.Seam
import Canon.Bridge.Proofs.CGP.State.Gluing.Squares

/-!
# The two graphs of a gluing agree

Every point of a strand of either graph is a marked point of a face, a marked point of the seam or
a drawn point.  Hence the two graphs have the same cores, their band vectors are joined by
segments that avoid the velocities, and the identity carries one onto the other.

## Main results

* `CGP.DecoratedCobordism.GluedGraphs.cases_curve`: the three kinds of points.
* `CGP.DecoratedCobordism.GluedGraphs.isCarriedBy`: the identity carries the graph that follows
  the gluing onto the covering graph.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup UnrolledSl2 Set

noncomputable section

namespace CGP

/-- The model vector space of a cobordism. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- A segment from a vector to a positive multiple avoids what the multiple avoids. -/
theorem linearIndependent_segment_smul {v b b' : E₂} (h : LinearIndependent ℝ ![v, b']) {a : ℝ}
    (ha : 0 < a) (hb : b' = a • b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![v, (1 - u) • b + u • b'] := by
  have h0 : 0 < (1 - u) / a + u := by
    rcases hu.1.eq_or_lt with h0 | h0
    · simp [← h0, ha]
    · exact add_pos_of_nonneg_of_pos (div_nonneg (by linarith [hu.2]) ha.le) h0
  refine LinearIndependent.pair_iff.2 fun s t hs => ?_
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h s (t * ((1 - u) / a + u)) (by
    rw [← hs, hb]
    match_scalars <;> field_simp)
  exact ⟨h1, (mul_eq_zero.1 h2).resolve_right h0.ne'⟩

omit [r.AtLeastTwo] in
/-- A point of a figure is on neither end. -/
theorem CobordismGraph.fst_ne_of_mem_figure {S S' : DecoratedSurface r}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1) :
    (∀ y, z.1 ≠ W.inEnd y) ∧ ∀ y, z.1 ≠ W.outEnd y := by
  obtain ⟨h, ρ, s, -, a, -, b, -, c, hN, rfl⟩ := T.exists_of_mem_figure_fst hz
  exact ⟨T.chart_ne_inEnd h hN, T.chart_ne_outEnd h hN⟩

/-- A strand of a graph with marked ends that follows a cobordism graph meets the faces in marked
points only. -/
theorem CobordismGraph.IsFollowedBy.exists_point {S S' : DecoratedSurface r}
    {M : DecoratedCobordism S S'}
    {G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
      M.toBordismB.toOther.carrier}
    (hG : M.graph.IsFollowedBy G M.toBordismB.toOtherDiffeomorph)
    {ε : Fin G.numEnds ≃ Fin S.toOther.numPoints ⊕ Fin S'.toOther.numPoints}
    (hm : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      Sum.elim
        (fun p ↦ Canon.IsMarkedEnd G M.toBordismB.toOther.inFace (S.toOther.point p)
          (S.toOther.sign p) (S.toOther.colour p) i b ∧ decide (b = 1) = S.toOther.sign p)
        (fun p ↦ Canon.IsMarkedEnd G M.toBordismB.toOther.outFace (S'.toOther.point p)
          (S'.toOther.sign p) (S'.toOther.colour p) i b ∧ decide (b = 0) = S'.toOther.sign p)
        (ε k))
    {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) :
    (∀ y, G.curve e t = M.toBordismB.toOther.inFace y →
      ∃ p, y = (S.toOther.point p).proj) ∧
    ∀ y, G.curve e t = M.toBordismB.toOther.outFace y →
      ∃ p, y = (S'.toOther.point p).proj := by
  rcases hG.strand e t ht with ⟨i, b, k, rfl, rfl, hk⟩ | ⟨z, hz, -, -, -, hx, -⟩
  · rcases mem_face_of_isMarkedEnd G hm i b k hk with ⟨p, hp⟩ | ⟨p, hp⟩
    · refine ⟨fun y hy => ⟨p, ?_⟩, fun y hy => ?_⟩
      · exact M.toBordismB.toOther.injective_inFace (hy.symm.trans hp)
      · exact absurd (hp.symm.trans hy) (M.toBordismB.toOther.inFace_ne_outFace _ _)
    · refine ⟨fun y hy => ?_, fun y hy => ⟨p, ?_⟩⟩
      · exact absurd (hy.symm.trans hp) (M.toBordismB.toOther.inFace_ne_outFace _ _)
      · exact M.toBordismB.toOther.injective_outFace (hy.symm.trans hp)
  · constructor <;> intro y hy <;> exfalso
    · rw [M.toOther_inFace] at hy
      exact (M.graph.fst_ne_of_mem_figure hz).1 y
        (M.toBordismB.toOtherDiffeomorph.injective (hx.symm.trans hy))
    · rw [M.toOther_outFace] at hy
      exact (M.graph.fst_ne_of_mem_figure hz).2 y
        (M.toBordismB.toOtherDiffeomorph.injective (hx.symm.trans hy))

namespace DecoratedCobordism.GluedGraphs

variable {S S' S'' : DecoratedSurface r}
  {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}
  {j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier}
  {G₁ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    M₁.toBordismB.toOther.carrier}
  {G₂ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    M₂.toBordismB.toOther.carrier}
  {GX G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    X.toBordismB.toOther.carrier}
  (h : GluedGraphs M₁ M₂ X j₁ j₂ G₁ G₂ GX G)
include h

/-- **The three kinds of points** of a strand of the covering graph. -/
theorem cases_curve {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) :
    (∃ p, G.curve e t = X.toBordismB.toOther.inFace (S.toOther.point p).proj) ∨
    (∃ p, G.curve e t = X.toBordismB.toOther.outFace (S''.toOther.point p).proj) ∨
    (∃ p, G.curve e t =
      X.toBordismB.toOtherDiffeomorph (j₁ (M₁.toBordismB.outEnd (S'.mark p).pt))) ∨
    X.graph.IsDrawnAt (G.curve e t) (G.strandColour e) (G.velocity e t) (G.band e t).2 := by
  by_contra! hne
  obtain ⟨hni, hno, hns, hnd⟩ := hne
  refine hnd ?_
  have P := h.pieces
  have hmid : ∀ y, X.toBordismB.toOtherDiffeomorph (j₁ (M₁.toBordismB.outEnd y)) =
      BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁
        (M₁.toBordismB.toOther.outFace y) := fun y => by
    rw [M₁.toOther_outFace, otherLeft_apply]
  have hmem : _ ∈ G.strandsAlong (Canon.collarModel 2) id univ :=
    ⟨e, t, ht, mem_univ _, rfl⟩
  rw [h.strands] at hmem
  have hmeet : ∀ {a b}, BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁ a =
      BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂ b →
      ∃ q, a = M₁.toBordismB.toOther.outFace q ∧ b = M₂.toBordismB.toOther.inFace q := by
    intro a b he
    obtain ⟨_, ⟨q, rfl⟩, ha'⟩ := P.meet.subset ⟨mem_range_self a, ⟨b, he.symm⟩⟩
    obtain rfl := P.injective_left ha'
    exact ⟨q, rfl, P.injective_right (he.symm.trans (P.middle q))⟩
  obtain ⟨ε₁, hε₁⟩ := h.marked₁
  obtain ⟨ε₂, hε₂⟩ := h.marked₂
  rcases hmem with ⟨e₁, t₁, ht₁, -, heq⟩ | ⟨e₁, t₁, ht₁, -, heq⟩
  all_goals
    have hband := congrArg (fun q => q.2.1) heq
    dsimp only at hband
    have hx := congrArg Bundle.TotalSpace.proj hband
    dsimp only at hx
    change G.curve e t = _ at hx
  · refine h.isDrawnAt ht (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨p, rfl⟩ := (h.follows₁.exists_point hε₁ ht₁).1 y
        (P.injective_left ((hx.symm.trans hy).trans (P.inFace y).symm))
      exact hni p hy
    · rw [hx, ← P.outFace] at hy
      obtain ⟨q, hq, -⟩ := hmeet hy
      obtain ⟨p, rfl⟩ := (h.follows₁.exists_point hε₁ ht₁).2 q hq
      exact hns p (hx.trans ((congrArg _ hq).trans (hmid _).symm))
    · obtain ⟨p, rfl⟩ := (h.follows₁.exists_point hε₁ ht₁).2 y
        (P.injective_left ((hx.symm.trans hy).trans (hmid y)))
      exact hns p hy
  · refine h.isDrawnAt ht (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
    · rw [hx, ← P.inFace] at hy
      obtain ⟨q, -, hq⟩ := hmeet hy.symm
      obtain ⟨p, rfl⟩ := (h.follows₂.exists_point hε₂ ht₁).1 q hq
      exact hns p (hx.trans ((congrArg _ hq).trans ((P.middle _).symm.trans (hmid _).symm)))
    · obtain ⟨p, rfl⟩ := (h.follows₂.exists_point hε₂ ht₁).2 y
        (P.injective_right ((hx.symm.trans hy).trans (P.outFace y).symm))
      exact hno p hy
    · obtain ⟨p, rfl⟩ := (h.follows₂.exists_point hε₂ ht₁).1 y
        (P.injective_right ((hx.symm.trans hy).trans ((hmid y).trans (P.middle y))))
      exact hns p hy

/-- The three kinds of points of a strand of the graph that follows the gluing. -/
theorem cases_follows {e : GX.Strand} {t : ℝ} (ht : t ∈ GX.domain e) :
    (∃ p, GX.curve e t = X.toBordismB.toOther.inFace (S.toOther.point p).proj) ∨
    (∃ p, GX.curve e t = X.toBordismB.toOther.outFace (S''.toOther.point p).proj) ∨
    X.graph.IsDrawnAt (GX.curve e t) (GX.strandColour e) (GX.velocity e t) (GX.band e t).2 := by
  by_contra! hne
  obtain ⟨hni, hno, hnd⟩ := hne
  obtain ⟨ε, hε⟩ := h.marked
  refine hnd (h.follows.isDrawnAt (fun i b k hk =>
    (mem_face_of_isMarkedEnd GX hε i b k hk).imp (fun ⟨_, hp⟩ => ⟨_, hp⟩)
      fun ⟨_, hp⟩ => ⟨_, hp⟩) ht (fun y hy => ?_) fun y hy => ?_)
  · obtain ⟨p, rfl⟩ := (h.follows.exists_point hε ht).1 y hy
    exact hni p hy
  · obtain ⟨p, rfl⟩ := (h.follows.exists_point hε ht).2 y hy
    exact hno p hy

/-- The two graphs have one image. -/
theorem image_eq : GX.image = G.image := by
  rw [h.image, h.imageGlued, h.image₁, h.image₂, h.support, image_union, image_image,
    image_image, image_image, image_image]
  exact congrArg₂ (· ∪ ·) (image_congr fun x _ => (otherLeft_apply x).symm)
    (image_congr fun x _ => (otherRight_apply x).symm)

/-- **The identity carries the graph that follows the gluing onto the covering graph.** -/
theorem isCarriedBy : Canon.EmbeddedRibbonGraph.IsCarriedBy id GX G := by
  have P := h.pieces
  set J := X.toBordismB.toOtherDiffeomorph
  set seam : Fin (Nat.card S'.marks) → X.toBordismB.toOther.carrier := fun p =>
    J (j₁ (M₁.toBordismB.outEnd (S'.mark p).pt))
  set F : Set X.toBordismB.toOther.carrier :=
    (range fun p => X.toBordismB.toOther.inFace (S.toOther.point p).proj) ∪
      (range fun p => X.toBordismB.toOther.outFace (S''.toOther.point p).proj) ∪ range seam
  have hF : F.Finite := ((finite_range _).union (finite_range _)).union (finite_range _)
  have hdG : ∀ e t, t ∈ G.domain e → G.curve e t ∉ F →
      X.graph.IsDrawnAt (G.curve e t) (G.strandColour e) (G.velocity e t) (G.band e t).2 := by
    intro e t ht hne
    rcases h.cases_curve ht with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | hd
    exacts [absurd (Or.inl (Or.inl ⟨p, hp.symm⟩)) hne, absurd (Or.inl (Or.inr ⟨p, hp.symm⟩)) hne,
      absurd (Or.inr ⟨p, hp.symm⟩) hne, hd]
  have hdX : ∀ e t, t ∈ GX.domain e → GX.curve e t ∉ F →
      X.graph.IsDrawnAt (GX.curve e t) (GX.strandColour e) (GX.velocity e t)
        (GX.band e t).2 := by
    intro e t ht hne
    rcases h.cases_follows ht with ⟨p, hp⟩ | ⟨p, hp⟩ | hd
    exacts [absurd (Or.inl (Or.inl ⟨p, hp.symm⟩)) hne, absurd (Or.inl (Or.inr ⟨p, hp.symm⟩)) hne,
      hd]
  -- the points of `F` are off all squares
  have hFw : ∀ x ∈ F, ∀ w ∈ X.graph.figure.2, x ∉ J '' range w.1 := by
    rintro x hx w hw ⟨_, ⟨q, rfl⟩, rfl⟩
    obtain ⟨hi, ho, hs⟩ := h.square_apply_ne hw q
    rcases hx with (⟨p, hp⟩ | ⟨p, hp⟩) | ⟨p, hp⟩
    exacts [hi _ hp.symm, ho _ hp.symm, hs _ (J.injective hp.symm)]
  have hcG : ∀ x ∈ F, ∀ c, x ∉ G.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
    rintro x hx c ⟨q, hq, rfl⟩
    obtain ⟨w, hw, ⟨ρ, hρ, hK⟩, -⟩ := h.exists_square c
    have hq' : ρ q ∈ RibbonGraphB.unitSquare :=
      (show Icc (0 : ℝ × ℝ) 1 = RibbonGraphB.unitSquare from Icc_prod_eq 0 1) ▸ hρ.bijOn.mapsTo hq
    exact hFw _ hx w hw ⟨_, ⟨⟨ρ q, hq'⟩, rfl⟩, (hK q hq hq').symm⟩
  obtain ⟨eC, σ, hσ, hK, hbox⟩ := h.exists_couponEquiv
  have hcX : ∀ x ∈ F, ∀ c, x ∉ GX.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
    rintro x hx c ⟨q, hq, rfl⟩
    exact hcG _ hx (eC c) ⟨σ c q, (hσ c).bijOn.mapsTo hq, (hK c q hq).symm⟩
  -- drawn points of one graph lie on the other
  have hGX : G.CoresLie GX := by
    refine Canon.EmbeddedRibbonGraph.coresLie_of_off_finite (fun e t ht => ?_) hF hcX
      fun e t ht hne => ?_
    · exact h.image_eq.ge (Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
    · have hd := hdG e t ht hne
      obtain ⟨z, hz, -, -, -, hx, -⟩ := id hd
      obtain ⟨e', t', ht', hc'⟩ := h.follows.strand_surj z hz
      have hc : GX.curve e' t' = G.curve e t := hc'.trans hx.symm
      have hd' := hdX e' t' ht' (by rwa [hc])
      rw [hc] at hd'
      obtain ⟨hcol, hvel, -⟩ := hd'.compare hd
      exact ⟨e', t', ht', hc, hcol.symm, hvel⟩
  have hXG : GX.CoresLie G := by
    refine Canon.EmbeddedRibbonGraph.coresLie_of_off_finite (fun e t ht => ?_) hF hcG
      fun e t ht hne => ?_
    · exact h.image_eq.le (Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
    · have hd := hdX e t ht hne
      obtain ⟨z, hz, -, -, -, hx, -⟩ := id hd
      obtain ⟨e', t', ht', hc⟩ :
          ∃ e', ∃ t' ∈ G.domain e', G.curve e' t' = GX.curve e t := by
        by_cases hs : z.1 ∈ range (j₁ ∘ M₁.toBordismB.outEnd)
        · obtain ⟨y, hy⟩ := hs
          rcases h.image_eq.le (Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)) with hm | hm
          · obtain ⟨e', t', ht', hc⟩ := mem_iUnion.1 hm
            exact ⟨e', t', ht', hc⟩
          · obtain ⟨c, q, hq, hcq⟩ := mem_iUnion.1 hm
            obtain ⟨w, hw, ⟨ρ, hρ, hKw⟩, -⟩ := h.exists_square c
            have hq' : ρ q ∈ RibbonGraphB.unitSquare :=
              (show Icc (0 : ℝ × ℝ) 1 = RibbonGraphB.unitSquare from Icc_prod_eq 0 1) ▸ hρ.bijOn.mapsTo hq
            rw [hKw q hq hq', hx] at hcq
            exact absurd ((J.injective hcq).trans hy.symm) ((h.square_apply_ne hw _).2.2 y)
        · obtain ⟨e', t', ht', hc'⟩ := h.exists_strand hz hs
          exact ⟨e', t', ht', hc'.trans hx.symm⟩
      have hd' := hdG e' t' ht' (by rwa [hc])
      rw [hc] at hd'
      obtain ⟨hcol, hvel, -⟩ := hd'.compare hd
      exact ⟨e', t', ht', hc, hcol.symm, hvel⟩
  -- the bands on the two faces
  have hi : BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁ ∘
      M₁.toBordismB.toOther.inFace = X.toBordismB.toOther.inFace := funext P.inFace
  have ho : BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂ ∘
      M₂.toBordismB.toOther.outFace = X.toBordismB.toOther.outFace := funext P.outFace
  have hface : ∀ e t e' t', t ∈ GX.domain e → t' ∈ G.domain e' → G.curve e' t' = GX.curve e t →
      ((∃ p, GX.curve e t = X.toBordismB.toOther.inFace (S.toOther.point p).proj) ∨
        ∃ p, GX.curve e t = X.toBordismB.toOther.outFace (S''.toOther.point p).proj) →
      ∃ a : ℝ, 0 < a ∧ ((G.band e' t').2 : E₂) = a • (show E₂ from (GX.band e t).2) := by
    intro e t e' t' ht ht' hc hp
    obtain ⟨ε, hε⟩ := h.marked
    obtain ⟨εG, hεG⟩ := h.markedGlued
    rw [hi, ho] at hεG
    have key : ∀ {a b : ℝ} {u w v : E₂}, 0 < a → 0 < b → u = a • v → w = b • v →
        ∃ k : ℝ, 0 < k ∧ w = k • u := fun {a b u w v} ha hb hu hw =>
      ⟨b / a, div_pos hb ha, by rw [hu, hw, smul_smul, div_mul_cancel₀ b ha.ne']⟩
    rcases hp with ⟨p, hp⟩ | ⟨p, hp⟩
    · obtain ⟨a, ha, hu⟩ := (exists_band_of_isMarkedEnd GX ε hε ht).1 p hp
      obtain ⟨b, hb, hw⟩ := (exists_band_of_isMarkedEnd G εG hεG ht').1 p (hc.trans hp)
      exact key ha hb hu hw
    · obtain ⟨a, ha, hu⟩ := (exists_band_of_isMarkedEnd GX ε hε ht).2 p hp
      obtain ⟨b, hb, hw⟩ := (exists_band_of_isMarkedEnd G εG hεG ht').2 p (hc.trans hp)
      exact key ha hb hu hw
  refine isCarriedBy_id_of_segments hXG hGX eC σ (fun c => (hσ c).isBaseChange) hK hbox (fun e t e' t' ht ht' hc u hu => ?_)
    fun i b k hk j b' hc => ?_
  · rcases h.cases_follows ht with hp | hp | hd
    · obtain ⟨a, ha, hb⟩ := hface e t e' t' ht ht' hc (Or.inl hp)
      exact linearIndependent_segment_smul (G.linearIndependent_band e' ht') ha hb hu
    · obtain ⟨a, ha, hb⟩ := hface e t e' t' ht ht' hc (Or.inr hp)
      exact linearIndependent_segment_smul (G.linearIndependent_band e' ht') ha hb hu
    obtain ⟨e₂, t₂, ht₂, hc₂, -, k, hk, hv⟩ := hGX e' t' ht'
    have hv₂ := GX.velocity_eq_of_curve_eq ht₂ ht (hc₂.trans hc)
    have hvel : (G.velocity e' t' : E₂) = k • (show E₂ from GX.velocity e t) := hv.trans
      (congrArg (k • ·) hv₂)
    have hdG' : X.graph.IsDrawnAt (GX.curve e t) (GX.strandColour e) (G.velocity e' t')
        (G.band e' t').2 := by
      rcases h.cases_curve ht' with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | hd'
      · exact absurd (hc.symm.trans hp) fun e0 => by
          obtain ⟨z, hz, -, -, -, hx, -⟩ := hd
          rw [e0, X.toOther_inFace] at hx
          exact (X.graph.fst_ne_of_mem_figure hz).1 _ (J.injective hx).symm
      · exact absurd (hc.symm.trans hp) fun e0 => by
          obtain ⟨z, hz, -, -, -, hx, -⟩ := hd
          rw [e0, X.toOther_outFace] at hx
          exact (X.graph.fst_ne_of_mem_figure hz).2 _ (J.injective hx).symm
      · obtain ⟨α, hα, hb⟩ := h.band_seam ht' hp
        rw [hvel, hb]
        have hx : GX.curve e t = _ := hc.symm.trans hp
        rw [hx] at hd ⊢
        exact (h.isDrawnAt_seam hd hα).smul hk
      · rw [hc] at hd'
        rwa [(hd.compare hd').1] at hd'
    exact (hd.compare hdG').2.2 u hu
  · have hbI : ∀ b : Fin 2, (((b : ℕ) : ℝ)) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc
    refine hface (Sum.inr i) _ (Sum.inr j) _ (hbI b) (hbI b') hc ?_
    obtain ⟨ε, hε⟩ := h.marked
    exact mem_face_of_isMarkedEnd GX hε i b k hk

end DecoratedCobordism.GluedGraphs

end CGP

end
