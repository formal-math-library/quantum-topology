/-
The graphs read from two decorated cobordisms and from their gluing.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.Class
import Canon.Bridge.Proofs.CGP.State.GluedPieces
import Canon.Bridge.Proofs.CGP.State.Gluing.Drawn
import Canon.CGP.CobordismGluing
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# The graphs of a gluing

A gluing of decorated cobordisms comes with two graphs that follow the graphs of the pieces, one
that follows the glued graph and one that covers the images of the first two.  Off the two faces
and the seam all of them are drawn in the glued figure.

## Main definitions

* `CGP.DecoratedCobordism.GluedGraphs`: the four graphs with what is known about them.

## Main results

* `CGP.DecoratedCobordism.GluedGraphs.isDrawnAt`: the covering graph is drawn in the glued figure.
* `CGP.DecoratedCobordism.GluedGraphs.exists_strand`: every point of the glued figure off the
  seam lies on the covering graph.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup UnrolledSl2 Set

noncomputable section

namespace CGP

/-- The model vector space of a cobordism. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

omit [NeZero r] in
/-- The free ends of a graph with marked ends are on the two faces. -/
theorem mem_face_of_isMarkedEnd {S T : Canon.DecoratedSurface r} {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (Canon.collarModel 2) ∞ W]
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) W)
    {fin : S.surface.carrier → W} {fout : T.surface.carrier → W}
    {ε : Fin G.numEnds ≃ Fin S.numPoints ⊕ Fin T.numPoints}
    (hm : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      Sum.elim
        (fun p ↦ Canon.IsMarkedEnd G fin (S.point p) (S.sign p) (S.colour p) i b ∧
          decide (b = 1) = S.sign p)
        (fun p ↦ Canon.IsMarkedEnd G fout (T.point p) (T.sign p) (T.colour p) i b ∧
          decide (b = 0) = T.sign p)
        (ε k))
    (i : Fin G.numEdges) (b : Fin 2) (k : Fin G.numEnds) (h : G.endpoint (i, b) = Sum.inr k) :
    (∃ p, (G.edge i ((b : ℕ) : ℝ)).proj = fin (S.point p).proj) ∨
      ∃ p, (G.edge i ((b : ℕ) : ℝ)).proj = fout (T.point p).proj := by
  have h' := hm i b k h
  rcases hk : ε k with p | p <;> rw [hk] at h' <;> obtain ⟨⟨-, hx, -⟩, -⟩ := h'
  exacts [Or.inl ⟨p, hx⟩, Or.inr ⟨p, hx⟩]

namespace CobordismGraph

variable {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
  {T : CobordismGraph (S := S) (S' := S') W} {x : W.toOther.carrier}
  {c : Canon.UnrolledWeightModule r} {v b : E₂}

/-- A positive multiple of the velocity is as good. -/
theorem IsDrawnAt.smul (h : T.IsDrawnAt x c v b) {k : ℝ} (hk : 0 < k) :
    T.IsDrawnAt x c (k • v) b := by
  obtain ⟨z, hz, w, a, ha, hx, hc, rfl, hb, hw⟩ := h
  exact ⟨z, hz, w, k * a, mul_pos hk ha, hx, hc, smul_smul k a _, hb, hw⟩

end CobordismGraph

namespace DecoratedCobordism

variable {S S' S'' : DecoratedSurface r} (M₁ : DecoratedCobordism S S')
  (M₂ : DecoratedCobordism S' S'') (X : DecoratedCobordism S S'')

/-- Graphs of the other part of the library that follow the graphs of two decorated cobordisms and of their
gluing, and one graph on the glued manifold that covers the images of the first two. -/
structure GluedGraphs (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier)
    (G₁ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
      M₁.toBordismB.toOther.carrier)
    (G₂ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
      M₂.toBordismB.toOther.carrier)
    (GX G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
      X.toBordismB.toOther.carrier) : Prop where
  gluing : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂
  support : X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support
  points : {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
    (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1
  squares : X.graph.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2
  follows₁ : M₁.graph.IsFollowedBy G₁ M₁.toBordismB.toOtherDiffeomorph
  follows₂ : M₂.graph.IsFollowedBy G₂ M₂.toBordismB.toOtherDiffeomorph
  follows : X.graph.IsFollowedBy GX X.toBordismB.toOtherDiffeomorph
  marked₁ : ∃ ε : Fin G₁.numEnds ≃ Fin S.toOther.numPoints ⊕ Fin S'.toOther.numPoints,
    ∀ i b k, G₁.endpoint (i, b) = Sum.inr k →
      Sum.elim
        (fun p ↦ Canon.IsMarkedEnd G₁ M₁.toBordismB.toOther.inFace (S.toOther.point p)
          (S.toOther.sign p) (S.toOther.colour p) i b ∧ decide (b = 1) = S.toOther.sign p)
        (fun p ↦ Canon.IsMarkedEnd G₁ M₁.toBordismB.toOther.outFace (S'.toOther.point p)
          (S'.toOther.sign p) (S'.toOther.colour p) i b ∧ decide (b = 0) = S'.toOther.sign p)
        (ε k)
  marked₂ : ∃ ε : Fin G₂.numEnds ≃ Fin S'.toOther.numPoints ⊕ Fin S''.toOther.numPoints,
    ∀ i b k, G₂.endpoint (i, b) = Sum.inr k →
      Sum.elim
        (fun p ↦ Canon.IsMarkedEnd G₂ M₂.toBordismB.toOther.inFace (S'.toOther.point p)
          (S'.toOther.sign p) (S'.toOther.colour p) i b ∧ decide (b = 1) = S'.toOther.sign p)
        (fun p ↦ Canon.IsMarkedEnd G₂ M₂.toBordismB.toOther.outFace (S''.toOther.point p)
          (S''.toOther.sign p) (S''.toOther.colour p) i b ∧ decide (b = 0) = S''.toOther.sign p)
        (ε k)
  marked : ∃ ε : Fin GX.numEnds ≃ Fin S.toOther.numPoints ⊕ Fin S''.toOther.numPoints,
    ∀ i b k, GX.endpoint (i, b) = Sum.inr k →
      Sum.elim
        (fun p ↦ Canon.IsMarkedEnd GX X.toBordismB.toOther.inFace (S.toOther.point p)
          (S.toOther.sign p) (S.toOther.colour p) i b ∧ decide (b = 1) = S.toOther.sign p)
        (fun p ↦ Canon.IsMarkedEnd GX X.toBordismB.toOther.outFace (S''.toOther.point p)
          (S''.toOther.sign p) (S''.toOther.colour p) i b ∧ decide (b = 0) = S''.toOther.sign p)
        (ε k)
  markedGlued : ∃ ε : Fin G.numEnds ≃ Fin S.toOther.numPoints ⊕ Fin S''.toOther.numPoints,
    ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      Sum.elim
        (fun p ↦ Canon.IsMarkedEnd G (BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁ ∘
            M₁.toBordismB.toOther.inFace) (S.toOther.point p)
          (S.toOther.sign p) (S.toOther.colour p) i b ∧ decide (b = 1) = S.toOther.sign p)
        (fun p ↦ Canon.IsMarkedEnd G (BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂ ∘
            M₂.toBordismB.toOther.outFace) (S''.toOther.point p)
          (S''.toOther.sign p) (S''.toOther.colour p) i b ∧ decide (b = 0) = S''.toOther.sign p)
        (ε k)
  image₁ : G₁.image = M₁.toBordismB.toOtherDiffeomorph '' M₁.graph.support
  image₂ : G₂.image = M₂.toBordismB.toOtherDiffeomorph '' M₂.graph.support
  image : GX.image = X.toBordismB.toOtherDiffeomorph '' X.graph.support
  imageGlued : G.image =
    BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁ '' G₁.image ∪
      BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂ '' G₂.image
  coupons : G.couponsAlong id =
    G₁.couponsAlong (BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁) ∪
      G₂.couponsAlong (BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂)
  strands : G.strandsAlong (Canon.collarModel 2) id univ =
    G₁.strandsAlong (Canon.collarModel 2)
        (BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁) univ ∪
      G₂.strandsAlong (Canon.collarModel 2)
        (BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂) univ

variable {M₁ M₂ X} {j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier}

omit [r.AtLeastTwo] in
/-- The map of the first piece commutes with the copies. -/
theorem otherLeft_apply (x : M₁.toBordismB.carrier) :
    BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁
        (M₁.toBordismB.toOtherDiffeomorph x) =
      X.toBordismB.toOtherDiffeomorph (j₁ x) :=
  congrArg (fun w => X.toBordismB.toOtherPoint (j₁ w))
    (M₁.toBordismB.toOtherPoint.symm_apply_apply x)

omit [r.AtLeastTwo] in
/-- The map of the second piece commutes with the copies. -/
theorem otherRight_apply (x : M₂.toBordismB.carrier) :
    BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂
        (M₂.toBordismB.toOtherDiffeomorph x) =
      X.toBordismB.toOtherDiffeomorph (j₂ x) :=
  congrArg (fun w => X.toBordismB.toOtherPoint (j₂ w))
    (M₂.toBordismB.toOtherPoint.symm_apply_apply x)

variable {G₁ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    M₁.toBordismB.toOther.carrier}
  {G₂ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    M₂.toBordismB.toOther.carrier}
  {GX G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    X.toBordismB.toOther.carrier}

namespace GluedGraphs

variable (h : GluedGraphs M₁ M₂ X j₁ j₂ G₁ G₂ GX G)
include h

/-- The two maps, read in the other part of the library. -/
theorem pieces : BordismB.IsGluing.OtherPieces M₁.toBordismB M₂.toBordismB X.toBordismB
    (BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁)
    (BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂) :=
  h.gluing.otherPieces

/-- The images of drawn points of the two pieces avoid the faces and the seam. -/
theorem apply_ne :
    (∀ p : M₁.toBordismB.carrier, (∀ y, p ≠ M₁.toBordismB.inEnd y) →
      (∀ y, p ≠ M₁.toBordismB.outEnd y) →
      (∀ y, X.toBordismB.toOtherDiffeomorph (j₁ p) ≠ X.toBordismB.toOther.inFace y) ∧
      (∀ y, X.toBordismB.toOtherDiffeomorph (j₁ p) ≠ X.toBordismB.toOther.outFace y) ∧
      ∀ y, j₁ p ≠ j₁ (M₁.toBordismB.outEnd y)) ∧
    ∀ p : M₂.toBordismB.carrier, (∀ y, p ≠ M₂.toBordismB.inEnd y) →
      (∀ y, p ≠ M₂.toBordismB.outEnd y) →
      (∀ y, X.toBordismB.toOtherDiffeomorph (j₂ p) ≠ X.toBordismB.toOther.inFace y) ∧
      (∀ y, X.toBordismB.toOtherDiffeomorph (j₂ p) ≠ X.toBordismB.toOther.outFace y) ∧
      ∀ y, j₂ p ≠ j₁ (M₁.toBordismB.outEnd y) := by
  have hJ := X.toBordismB.toOtherDiffeomorph.injective
  refine ⟨fun p hin hout => ⟨fun y e => ?_, fun y e => ?_, fun y e => ?_⟩,
    fun p hin hout => ⟨fun y e => ?_, fun y e => ?_, fun y e => ?_⟩⟩
  · rw [X.toOther_inFace, ← h.gluing.apply_inEnd] at e
    exact hin y (h.gluing.injective_left (hJ e))
  · rw [X.toOther_outFace, ← h.gluing.apply_outEnd] at e
    obtain ⟨y', hp, -⟩ := (h.gluing.eq_iff _ _).1 (hJ e)
    exact hout y' hp
  · exact hout y (h.gluing.injective_left e)
  · rw [X.toOther_inFace, ← h.gluing.apply_inEnd] at e
    obtain ⟨y', -, hp⟩ := (h.gluing.eq_iff _ _).1 (hJ e).symm
    exact hin y' hp
  · rw [X.toOther_outFace, ← h.gluing.apply_outEnd] at e
    exact hout y (h.gluing.injective_right (hJ e))
  · obtain ⟨y', -, hp⟩ := (h.gluing.eq_iff _ _).1 e.symm
    exact hin y' hp

/-- A point of the covering graph off the faces and the seam comes from a point inside one of
the pieces and is drawn in the glued figure. -/
theorem isDrawnAt {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    (hin : ∀ y, G.curve e t ≠ X.toBordismB.toOther.inFace y)
    (hout : ∀ y, G.curve e t ≠ X.toBordismB.toOther.outFace y)
    (hseam : ∀ y, G.curve e t ≠ X.toBordismB.toOtherDiffeomorph
      (j₁ (M₁.toBordismB.outEnd y))) :
    X.graph.IsDrawnAt (G.curve e t) (G.strandColour e) (G.velocity e t) (G.band e t).2 := by
  have P := h.pieces
  have hmid : ∀ y, X.toBordismB.toOtherDiffeomorph (j₁ (M₁.toBordismB.outEnd y)) =
      BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁
        (M₁.toBordismB.toOther.outFace y) := fun y => by
    rw [M₁.toOther_outFace, otherLeft_apply]
  have hid : ∀ (v : E₂), (Canon.differential (Canon.collarModel 2) (Canon.collarModel 2) id
      (G.curve e t) v : E₂) = v := fun v => by
    rw [Canon.differential, mfderiv_id]
    rfl
  have hmem : _ ∈ G.strandsAlong (Canon.collarModel 2) id univ :=
    ⟨e, t, ht, mem_univ _, rfl⟩
  rw [h.strands] at hmem
  rcases hmem with ⟨e₁, t₁, ht₁, -, heq⟩ | ⟨e₁, t₁, ht₁, -, heq⟩
  all_goals
    obtain ⟨hcol, hband, hrays⟩ : _ ∧ _ ∧ _ := ⟨congrArg Prod.fst heq,
      congrArg (fun q => q.2.1) heq, congrArg (fun q => q.2.2) heq⟩
    dsimp only at hcol hband hrays
    have hx := congrArg Bundle.TotalSpace.proj hband
    have hb : ((G.band e t).2 : E₂) = _ :=
      (hid _).symm.trans (congrArg (fun q : TangentBundle (Canon.collarModel 2)
        X.toBordismB.toOther.carrier => (q.2 : E₂)) hband)
    obtain ⟨a, ha, hv⟩ : ∃ a ∈ Ioi (0 : ℝ), _ = (G.velocity e t : E₂) := by
      have h1 : (G.velocity e t : E₂) ∈ (fun a : ℝ => a • (show E₂ from Canon.differential
          (Canon.collarModel 2) (Canon.collarModel 2) id (G.curve e t) (G.velocity e t))) ''
          Ioi 0 :=
        ⟨1, mem_Ioi.2 one_pos, by simp only [hid, one_smul]⟩
      exact hrays.subset h1
    dsimp only at hx
    change G.curve e t = _ at hx
    rw [hx] at hin hout hseam ⊢
  · have hm := h.marked₁
    obtain ⟨ε, hε⟩ := hm
    have hd := h.follows₁.isDrawnAt (fun i b k hk =>
        (mem_face_of_isMarkedEnd G₁ hε i b k hk).imp (fun ⟨_, hp⟩ => ⟨_, hp⟩)
          fun ⟨_, hp⟩ => ⟨_, hp⟩) ht₁
      (fun y hy => hin y (by rw [hy, P.inFace]))
      (fun y hy => hseam y (by rw [hy, hmid]))
    have hj : ∀ z ∈ M₁.graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 ∧
          M₁.toBordismB.orientation.PreservesAt X.toBordismB.orientation j₁ z.1 := fun z hz =>
      ⟨(h.gluing.isLocalDiffeomorphAt_left _
          (M₁.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp),
        h.gluing.preservesAt_left _ (M₁.graph.fst_mem_of_mem_figure hz).2.2⟩
    have h' := (hd.map (P.smooth_left.mdifferentiable (by simp)) otherLeft_apply
      (fun z hz => (h.points.ge (Or.inl hz)).1) hj).smul (mem_Ioi.1 ha)
    rw [hcol, hb, ← hv]
    exact h'
  · have hm := h.marked₂
    obtain ⟨ε, hε⟩ := hm
    have hd := h.follows₂.isDrawnAt (fun i b k hk =>
        (mem_face_of_isMarkedEnd G₂ hε i b k hk).imp (fun ⟨_, hp⟩ => ⟨_, hp⟩)
          fun ⟨_, hp⟩ => ⟨_, hp⟩) ht₁
      (fun y hy => hseam y (by rw [hy, ← P.middle, hmid]))
      (fun y hy => hout y (by rw [hy, P.outFace]))
    have hj : ∀ z ∈ M₂.graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 ∧
          M₂.toBordismB.orientation.PreservesAt X.toBordismB.orientation j₂ z.1 := fun z hz =>
      ⟨(h.gluing.isLocalDiffeomorphAt_right _
          (M₂.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp),
        h.gluing.preservesAt_right _ (M₂.graph.fst_mem_of_mem_figure hz).2.1⟩
    have h' := (hd.map (P.smooth_right.mdifferentiable (by simp)) otherRight_apply
      (fun z hz => (h.points.ge (Or.inr hz)).1) hj).smul (mem_Ioi.1 ha)
    rw [hcol, hb, ← hv]
    exact h'

/-- A point of the glued figure off the seam lies on a strand of the covering graph. -/
theorem exists_strand {z : Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r} (hz : z ∈ X.graph.figure.1)
    (hs : z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)) :
    ∃ e, ∃ t ∈ G.domain e, G.curve e t = X.toBordismB.toOtherDiffeomorph z.1 := by
  have key : ∀ {q}, q ∈ G.strandsAlong (Canon.collarModel 2) id univ →
      ∃ e, ∃ t ∈ G.domain e, G.curve e t = q.2.1.proj := by
    rintro _ ⟨e, t, ht, -, rfl⟩
    exact ⟨e, t, ht, rfl⟩
  rcases h.points.subset ⟨hz, hs⟩ with ⟨z₁, hz₁, rfl⟩ | ⟨z₁, hz₁, rfl⟩
  · obtain ⟨e₁, t₁, ht₁, hc⟩ := h.follows₁.strand_surj z₁ hz₁
    obtain ⟨e, t, ht, he⟩ := key (h.strands.ge (Or.inl ⟨e₁, t₁, ht₁, mem_univ _, rfl⟩))
    refine ⟨e, t, ht, he.trans ?_⟩
    show BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁ (G₁.curve e₁ t₁) = _
    rw [hc]
    exact otherLeft_apply z₁.1
  · obtain ⟨e₁, t₁, ht₁, hc⟩ := h.follows₂.strand_surj z₁ hz₁
    obtain ⟨e, t, ht, he⟩ := key (h.strands.ge (Or.inr ⟨e₁, t₁, ht₁, mem_univ _, rfl⟩))
    refine ⟨e, t, ht, he.trans ?_⟩
    show BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂ (G₂.curve e₁ t₁) = _
    rw [hc]
    exact otherRight_apply z₁.1

end GluedGraphs

end DecoratedCobordism

end CGP

end
