import Canon.Bridge.Proofs.CGP.State.Reflect.Cobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Reflections of composites

The reflection of a composite is a composite of the reflections: the Maslov index changes its sign
with the cup product form, and a graph that covers two others still does so when all three are
turned around. An adapted collar stays adapted.

## Main results

* `Canon.DecoratedCobordism.IsComposite.reflect`;
* `Canon.DecoratedCobordism.HasAdaptedCollar.reflect`,
  `Canon.DecoratedCobordism.HasAdaptedInCollar.reflect`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- The Maslov index changes its sign with the form. -/
lemma maslovIndex_neg {V : Type*} [AddCommGroup V] [Module ℝ V] (β : LinearMap.BilinForm ℝ V)
    (A B C : Submodule ℝ V) : maslovIndex (-β) A B C = -maslovIndex β A B C := by
  have h : maslovForm (-β) A B C = -maslovForm β A B C := QuadraticMap.ext fun _ ↦ rfl
  simp only [maslovIndex, h, sigPos_neg, sigNeg_neg, neg_sub]

namespace EmbeddedRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The half turn of the unit square. -/
def squareTurn (p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ))) : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) :=
  ⟨rectTurn p, mapsTo_rectTurn p.2⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace H' N] in
/-- The coupons of the turned graph are those of the graph, turned. -/
lemma couponsAlong_turnAround (f : M → N) :
    T.turnAround.couponsAlong f =
      (fun q ↦ (turnedLabel q.1, q.2 ∘ squareTurn)) '' T.couponsAlong f := by
  rw [couponsAlong, couponsAlong, ← range_comp]
  rfl

omit [FiniteDimensional ℝ E] in
/-- A turned strand runs backwards with the opposite vector. -/
lemma strand_turnAround (e : T.Strand) :
    ∃ c : ℝ, MapsTo (fun t ↦ c - t) (T.domain e) (T.domain e) ∧ ∀ t ∈ T.domain e,
      T.turnAround.curve e t = T.curve e (c - t) ∧
      ((T.turnAround.band e t).2 : E) = -((T.band e (c - t)).2 : E) ∧
      T.turnAround.velocity e t = -T.velocity e (c - t) := by
  rcases e with i | i
  · refine ⟨0, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    rw [zero_sub]
    refine ⟨rfl, rfl, ?_⟩
    show (mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.loop i (-u)).proj) univ t (1 : ℝ) : E) =
      -(mfderivWithin 𝓘(ℝ) I (fun u ↦ (T.loop i u).proj) univ (-t) (1 : ℝ) : E)
    rw [mfderivWithin_univ, mfderivWithin_univ]
    exact T.curveVelocity_loop_neg i t
  · exact ⟨1, mapsTo_one_sub, fun t ht ↦ ⟨rfl, rfl, T.mfderivWithin_edge_one_sub i ht⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The strands of the turned graph are those of the graph with vector and direction negated. -/
lemma strandsAlong_turnAround (f : M → N) (U : Set M) :
    T.turnAround.strandsAlong J f U =
      (fun q ↦ (q.1, negVector J q.2.1, Neg.neg '' q.2.2)) '' T.strandsAlong J f U := by
  have key : ∀ (e : T.Strand) (c t : ℝ), T.turnAround.curve e t = T.curve e (c - t) →
      ((T.turnAround.band e t).2 : E) = -((T.band e (c - t)).2 : E) →
      T.turnAround.velocity e t = -T.velocity e (c - t) →
      ((T.strandColour e, (⟨f (T.turnAround.curve e t), differential I J f
          (T.turnAround.curve e t) (T.turnAround.band e t).2⟩ : TangentBundle J N),
          (fun a : ℝ ↦ a • differential I J f (T.turnAround.curve e t)
            (T.turnAround.velocity e t)) '' Ioi 0) :
        UnrolledWeightModule r × TangentBundle J N × Set E') =
        (T.strandColour e, negVector J (⟨f (T.curve e (c - t)), differential I J f
          (T.curve e (c - t)) (T.band e (c - t)).2⟩ : TangentBundle J N),
          Neg.neg '' ((fun a : ℝ ↦ a • differential I J f (T.curve e (c - t))
            (T.velocity e (c - t))) '' Ioi 0)) := by
    intro e c t h₁ h₂ h₃
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [h₁]
      refine congrArg (fun v : E' ↦ (⟨_, v⟩ : TangentBundle J N)) ?_
      show differential I J f _ (T.turnAround.band e t).2 =
        -differential I J f _ (T.band e (c - t)).2
      exact (congrArg _ h₂).trans (map_neg (differential I J f (T.curve e (c - t))) _)
    · rw [h₁, h₃, image_image]
      refine image_congr fun a _ ↦ ?_
      rw [← smul_neg]
      exact congrArg (a • ·) (map_neg (differential I J f (T.curve e (c - t))) _)
  ext q
  constructor
  · rintro ⟨e, t, ht, hU, rfl⟩
    obtain ⟨c, hc, h⟩ := T.strand_turnAround e
    obtain ⟨h₁, h₂, h₃⟩ := h t ht
    exact ⟨_, ⟨e, c - t, hc ht, h₁ ▸ hU, rfl⟩, (key e c t h₁ h₂ h₃).symm⟩
  · rintro ⟨_, ⟨e, t, ht, hU, rfl⟩, rfl⟩
    obtain ⟨c, hc, h⟩ := T.strand_turnAround e
    obtain ⟨h₁, h₂, h₃⟩ := h (c - t) (hc ht)
    rw [sub_sub_cancel] at h₁ h₂ h₃
    refine ⟨e, c - t, hc ht, h₁.symm ▸ hU, ?_⟩
    have := key e c (c - t)
    rw [sub_sub_cancel] at this
    exact (this h₁ h₂ h₃).symm

end EmbeddedRibbonGraph

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- The reflection of a gluing glues the reflections. -/
theorem IsGluing.reflect {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} (h : IsGluing M₁ M₂ M) :
    IsGluing M₁.reflect M₂.reflect M.reflect := by
  obtain ⟨hw, j₁, j₂, ⟨a₁, b₁, d₁, o₁⟩, ⟨a₂, b₂, d₂, o₂⟩, hu, hi, hmid, hin, hout, himg, hcp,
    hst, c, ⟨f₁, k₁, e₁, c₁⟩, ⟨f₂, k₂, e₂, c₂⟩, cM⟩ := h
  have hB : M.reflect.basePoints ∪ j₁ '' (M₁.bordism.reflect.outFace '' range T.reflect.basePoint) =
      M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint) :=
    congrArg₂ (fun A B ↦ A ∪ j₁ '' B) M.basePoints_bordism_reflect
      (image_congr fun y _ ↦ M₁.bordism.outFace_reflect y)
  have hc : MapsTo M.reflectComplement
      (Subtype.val ⁻¹' (M.reflect.basePoints ∪
        j₁ '' (M₁.bordism.reflect.outFace '' range T.reflect.basePoint)))
      (Subtype.val ⁻¹' (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))) :=
    fun _ hp ↦ hB.subset hp
  have hc' : MapsTo M.complementReflect
      (Subtype.val ⁻¹' (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint)))
      (Subtype.val ⁻¹' (M.reflect.basePoints ∪
        j₁ '' (M₁.bordism.reflect.outFace '' range T.reflect.basePoint))) :=
    fun _ hp ↦ hB.superset hp
  have k₁' : MapsTo (f₁.comp M₁.reflectComplement) (Subtype.val ⁻¹' M₁.reflect.basePoints)
      (Subtype.val ⁻¹' (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))) :=
    fun _ hp ↦ k₁ (M₁.mapsTo_reflectComplement hp)
  have k₂' : MapsTo (f₂.comp M₂.reflectComplement) (Subtype.val ⁻¹' M₂.reflect.basePoints)
      (Subtype.val ⁻¹' (M.basePoints ∪ j₁ '' (M₁.bordism.outFace '' range T.basePoint))) :=
    fun _ hp ↦ k₂ (M₂.mapsTo_reflectComplement hp)
  refine ⟨?_, j₁, j₂, ⟨a₁, b₁, d₁, isOrientationPreserving_neg_neg_iff.2 o₁⟩,
    ⟨a₂, b₂, d₂, isOrientationPreserving_neg_neg_iff.2 o₂⟩, hu, hi, hmid, hin, hout, ?_, ?_, ?_,
    RelativeCohomologyOne.map M.reflectComplement hc c,
    ⟨M.complementReflect.comp (f₁.comp M₁.reflectComplement), fun _ hp ↦ hc' (k₁' hp),
      fun p ↦ (M.coe_complementReflect _).trans
        ((e₁ _).trans (congrArg j₁ (M₁.coe_reflectComplement p))),
      (M.map_complementReflect _ hc _ k₁' c).trans
        ((RelativeCohomologyOne.map_map M₁.reflectComplement _ f₁ k₁ c).symm.trans
          (congrArg (RelativeCohomologyOne.map M₁.reflectComplement _) c₁))⟩,
    ⟨M.complementReflect.comp (f₂.comp M₂.reflectComplement), fun _ hp ↦ hc' (k₂' hp),
      fun p ↦ (M.coe_complementReflect _).trans
        ((e₂ _).trans (congrArg j₂ (M₂.coe_reflectComplement p))),
      (M.map_complementReflect _ hc _ k₂' c).trans
        ((RelativeCohomologyOne.map_map M₂.reflectComplement _ f₂ k₂ c).symm.trans
          (congrArg (RelativeCohomologyOne.map M₂.reflectComplement _) c₂))⟩, ?_⟩
  · show -M.weight = -M₁.weight + -M₂.weight - maslovIndex T.surface.reverse.cupForm
      (M₁.bordism.pushLagrangian S.lagrangian) T.lagrangian
      (M₂.bordism.pullLagrangian U.lagrangian)
    rw [ClosedOrientedManifold.cupForm_reverse, maslovIndex_neg, hw]
    ring
  · show M.graph.turnAround.image = _
    rw [EmbeddedRibbonGraph.image_turnAround, himg]
    exact congrArg₂ (· ∪ ·) (congrArg _ M₁.graph.image_turnAround.symm)
      (congrArg _ M₂.graph.image_turnAround.symm)
  · show M.graph.turnAround.couponsAlong id = M₁.graph.turnAround.couponsAlong j₁ ∪
      M₂.graph.turnAround.couponsAlong j₂
    simp only [EmbeddedRibbonGraph.couponsAlong_turnAround, hcp, image_union]
  · show M.graph.turnAround.strandsAlong (collarModel 2) id univ =
      M₁.graph.turnAround.strandsAlong (collarModel 2) j₁ univ ∪
        M₂.graph.turnAround.strandsAlong (collarModel 2) j₂ univ
    simp only [EmbeddedRibbonGraph.strandsAlong_turnAround, hst, image_union]
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans (Eq.trans ?_
      ((RelativeCohomologyOne.map_map M.reflectComplement M.mapsTo_reflectComplement _ _
        c).symm.trans (congrArg (RelativeCohomologyOne.map M.reflectComplement _) cM)))
    exact RelativeCohomologyOne.map_congr
      ((ContinuousMap.comp_id _).trans (ContinuousMap.id_comp _).symm) _ _ _

/-- The reflection of a composite is a composite of the reflections. -/
theorem IsComposite.reflect {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} (h : IsComposite M₁ M₂ M) :
    IsComposite M₁.reflect M₂.reflect M.reflect :=
  let ⟨N₁, N₂, N, h₁, h₂, hN, hg⟩ := h
  ⟨N₁.reflect, N₂.reflect, N.reflect, h₁.reflect, h₂.reflect, hN.reflect, hg.reflect⟩

end DecoratedCobordism

/-- The framing vectors of the ends at a reflected surface are the opposite ones. -/
lemma DecoratedSurface.strandVector_reflect {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)
    (i : Fin S.numPoints) : S.reflect.strandVector i = -S.strandVector i := by
  show (if (!S.sign i) then (1 : ℝ) else -1) • ((S.point i).2 : EuclideanSpace ℝ (Fin 2)) =
    -((if S.sign i then (1 : ℝ) else -1) • ((S.point i).2 : EuclideanSpace ℝ (Fin 2)))
  cases S.sign i <;> simp

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M : DecoratedCobordism S T}

/-- An adapted collar is adapted for the reflection. -/
theorem HasAdaptedCollar.reflect (hM : M.HasAdaptedCollar) : M.reflect.HasAdaptedCollar where
  isOpenEmbedding := hM.isOpenEmbedding
  isLocalDiffeomorph := hM.isLocalDiffeomorph
  isOrientationReversing := M.reflect.bordism.isOrientationReversing_outCollar
  face := hM.face
  range_subset := hM.range_subset
  line_mem j z := M.graph.image_turnAround.symm.subset (hM.line_mem j z)
  coupon_notMem k p hp := hM.coupon_notMem k _ (mapsTo_rectTurn hp)
  loop_notMem l t := hM.loop_notMem l (-t)
  strand e t ht hr := by
    obtain ⟨c, hc, h⟩ := M.graph.strand_turnAround e
    obtain ⟨h₁, -, h₃⟩ := h t ht
    obtain ⟨j, z, w, hline, hcol, hvel, hw⟩ := hM.strand e (c - t) (hc ht) (h₁ ▸ hr)
    refine ⟨j, z, -w, h₁.trans hline, hcol, (h₃.trans (congrArg Neg.neg hvel)).trans ?_, ?_⟩
    · refine (map_neg (differential (collarModel 2) (collarModel 2)
        M.bordism.outCollar (T.endPoints.point j, z))
        ((0 : EuclideanSpace ℝ (Fin 2)), w)).symm.trans ?_
      exact congrArg _ (Prod.ext neg_zero rfl)
    · revert hw
      show 0 < (if T.sign j then (1 : ℝ) else -1) * w 0 →
        0 < (if (!T.sign j) then (1 : ℝ) else -1) * (-w) 0
      cases T.sign j <;> simp
  framing e t ht j z he := by
    obtain ⟨c, hc, h⟩ := M.graph.strand_turnAround e
    obtain ⟨h₁, h₂, -⟩ := h t ht
    refine h₂.trans ((congrArg Neg.neg (hM.framing e (c - t) (hc ht) j z (h₁.symm.trans he))).trans
      ((map_neg (differential (collarModel 2) (collarModel 2) M.bordism.outCollar
        (T.endPoints.point j, z)) _).symm.trans (congrArg _ ?_)))
    exact Prod.ext (T.strandVector_reflect j).symm neg_zero

/-- An adapted incoming collar is adapted for the reflection. -/
theorem HasAdaptedInCollar.reflect (hM : M.HasAdaptedInCollar) : M.reflect.HasAdaptedInCollar where
  isOpenEmbedding := hM.isOpenEmbedding
  isLocalDiffeomorph := hM.isLocalDiffeomorph
  isOrientationReversing := M.reflect.bordism.reverse.isOrientationReversing_outCollar
  face := hM.face
  range_subset := hM.range_subset
  line_mem j z := M.graph.image_turnAround.symm.subset (hM.line_mem j z)
  coupon_notMem k p hp := hM.coupon_notMem k _ (mapsTo_rectTurn hp)
  loop_notMem l t := hM.loop_notMem l (-t)
  strand e t ht hr := by
    obtain ⟨c, hc, h⟩ := M.graph.strand_turnAround e
    obtain ⟨h₁, -, h₃⟩ := h t ht
    obtain ⟨j, z, w, hline, hcol, hvel, hw⟩ := hM.strand e (c - t) (hc ht) (h₁ ▸ hr)
    refine ⟨j, z, -w, h₁.trans hline, hcol, (h₃.trans (congrArg Neg.neg hvel)).trans ?_, ?_⟩
    · refine (map_neg (differential (collarModel 2) (collarModel 2)
        M.bordism.inCollar (S.endPoints.point j, z))
        ((0 : EuclideanSpace ℝ (Fin 2)), w)).symm.trans ?_
      exact congrArg _ (Prod.ext neg_zero rfl)
    · revert hw
      show 0 < (if (!S.sign j) then (1 : ℝ) else -1) * w 0 →
        0 < (if (!!S.sign j) then (1 : ℝ) else -1) * (-w) 0
      cases S.sign j <;> simp
  framing e t ht j z he := by
    obtain ⟨c, hc, h⟩ := M.graph.strand_turnAround e
    obtain ⟨h₁, h₂, -⟩ := h t ht
    refine h₂.trans ((congrArg Neg.neg (hM.framing e (c - t) (hc ht) j z (h₁.symm.trans he))).trans
      ((map_neg (differential (collarModel 2) (collarModel 2) M.bordism.inCollar
        (S.endPoints.point j, z)) _).symm.trans (congrArg _ ?_)))
    exact Prod.ext (S.strandVector_reflect j).symm neg_zero

end DecoratedCobordism

end Canon

end
