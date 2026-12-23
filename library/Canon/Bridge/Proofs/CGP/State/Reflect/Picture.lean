import Canon.Bridge.Proofs.CGP.State.Reflect.Composite
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Variation

/-!
# Pictures of graphs turned around

The picture of a graph turned around is that of the graph with framing vectors and directions
negated and every coupon turned by a half turn. A variation of a cobordism is reflected to a
variation of its reflection in the same set.

## Main definitions

* `Canon.Skein.RibbonPicture.turnAround`.

## Main results

* `Canon.Skein.RibbonPicture.ofGraph_turnAround`;
* `Canon.DecoratedCobordism.IsVariation.reflect`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

open EmbeddedRibbonGraph (squareTurn)

lemma squareTurn_squareTurn (p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ))) :
    squareTurn (squareTurn p) = p :=
  Subtype.ext (rectTurn_rectTurn p)

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace RibbonPicture

/-- A picture turned around: framing vectors and directions negated, coupons turned by a half
turn. -/
def turnAround
    (P : RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M) :
    RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M :=
  ((fun d ↦ (negVector I d.framed, negVector I d.direction, d.colour)) '' P.ribbons,
    (fun c ↦ (c.1 ∘ squareTurn, turnedLabel c.2)) '' P.coupons)

variable (P : RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M)

lemma ribbonSet_turnAround : P.turnAround.ribbonSet = P.ribbonSet :=
  (image_image _ _ _).trans rfl

lemma points_turnAround : P.turnAround.points = P.points := by
  refine congrArg₂ (· ∪ ·) P.ribbonSet_turnAround ?_
  simp only [turnAround, coupons, biUnion_image]
  exact iUnion₂_congr fun c _ ↦
    (LeftInverse.surjective squareTurn_squareTurn).range_comp c.1

lemma restrict_turnAround (U : Set M) : P.turnAround.restrict U = (P.restrict U).turnAround := by
  refine Prod.ext (Set.ext fun d ↦ ⟨?_, ?_⟩) (Set.ext fun c ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨d, hd, rfl⟩, hU⟩
    exact ⟨d, ⟨hd, hU⟩, rfl⟩
  · rintro ⟨d, ⟨hd, hU⟩, rfl⟩
    exact ⟨⟨d, hd, rfl⟩, hU⟩
  · rintro ⟨⟨c, hc, rfl⟩, p, hU⟩
    exact ⟨c, ⟨hc, squareTurn p, hU⟩, rfl⟩
  · rintro ⟨c, ⟨hc, p, hU⟩, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, squareTurn p, ?_⟩
    show c.1 (squareTurn (squareTurn p)) ∈ U
    rwa [squareTurn_squareTurn]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The differential commutes with negation of vectors. -/
lemma tangentMap_negVector (f : M → N) (v : TangentBundle I M) :
    tangentMap I J f (negVector I v) = negVector J (tangentMap I J f v) :=
  Bundle.TotalSpace.ext rfl (heq_of_eq (map_neg (mfderiv I J f v.proj) v.2))

lemma map_turnAround (f : M → N) :
    (P.turnAround.map f : RibbonPicture _ _ J N) =
      (P.map f : RibbonPicture _ _ J N).turnAround := by
  refine Prod.ext ?_ ?_
  · simp only [turnAround, map, ribbons, image_image]
    refine image_congr fun d _ ↦ ?_
    exact Prod.ext (tangentMap_negVector f _) (Prod.ext (tangentMap_negVector f _) rfl)
  · simp only [turnAround, map, coupons, image_image]
    rfl

variable [IsManifold I ∞ M] {P}

/-- The picture of a graph turned around is the picture of the graph turned around. -/
theorem ofGraph_turnAround
    (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M) :
    ofGraph T.turnAround = (ofGraph T).turnAround := by
  have key : ∀ (e : T.Strand) (c t ρ : ℝ), T.turnAround.curve e t = T.curve e (c - t) →
      ((T.turnAround.band e t).2 : E) = -((T.band e (c - t)).2 : E) →
      T.turnAround.velocity e t = -T.velocity e (c - t) →
      ((T.turnAround.band e t, ⟨T.turnAround.curve e t, ρ • T.turnAround.velocity e t⟩,
          T.strandColour e) : RibbonPoint (UnrolledWeightModule r) I M) =
        (negVector I (T.band e (c - t)),
          negVector I ⟨T.curve e (c - t), ρ • T.velocity e (c - t)⟩, T.strandColour e) := by
    intro e c t ρ h₁ h₂ h₃
    refine Prod.ext (Bundle.TotalSpace.ext h₁ (heq_of_eq h₂))
      (Prod.ext (Bundle.TotalSpace.ext h₁ (heq_of_eq ?_)) rfl)
    exact (congrArg (ρ • ·) h₃).trans (smul_neg ρ _)
  refine Prod.ext (Set.ext fun d ↦ ⟨?_, ?_⟩) ?_
  · rintro ⟨e, t, ht, ρ, hρ, rfl⟩
    obtain ⟨c, hc, h⟩ := T.strand_turnAround e
    obtain ⟨h₁, h₂, h₃⟩ := h t ht
    exact ⟨_, ⟨e, c - t, hc ht, ρ, hρ, rfl⟩, (key e c t ρ h₁ h₂ h₃).symm⟩
  · rintro ⟨_, ⟨e, t, ht, ρ, hρ, rfl⟩, rfl⟩
    obtain ⟨c, hc, h⟩ := T.strand_turnAround e
    obtain ⟨h₁, h₂, h₃⟩ := h (c - t) (hc ht)
    refine ⟨e, c - t, hc ht, ρ, hρ, ?_⟩
    have := key e c (c - t) ρ h₁ h₂ h₃
    rw [sub_sub_cancel] at this
    exact this.symm
  · show range _ = _ '' range _
    rw [← range_comp]
    rfl

/-- A picture of arcs turned around is one. -/
theorem IsOfArcs.turnAround (h : P.IsOfArcs) : P.turnAround.IsOfArcs := by
  obtain ⟨n, b, x, hb, hone, hP⟩ := h
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ((tangentMapWithin 𝓘(ℝ) I (fun u ↦ (negVector I (b i (1 - u))).proj) (Icc 0 1)
          ⟨t, (1 : ℝ)⟩).2 : E) =
        -((tangentMapWithin 𝓘(ℝ) I (fun u ↦ (b i u).proj) (Icc 0 1) ⟨1 - t, (1 : ℝ)⟩).2 : E) := by
    intro i t ht
    have hp : ContMDiffOn 𝓘(ℝ) I ∞ (fun u ↦ (b i u).proj) (Icc 0 1) :=
      (Bundle.contMDiff_proj (n := ∞) (IB := I) (TangentSpace I)).comp_contMDiffOn (hb i)
    have hg : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ ↦ 1 - u) (Icc 0 1) t _ :=
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
    have h := (((hp _ (hmaps ht)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp
      t hg hmaps).mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc one_pos t ht))
    refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
    show mfderivWithin 𝓘(ℝ) I (fun u ↦ (b i u).proj) (Icc 0 1) (1 - t) ((1 : ℝ) • (-1 : ℝ)) = _
    rw [one_smul]
    exact map_neg (mfderivWithin 𝓘(ℝ) I (fun u ↦ (b i u).proj) (Icc 0 1) (1 - t)) (1 : ℝ)
  refine ⟨n, fun i t ↦ negVector I (b i (1 - t)), x,
    fun i ↦ contMDiff_negVector.comp_contMDiffOn
      ((hb i).comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps),
    fun i j s hs t ht e ↦ congrArg (negVector I) (hone i j _ (hmaps hs) _ (hmaps ht) e), ?_⟩
  show _ '' P.ribbons = _
  rw [hP, image_iUnion]
  refine iUnion_congr fun i ↦ Set.ext fun d ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, ρ, hρ, rfl⟩, rfl⟩
    refine ⟨1 - t, hmaps ht, ρ, hρ, ?_⟩
    have key : ∀ u : ℝ, u = t →
        ((negVector I (b i t), negVector I ⟨(b i t).proj,
          ρ • ((tangentMapWithin 𝓘(ℝ) I (fun u ↦ (b i u).proj) (Icc 0 1) ⟨t, (1 : ℝ)⟩).2 : E)⟩,
          x i) : RibbonPoint (UnrolledWeightModule r) I M) =
        (negVector I (b i u), ⟨(negVector I (b i u)).proj, ρ • (-((tangentMapWithin 𝓘(ℝ) I
          (fun u ↦ (b i u).proj) (Icc 0 1) ⟨u, (1 : ℝ)⟩).2 : E))⟩, x i) := by
      rintro u rfl
      exact Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq
        (smul_neg ρ ((tangentMapWithin 𝓘(ℝ) I (fun u' ↦ (b i u').proj) (Icc 0 1)
          ⟨u, (1 : ℝ)⟩).2 : E)).symm)) rfl)
    rw [hvel i _ (hmaps ht)]
    exact key _ (sub_sub_cancel 1 t)
  · rintro ⟨t, ht, ρ, hρ, rfl⟩
    refine ⟨_, ⟨1 - t, hmaps ht, ρ, hρ, rfl⟩, ?_⟩
    rw [hvel i t ht]
    exact Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq
      (smul_neg ρ ((tangentMapWithin 𝓘(ℝ) I (fun u ↦ (b i u).proj) (Icc 0 1)
        ⟨1 - t, (1 : ℝ)⟩).2 : E)).symm)) rfl)

end RibbonPicture

end Skein

namespace DecoratedCobordism

open Skein (RibbonPicture)

variable {S T : DecoratedSurface r} {M M' : DecoratedCobordism S T}
  {ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier} {K : Set M.Carrier}

/-- Reflection takes a variation in a set to a variation in that set. -/
theorem IsVariation.reflect (h : M.IsVariation M' ψ K) : M.reflect.IsVariation M'.reflect ψ K where
  isOrientationPreserving := isOrientationPreserving_neg_neg_iff.2 h.isOrientationPreserving
  weight := congrArg Neg.neg h.weight
  inCollar := h.inCollar
  outCollar := h.outCollar
  picture := by
    show ((RibbonPicture.ofGraph M'.graph.turnAround).map ψ :
        RibbonPicture _ _ (collarModel 2) M.Carrier).restrict Kᶜ =
      (RibbonPicture.ofGraph M.graph.turnAround).restrict Kᶜ
    rw [RibbonPicture.ofGraph_turnAround, RibbonPicture.ofGraph_turnAround,
      RibbonPicture.map_turnAround, RibbonPicture.restrict_turnAround,
      RibbonPicture.restrict_turnAround, h.picture]
  exists_class := by
    obtain ⟨f, hf, j, hj, hfv, hjv, e⟩ := h.exists_class
    have hK : (M.graph.turnAround.image ∪ K)ᶜ ⊆ (M.graph.image ∪ K)ᶜ :=
      (congrArg (fun A ↦ (A ∪ K)ᶜ) M.graph.image_turnAround).subset
    let i : C(↥(M.graph.turnAround.image ∪ K)ᶜ, ↥(M.graph.image ∪ K)ᶜ) :=
      ContinuousMap.inclusion hK
    have hiv : ∀ p, (i p : M.Carrier) = p := coe_inclusion hK
    have hi : MapsTo i (Subtype.val ⁻¹' M.reflect.basePoints) (Subtype.val ⁻¹' M.basePoints) :=
      fun _ hp ↦ M.mem_basePoints_reflect.1 hp
    have hf' : MapsTo (f.comp i) (Subtype.val ⁻¹' M.reflect.basePoints)
        (Subtype.val ⁻¹' M'.basePoints) := fun _ hp ↦ hf (hi hp)
    have hj' : MapsTo (j.comp i) (Subtype.val ⁻¹' M.reflect.basePoints)
        (Subtype.val ⁻¹' M.basePoints) := fun _ hp ↦ hj (hi hp)
    refine ⟨M'.complementReflect.comp (f.comp i), fun _ hp ↦ M'.mapsTo_complementReflect (hf' hp),
      M.complementReflect.comp (j.comp i), fun _ hp ↦ M.mapsTo_complementReflect (hj' hp),
      fun p ↦ (congrArg ψ (M'.coe_complementReflect _)).trans ((hfv _).trans (hiv p)),
      fun p ↦ (M.coe_complementReflect _).trans ((hjv _).trans (hiv p)), ?_⟩
    exact (M'.map_complementReflect _ M'.mapsTo_reflectComplement _ hf' M'.omega).trans
      ((RelativeCohomologyOne.map_map i hi f hf _).symm.trans
        ((congrArg (RelativeCohomologyOne.map i hi) e).trans
          ((RelativeCohomologyOne.map_map i hi j hj _).trans
            (M.map_complementReflect _ M.mapsTo_reflectComplement _ hj' M.omega).symm)))

end DecoratedCobordism

end Canon

end
