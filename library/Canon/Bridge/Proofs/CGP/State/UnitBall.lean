/-
The unit ball read in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Empty
import Canon.Bridge.Proofs.CGP.State.Pants.RowRelabelling
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Bridge.Proofs.CGP.State.UnitBallImage
import Canon.Bridge.Proofs.CGP.State.UnitBallSphere
import Canon.CGP.Pants
import Canon.Lemmas.Bordism.SpaceBall
import Canon.Lemmas.CGP.UnitBall.ClassUnique
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallUnique

/-!
# The unit ball read in the other part of the library

A cobordism of the other part of the library that reads a unit ball of this one, entered from the empty
surface and left through the map of the spheres of the moves, is diffeomorphic to the recoloured
reflection of the ball with the orthogonal arc, and so to that of every unit ball of the other
part of the library.

## Main results

* `CGP.UnitBall.isDiffeomorphic_relabel_ballArc`;
* `CGP.UnitBall.isDiffeomorphic_relabel_of_isUnitBall`.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace CGP.UnitBall

open Canon (differential collarModel)
open Canon.DecoratedSurface (gradingSphere)
open RibbonGraphB (spaceOrientation det3)
open QuantumGroup.UnrolledSl2 (typicalModule)
open Skein (ofCoords3 ofCoords3_apply)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ}

/-- The core of a strand in space has the image of the velocity as derivative. -/
private theorem hasDerivWithinAt_curve [r.AtLeastTwo] {S T : Canon.DecoratedSurface r}
    {W : Canon.DecoratedCobordism S T} {κ : W.Carrier → E3}
    (hκ : ContMDiff (collarModel 2) (𝓡 3) ∞ κ) (e : W.graph.Strand) {t : ℝ}
    (ht : t ∈ W.graph.domain e) :
    HasDerivWithinAt (fun s => κ (W.graph.curve e s))
      (differential (collarModel 2) (𝓡 3) κ (W.graph.curve e t) (W.graph.velocity e t))
      (W.graph.domain e) t := by
  have hcur : ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (W.graph.curve e) (W.graph.domain e) := by
    rcases e with l | i
    · exact (Bundle.contMDiff_proj (IB := collarModel 2)
        (TangentSpace (collarModel 2) : W.Carrier → Type _)).comp_contMDiffOn
          (W.graph.isFramedLinkBand.smooth l).contMDiffOn
    · exact (Bundle.contMDiff_proj (IB := collarModel 2)
        (TangentSpace (collarModel 2) : W.Carrier → Type _)).comp_contMDiffOn
          (W.graph.smooth_edge i)
  have hu : UniqueDiffWithinAt ℝ (W.graph.domain e) t := by
    rcases e with l | i
    · exact uniqueDiffWithinAt_univ
    · exact uniqueDiffOn_Icc zero_lt_one t ht
  have hc := mfderiv_comp_mfderivWithin t ((hκ (W.graph.curve e t)).mdifferentiableAt (by simp))
    ((hcur t ht).mdifferentiableWithinAt (by simp)) hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hc
  have hd : DifferentiableWithinAt ℝ (κ ∘ W.graph.curve e) (W.graph.domain e) t :=
    ((hκ.comp_contMDiffOn hcur).contDiffOn.differentiableOn (by simp)) t ht
  refine hd.hasDerivWithinAt.congr_deriv ?_
  rw [← fderivWithin_derivWithin]
  exact DFunLike.congr_fun hc (1 : ℝ)

/-- A representative of the side of the drawn normal of the diameter points downwards, or to the
viewer. -/
theorem band_side {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X} {g : X → ℝ × ℝ × ℝ}
    {x : X} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ × ℝ) g x)
    (hgo : o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) g x)
    {T v ν : E} (h : BandAt o x T v ν) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hT : mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) g x T = a • ((-2 : ℝ), (0 : ℝ), (0 : ℝ)))
    (hν : mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) g x ν =
      b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • ((-2 : ℝ), (0 : ℝ), (0 : ℝ))) :
    (mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) g x v : ℝ × ℝ × ℝ).2.2 < 0 ∨
      (mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) g x v : ℝ × ℝ × ℝ).2.2 = 0 ∧
        (mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) g x v : ℝ × ℝ × ℝ).2.1 < 0 := by
  obtain ⟨φ, q, T₀, v₀, ν₀, rfl, hφ, hφo, rfl, rfl, rfl, hc⟩ := h
  obtain ⟨A, hA, hAd⟩ := exists_positive_change (hgo.comp hφo hg hφ)
    (Manifold.Orientation.Preserves.id
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (g (φ q))) rfl
  have hA' : ∀ u, A u = mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) g (φ q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q u) := fun u => by
    have := hAd u
    rw [mfderiv_comp q hg hφ, mfderiv_id] at this
    exact this
  have hm := hc.map A hA
  rw [hA' T₀, hA' v₀, hA' ν₀] at hm
  revert hm
  generalize (mfderiv I 𝓘(ℝ, ℝ × ℝ × ℝ) g (φ q) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I φ q v₀) :
    ℝ × ℝ × ℝ) = u
  rw [hT, hν]
  rintro (h | ⟨β, hβ, γ, rfl⟩)
  · refine Or.inl ?_
    simp [det3] at h
    nlinarith [mul_pos ha hb]
  · refine Or.inr ⟨by simp, ?_⟩
    simp
    nlinarith [mul_pos hβ hb]

variable [NeZero r] [r.AtLeastTwo]
  {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
  {W : Canon.DecoratedCobordism (DecoratedSurface.empty r).toOther (sphere r 0).toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ W.Carrier}

/-- The recoloured reflection of the ball with the orthogonal arc is the image of every unit ball
of this library that the other part of the library reads, left through the map of the spheres. -/
theorem isDiffeomorphic_relabel_ballArc (hM : M.IsUnitBall) (hW : M.IsReading W J)
    (θ : Canon.UnrolledWeightModule.Recolouring r)
    (hV : θ.colour (Canon.UnrolledWeightModule.highestWeightModule r 0) =
      Canon.UnrolledWeightModule.highestWeightModule r 0) :
    ((W.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
        (PantsMoves.rowRelabelling r 0 θ hV fun h => absurd rfl h)).IsDiffeomorphic
      ((Canon.BallArc.cobordism r).reflect.recolour θ).changeEmptyIn := by
  obtain ⟨ι₀, hmodel, ⟨ε, hε, hcol⟩, hfig, hweight⟩ := hM
  obtain ⟨-, -, -, hsupp⟩ := DecoratedCobordism.support_eq_of_unitBall hmodel hε hcol hfig
  obtain ⟨hs₀, hinj₀, hrange₀, ho₀⟩ := hmodel
  set W' := (W.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
    (PantsMoves.rowRelabelling r 0 θ hV fun h => absurd rfl h) with hW'
  set ι : W.Carrier → E3 := fun x => ofCoords3 (ι₀ (J.symm x)) with hι
  have hιs : ContMDiff (collarModel 2) (𝓡 3) ∞ ι :=
    ofCoords3.contMDiff.comp (hs₀.comp J.symm.contMDiff)
  have hιJ : ∀ x, ι (J x) = ofCoords3 (ι₀ x) := fun x =>
    congrArg (fun y => ofCoords3 (ι₀ y)) (J.symm_apply_apply x)
  have hd : ∀ y x, y = J x → ∀ v, differential (collarModel 2) (𝓡 3) ι y
      (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J x v) =
        ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι₀ x v) := by
    rintro _ x rfl v
    have h := mfderiv_comp x ((hιs (J x)).mdifferentiableAt (by simp))
      ((J.contMDiff x).mdifferentiableAt (by simp))
    have h' := mfderiv_comp x (ofCoords3.contMDiff.mdifferentiable (n := ∞) (by simp) (ι₀ x))
      ((hs₀ x).mdifferentiableAt (by simp))
    rw [show ι ∘ J = ofCoords3 ∘ ι₀ from funext hιJ, h'] at h
    refine (DFunLike.congr_fun h v).symm.trans ?_
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  -- the strands inside
  have hstrand : ∀ e, ∀ t ∈ W.graph.domain e,
      (∃ i, ∃ b : Fin 2, e = Sum.inr i ∧ t = ((b : ℕ) : ℝ)) ∨
      (differential (collarModel 2) (𝓡 3) ι (W.graph.curve e t) (W.graph.velocity e t)) 0 < 0 ∧
        W.graph.strandColour e = Canon.UnrolledWeightModule.highestWeightModule r 0 ∧
        ((differential (collarModel 2) (𝓡 3) ι (W.graph.curve e t) (W.graph.band e t).2) 2 < 0 ∨
          (differential (collarModel 2) (𝓡 3) ι (W.graph.curve e t) (W.graph.band e t).2) 2 = 0 ∧
            (differential (collarModel 2) (𝓡 3) ι (W.graph.curve e t)
              (W.graph.band e t).2) 1 < 0) := by
    intro e t ht
    rcases hW.strand e t ht with ⟨i, b, -, he, hb, -⟩ |
      ⟨z, hz, w, a, ha, hc, hcolour, hv, hw, hband⟩
    · exact Or.inl ⟨i, b, he, hb⟩
    refine Or.inr ?_
    obtain ⟨s, -, a', ha', b', hb', c', e'⟩ :=
      (congrArg Prod.fst hfig).subset (mem_image_of_mem _ hz)
    have hder : deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s = (-2, 0, 0) :=
      (((hasDerivAt_id' s).const_mul 2).const_sub 1 |>.prodMk
        ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_const s (0 : ℝ)))).deriv.trans
          (by simp)
    have eT := congrArg (fun q => q.2.1) e'
    have eN := congrArg (fun q => q.2.2.1) e'
    have eC : z.2.2.2 = typicalModule r 0 := congrArg (fun q => q.2.2.2) e'
    simp only [hder] at eT eN
    have hgd : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι₀ z.1 :=
      (hs₀ z.1).mdifferentiableAt (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [show W.graph.velocity e t = a • _ from hv, map_smul, hd _ _ hc]
      rw [show (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι₀ z.1 z.2.1 : ℝ × ℝ × ℝ) = _ from eT]
      simp [ofCoords3_apply]
      nlinarith [mul_pos ha ha']
    · rw [hcolour, eC, Bridge.toOtherObj_typicalModule]
    · have eb : differential (collarModel 2) (𝓡 3) ι (W.graph.curve e t) (W.graph.band e t).2 =
          ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι₀ z.1 w) :=
        (congrArg (differential (collarModel 2) (𝓡 3) ι (W.graph.curve e t)) hw).trans (hd _ _ hc w)
      rw [eb]
      have hside := band_side hgd (ho₀ z.1) hband ha' hb' eT eN
      revert hside
      generalize (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι₀ z.1 w : ℝ × ℝ × ℝ) = u
      intro hside
      have h1 : (ofCoords3 u : E3) 1 = u.2.1 := congrArg (fun p : E3 => p 1) (ofCoords3_apply u)
      have h2 : (ofCoords3 u : E3) 2 = u.2.2 := congrArg (fun p : E3 => p 2) (ofCoords3_apply u)
      exact hside.imp h2.trans_lt fun h => ⟨h2.trans h.1, h1.trans_lt h.2⟩
  have hfig₂ : M.graph.figure.2 = ∅ := image_eq_empty.1 (congrArg Prod.snd hfig)
  have hC : W.graph.numCoupons = 0 := hW.coupons hfig₂
  have hL : W.graph.numLoops = 0 := by
    by_contra hne
    let l : Fin W.graph.numLoops := ⟨0, Nat.pos_of_ne_zero hne⟩
    have hder : ∀ t, HasDerivAt (fun s => ι (W.graph.curve (.inl l) s) 0)
        ((differential (collarModel 2) (𝓡 3) ι (W.graph.curve (.inl l) t)
          (W.graph.velocity (.inl l) t)) 0) t := fun t =>
      hasDerivAt_coord (hasDerivWithinAt_univ.1
        (hasDerivWithinAt_curve hιs (.inl l) (mem_univ t))) 0
    have hanti : StrictAnti fun s => ι (W.graph.curve (.inl l) s) 0 :=
      strictAnti_of_deriv_neg fun t => by
        rw [(hder t).deriv]
        rcases hstrand (.inl l) t (mem_univ t) with ⟨i, b, he, -⟩ | h
        · exact absurd he Sum.inl_ne_inr
        · exact h.1
    have := hanti zero_lt_one
    simp only [Canon.EmbeddedRibbonGraph.curve, Canon.EmbeddedRibbonGraph.band,
      Sum.elim_inl] at this
    rw [show W.graph.loop l 1 = W.graph.loop l 0 by
      simpa using W.graph.isFramedLinkBand.periodic l 0] at this
    exact lt_irrefl _ this
  have : IsEmpty (Fin W.graph.numCoupons) := by rw [hC]; infer_instance
  have : IsEmpty (Fin W.graph.numLoops) := by rw [hL]; infer_instance
  have hE : W.graph.numEdges = 1 := by
    have h : W.graph.numEdges * 2 = 2 := by
      have h₁ := Fintype.card_congr ((W.graph.endpoint.trans (Equiv.emptySum _ _)).trans
        (W'.endEquiv.trans (Equiv.sumCongr (Equiv.refl _) (Canon.BallArc.pointIndex r).symm)))
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at h₁
      exact h₁
    omega
  let i : Fin W.graph.numEdges := ⟨0, hE.symm ▸ Nat.one_pos⟩
  have : Subsingleton (Fin W.graph.numEdges) := by rw [hE]; infer_instance
  have hinside : ∀ t ∈ Ioo (0 : ℝ) 1,
      (differential (collarModel 2) (𝓡 3) ι (W.graph.curve (.inr i) t)
          (W.graph.velocity (.inr i) t)) 0 < 0 ∧ _ := fun t ht => by
    refine (hstrand (.inr i) t (Ioo_subset_Icc_self ht)).resolve_left ?_
    rintro ⟨-, b, -, hb⟩
    fin_cases b
    · exact ht.1.ne (by simpa using hb.symm)
    · exact ht.2.ne (by simpa using hb)
  refine (isDiffeomorphic_reflect_ball (W := W') (ι := ι) (hW.weight.trans hweight) hL hE hC i
    ?_ hιs ?_ (fun x => ?_) ?_ ?_ (fun y => ?_) ?_ ?_ fun t ht => (hinside t ht).2.2).symm
  · exact ((hinside (1 / 2) ⟨by norm_num, by norm_num⟩).2.1).trans hV.symm
  · exact RibbonGraphB.injective_ofCoords3.comp (hinj₀.comp J.symm.injective)
  · obtain ⟨x, rfl⟩ : ∃ x', J x' = x := J.surjective x
    have hbJ : Bijective (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J x) :=
      (J.mfderivToContinuousLinearEquiv (by simp) x).bijective
    refine (hbJ.of_comp_iff _).1 ?_
    obtain ⟨L, hL', -⟩ := ho₀ x
    have e : ⇑(differential (collarModel 2) (𝓡 3) ι (J x)) ∘
        mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J x = ofCoords3 ∘ L :=
      funext fun v => (hd _ _ rfl v).trans (congrArg ofCoords3 (hL' v).symm)
    refine (congrArg Bijective e).mpr ?_
    exact (show Bijective ofCoords3 from ⟨RibbonGraphB.injective_ofCoords3,
      fun y => ⟨Knot.coords3 y, Skein.ofCoords3_coords3 y⟩⟩).comp L.bijective
  · let K := M.toBordismB.toOtherDiffeomorph.symm.trans J
    have hg : M.toBordismB.orientation.Preserves (Manifold.Orientation.euclidean 3)
        (ofCoords3 ∘ ι₀) := fun x =>
      (RibbonGraphB.preserves_ofCoords3 (ι₀ x)).comp (ho₀ x)
        (ofCoords3.contMDiff.mdifferentiable (n := ∞) (by simp) _)
        ((hs₀ x).mdifferentiableAt (by simp))
    have hgd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡 3) (ofCoords3 ∘ ι₀) :=
      (ofCoords3.contMDiff.comp hs₀).mdifferentiable (n := ∞) (by simp)
    have ho' : Canon.IsOrientationPreserving M.toBordismB.toOther.orientation
        (Canon.standardOrientation 3)
        ((ofCoords3 ∘ ι₀) ∘ M.toBordismB.toOtherDiffeomorph.symm) := by
      rw [← Manifold.Orientation.toOther_euclidean]
      exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
        ((Manifold.ModelChange.preserves_comp_equiv_symm_iff _ _ hgd).2 hg)
    have := ho'.comp hW.preserves.symm_diffeomorph
      (hgd.comp (M.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp)))
      (K.symm.mdifferentiable (by simp))
    refine Eq.subst (motive := fun f => Canon.IsOrientationPreserving W.bordism.orientation
      (Canon.standardOrientation 3) f) (funext fun x => ?_) this
    exact congrArg (fun z => ofCoords3 (ι₀ z))
      (M.toBordismB.toOtherDiffeomorph.symm_apply_apply (J.symm x))
  · refine (J.symm.surjective.range_comp (ofCoords3 ∘ ι₀)).trans ?_
    rw [range_comp, hrange₀]
    ext p
    simp only [mem_image, mem_closedBall_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [← sq_le_one_iff₀ (norm_nonneg _), Skein.norm_sq_ofCoords3]
      exact hq
    · intro hp
      refine ⟨Knot.coords3 p, ?_, Skein.ofCoords3_coords3 p⟩
      rw [← Skein.norm_sq_ofCoords3, Skein.ofCoords3_coords3, sq_le_one_iff₀ (norm_nonneg _)]
      exact hp
  · have hout₀ : ∀ x, ι (W.bordism.outFace x) = x.1 := fun x => by
      rw [← hW.outFace x, toOtherDiffeomorph_symm_outFace, hιJ]
      have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
      have h := hcol (Manifold.halfLineMk 0) (h0.trans_lt hε) x
      rw [h0, sub_zero] at h
      refine (congrArg ofCoords3 h).trans ?_
      ext k
      fin_cases k <;> simp [spherePoint, ofCoords3_apply]
    show toArcBall (ι (W.bordism.outFace (PantsMoves.rowTurn.symm y))) = y.1
    exact (congrArg toArcBall (hout₀ _)).trans
      ((toArcBall_eq_secondMirror_turnFamily (norm_eq_of_mem_sphere _)).trans
        ((PantsMoves.coe_rowTurn _).symm.trans
          (congrArg Subtype.val (PantsMoves.rowTurn.apply_symm_apply y))))
  · refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (fun t ht => ?_) fun t ht => ?_
    · have hproj : ContinuousAt (fun p : E3 => p 0) (ι (W.graph.curve (.inr i) t)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt
      exact hproj.comp_continuousWithinAt (f := fun s => ι (W.graph.curve (.inr i) s))
        (hasDerivWithinAt_curve hιs (.inr i) ht).continuousWithinAt
    · rw [interior_Icc] at ht
      have h := (hasDerivWithinAt_curve hιs (.inr i) (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      exact (hasDerivAt_coord h 0).deriv.trans_lt (hinside t ht).1
  · have himgW : W.graph.image = W.graph.curve (.inr i) '' Icc (0 : ℝ) 1 := by
      ext x
      simp only [Canon.EmbeddedRibbonGraph.image, mem_union, mem_iUnion]
      constructor
      · rintro (⟨l | j, h⟩ | ⟨c, -⟩)
        · exact isEmptyElim l
        · exact Subsingleton.elim j i ▸ h
        · exact isEmptyElim c
      · exact fun h => Or.inl ⟨.inr i, h⟩
    show ι ∘ W.graph.curve (.inr i) '' Icc (0 : ℝ) 1 = _
    rw [image_comp, ← himgW, hW.image, image_image]
    simp only [hιJ]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hb : ι₀ x ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} :=
        hrange₀ ▸ mem_range_self x
      obtain ⟨u, v₁, v₂, e⟩ : ∃ u v₁ v₂, ι₀ x = (u, v₁, v₂) := ⟨_, _, _, rfl⟩
      have h0 := (hsupp x).1 hx
      rw [e] at hb h0
      simp only [Prod.mk_eq_zero] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have hu : u ^ 2 ≤ 1 := by simpa using hb
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · nlinarith
      · nlinarith
      show axisVec u = ofCoords3 (ι₀ x)
      rw [e]
      ext k
      fin_cases k <;> simp [axisVec, ofCoords3_apply]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, hx⟩ : (u, (0 : ℝ), (0 : ℝ)) ∈ range ι₀ := by
        rw [hrange₀]
        show u ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ (1 : ℝ)
        nlinarith [hu.1, hu.2]
      refine ⟨x, (hsupp x).2 (by rw [hx]; rfl), ?_⟩
      show ofCoords3 (ι₀ x) = axisVec u
      rw [hx]
      ext k
      fin_cases k <;> simp [axisVec, ofCoords3_apply]

/-- The image of a unit ball of this library that the other part of the library reads is the recoloured
reflection of every unit ball of the other part of the library. -/
theorem isDiffeomorphic_relabel_of_isUnitBall (hM : M.IsUnitBall) (hW : M.IsReading W J)
    {B : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (gradingSphere r 0)}
    (hB : B.IsUnitBall) (θ : Canon.UnrolledWeightModule.Recolouring r)
    (hV : θ.colour (Canon.UnrolledWeightModule.highestWeightModule r 0) =
      Canon.UnrolledWeightModule.highestWeightModule r 0) :
    ((W.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
        (PantsMoves.rowRelabelling r 0 θ hV fun h => absurd rfl h)).IsDiffeomorphic
      (B.reflect.recolour θ).changeEmptyIn :=
  (isDiffeomorphic_relabel_ballArc hM hW θ hV).trans
    (hB.isDiffeomorphic_ballArc.reflect.recolour θ).changeEmptyIn

end CGP.UnitBall

end
