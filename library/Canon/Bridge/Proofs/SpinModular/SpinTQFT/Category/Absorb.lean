/-
The spin structure near a cylinder absorbed into a collar.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CollarPush
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.HalfLineFrame
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Track

/-!
# Spin structures and absorbed cylinders

Pushing a collar inwards moves the frames of its end along the vertical lines of the cylinder that
fills the piece swept out.  So the spin structure changes by marks off the ends into one that is
the given one on the pushed manifold and the product on that cylinder.

## Main results

* `Canon.SpinLinkedBordism.exists_isPullback_absorb`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module TopologicalSpace Manifold.OrientedFrameBundle

noncomputable section

namespace Canon.SpinLinkedBordism

open LinkedBordism (unitCylinder verticalFreeFrame mem_linkFree_unitCylinder)
open Canon.Manifold (collarPush halfLinePush)

/-- **The structure near an absorbed cylinder.**  The collar `c` leaves the end along `s` times the
unit vector, `collarPush c` moves the end, and `g` maps the cylinder onto the piece swept out,
`(y, t) ↦ c (y, α + s * t)`. -/
theorem exists_isPullback_absorb {X Y : ExtendedSurface} (M : LinkedBordism X Y)
    (q₀ : _root_.Manifold.RigidSpinStructure M.freeOrientation) {S : BordismB.ExtendedSpinSurface}
    {c : S.toExtendedSurface.surface.carrier × EuclideanHalfSpace 1 → M.bordism.carrier}
    (hl : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c) (hinj : Injective c)
    (hcU : range c ⊆ (M.linkFree : Set M.bordism.carrier))
    {oH : _root_.Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1)}
    (hcp : (oH.prod S.toExtendedSurface.surface.orientation).Preserves M.bordism.orientationB
      (c ∘ Prod.swap))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)))
    (hb : ∀ z, b.orientation = oH.toFun z) {s : ℝ}
    (hbs : ∀ i, (b i : EuclideanSpace ℝ (Fin 1)) = s • EuclideanSpace.single 0 1) {α : ℝ}
    {a₀ a₁ : Icc (0 : ℝ) 1} (ha : a₀ = 0 ∧ a₁ = 1 ∨ a₀ = 1 ∧ a₁ = 0)
    (hα₀ : α + s * a₀ = 0) (hα₁ : α + s * a₁ = 1)
    (hα : ∀ t : Icc (0 : ℝ) 1, 0 ≤ α + s * t)
    (B : Set (_root_.Manifold.OrientedFrameBundle M.freeOrientation))
    (hB : ∀ P ∈ B, ((proj P : M.linkFree) : M.bordism.carrier) ∉ range c)
    (endFrame : C(_root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation,
      _root_.Manifold.OrientedFrameBundle M.freeOrientation))
    (hendFrame : ∀ p, push (M.bordism.orientationB.restrictOpens_preserves M.linkFree)
      (contMDiff_subtype_val (n := 1) (U := M.linkFree)) (endFrame p) =
      pushMap hcp ((Bordism.isLocalDiffeomorph_comp_swap hl).contMDiff.of_le (by simp))
        Bordism.finrank_collar_eq
        (slice S.toExtendedSurface.surface.orientation 0 b (hb 0) p))
    (hend : q₀.transport.comap endFrame = S.spin.transport)
    (hpush : Topology.IsEmbedding (collarPush c 1))
    {g : (unitCylinder S.toExtendedSurface).bordism.carrier → M.bordism.carrier}
    (hg : (unitCylinder S.toExtendedSurface).bordism.orientationB.Preserves
      M.bordism.orientationB g)
    (hgc : ContMDiff (collarModel 2) (collarModel 2) 1 g)
    (hgeq : ∀ x, g x = c (x.1, Manifold.halfLineMk (α + s * x.2)))
    {f₁ : M.linkFree → M.linkFree} (hf₁ : ∀ x, (f₁ x : M.bordism.carrier) = collarPush c 1 x.1)
    {f₂ : (unitCylinder S.toExtendedSurface).linkFree → M.linkFree}
    (hf₂ : ∀ x, (f₂ x : M.bordism.carrier) = g x.1) :
    ∃ q : _root_.Manifold.RigidSpinStructure M.freeOrientation,
      q.IsPullback id q₀ (B ∪ range endFrame) ∧ q₀.IsPullback f₁ q (B ∪ range endFrame) ∧
      (idCylinder S).spin.IsPullback f₂ q (idCylinder S).freeEndFrames := by
  have hF := Manifold.contMDiff_collarPush (I := 𝓡 2) (J := collarModel 2) hl hinj
  have hFc : ∀ t, ContMDiff (collarModel 2) (collarModel 2) 1 (collarPush c t) := fun t =>
    (Manifold.contMDiff_collarPush_apply hl hinj t).of_le (by simp)
  have hFp : ∀ t, M.bordism.orientationB.Preserves M.bordism.orientationB (collarPush c t) :=
    fun t => Manifold.preserves_collarPush hl hinj M.bordism.orientationB t
  have hK : ∀ t, ∀ x ∈ M.linkFree, collarPush c t x ∈ M.linkFree := fun t _ hx =>
    Manifold.collarPush_mem_of_mem hinj hcU t hx
  let G : ℝ → M.linkFree → M.linkFree := fun t =>
    _root_.Manifold.opensMap (collarPush c t) (hK t)
  have hG : ContMDiff (𝓘(ℝ).prod (collarModel 2)) (collarModel 2) 1 (uncurry G) := fun z =>
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp (𝓘(ℝ).prod (collarModel 2)) (collarModel 2) 1) (uncurry G) ..).1
      (((hF.of_le (by simp)).comp
        (contMDiff_fst.prodMk ((contMDiff_subtype_val (n := 1)).comp contMDiff_snd))) z)
  have hGp : ∀ t, M.freeOrientation.Preserves M.freeOrientation (G t) := fun t =>
    _root_.Manifold.Orientation.Preserves.opensMap (hFc t) (hK t) fun x _ => hFp t x
  have hGc : ∀ t, ContMDiff (collarModel 2) (collarModel 2) 1 (G t) := fun t =>
    _root_.Manifold.contMDiff_opensMap (hFc t) (hK t)
  have hK₂ : ∀ x ∈ (unitCylinder S.toExtendedSurface).linkFree, g x ∈ M.linkFree := fun x _ => by
    rw [hgeq]
    exact hcU ⟨_, rfl⟩
  obtain rfl : f₁ = G 1 := funext fun x => Subtype.ext (hf₁ x)
  obtain rfl : f₂ = _root_.Manifold.opensMap g hK₂ := funext fun x => Subtype.ext (hf₂ x)
  have hcd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) 1 (c ∘ Prod.swap) :=
    (Bordism.isLocalDiffeomorph_comp_swap hl).contMDiff.of_le (by simp)
  let ρ : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1 := fun t => Manifold.halfLineMk (α + s * t)
  have hρ : ∀ t, Manifold.halfLineCoord (ρ t) = α + s * t := fun t => max_eq_left (hα t)
  have hρc : ContMDiff (𝓡∂ 1) (𝓡∂ 1) 1 ρ :=
    Manifold.contMDiffOn_halfLineMk.comp_contMDiff
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).comp_contMDiff
        contMDiff_subtypeVal_Icc) hα
  -- both frames over the time `τ` are made from the constant frame at that height
  have hsweep : ∀ t, α + s * (segmentPoint a₀ a₁ t : ℝ) = Real.smoothTransition t := fun t => by
    simp only [segmentPoint]
    linear_combination (1 - Real.smoothTransition t) * hα₀ + Real.smoothTransition t * hα₁
  have htrack : ∀ t p, push (hGp t) (hGc t) (endFrame p) =
      push (_root_.Manifold.Orientation.Preserves.opensMap hgc hK₂ fun x _ => hg x)
        (_root_.Manifold.contMDiff_opensMap hgc hK₂)
        (verticalFreeFrame S.toExtendedSurface (segmentPoint a₀ a₁ t, p)) := by
    intro t p
    refine (isEmbedding_push_val _ M.linkFree).injective ?_
    refine (push_val_push_opensMap (hFc t) (hK t) (hFp t) _).trans ?_
    refine ((congrArg (push (hFp t) (hFc t)) (hendFrame p)).trans ?_).trans
      ((push_val_push_opensMap hgc hK₂ hg _).trans
        (congrArg (push hg hgc) (push_toPart (BordismB.verticalFrame _) _ _))).symm
    set r := ρ (segmentPoint a₀ a₁ t) with hr
    have hr₀ : halfLinePush t 0 = r := Manifold.halfLineCoord_injective (by
      rw [Manifold.halfLineCoord_halfLinePush, hr, hρ, hsweep, Manifold.halfLineCoord_zero,
        Manifold.collarPushHeight_of_le t zero_le_one, zero_add])
    have hk : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLinePush t) 0 :=
      ((Manifold.contMDiff_halfLinePush.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
        (by simp)) _
    have hP₁ : (oH.prod S.toExtendedSurface.surface.orientation).Preserves M.bordism.orientationB
        (collarPush c t ∘ c ∘ Prod.swap) :=
      fun z => (hFp t _).comp (hcp z) ((hFc t).mdifferentiable one_ne_zero _)
        (hcd.mdifferentiable one_ne_zero z)
    refine ((pushMap_pushMap hcp (hFp t) hP₁ hcd (hFc t) Bordism.finrank_collar_eq rfl _).trans
      (pushMap_slice_eq_pushMap_prodMap hP₁ ((hFc t).comp hcd) hcp hcd _ (g := halfLinePush t)
        (fun z => Manifold.collarPush_collar hinj t _) 0 hk b (hb 0) (constFrame oH b hb r) hr₀
        (fun i => ?_) p)).trans ?_
    · have h := BordismB.mfderiv_comp_halfLine_unit
        (c := fun y => _root_.Manifold.halfLineCoord (halfLinePush t y))
        (f := Manifold.collarPushHeight t) (d := 1)
        (Manifold.halfLineCoord_halfLinePush t)
        (((hasDerivAt_id (0 : ℝ)).add_const (Real.smoothTransition t)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Iio_mem_nhds zero_lt_one) fun r hr =>
            Manifold.collarPushHeight_of_le t (le_of_lt hr))) s
      rw [BordismB.halfLineMk_zero_eq, ← hbs i, mul_one] at h
      refine (BordismB.tangentMap_halfLine_eq hk h (w := b i) ?_).trans ?_
      · rw [hbs i]
        simp
      · rw [hr₀]
        rfl
    · have hP₂ : ((_root_.Manifold.Orientation.icc (0 : ℝ) 1).prod
          S.toExtendedSurface.surface.orientation).Preserves M.bordism.orientationB
            (g ∘ Prod.swap) := fun z =>
        (hg z.swap).comp (BordismB.preserves_swap_cylinder _ z)
          (hgc.mdifferentiable one_ne_zero _)
          ((show ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) 1 Prod.swap from
            contMDiff_snd.prodMk contMDiff_fst).mdifferentiable one_ne_zero z)
      refine ((pushMap_pushMap (BordismB.preserves_swap_cylinder _) hg hP₂
        (contMDiff_snd.prodMk contMDiff_fst) hgc Bordism.finrank_collar_eq rfl _).trans
        (pushMap_prodMap_eq hP₂ (hgc.comp (contMDiff_snd.prodMk contMDiff_fst)) hcp hcd _
          (g := ρ) (fun z => hgeq z.swap) (_root_.Manifold.unitFrame (segmentPoint a₀ a₁ t))
          (hρc.mdifferentiable one_ne_zero _) (constFrame oH b hb r) rfl (fun i => ?_) p)).symm
      have hlin : HasDerivAt (fun r : ℝ => α + s * r) s (segmentPoint a₀ a₁ t : ℝ) :=
        (((hasDerivAt_id _).const_mul s).const_add α).congr_deriv (mul_one s)
      have hval := (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1)).mdifferentiableAt
        one_ne_zero (x := segmentPoint a₀ a₁ t)
      refine (BordismB.tangentMap_halfLine_eq (hρc.mdifferentiable one_ne_zero _) (d := s) ?_
        (w := b i) ?_).trans rfl
      · rw [show (fun y => _root_.Manifold.halfLineCoord (ρ y)) =
          (fun r : ℝ => α + s * r) ∘ Subtype.val from funext hρ,
          (hlin.hasFDerivAt.hasMFDerivAt.comp _ hval.hasMFDerivAt).mfderiv]
        show (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val (segmentPoint a₀ a₁ t)
          (1 : TangentSpace (𝓡∂ 1) (segmentPoint a₀ a₁ t))) • s = s
        rw [mfderiv_subtypeVal_Icc_one]
        exact one_smul ℝ s
      · rw [hbs i]
        simp
  have hfix : ∀ P ∈ B, ∀ t, push (hGp t) (hGc t) P = P := by
    intro P hP t
    refine (isEmbedding_push_val _ M.linkFree).injective
      ((push_val_push_opensMap (hFc t) (hK t) (hFp t) _).trans ?_)
    obtain ⟨b', hb', hv⟩ := (push (M.bordism.orientationB.restrictOpens_preserves M.linkFree)
      (contMDiff_subtype_val (n := 1) (U := M.linkFree)) P).2
    have he : collarPush c t =ᶠ[𝓝 ((proj P : M.linkFree) : M.bordism.carrier)] id :=
      (Manifold.eventually_collarPush_eq hl hinj (hB P hP)).mono fun w hw => hw t
    refine Subtype.ext (Prod.ext he.self_of_nhds (funext fun i => ?_))
    show tangentMap (collarModel 2) (collarModel 2) (collarPush c t)
      ((push _ _ P).1.2 (Fin.cast _ i)) = _
    rw [hv]
    refine (tangentMap_eq_of_eventuallyEq he).trans ?_
    rw [tangentMap_id]
    exact (hv i).symm
  have hmid : ∀ p, push (hGp 1) (hGc 1) (endFrame p) ∉ B ∪ range endFrame := by
    intro p hp
    have hbase : ((proj (push (hGp 1) (hGc 1) (endFrame p)) : M.linkFree) : M.bordism.carrier) =
        c (p.1.1, Manifold.halfLineMk 1) := by
      show collarPush c 1 ((proj (endFrame p) : M.linkFree) : M.bordism.carrier) = _
      rw [show ((proj (endFrame p) : M.linkFree) : M.bordism.carrier) = c (p.1.1, 0) from
        congrArg proj (hendFrame p), Manifold.collarPush_collar hinj]
      refine congrArg c (Prod.ext rfl (Manifold.halfLineCoord_injective ?_))
      rw [Manifold.halfLineCoord_halfLinePush, Manifold.halfLineCoord_zero,
        Manifold.collarPushHeight_one_left, Manifold.stretch_of_le zero_le_one, zero_add,
        Manifold.halfLineCoord_mk, max_eq_left zero_le_one]
    rcases hp with hp | ⟨p', hp'⟩
    · exact hB _ hp ⟨_, hbase.symm⟩
    · have h : c (p'.1.1, 0) = c (p.1.1, Manifold.halfLineMk 1) :=
        (congrArg proj (hendFrame p')).symm.trans ((congrArg
          (fun P => ((proj P : M.linkFree) : M.bordism.carrier)) hp').trans hbase)
      have h' := congrArg (fun z => Manifold.halfLineCoord z.2) (hinj h)
      simp at h'
  obtain ⟨q, hq, hq₁, hq₂⟩ := exists_isPullback_of_track q₀ hG hGp hGc
    (funext fun x => Subtype.ext (congrFun (Manifold.collarPush_zero hinj) x.1))
    (Topology.IsEmbedding.of_comp (hGc 1).continuous continuous_subtype_val
      (hpush.comp Topology.IsEmbedding.subtypeVal))
    B endFrame hfix hend hmid (_root_.Manifold.Orientation.Preserves.opensMap hgc hK₂ fun x _ => hg x)
    (_root_.Manifold.contMDiff_opensMap hgc hK₂) ha htrack
  exact ⟨q, hq, hq₁, hq₂⟩

end Canon.SpinLinkedBordism

end
