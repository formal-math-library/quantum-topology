/-
Identity cylinders are units for the composition of spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Absorb
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Units

/-!
# Identity cylinders are units

A cylinder glued to a spin linked bordism is absorbed in a short piece of the collar, clear of the
link, and changes the marks only off the ends.

## Main results

* `Canon.SpinLinkedBordism.comp_idCylinder`, `idCylinder_comp`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : Type} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
  {W : Type} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
  {oP : Orientation I P} {o : Orientation L W} {c c' : P → W}

/-- Maps with one germ at the foot of a frame carry it alike. -/
theorem pushMap_eq_of_eventuallyEq (hc : oP.Preserves o c) (hcd : ContMDiff I L 1 c)
    (hc' : oP.Preserves o c') (hcd' : ContMDiff I L 1 c') (h : finrank ℝ E = finrank ℝ D)
    (p : OrientedFrameBundle oP) (he : c =ᶠ[𝓝 (proj p)] c') :
    pushMap hc hcd h p = pushMap hc' hcd' h p := by
  obtain ⟨b, -, hv⟩ := p.2
  refine Subtype.ext (Prod.ext he.self_of_nhds (funext fun i => ?_))
  show tangentMap I L c (p.1.2 _) = tangentMap I L c' (p.1.2 _)
  simp only [hv]
  exact Canon.tangentMap_eq_of_eventuallyEq he

end Manifold.OrientedFrameBundle

namespace BordismB

/-- A collar shrunk keeps its orientation. -/
theorem preserves_comp_shrink {P : ClosedOrientedManifold 2} {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (Canon.collarModel 2) 1 W] {o : Manifold.Orientation (Canon.collarModel 2) W}
    {c : P.carrier × EuclideanHalfSpace 1 → W}
    (hl : IsLocalDiffeomorph (Canon.collarModel 2) (Canon.collarModel 2) ∞ c)
    (hc : (halfLine.prod P.orientation).Preserves o (c ∘ Prod.swap)) {δ : ℝ} (hδ : 0 < δ) :
    (halfLine.prod P.orientation).Preserves o
      ((c ∘ Prod.map id (Canon.Manifold.shrinkCoord δ)) ∘ Prod.swap) := fun z => by
  have hs := (Canon.Manifold.isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)
  have hm : MDifferentiable ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.map (Canon.Manifold.shrinkCoord δ) (id : P.carrier → P.carrier)) :=
    hs.prodMap mdifferentiable_id
  exact (hc _).comp ((preserves_shrinkCoord hδ).prodMap (Manifold.Orientation.Preserves.id _)
      hs mdifferentiable_id z)
    ((Canon.Bordism.isLocalDiffeomorph_comp_swap hl).mdifferentiable (by simp) _) (hm z)

end BordismB

namespace Canon.SpinLinkedBordism

open LinkedBordism (unitCylinder)
open Canon.Manifold (collarPush halfLineMk halfLineCoord cylinderCollarBot cylinderCollarTop)

variable {S T : BordismB.ExtendedSpinSurface}

/-- **The identity is a unit on the right.** -/
theorem comp_idCylinder (M : SpinLinkedBordism S T) : (M.comp (idCylinder T)).IsEquivalent M := by
  let C := unitCylinder T.toExtendedSurface
  let G : Manifold.CollarGluing (𝓡 2) T.toExtendedSurface.surface.carrier M.bordism.carrier
      (T.toExtendedSurface.surface.carrier × Icc (0 : ℝ) 1) := M.bordism.gluing C.bordism
  have hG : G.collar₂ = cylinderCollarBot T.toExtendedSurface.surface.carrier := rfl
  obtain ⟨δ, hδ, hclear⟩ := M.toLinkedBordism.exists_height
    M.bordism.isOpenEmbedding_outCollar.continuous
    fun y hy => (LinkedBordism.notMem_zeroSections M.bordism hy).2 ⟨y, rfl⟩
  let c : T.toExtendedSurface.surface.carrier × EuclideanHalfSpace 1 → M.bordism.carrier :=
    (G.shrink₁ hδ).collar₁
  have hc : ∀ p, c p = M.bordism.outCollar (p.1, Manifold.shrinkCoord δ p.2) := fun _ => rfl
  have hl : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c :=
    (G.shrink₁ hδ).isLocalDiffeomorph₁
  have hinj : Injective c := (G.shrink₁ hδ).injective₁
  have hcU : range c ⊆ (M.linkFree : Set M.bordism.carrier) := by
    rintro _ ⟨p, rfl⟩ hp
    exact (hclear _ hp).self_of_nhds p rfl
  let Φ : M.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (M.comp (idCylinder T)).bordism.carrier := G.absorbInl hG hδ
  have hΦ : M.bordism.orientationB.Preserves (M.comp (idCylinder T)).bordism.orientationB Φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (Manifold.CollarGluing.isOrientationPreserving_absorbInl hG hδ
        (hc₁ := M.bordism.isOrientationPreserving_gluing₁ C.bordism)
        (hc₂ := M.bordism.isOrientationReversing_gluing₂ C.bordism))
  have hφ := hΦ.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
    (Φ.symm.mdifferentiable (by simp))
  have hcyl := (G.shrink₁ hδ).isCylinderGluing_inl hG
  -- the two inclusions, seen in the manifold
  have hinl : ∀ x, Φ.symm (G.inl x) = collarPush c 1 x := by
    intro x
    refine Φ.symm_apply_eq.2 (Eq.symm ?_)
    by_cases hx : x ∈ range c
    · obtain ⟨⟨y, r⟩, rfl⟩ := hx
      rw [Manifold.collarPush_collar hinj]
      show G.shrink₁Diffeomorph hδ (Manifold.absorbMap c _ _ _ _) = _
      rw [hcyl.absorbMap_collar]
      have hs := Manifold.halfLineCoord_halfLinePush 1 r
      rw [Manifold.collarPushHeight_one_left] at hs
      rcases (Manifold.halfLineCoord_nonneg r).eq_or_lt with h0 | h0
      · have hr : r = 0 := Manifold.halfLineCoord_eq_zero.1 h0.symm
        rw [← h0, Manifold.stretch_of_le zero_le_one, zero_add] at hs
        rw [Manifold.absorbCollar_of_eq_one (p := (y, Manifold.halfLinePush 1 r)) hs,
          (G.shrink₁ hδ).seam_of_nonpos le_rfl, neg_zero, Manifold.halfLineMk_of_nonpos le_rfl, hr]
        rfl
      · have h1 : 1 < Manifold.stretch (halfLineCoord r) := by
          have h := Manifold.strictMono_stretch h0
          rwa [Manifold.stretch_of_le zero_le_one, zero_add] at h
        rw [hcyl.absorbCollar_of_one_lt (p := (y, Manifold.halfLinePush 1 r)) (hs ▸ h1), hs,
          ← Manifold.coe_stretchDiffeomorph, Manifold.stretchDiffeomorph.symm_apply_apply,
          Manifold.halfLineMk_coord]
        rfl
    · rw [Manifold.collarPush_of_notMem 1 hx]
      show G.shrink₁Diffeomorph hδ (Manifold.absorbMap c _ _ _ x) = _
      rw [Manifold.absorbMap, Function.extend_apply' _ _ _ hx]
      rfl
  have hinr : ∀ x, Φ.symm (G.inr x) = c (x.1, halfLineMk (1 + (-1) * x.2)) := by
    rintro ⟨y, t⟩
    refine Φ.symm_apply_eq.2 (Eq.symm ?_)
    show G.shrink₁Diffeomorph hδ (Manifold.absorbMap c _ _ _ _) = _
    rw [hcyl.absorbMap_collar]
    have hs : halfLineCoord (halfLineMk (1 + (-1) * (t : ℝ))) = 1 - t := by
      rw [Manifold.halfLineCoord_mk, max_eq_left (by linarith [t.2.2])]
      ring
    rcases t.2.1.eq_or_lt with h0 | h0
    · rw [Manifold.absorbCollar_of_eq_one (p := (y, halfLineMk (1 + (-1) * (t : ℝ))))
          (hs.trans (by rw [← h0, sub_zero])),
        (G.shrink₁ hδ).seam_of_nonneg le_rfl, Manifold.halfLineMk_of_nonpos le_rfl,
        show t = ⟨0, by norm_num⟩ from Subtype.ext h0.symm,
        show ((y, ⟨0, by norm_num⟩) : _ × Icc (0 : ℝ) 1) = G.collar₂ (y, 0) from
          (Manifold.cylinderCollarBot_zero y).symm]
      rfl
    · rw [hcyl.absorbCollar_of_lt_one (p := (y, halfLineMk (1 + (-1) * (t : ℝ))))
          (show halfLineCoord _ < 1 by rw [hs]; linarith),
        show Manifold.intervalFlip (Manifold.intervalMk (halfLineMk (1 + (-1) * (t : ℝ)))) = t from
          Subtype.ext (by
            rw [Manifold.coe_intervalFlip_apply, Manifold.coe_intervalMk
              (by rw [hs]; linarith), hs]
            ring)]
      rfl
  have hin₀ : ∀ p, M.bordism.inCollar p ∉ range c := fun p ⟨q, hq⟩ =>
    disjoint_left.1 M.bordism.disjoint_collars ⟨p, rfl⟩ ⟨_, (hc q).symm.trans hq⟩
  have hpush : Topology.IsEmbedding (collarPush c 1) := by
    refine ((Manifold.contMDiff_collarPush_apply hl hinj 1).continuous.isClosedEmbedding
      fun x x' h => G.inl_injective (Φ.symm.injective ?_)).isEmbedding
    exact (hinl x).trans (h.trans (hinl x').symm)
  have hcp : ((-BordismB.halfLine).prod T.toExtendedSurface.surface.orientation).Preserves
      M.bordism.orientationB (c ∘ Prod.swap) := by
    have h := M.bordism.preserves_outCollar_swap
    rw [_root_.Manifold.Orientation.neg_prod, _root_.Manifold.Orientation.neg_preserves_iff] at h ⊢
    exact BordismB.preserves_comp_shrink M.bordism.isLocalDiffeomorph_outCollar h hδ
  have hgc : ContMDiff (collarModel 2) (collarModel 2) 1
      (Φ.symm ∘ (M.bordism.gluing C.bordism).inr) :=
    (Φ.symm.contMDiff.of_le (by simp)).comp (M.bordism.contMDiff_one_gluing_inr C.bordism)
  have hgp : C.bordism.orientationB.Preserves M.bordism.orientationB
      (Φ.symm ∘ (M.bordism.gluing C.bordism).inr) := fun x =>
    (hφ _).comp (M.bordism.preserves_gluing_inr C.bordism x)
      (Φ.symm.mdifferentiable (by simp) _)
      ((M.bordism.contMDiff_one_gluing_inr C.bordism).mdifferentiable one_ne_zero x)
  have hK₁ : ∀ x ∈ M.linkFree, collarPush c 1 x ∈ M.linkFree := fun x hx =>
    Manifold.collarPush_mem_of_mem hinj hcU 1 hx
  have hK₂ : ∀ x ∈ C.linkFree, (Φ.symm ∘ (M.bordism.gluing C.bordism).inr) x ∈ M.linkFree :=
    fun x _ => Eq.subst (motive := fun z => z ∈ M.linkFree) (hinr x).symm (hcU ⟨_, rfl⟩)
  obtain ⟨q, hq, hq₁, hq₂⟩ := exists_isPullback_absorb M.toLinkedBordism M.spin (S := T) hl hinj
    hcU hcp BordismB.negHalfLineBasis (fun _ => BordismB.orientation_negHalfLineBasis)
    BordismB.coe_negHalfLineBasis (α := 1) (a₀ := 1) (a₁ := 0) (Or.inr ⟨rfl, rfl⟩)
    (by simp) (by simp) (fun t => by linarith [t.2.2]) (range M.inFreeFrame)
    (by rintro _ ⟨p, rfl⟩; rw [M.proj_inFreeFrame]; exact hin₀ _)
    M.outFreeFrame (fun p => (push_toPart M.bordism.outFrame _ p).trans
      (pushMap_eq_of_eventuallyEq M.bordism.preserves_outCollar_swap
        ((Bordism.isLocalDiffeomorph_comp_swap
          M.bordism.isLocalDiffeomorph_outCollar).contMDiff.of_le (by simp)) hcp
        ((Bordism.isLocalDiffeomorph_comp_swap hl).contMDiff.of_le (by simp))
        Bordism.finrank_collar_eq _
        (((continuous_swap.tendsto' ((0, p.1.1) : EuclideanHalfSpace 1 × _) (p.1.1, 0) rfl)
          ).eventually ((Manifold.CollarGluing.eventually_shrinkCoord_eq hδ p.1.1).mono
            fun z hz => (congrArg M.bordism.outCollar hz).symm))))
    M.restricts_out hpush hgp hgc hinr
    (f₁ := _root_.Manifold.opensMap (collarPush c 1) hK₁) (fun _ => rfl)
    (f₂ := _root_.Manifold.opensMap _ hK₂) (fun _ => rfl)
  refine isEquivalent_comp M (idCylinder T) M
    (WeightedBordism.weight_comp_cylinder (LinkedBordism.preservesLagrangian_refl _)
      M.toWeightedBordism)
    Φ.symm hφ (fun x => Eventually.of_forall fun p => ?_) (fun y => ?_) ?_ q hq
    (f₁ := _root_.Manifold.opensMap (collarPush c 1) hK₁) (fun x => (hinl x.1).symm) hq₁
    (f₂ := _root_.Manifold.opensMap _ hK₂) (fun _ => rfl) hq₂
  · show Φ.symm (G.inl (M.bordism.inCollar p)) = _
    rw [hinl, Manifold.collarPush_of_notMem 1 (hin₀ p)]
  · have hz := (Manifold.continuous_halfLineCoord.comp
      (continuous_snd (X := T.toExtendedSurface.surface.carrier))).tendsto' (y, 0) 0 (by simp)
    filter_upwards [Manifold.CollarGluing.eventually_shrinkCoord_eq hδ y,
      hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))] with p hp hp'
    show Φ.symm (G.inr (cylinderCollarTop _ (p.1, p.2))) = _
    rw [hinr, hc]
    refine congrArg M.bordism.outCollar (Eq.trans ?_ hp)
    refine Prod.ext rfl (congrArg (Manifold.shrinkCoord δ) (Manifold.halfLineCoord_injective ?_))
    have hle : halfLineCoord p.2 ≤ 1 / 16 := le_of_lt hp'
    simp only [Manifold.cylinderCollarTop_apply, Manifold.coe_intervalFlip_apply,
      Manifold.coe_intervalCollar, Manifold.halfLineCoord_mk]
    rw [Manifold.collarProfile_of_le hle]
    rw [max_eq_left] <;> linarith [Manifold.halfLineCoord_nonneg p.2]
  · refine (LinkedBordism.image_support_comp M.toLinkedBordism C
      fun x _ => Φ.symm.mdifferentiable (by simp) x).trans ?_
    rw [show C.link.support = ∅ from LinkedBordism.support_cylinder _ _, image_empty, union_empty]
    refine (image_tangentMap_congr fun v hv => ?_).trans
      (show tangentMap (collarModel 2) (collarModel 2) id '' M.link.support = M.link.support by
        rw [tangentMap_id, image_id])
    filter_upwards [hclear _ ⟨v, hv, rfl⟩] with w hw
    show Φ.symm (G.inl w) = w
    rw [hinl]
    exact Manifold.collarPush_of_notMem 1 fun ⟨p, hp⟩ => hw p hp

/-- **The identity is a unit on the left.** -/
theorem idCylinder_comp (M : SpinLinkedBordism S T) : ((idCylinder S).comp M).IsEquivalent M := by
  let C := unitCylinder S.toExtendedSurface
  let G : Manifold.CollarGluing (𝓡 2) S.toExtendedSurface.surface.carrier
      (S.toExtendedSurface.surface.carrier × Icc (0 : ℝ) 1) M.bordism.carrier :=
    C.bordism.gluing M.bordism
  have hG : G.collar₁ = cylinderCollarTop S.toExtendedSurface.surface.carrier :=
    funext fun _ => rfl
  obtain ⟨δ, hδ, hclear⟩ := M.toLinkedBordism.exists_height
    M.bordism.isOpenEmbedding_inCollar.continuous
    fun y hy => (LinkedBordism.notMem_zeroSections M.bordism hy).1 ⟨y, rfl⟩
  let c : S.toExtendedSurface.surface.carrier × EuclideanHalfSpace 1 → M.bordism.carrier :=
    (G.shrink₂ hδ).collar₂
  have hc : ∀ p, c p = M.bordism.inCollar (p.1, Manifold.shrinkCoord δ p.2) := fun _ => rfl
  have hl : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c :=
    (G.shrink₂ hδ).isLocalDiffeomorph₂
  have hinj : Injective c := (G.shrink₂ hδ).injective₂
  have hcU : range c ⊆ (M.linkFree : Set M.bordism.carrier) := by
    rintro _ ⟨p, rfl⟩ hp
    exact (hclear _ hp).self_of_nhds p rfl
  let Φ : M.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      ((idCylinder S).comp M).bordism.carrier := G.absorbInr hG hδ
  have hΦ : M.bordism.orientationB.Preserves ((idCylinder S).comp M).bordism.orientationB Φ :=
    (_root_.Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (Manifold.CollarGluing.isOrientationPreserving_absorbInr hG hδ
        (hc₁ := C.bordism.isOrientationPreserving_gluing₁ M.bordism)
        (hc₂ := C.bordism.isOrientationReversing_gluing₂ M.bordism))
  have hφ := hΦ.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
    (Φ.symm.mdifferentiable (by simp))
  have hcyl := (G.shrink₂ hδ).isCylinderGluing_inr hG
  -- the two inclusions, seen in the manifold
  have hinr : ∀ x, Φ.symm (G.inr x) = collarPush c 1 x := by
    intro x
    refine Φ.symm_apply_eq.2 (Eq.symm ?_)
    by_cases hx : x ∈ range c
    · obtain ⟨⟨y, r⟩, rfl⟩ := hx
      rw [Manifold.collarPush_collar hinj]
      show G.shrink₂Diffeomorph hδ (Manifold.absorbMap c _ _ _ _) = _
      rw [hcyl.absorbMap_collar]
      have hs := Manifold.halfLineCoord_halfLinePush 1 r
      rw [Manifold.collarPushHeight_one_left] at hs
      rcases (Manifold.halfLineCoord_nonneg r).eq_or_lt with h0 | h0
      · have hr : r = 0 := Manifold.halfLineCoord_eq_zero.1 h0.symm
        rw [← h0, Manifold.stretch_of_le zero_le_one, zero_add] at hs
        rw [Manifold.absorbCollar_of_eq_one (p := (y, Manifold.halfLinePush 1 r)) hs]
        simp only [neg_zero]
        rw [(G.shrink₂ hδ).seam_of_nonneg le_rfl, Manifold.halfLineMk_of_nonpos le_rfl, hr]
        rfl
      · have h1 : 1 < Manifold.stretch (halfLineCoord r) := by
          have h := Manifold.strictMono_stretch h0
          rwa [Manifold.stretch_of_le zero_le_one, zero_add] at h
        rw [hcyl.absorbCollar_of_one_lt (p := (y, Manifold.halfLinePush 1 r)) (hs ▸ h1), hs,
          ← Manifold.coe_stretchDiffeomorph, Manifold.stretchDiffeomorph.symm_apply_apply,
          Manifold.halfLineMk_coord]
        rfl
    · rw [Manifold.collarPush_of_notMem 1 hx]
      show G.shrink₂Diffeomorph hδ (Manifold.absorbMap c _ _ _ x) = _
      rw [Manifold.absorbMap, Function.extend_apply' _ _ _ hx]
      rfl
  have hinl : ∀ x, Φ.symm (G.inl x) = c (x.1, halfLineMk (0 + 1 * x.2)) := by
    rintro ⟨y, t⟩
    refine Φ.symm_apply_eq.2 (Eq.symm ?_)
    show G.shrink₂Diffeomorph hδ (Manifold.absorbMap c _ _ _ _) = _
    rw [hcyl.absorbMap_collar]
    have hs : halfLineCoord (halfLineMk (0 + 1 * (t : ℝ))) = t := by
      rw [Manifold.halfLineCoord_mk, max_eq_left (by linarith [t.2.1])]
      ring
    rcases t.2.2.eq_or_lt with h1 | h1
    · rw [Manifold.absorbCollar_of_eq_one (p := (y, halfLineMk (0 + 1 * (t : ℝ)))) (hs.trans h1)]
      simp only [neg_zero]
      rw [(G.shrink₂ hδ).seam_of_nonpos le_rfl, neg_zero, Manifold.halfLineMk_of_nonpos le_rfl,
        show t = ⟨1, by norm_num⟩ from Subtype.ext h1,
        show ((y, ⟨1, by norm_num⟩) : _ × Icc (0 : ℝ) 1) = G.collar₁ (y, 0) from
          (Manifold.cylinderCollarTop_zero y).symm.trans (congrFun hG.symm _)]
      rfl
    · rw [hcyl.absorbCollar_of_lt_one (p := (y, halfLineMk (0 + 1 * (t : ℝ))))
          (show halfLineCoord _ < 1 by rw [hs]; exact h1)]
      simp only [Manifold.intervalFlip_intervalFlip]
      rw [show Manifold.intervalMk (halfLineMk (0 + 1 * (t : ℝ))) = t from
          Subtype.ext ((Manifold.coe_intervalMk (by rw [hs]; linarith)).trans hs)]
      rfl
  have hout₀ : ∀ p, M.bordism.outCollar p ∉ range c := fun p ⟨q, hq⟩ =>
    disjoint_left.1 M.bordism.disjoint_collars ⟨_, (hc q).symm.trans hq⟩ ⟨p, rfl⟩
  have hpush : Topology.IsEmbedding (collarPush c 1) := by
    refine ((Manifold.contMDiff_collarPush_apply hl hinj 1).continuous.isClosedEmbedding
      fun x x' h => G.inr_injective (Φ.symm.injective ?_)).isEmbedding
    exact (hinr x).trans (h.trans (hinr x').symm)
  have hcp : (BordismB.halfLine.prod S.toExtendedSurface.surface.orientation).Preserves
      M.bordism.orientationB (c ∘ Prod.swap) :=
    BordismB.preserves_comp_shrink M.bordism.isLocalDiffeomorph_inCollar
      M.bordism.preserves_inCollar_swap hδ
  have hgc : ContMDiff (collarModel 2) (collarModel 2) 1
      (Φ.symm ∘ (C.bordism.gluing M.bordism).inl) :=
    (Φ.symm.contMDiff.of_le (by simp)).comp (C.bordism.contMDiff_one_gluing_inl M.bordism)
  have hgp : C.bordism.orientationB.Preserves M.bordism.orientationB
      (Φ.symm ∘ (C.bordism.gluing M.bordism).inl) := fun x =>
    (hφ _).comp (C.bordism.preserves_gluing_inl M.bordism x)
      (Φ.symm.mdifferentiable (by simp) _)
      ((C.bordism.contMDiff_one_gluing_inl M.bordism).mdifferentiable one_ne_zero x)
  have hK₁ : ∀ x ∈ M.linkFree, collarPush c 1 x ∈ M.linkFree := fun x hx =>
    Manifold.collarPush_mem_of_mem hinj hcU 1 hx
  have hK₂ : ∀ x ∈ C.linkFree, (Φ.symm ∘ (C.bordism.gluing M.bordism).inl) x ∈ M.linkFree :=
    fun x _ => Eq.subst (motive := fun z => z ∈ M.linkFree) (hinl x).symm (hcU ⟨_, rfl⟩)
  obtain ⟨q, hq, hq₁, hq₂⟩ := exists_isPullback_absorb M.toLinkedBordism M.spin (S := S) hl hinj
    hcU hcp BordismB.halfLineBasis (fun _ => BordismB.orientation_halfLineBasis) (s := 1)
    (fun i => (BordismB.halfLineBasis_apply i).trans (one_smul ℝ _).symm) (α := 0) (a₀ := 0)
    (a₁ := 1) (Or.inl ⟨rfl, rfl⟩)
    (by simp) (by simp) (fun t => by linarith [t.2.1]) (range M.outFreeFrame)
    (by rintro _ ⟨p, rfl⟩; rw [M.proj_outFreeFrame]; exact hout₀ _)
    M.inFreeFrame (fun p => (push_toPart M.bordism.inFrame _ p).trans
      (pushMap_eq_of_eventuallyEq M.bordism.preserves_inCollar_swap
        ((Bordism.isLocalDiffeomorph_comp_swap
          M.bordism.isLocalDiffeomorph_inCollar).contMDiff.of_le (by simp)) hcp
        ((Bordism.isLocalDiffeomorph_comp_swap hl).contMDiff.of_le (by simp))
        Bordism.finrank_collar_eq _
        (((continuous_swap.tendsto' ((0, p.1.1) : EuclideanHalfSpace 1 × _) (p.1.1, 0) rfl)
          ).eventually ((Manifold.CollarGluing.eventually_shrinkCoord_eq hδ p.1.1).mono
            fun z hz => (congrArg M.bordism.inCollar hz).symm))))
    M.restricts_in hpush hgp hgc hinl
    (f₁ := _root_.Manifold.opensMap (collarPush c 1) hK₁) (fun _ => rfl)
    (f₂ := _root_.Manifold.opensMap _ hK₂) (fun _ => rfl)
  rw [union_comm] at hq hq₁
  refine isEquivalent_comp (idCylinder S) M M
    (WeightedBordism.weight_cylinder_comp (LinkedBordism.preservesLagrangian_refl _)
      M.toWeightedBordism)
    Φ.symm hφ (fun y => ?_) (fun x => Eventually.of_forall fun p => ?_) ?_ q hq
    (f₁ := _root_.Manifold.opensMap _ hK₂) (fun _ => rfl) hq₂
    (f₂ := _root_.Manifold.opensMap (collarPush c 1) hK₁) (fun x => (hinr x.1).symm) hq₁
  · have hz := (Manifold.continuous_halfLineCoord.comp
      (continuous_snd (X := S.toExtendedSurface.surface.carrier))).tendsto' (y, 0) 0 (by simp)
    filter_upwards [Manifold.CollarGluing.eventually_shrinkCoord_eq hδ y,
      hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))] with p hp hp'
    show Φ.symm (G.inl (cylinderCollarBot _ p)) = _
    rw [hinl, hc]
    refine congrArg M.bordism.inCollar (Eq.trans ?_ hp)
    refine Prod.ext rfl (congrArg (Manifold.shrinkCoord δ) (Manifold.halfLineCoord_injective ?_))
    have hle : halfLineCoord p.2 ≤ 1 / 16 := le_of_lt hp'
    simp only [Manifold.cylinderCollarBot_apply, Manifold.coe_intervalCollar,
      Manifold.halfLineCoord_mk]
    rw [Manifold.collarProfile_of_le hle]
    rw [max_eq_left] <;> linarith [Manifold.halfLineCoord_nonneg p.2]
  · show Φ.symm (G.inr (M.bordism.outCollar p)) = _
    rw [hinr]
    exact Manifold.collarPush_of_notMem 1 (hout₀ p)
  · refine (LinkedBordism.image_support_comp C M.toLinkedBordism
      fun x _ => Φ.symm.mdifferentiable (by simp) x).trans ?_
    rw [show C.link.support = ∅ from LinkedBordism.support_cylinder _ _, image_empty, empty_union]
    refine (image_tangentMap_congr fun v hv => ?_).trans
      (show tangentMap (collarModel 2) (collarModel 2) id '' M.link.support = M.link.support by
        rw [tangentMap_id, image_id])
    filter_upwards [hclear _ ⟨v, hv, rfl⟩] with w hw
    show Φ.symm (G.inr w) = w
    rw [hinr]
    exact Manifold.collarPush_of_notMem 1 fun ⟨p, hp⟩ => hw p hp

end Canon.SpinLinkedBordism

end
