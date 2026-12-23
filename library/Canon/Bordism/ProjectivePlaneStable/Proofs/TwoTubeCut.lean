/-
Two-tube models without two balls.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Neck
import Canon.Lemmas.Bordism.GluckCriterion.Exterior

/-!
# Two-tube models without two balls

A closed four-manifold glued from two tubes of two-spheres, without a ball in each tube, is cut
along the boundary of the first tube into the punctured `S² × D²` and the exterior of the small
tube, read through the gluing map of the tubes.

## Main results

* `BordismB.exists_isTwicePunctured_of_isTwoTubeModel`: the cut.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open Manifold.CircleSurgery SphereDiscModel

/-- Reflecting the second factor reverses the orientation of `S² × ℝ²`. -/
theorem preservesAt_neg_prodMap_planeConj
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
      (-(Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      (Prod.map id planeConj) q := by
  rw [← Manifold.Orientation.prod_neg]
  refine Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
    (Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_) mdifferentiableAt_id
    planeConj.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
  rw [show fderiv ℝ planeConj q.2 = planeConj.toContinuousLinearEquiv.toContinuousLinearMap from
    planeConj.toContinuousLinearEquiv.fderiv]
  show LinearMap.det planeConj.toLinearEquiv.toLinearMap < 0
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeConj_apply]

/-- A non-zero vector of the plane is a positive multiple of a point of the circle. -/
theorem exists_smul_circleVector {q : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ 0) :
    ∃ θ : Circle, q = ‖q‖ • circleVector θ := by
  refine ⟨PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm q), ?_⟩
  have h0 : Complex.orthonormalBasisOneI.repr.symm q ≠ 0 := fun e =>
    hq (Complex.orthonormalBasisOneI.repr.symm.injective (e.trans (map_zero _).symm))
  simp only [circleVector, PlanarDomain.coe_dir h0, LinearIsometryEquiv.norm_map]
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul,
    LinearIsometryEquiv.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]

section Overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {o : Manifold.Orientation I X}
  {G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle →
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {F₁ F₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → X}

/-- A point of the first tube off its core, read in the second tube. -/
theorem exists_eq_of_isTwoTubeModel (hm : Manifold.IsTwoTubeModel G o F₁ F₂)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ≠ 0) : ∃ θ : Circle, F₂ (G (s, θ), ‖q‖⁻¹ • circleVector θ⁻¹) = F₁ (s, q) := by
  obtain ⟨θ, hθ⟩ := exists_smul_circleVector hq
  have h := hm.glue s θ ‖q‖ (norm_pos_iff.2 hq)
  rw [← hθ] at h
  exact ⟨θ, h⟩

/-- Where the two tubes meet the product of the radii is one. -/
theorem mul_norm_eq_one_of_isTwoTubeModel (hm : Manifold.IsTwoTubeModel G o F₁ F₂)
    {a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (e : F₁ a = F₂ b) : ‖a.2‖ * ‖b.2‖ = 1 := by
  obtain ⟨s, q⟩ := a
  have hq : q ≠ 0 := fun e0 => hm.compl₂.symm.subset
    ⟨(s, q), ⟨trivial, e0⟩, rfl⟩ ⟨b, e.symm⟩
  obtain ⟨θ, he⟩ := exists_eq_of_isTwoTubeModel hm s hq
  rw [← hm.injective₂ (he.trans e), norm_smul, norm_inv, norm_norm, norm_circleVector, mul_one,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hq)]

/-- The complement of the open unit disc tube of the first is the closed one of the second. -/
theorem compl_image_tube_of_isTwoTubeModel (hm : Manifold.IsTwoTubeModel G o F₁ F₂) :
    (F₁ '' {a | ‖a.2‖ < 1})ᶜ = F₂ '' {b | ‖b.2‖ ≤ 1} := by
  ext x
  constructor
  · intro hx
    by_cases hr : x ∈ range F₁
    · obtain ⟨⟨s, q⟩, rfl⟩ := hr
      have h1 : 1 ≤ ‖q‖ := le_of_not_gt fun h => hx ⟨(s, q), h, rfl⟩
      obtain ⟨θ, he⟩ := exists_eq_of_isTwoTubeModel hm s
        (norm_pos_iff.1 (lt_of_lt_of_le one_pos h1))
      refine ⟨_, ?_, he⟩
      simp only [mem_ofPred_eq, norm_smul, norm_inv, norm_norm, norm_circleVector, mul_one]
      exact inv_le_one_of_one_le₀ h1
    · obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hm.compl₁.subset hr
      refine ⟨b, ?_, rfl⟩
      simp only [mem_singleton_iff] at hb
      simp [hb]
  · rintro ⟨b, (hb : ‖b.2‖ ≤ 1), rfl⟩ ⟨a, (ha : ‖a.2‖ < 1), e⟩
    nlinarith [mul_norm_eq_one_of_isTwoTubeModel hm e, norm_nonneg a.2, norm_nonneg b.2]

end Overlap

/-- **A two-tube model without two balls is the punctured `S² × D²` followed by the exterior of
the small tube read through the gluing of the tubes.** -/
theorem exists_isTwicePunctured_of_isTwoTubeModel
    {X : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {F₁ F₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → X.carrier}
    (hm : Manifold.IsTwoTubeModel G X.orientation F₁ F₂)
    {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    {K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K))
    {W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold} {ι : W.carrier → _}
    (hW : IsDiscBundle W ι) {i : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {P : BordismB (ClosedOrientedManifold.sphere 3) SphereCircle.manifold}
    (hP : W.IsPuncture i P)
    {Q : BordismB SphereCircle.manifold (ClosedOrientedManifold.sphere 3)} {ιQ : Q.carrier → _}
    (hQ : IsTubeExterior R Q ιQ)
    (g : SphereCircle.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircle.manifold.carrier)
    (hg : SphereCircle.manifold.orientation.Preserves SphereCircle.manifold.orientation g)
    (hge : ∀ y, SphereCircle.prod (g y) =
      (G (SphereCircle.prod y), (SphereCircle.prod y).2)) :
    ∃ L, IsTwicePunctured X L ∧
      Hom.mk L = (Hom.mk P).comp (Hom.mk (Q.relabelIn g hg)) := by
  have := hW.connectedSpace
  have := nonempty_sphereDisc
  have hmul : ∀ {a b}, F₁ a = F₂ b → ‖a.2‖ * ‖b.2‖ = 1 := fun {_ _} e =>
    mul_norm_eq_one_of_isTwoTubeModel hm e
  have hcov := compl_image_tube_of_isTwoTubeModel hm
  -- the two pieces
  obtain ⟨κQ, j, hjd, hji, hjo, hjn, hjh, hκQ, hκQr, hκQi, hκQo⟩ := hQ.exists_sphereDisc hR
  obtain ⟨σ, hσd, hσi, hσo, hσn, -⟩ := Manifold.exists_ballShrink (n := 3)
  let b : EuclideanSpace ℝ (Fin 4) → _ := fibreBall K ∘ σ
  have hbd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ b := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (hσd v) (isLocalDiffeomorph_fibreBall K _)
  have hbi : Injective b := (injective_fibreBall K).comp hσi
  have hbo : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) b := fun v =>
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hK _)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo v)
      ((isLocalDiffeomorph_fibreBall K _).contMDiffAt.mdifferentiableAt (by simp))
      ((hσd v).contMDiffAt.mdifferentiableAt (by simp))
  have hbn : ∀ v, ‖(b v).2‖ < 1 / 4 := fun v =>
    lt_of_le_of_lt (norm_fibreBall_snd_le K _) (by linarith [hσn v])
  have hWb : ∀ v, range ι ∈ 𝓝 (b v) := fun v => by
    rw [hW.2.1]
    exact mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds
      ⟨mem_univ _, mem_ball_zero_iff.2 ((hbn v).trans (by norm_num))⟩)
      (prod_mono subset_rfl ball_subset_closedBall)
  let C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    Prod.map id planeConj
  have hCn : ∀ q, ‖(C q).2‖ = ‖q.2‖ := fun q => LinearIsometryEquiv.norm_map _ _
  have hCd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ C := fun q =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1)
      (planeConj.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph q.2)
  have hCi : Injective C := injective_id.prodMap planeConj.injective
  have hCs : ∀ {r : ℝ}, C '' {q | ‖q.2‖ ≤ r} = {q | ‖q.2‖ ≤ r} := fun {r} => by
    ext q
    constructor
    · rintro ⟨a, (ha : ‖a.2‖ ≤ r), rfl⟩
      show ‖(C a).2‖ ≤ r
      rwa [hCn]
    · intro (hq : ‖q.2‖ ≤ r)
      exact ⟨(q.1, planeConj.symm q.2), by simpa using hq,
        Prod.ext rfl (planeConj.apply_symm_apply _)⟩
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → X.carrier :=
    F₂ ∘ C
  have hFd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (hCd q) (hm.smooth₂ _)
  have hFo : ∀ q, (-(Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2) :
      Manifold.Orientation ((𝓡 2).prod (𝓡 2)) _).PreservesAt X.orientation F q := fun q =>
    Manifold.Orientation.preservesAt_neg_left_iff.2 (Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hm.preserves₂ _))
      (preservesAt_neg_prodMap_planeConj q)
      ((hm.smooth₂ _).contMDiffAt.mdifferentiableAt (by simp))
      ((hCd q).contMDiffAt.mdifferentiableAt (by simp)))
  have hib : X.IsBall (F₁ ∘ b) :=
    ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hbd v) (hm.smooth₁ _), hm.injective₁.comp hbi,
      fun v => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hm.preserves₁ _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hbo v)
        ((hm.smooth₁ _).contMDiffAt.mdifferentiableAt (by simp))
        ((hbd v).contMDiffAt.mdifferentiableAt (by simp))⟩
  obtain ⟨L, ιL, hL, hιL, hLr, hLi, hLo⟩ := exists_isTwicePunctured (i' := F ∘ j) hib
    (fun v => IsLocalDiffeomorphAt.comp _ _ (hjd v) (hFd _))
    ((hm.injective₂.comp hCi).comp hji)
    (fun v => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_left_iff.1 (hFo _))
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hjo v)
      ((hFd _).contMDiffAt.mdifferentiableAt (by simp))
      ((hjd v).contMDiffAt.mdifferentiableAt (by simp)))
    (disjoint_left.2 fun x ⟨u, _, e⟩ ⟨v, e'⟩ => by
      have := hmul (e.trans e'.symm)
      rw [hCn] at this
      nlinarith [hbn u, hjn v, norm_nonneg (b u).2, norm_nonneg (j v).2])
  refine ⟨L, hL, ?_⟩
  -- cut along the first tube
  have hcl : IsClosed ((F₁ ∘ b) '' closedBall 0 1 ∪ (F ∘ j) '' closedBall 0 1) :=
    (((isCompact_closedBall 0 1).image hib.1.contMDiff.continuous).union
      ((isCompact_closedBall 0 1).image
        (hFd.contMDiff.continuous.comp hjd.contMDiff.continuous))).isClosed
  obtain ⟨W₁, W₂, κ, ι₂, hcomp, h₁, h₂, hr₁, hr₂, ho₁, hi₂, hi₁, ho₂⟩ :=
    hιL.exists_cut_tube (F := F₁) isRadialCollar_discCollar hm.smooth₁ hm.injective₁
      hm.preserves₁
      (fun a h1 h2 => by
        rw [hLr]
        refine mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) (compl_subset_compl.2
          (union_subset_union (image_mono ball_subset_closedBall)
            (image_mono ball_subset_closedBall)))
        rintro (⟨u, -, e⟩ | ⟨u, hu, e⟩)
        · rw [← hm.injective₁ e] at h1
          linarith [hbn u]
        · have := hmul e.symm
          rw [hCn] at this
          nlinarith [hjh u (mem_closedBall_zero_iff.1 hu), norm_nonneg (j u).2])
      (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
        ⟨b z, (hbn _).trans (by norm_num), (hLi z).symm⟩)
      (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) a ha e => by
        have := hmul (e.trans (hLo z))
        rw [hCn] at this
        nlinarith [hjh _ (norm_eq_of_mem_sphere z).le, norm_nonneg (j z).2])
  rw [← hcomp]
  obtain ⟨i₀, hi₀⟩ := hW.1.isPuncture hbd hbi hbo hWb h₁ (by
      rw [hr₁, hLr, hW.2.1]
      ext q
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_union, not_or,
        Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_closedBall_zero_iff]
      constructor
      · rintro ⟨hq, h', -⟩
        exact ⟨hq, fun ⟨v, hv, e⟩ => h' ⟨v, hv, congrArg F₁ e⟩⟩
      · rintro ⟨hq, h'⟩
        refine ⟨hq, fun ⟨v, hv, e⟩ => h' ⟨v, hv, hm.injective₁ e⟩, fun ⟨v, hv, e⟩ => ?_⟩
        have := hmul e.symm
        rw [hCn] at this
        nlinarith [hjn v, norm_nonneg (j v).2, norm_nonneg q.2])
    (fun z => hm.injective₁ ((hi₁ z).trans (hLi z)))
    (fun y => (ho₁ y).trans (hW.2.2 y).symm)
  have hQX : IsDomain X.orientation (Q.relabelIn g hg) (F ∘ κQ) :=
    IsDomain.comp_left_on (W := Q.relabelIn g hg) hκQ isOpen_univ (subset_univ _)
      (hm.injective₂.comp hCi).injOn fun q _ => ⟨hFd q, hFo q⟩
  have hW₂ : W₂.Equiv (Q.relabelIn g hg) := by
    refine h₂.equiv hQX ?_ (fun y => ?_) fun z => ?_
    · have hs : {a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) |
          ‖a.2‖ ≤ 1} = univ ×ˢ closedBall 0 1 := by
        ext q
        simp
      have hb : (F₁ ∘ b) '' ball 0 1 ⊆ F₁ '' {a | ‖a.2‖ < 1} := by
        rintro _ ⟨v, -, rfl⟩
        exact ⟨b v, (hbn v).trans (by norm_num), rfl⟩
      rw [hr₂, hLr]
      refine Eq.trans ?_ (range_comp F κQ).symm
      rw [hκQr, image_sdiff (hm.injective₂.comp hCi), image_image,
        image_comp F₂ C, ← hs, hCs, ← hcov, Set.sdiff_eq, Set.sdiff_eq, compl_union]
      ext x
      simp only [mem_inter_iff, mem_compl_iff]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨fun h => h3 (hb h), h2⟩, h3⟩⟩
    · refine (hi₂ y).trans ?_
      show _ = F (κQ (Q.inEnd (g y)))
      rw [hκQi, collar_eq (by norm_num), collar_eq (by norm_num)]
      simp only [F, C, comp_apply, Prod.map_apply, id, hge, add_zero, one_smul]
      have hpc := planeConj_circleVector (SphereCircle.prod y).2⁻¹
      rw [inv_inv] at hpc
      rw [hpc]
      simpa using (hm.glue (SphereCircle.prod y).1 (SphereCircle.prod y).2 1 one_pos).symm
    · exact (ho₂ z).trans ((hLo z).trans (congrArg F (hκQo z).symm))
  rw [Hom.mk_eq_mk (hP.equiv hi₀), Hom.mk_eq_mk hW₂]

end BordismB
