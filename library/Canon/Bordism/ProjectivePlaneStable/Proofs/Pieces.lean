/-
The identities between the pieces of the Gluck criterion.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.DiscTheorem
import Canon.Lemmas.Bordism.GluckCriterion.DomainSum
import Canon.Lemmas.Bordism.GluckCriterion.Pieces
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubeModels

/-!
# The pieces of the Gluck criterion

The four-ball less a ball is the cylinder over the three-sphere.  Cutting it along the small
tube of a circle, and along a tube of a two-sphere, gives one-sided inverses of the exterior of
the small tube and of the punctured `S² × D²`.  Cutting `S² × D²` less a small tube along a
sphere around the tube gives the exterior of the tube followed by the punctured `S² × D²`.

## Main results

* `BordismB.IsTubeExterior.exists_leftInverse`: the exterior of the small tube.
* `BordismB.IsDiscBundle.exists_rightInverse`: the punctured `S² × D²`.
* `BordismB.IsDiscBundle.exists_discBundleTube`: `S² × D²` less a small tube.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open Manifold.CircleSurgery SphereDiscModel

section General

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}

/-- A domain inside a domain is a domain of it. -/
theorem IsDomain.exists_lift {W : BordismB M N} {ι : W.carrier → X} (h : IsDomain o W ι)
    {W' : BordismB M' N'} {ι' : W'.carrier → X} (h' : IsDomain o W' ι')
    (hs : range ι' ⊆ range ι) :
    ∃ j : W'.carrier → W.carrier, (∀ w, ι (j w) = ι' w) ∧ IsDomain W.orientation W' j := by
  choose j hj using fun w => hs (mem_range_self (f := ι') w)
  have hc : ι ∘ j = ι' := funext hj
  have hjs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j := fun w =>
    h.2.2.1 (𝓡∂ (m + 1)) j w (by rw [hc]; exact h'.2.1 w)
  refine ⟨j, hj, fun a b e => h'.1 ?_, hjs, fun {E' _ _ H' _} J {S _ _} f s hf => ?_,
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w => ?_⟩
  · rw [← hj a, ← hj b, e]
  · refine h'.2.2.1 J f s ?_
    rw [← hc]
    exact (h.2.1 _).comp s hf
  · refine Manifold.Orientation.PreservesAt.of_comp_left
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h.2.2.2 (j w)) ?_
      (h.2.1.mdifferentiableAt (by simp)) (hjs.mdifferentiableAt (by simp))
    rw [hc]
    exact Manifold.Orientation.preserves_iff_forall_preservesAt.1 h'.2.2.2 w

/-- A ball of the ambient manifold in the interior of a domain is a ball of it. -/
theorem IsDomain.exists_isBall [T2Space X] {W : BordismB M N} {ι : W.carrier → X}
    (h : IsDomain o W ι) {b : EuclideanSpace ℝ (Fin (m + 1)) → X}
    (hb : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I ∞ b) (hbi : Injective b)
    (hbo : (Manifold.Orientation.euclidean (m + 1)).Preserves o b)
    (hr : ∀ v, range ι ∈ 𝓝 (b v)) : ∃ i, W.IsBall i ∧ ∀ v, ι (i v) = b v := by
  choose i hi using fun v => (mem_of_mem_nhds (hr v) : b v ∈ range ι)
  have hιd : ∀ v, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) I ∞ ι (i v) := fun v =>
    h.isLocalDiffeomorphAt (by rw [hi]; exact hr v)
  have hc : ι ∘ i = b := funext hi
  have hid : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ i :=
    fun v => Manifold.isLocalDiffeomorphAt_of_comp_left h.1 (hιd v) (by rw [hc]; exact hb v)
  refine ⟨i, ⟨hid, fun a c e => hbi (by rw [← hi a, ← hi c, e]),
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v => ?_⟩, hi⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h.2.2.2 (i v)) ?_
    (h.2.1.mdifferentiableAt (by simp)) ((hid v).contMDiffAt.mdifferentiableAt (by simp))
  rw [hc]
  exact Manifold.Orientation.preserves_iff_forall_preservesAt.1 hbo v

/-- Every ball in the interior of a domain gives a puncture which is a domain of the ambient
manifold. -/
theorem IsDomain.exists_puncture [T2Space X] (hm : 0 < m)
    {W : BordismB (ClosedOrientedManifold.empty m) N} {ι : W.carrier → X} (h : IsDomain o W ι)
    {b : EuclideanSpace ℝ (Fin (m + 1)) → X}
    (hb : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I ∞ b) (hbi : Injective b)
    (hbo : (Manifold.Orientation.euclidean (m + 1)).Preserves o b)
    (hr : ∀ v, range ι ∈ 𝓝 (b v)) :
    ∃ (i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier)
      (V : BordismB (ClosedOrientedManifold.sphere m) N) (κ : V.carrier → X),
      W.IsPuncture i V ∧ IsDomain o V κ ∧ range κ = range ι \ b '' ball 0 1 ∧
      (∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        κ (V.inEnd z) = b (z : EuclideanSpace ℝ (Fin (m + 1)))) ∧
      ∀ y, κ (V.outEnd y) = ι (W.outEnd y) := by
  obtain ⟨i, hi, hib⟩ := h.exists_isBall hb hbi hbo hr
  obtain ⟨V, hV⟩ := exists_isPuncture hm hi
  obtain ⟨-, j, hj, hjr, hjin, hjout⟩ := hV
  refine ⟨i, V, ι ∘ j, ⟨hi, j, hj, hjr, hjin, hjout⟩, ⟨h.1.comp hj.1, h.2.1.comp hj.2.1,
    fun {E' _ _ H' _} J {S _ _} f s hf => hj.2.2.1 J f s (h.2.2.1 J _ s hf), ?_⟩, ?_,
    fun z => (congrArg ι (hjin z)).trans (hib _), fun y => congrArg ι (hjout y)⟩
  · exact Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w =>
      Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 h.2.2.2 _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hj.2.2.2 w)
        (h.2.1.mdifferentiableAt (by simp)) (hj.2.1.mdifferentiableAt (by simp))
  · rw [range_comp, hjr, compl_eq_univ_sdiff, image_sdiff h.1, image_univ, image_image]
    simp only [hib]

/-- A domain which is the complement of an open ball in another domain is a puncture of it. -/
theorem IsDomain.isPuncture [T2Space X] {W : BordismB (ClosedOrientedManifold.empty m) N}
    {ι : W.carrier → X} (h : IsDomain o W ι)
    {b : EuclideanSpace ℝ (Fin (m + 1)) → X}
    (hb : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) I ∞ b) (hbi : Injective b)
    (hbo : (Manifold.Orientation.euclidean (m + 1)).Preserves o b)
    (hr : ∀ v, range ι ∈ 𝓝 (b v)) {V : BordismB (ClosedOrientedManifold.sphere m) N}
    {κ : V.carrier → X} (hV : IsDomain o V κ) (hVr : range κ = range ι \ b '' ball 0 1)
    (hVi : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      κ (V.inEnd z) = b (z : EuclideanSpace ℝ (Fin (m + 1))))
    (hVo : ∀ y, κ (V.outEnd y) = ι (W.outEnd y)) : ∃ i, W.IsPuncture i V := by
  obtain ⟨i, hi, hib⟩ := h.exists_isBall hb hbi hbo hr
  obtain ⟨j, hj, hjd⟩ := h.exists_lift hV (hVr ▸ sdiff_subset)
  refine ⟨i, hi, j, hjd, ?_, fun z => h.1 (((hj _).trans (hVi z)).trans (hib _).symm),
    fun y => h.1 ((hj _).trans (hVo y))⟩
  refine image_injective.2 h.1 ?_
  rw [← range_comp, show ι ∘ j = κ from funext hj, hVr, compl_eq_univ_sdiff, image_sdiff h.1,
    image_univ, image_image]
  simp only [hib]

/-- Reparametrising the line coordinate increasingly keeps the orientation of a collar. -/
theorem preservesAt_comp_prodMap_line {β : ℝ × N.carrier → X} {A : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    {p : ℝ × N.carrier} (hA : HasDerivAt A d p.1)
    (hβ : (Manifold.lineOrientation.prod N.orientation).PreservesAt o β (A p.1, p.2))
    (hβd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I β (A p.1, p.2)) :
    (Manifold.lineOrientation.prod N.orientation).PreservesAt o (β ∘ Prod.map A id) p :=
  Manifold.Orientation.PreservesAt.comp (f := Prod.map A id) hβ
    (Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
        rw [hA.hasFDerivAt.fderiv, ContinuousLinearMap.det, LinearMap.det_ring]
        simpa using hd))
      (N.orientation.preservesAt_id _) hA.differentiableAt.mdifferentiableAt mdifferentiableAt_id)
    hβd (hA.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id)

end General

/-- The identity realises a bordism as a domain of itself. -/
theorem isDomain_self {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    IsDomain W.orientation W id :=
  ⟨injective_id, contMDiff_id, fun {_ _ _ _ _} _ {_ _ _} _ _ hf => hf,
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
      W.orientation.preservesAt_id x⟩

/-- A positive ball fits into every non-empty open set of space. -/
theorem exists_ball_subset {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ b ∧ Injective b ∧
      (Manifold.Orientation.euclidean (n + 1)).Preserves
        (Manifold.Orientation.euclidean (n + 1)) b ∧ range b ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨σ, hσd, hσi, hσo, hσn, -⟩ := Manifold.exists_ballShrink (n := n)
  let a : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w => x + (ε / 2) • w
  have hε2 : 0 < ε / 2 := half_pos hε
  have had : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ a := fun w => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
        ((contDiff_const.add (contDiff_id.const_smul (ε / 2))).contMDiff).contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, show fderiv ℝ a w = (ε / 2) • ContinuousLinearMap.id ℝ _ from
      (((hasFDerivAt_id w).const_smul (ε / 2)).const_add x).fderiv]
    exact (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin (n + 1))) (ε / 2) hε2.ne').bijective
  refine ⟨a ∘ σ, fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (had _), ?_, fun v => ?_,
    range_subset_iff.2 fun v => hεU ?_⟩
  · exact ((add_right_injective x).comp (smul_right_injective _ hε2.ne')).comp hσi
  · refine Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo v)
      ((had _).contMDiffAt.mdifferentiableAt (by simp))
      ((hσd v).contMDiffAt.mdifferentiableAt (by simp))
    rw [show fderiv ℝ a (σ v) = (ε / 2) • ContinuousLinearMap.id ℝ _ from
      (((hasFDerivAt_id (σ v)).const_smul (ε / 2)).const_add x).fderiv]
    show 0 < LinearMap.det ((ε / 2) • (LinearMap.id : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity
  · show a (σ v) ∈ ball x ε
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε2.le]
    nlinarith [hσn v]

/-- The four-ball is a bordism from the empty manifold to the three-sphere. -/
theorem exists_ballBordism :
    ∃ (D : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.sphere 3))
      (ι : D.carrier → EuclideanSpace ℝ (Fin 4)),
      IsDomain (Manifold.Orientation.euclidean 4) D ι ∧ range ι = closedBall 0 1 ∧
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ι (D.outEnd z) = (z : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨S, ψ, F₁, F₂, hψ, hS⟩ := exists_sphereProductTubes
  obtain ⟨Φ, hΦs, hΦo, -⟩ := Manifold.exists_sphereDiscBall
  have hΦd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ Φ := fun v =>
    ⟨Φ, hΦs.symm ▸ mem_univ v, fun _ _ => rfl⟩
  have hΦi : Injective Φ := fun v w e => Φ.toPartialEquiv.injOn
    (hΦs.symm ▸ mem_univ v) (hΦs.symm ▸ mem_univ w) e
  obtain ⟨D, -, κ, -, -, hD, -, hr, -, hout, -, -, -⟩ :=
    (isDomain_self S).exists_cut_tube (F := F₁ ∘ Φ) (isRadialCollar_radial (m := 3) (by norm_num))
      (fun v => IsLocalDiffeomorphAt.comp _ _ (hΦd v) (hS.smooth₁ _))
      (hS.injective₁.comp hΦi)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
        Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hS.preserves₁ _)
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hΦo v)
          ((hS.smooth₁ _).contMDiffAt.mdifferentiableAt (by simp))
          ((hΦd v).contMDiffAt.mdifferentiableAt (by simp)))
      (fun a _ _ => by simp) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
  refine ⟨D, κ, hD, ?_, fun z => (hout z).trans ?_⟩
  · rw [hr]
    ext v
    simp
  · simp [Manifold.radial]

/-- The half-sized ball inside the unit ball. -/
theorem exists_halfBall :
    ∃ b : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ b ∧
      Injective b ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) b ∧
      (∀ v, ‖b v‖ < 1) ∧ ∀ v, ‖v‖ ≤ 1 → b v = (1 / 2 : ℝ) • v := by
  obtain ⟨σ, hσd, hσi, hσo, hσn, hσid⟩ := Manifold.exists_ballShrink (n := 3)
  let a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun w => (1 / 2 : ℝ) • w
  have had : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ a :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 4))
      (Units.mk0 (1 / 2 : ℝ) (by norm_num))).toDiffeomorph.isLocalDiffeomorph
  refine ⟨a ∘ σ, fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (had _),
    (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)).comp hσi, fun v => ?_,
    fun v => ?_, fun v hv => ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo v)
      ((had _).contMDiffAt.mdifferentiableAt (by simp))
      ((hσd v).contMDiffAt.mdifferentiableAt (by simp))
    rw [show fderiv ℝ a (σ v) = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _ from
      ((hasFDerivAt_id (σ v)).const_smul (1 / 2 : ℝ)).fderiv]
    show 0 < LinearMap.det ((1 / 2 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity
  · show ‖(1 / 2 : ℝ) • σ v‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hσn v]
  · show (1 / 2 : ℝ) • σ v = _
    rw [hσid v hv]

/-- **The four-ball less a ball is the cylinder over the three-sphere.** -/
theorem mk_eq_id_of_isPuncture_ball
    {D : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.sphere 3)}
    {ι : D.carrier → EuclideanSpace ℝ (Fin 4)}
    (hD : IsDomain (Manifold.Orientation.euclidean 4) D ι) (hr : range ι = closedBall 0 1)
    (ho : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ι (D.outEnd z) = (z : EuclideanSpace ℝ (Fin 4)))
    {i : EuclideanSpace ℝ (Fin 4) → D.carrier}
    {V : BordismB (ClosedOrientedManifold.sphere 3) (ClosedOrientedManifold.sphere 3)}
    (hV : D.IsPuncture i V) : Hom.mk V = Hom.id (ClosedOrientedManifold.sphere 3) := by
  have : ConnectedSpace D.carrier := connectedSpace_of_range D hD.2.1.continuous hD.1
    (hr ▸ (convex_closedBall _ _).isConnected ⟨0, by simp⟩)
  obtain ⟨b, hbd, hbi, hbo, hbn, hbh⟩ := exists_halfBall
  let L := ClosedOrientedManifold.sphere 3
  let β : ℝ × L.carrier → EuclideanSpace ℝ (Fin 4) := fun p =>
    Manifold.radial ((p.1 - 1) / 2, p.2)
  let A : ℝ → ℝ := fun t => (t - 1) / 2
  have hAd : ∀ t, HasDerivAt A (1 / 2) t := fun t =>
    ((hasDerivAt_id t).sub_const 1).div_const 2
  have hAld : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ A := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
        ((contDiff_id.sub contDiff_const).div_const 2).contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, (hAd t).hasFDerivAt.fderiv]
    show Bijective fun x : ℝ => x • (1 / 2 : ℝ)
    exact ⟨fun a c h => mul_right_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) h,
      fun c => ⟨c * 2, show c * 2 * (1 / 2) = c by ring⟩⟩
  have hlt : ∀ p : ℝ × L.carrier, p.1 ∈ Ioo (-1 / 2 : ℝ) (3 / 2) → -1 < A p.1 := fun p hp => by
    show -1 < (p.1 - 1) / 2
    linarith [hp.1]
  obtain ⟨κ, hκ, hκr, hκi, hκo⟩ := exists_isDomain_cylinder (L := L) (β := β)
    (o := Manifold.Orientation.euclidean 4) (a := -1 / 2) (b := 3 / 2) (by norm_num) (by norm_num)
    (fun p hp => IsLocalDiffeomorphAt.comp (g := Manifold.radial)
      (f := Prod.map A id) _ _ (IsLocalDiffeomorphAt.prodMap (hAld p.1)
        ((Diffeomorph.refl (𝓡 3) L.carrier ∞).isLocalDiffeomorph p.2))
      (Manifold.isLocalDiffeomorphAt_radial (hlt p hp)))
    (fun p hp q hq e => by
      have hp' := hlt p hp
      have hq' := hlt q hq
      have e1 := (Manifold.norm_radial (p := (A p.1, p.2)) hp').symm.trans
        ((congrArg norm e).trans (Manifold.norm_radial (p := (A q.1, q.2)) hq'))
      have e2 : p.1 = q.1 := by simp only [A] at e1; linarith
      refine Prod.ext e2 (Subtype.ext ?_)
      simp only [β, Manifold.radial, e2] at e
      exact smul_right_injective _ (by simp only [A] at hq'; linarith) e)
    (fun p hp => preservesAt_comp_prodMap_line (N := L) (β := Manifold.radial) (by norm_num)
      (hAd p.1) (Manifold.preservesAt_radial (by norm_num) (hlt p hp))
      (Manifold.contMDiff_radial.mdifferentiableAt (by simp)))
  have hbr : b '' ball 0 1 = ball 0 (1 / 2) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ball_zero_iff] at hv ⊢
      rw [hbh v hv.le, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · intro hx
      rw [mem_ball_zero_iff] at hx
      have h2 : ‖(2 : ℝ) • x‖ < 1 := by
        rw [norm_smul, Real.norm_two]
        linarith
      exact ⟨(2 : ℝ) • x, mem_ball_zero_iff.2 h2, by rw [hbh _ h2.le, smul_smul]; norm_num⟩
  obtain ⟨i', hi'⟩ := hD.isPuncture hbd hbi hbo (fun v => by
      rw [hr]
      exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hbn v)))
        ball_subset_closedBall) (V := cylinder L) hκ (by
      rw [hκr, hr, hbr]
      ext x
      constructor
      · rintro ⟨⟨t, z⟩, ⟨⟨ht0, ht1⟩, -⟩, rfl⟩
        have := Manifold.norm_radial (p := ((t - 1) / 2, z)) (show -1 < (t - 1) / 2 by linarith)
        dsimp only at ht0 ht1 this
        simp only [β, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, this]
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        rw [mem_closedBall_zero_iff] at h1
        rw [mem_ball_zero_iff, not_lt] at h2
        have hx0 : x ≠ 0 := fun e => by rw [e, norm_zero] at h2; linarith
        refine ⟨(2 * ‖x‖ - 1, Schoenflies.sphereRetraction 3 x),
          ⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
        show Manifold.radial ((2 * ‖x‖ - 1 - 1) / 2, _) = x
        rw [show (2 * ‖x‖ - 1 - 1) / 2 = ‖x‖ - 1 by ring]
        exact Manifold.radial_sub_one_retraction hx0)
    (fun z => by
      refine (hκi z).trans ?_
      rw [hbh _ (by simp)]
      show (1 + ((0 : ℝ) - 1) / 2) • (z : EuclideanSpace ℝ (Fin 4)) = _
      norm_num)
    (fun z => by
      refine (hκo z).trans ((ho z).trans ?_).symm
      simp [β, Manifold.radial])
  exact Hom.mk_eq_mk (hV.equiv hi')

/-- **The exterior of the small tube has a one-sided inverse.** -/
theorem IsTubeExterior.exists_leftInverse
    {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    {Q : BordismB SphereCircle.manifold (ClosedOrientedManifold.sphere 3)}
    {ι : Q.carrier → EuclideanSpace ℝ (Fin 4)} (hQ : IsTubeExterior R Q ι) :
    ∃ U : BordismB (ClosedOrientedManifold.sphere 3) SphereCircle.manifold,
      (Hom.mk U).comp (Hom.mk Q) = Hom.id (ClosedOrientedManifold.sphere 3) := by
  obtain ⟨D, ιD, hD, hDr, hDo⟩ := exists_ballBordism
  let O := smallTube R '' (ball 0 (1 / 2) ×ˢ univ)
  have hO : IsOpen O := (isLocalDiffeomorph_smallTube R).isOpenMap _ (isOpen_ball.prod isOpen_univ)
  obtain ⟨b, hbd, hbi, hbo, hbO⟩ := exists_ball_subset (n := 3) hO
    ⟨_, mem_image_of_mem _ (⟨mem_ball_self (by norm_num), mem_univ _⟩ :
      ((0, 1) : EuclideanSpace ℝ (Fin 3) × Circle) ∈ ball 0 (1 / 2) ×ˢ univ)⟩
  have hn : ∀ (a : EuclideanSpace ℝ (Fin 3) × Circle), ‖a.1‖ ≤ 3 / 2 → ‖smallTube R a‖ < 1 :=
    fun a ha => lt_of_le_of_lt (norm_smallTube_le R a) (by linarith)
  have hb1 : ∀ v, ‖b v‖ < 1 := fun v => by
    obtain ⟨a, ⟨ha, -⟩, e⟩ := hbO ⟨v, rfl⟩
    rw [← e]
    exact hn a (by rw [mem_ball_zero_iff] at ha; linarith)
  obtain ⟨i, V, κ, hV, hκ, hκr, hκi, hκo⟩ := hD.exists_puncture (by norm_num) hbd hbi hbo
    (fun v => by
      rw [hDr]
      exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hb1 v)))
        ball_subset_closedBall)
  have hsep : ∀ (a : EuclideanSpace ℝ (Fin 3) × Circle), 1 / 2 ≤ ‖a.1‖ →
      smallTube R a ∉ range b := fun a ha h => by
    obtain ⟨c, ⟨hc, -⟩, e⟩ := hbO h
    rw [injective_smallTube R e, mem_ball_zero_iff] at hc
    linarith
  obtain ⟨U, Q', κ₁, ι₂, hcomp, -, h₂, -, hr₂, -, hi₂, -, ho₂⟩ :=
    hκ.exists_cut_tube (F := smallTube R) isRadialCollar_torusCollar
      (isLocalDiffeomorph_smallTube R) (injective_smallTube R) hR
      (fun a h1 h2 => by
        rw [hκr, hDr]
        have hK : IsClosed (b '' closedBall 0 1) :=
          ((isCompact_closedBall 0 1).image hbd.contMDiff.continuous).isClosed
        refine mem_of_superset ((isOpen_ball.sdiff hK).mem_nhds
          ⟨mem_ball_zero_iff.2 (hn a h2.le), fun h => hsep a h1.le (image_subset_range _ _ h)⟩) ?_
        exact sdiff_le_sdiff ball_subset_closedBall (image_mono ball_subset_closedBall))
      (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => by
        obtain ⟨a, ⟨ha, -⟩, e⟩ := hbO (mem_range_self (z : EuclideanSpace ℝ (Fin 4)))
        exact ⟨a, mem_ball_zero_iff.1 ha, e.trans (hκi z).symm⟩)
      (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) a ha e => by
        have := hn a ha
        rw [e.trans ((hκo z).trans (hDo z)), norm_eq_of_mem_sphere] at this
        exact lt_irrefl _ this)
  refine ⟨U, ?_⟩
  have hb' : b '' ball 0 1 ⊆ smallTube R '' {p | ‖p.1‖ < 1} := fun x hx => by
    obtain ⟨a, ⟨ha, -⟩, e⟩ := hbO (image_subset_range _ _ hx)
    exact ⟨a, by rw [mem_ball_zero_iff] at ha; simp only [mem_ofPred_eq]; linarith, e⟩
  rw [← mk_eq_id_of_isPuncture_ball hD hDr hDo hV, ← hcomp]
  refine congrArg (Hom.comp (Hom.mk U)) (Hom.mk_eq_mk (hQ.1.equiv h₂ ?_
    (fun y => (hQ.2.2.1 y).trans (hi₂ y).symm)
    fun z => (hQ.2.2.2 z).trans ((hDo z).symm.trans ((hκo z).symm.trans (ho₂ z).symm))))
  rw [hr₂, hκr, hDr, hQ.2.1, Set.sdiff_sdiff, union_eq_self_of_subset_left hb']

/-- The map `S² × ℝ² → ℝ⁴` onto a tube of a two-sphere in the unit ball. -/
theorem exists_sphereTube (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R)) :
    ∃ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 4),
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ ν ∧ Injective ν ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
        (Manifold.Orientation.euclidean 4) ν ∧ ∀ q, ‖ν q‖ < 1 := by
  obtain ⟨σ, hσd, hσi, hσo, hσn, -⟩ := Manifold.exists_ballShrink (n := 1)
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    Prod.map id (discMap ∘ σ)
  have hc : ‖discCentre‖ = 1 / 2 := by simp [discCentre]
  have hw : ∀ q, 0 < ‖(a q).2‖ ∧ ‖(a q).2‖ < 1 := fun q => by
    have h1 : ‖(1 / 8 : ℝ) • σ q.2‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hσn q.2]
    have h2 := norm_add_le discCentre ((1 / 8 : ℝ) • σ q.2)
    have h3 := norm_sub_norm_le discCentre (-((1 / 8 : ℝ) • σ q.2))
    rw [norm_neg, sub_neg_eq_add] at h3
    show 0 < ‖discCentre + _‖ ∧ ‖discCentre + _‖ < 1
    constructor <;> linarith
  have hane : ∀ q, (a q).2 ≠ 0 := fun q => norm_pos_iff.1 (hw q).1
  have had : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ a := fun q =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1)
      (IsLocalDiffeomorphAt.comp _ _ (hσd q.2) (discMap_spec _).1)
  have hai : Injective a := injective_id.prodMap
    (((add_right_injective discCentre).comp
      (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 8 : ℝ) ≠ 0))).comp hσi)
  have hGd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ (exchangeInv ∘ a) :=
    fun q => IsLocalDiffeomorphAt.comp _ _ (had q) (exchangeInv_spec (hane q)).1
  refine ⟨smallTube R ∘ exchangeInv ∘ a, fun q => IsLocalDiffeomorphAt.comp _ _ (hGd q)
    (isLocalDiffeomorph_smallTube R _), (injective_smallTube R).comp fun p q e => hai ?_,
    fun q => ?_, fun q => ?_⟩
  · rw [← exchange_exchangeInv (hane p), ← exchange_exchangeInv (hane q)]
    exact congrArg exchange e
  · refine Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hR _)
      (Manifold.Orientation.PreservesAt.comp (exchangeInv_spec (hane q)).2
        (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
          (Manifold.Orientation.PreservesAt.comp (discMap_spec _).2
            (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo q.2)
            ((discMap_spec _).1.contMDiffAt.mdifferentiableAt (by simp))
            ((hσd q.2).contMDiffAt.mdifferentiableAt (by simp))) mdifferentiableAt_id
          (((discMap_spec _).1.contMDiffAt.mdifferentiableAt (by simp)).comp q.2
            ((hσd q.2).contMDiffAt.mdifferentiableAt (by simp))))
        ((exchangeInv_spec (hane q)).1.contMDiffAt.mdifferentiableAt (by simp))
        ((had q).contMDiffAt.mdifferentiableAt (by simp)))
      ((isLocalDiffeomorph_smallTube R _).contMDiffAt.mdifferentiableAt (by simp))
      ((hGd q).contMDiffAt.mdifferentiableAt (by simp))
  · refine lt_of_le_of_lt (norm_smallTube_le R _) ?_
    show (2 * ‖(exchangeInv (a q)).1‖ + 1) / 8 < 1
    rw [norm_exchangeInv_fst]
    linarith [(hw q).2]

/-- The point of the sphere over which the models are centred. -/
theorem nonempty_sphereDisc :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :=
  ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩

/-- **`S² × D²` is a bordism.** -/
theorem exists_isDiscBundle :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold) (ι : _),
      IsDiscBundle W ι := by
  have := nonempty_sphereDisc
  obtain ⟨R, hR⟩ := exists_preserves_smallTube
  obtain ⟨ν, hνd, hνi, hνo, hνn⟩ := exists_sphereTube R hR
  obtain ⟨D, ιD, hD, hDr, hDo⟩ := exists_ballBordism
  have hin : ∀ q, range ιD ∈ 𝓝 (ν q) := fun q => by
    rw [hDr]
    exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hνn q)))
      ball_subset_closedBall
  obtain ⟨W, -, κ, -, -, hW, -, hr, -, hout, -, -, -⟩ :=
    hD.exists_cut_tube (F := ν) isRadialCollar_discCollar hνd hνi hνo (fun a _ _ => hin a)
      (fun x => isEmptyElim x)
      (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) a _ e => by
        have := hνn a
        rw [e.trans (hDo z), norm_eq_of_mem_sphere] at this
        exact lt_irrefl _ this)
  refine ⟨W, κ, hW, ?_, hout⟩
  rw [hr]
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and,
    mem_closedBall_zero_iff, and_iff_left_iff_imp]
  exact fun _ => mem_of_mem_nhds (hin q)

/-- `S² × D²` is connected. -/
theorem IsDiscBundle.connectedSpace
    {W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold} {ι : W.carrier → _}
    (hW : IsDiscBundle W ι) : ConnectedSpace W.carrier :=
  connectedSpace_of_range W hW.1.2.1.continuous hW.1.1 (hW.2.1 ▸ IsConnected.prod
    (haveI := connectedSpace_sphere_three; isConnected_univ)
    ((convex_closedBall _ _).isConnected ⟨0, by simp⟩))
where
  /-- The two-sphere is connected. -/
  connectedSpace_sphere_three :
      ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0
      zero_le_one)

/-- **A punctured `S² × D²` has a one-sided inverse.** -/
theorem IsDiscBundle.exists_rightInverse
    {W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold} {ι : W.carrier → _}
    (hW : IsDiscBundle W ι) {i : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {P : BordismB (ClosedOrientedManifold.sphere 3) SphereCircle.manifold}
    (hP : W.IsPuncture i P) :
    ∃ U : BordismB SphereCircle.manifold (ClosedOrientedManifold.sphere 3),
      (Hom.mk P).comp (Hom.mk U) = Hom.id (ClosedOrientedManifold.sphere 3) := by
  have := nonempty_sphereDisc
  have := hW.connectedSpace
  obtain ⟨R, hR⟩ := exists_preserves_smallTube
  obtain ⟨ν, hνd, hνi, hνo, hνn⟩ := exists_sphereTube R hR
  obtain ⟨D, ιD, hD, hDr, hDo⟩ := exists_ballBordism
  let O := ν '' (univ ×ˢ ball 0 (1 / 2))
  have hO : IsOpen O := hνd.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  obtain ⟨b, hbd, hbi, hbo, hbO⟩ := exists_ball_subset (n := 3) hO
    ⟨_, mem_image_of_mem _ (⟨mem_univ _, mem_ball_self (by norm_num)⟩ :
      ((nonempty_sphereDisc.some).1, (0 : EuclideanSpace ℝ (Fin 2))) ∈ univ ×ˢ ball 0 (1 / 2))⟩
  have hin : ∀ q, closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 (ν q) := fun q =>
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hνn q))) ball_subset_closedBall
  obtain ⟨j, V, κ, hV, hκ, hκr, hκi, hκo⟩ := hD.exists_puncture (by norm_num) hbd hbi hbo
    (fun v => by
      obtain ⟨a, -, e⟩ := hbO ⟨v, rfl⟩
      rw [hDr, ← e]
      exact hin a)
  have hsep : ∀ q, 1 / 2 ≤ ‖q.2‖ → ν q ∉ range b := fun q hq h => by
    obtain ⟨c, ⟨-, hc⟩, e⟩ := hbO h
    rw [hνi e, mem_ball_zero_iff] at hc
    linarith
  obtain ⟨P', U, κ₁, ι₂, hcomp, h₁, -, hr₁, -, ho₁, -, hi₁, -⟩ :=
    hκ.exists_cut_tube (F := ν) isRadialCollar_discCollar hνd hνi hνo
      (fun a h1 _ => by
        rw [hκr, hDr]
        have hK : IsClosed (b '' closedBall 0 1) :=
          ((isCompact_closedBall 0 1).image hbd.contMDiff.continuous).isClosed
        refine mem_of_superset ((isOpen_ball.sdiff hK).mem_nhds
          ⟨mem_ball_zero_iff.2 (hνn a), fun h => hsep a h1.le (image_subset_range _ _ h)⟩) ?_
        exact sdiff_le_sdiff ball_subset_closedBall (image_mono ball_subset_closedBall))
      (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => by
        obtain ⟨a, ⟨-, ha⟩, e⟩ := hbO (mem_range_self (z : EuclideanSpace ℝ (Fin 4)))
        exact ⟨a, mem_ball_zero_iff.1 ha, e.trans (hκi z).symm⟩)
      (fun (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) a _ e => by
        have := hνn a
        rw [e.trans ((hκo z).trans (hDo z)), norm_eq_of_mem_sphere] at this
        exact lt_irrefl _ this)
  choose b' hb' using fun v => (hbO ⟨v, rfl⟩ : b v ∈ O)
  have hb'e : ∀ v, ν (b' v) = b v := fun v => (hb' v).2
  have hb'c : ν ∘ b' = b := funext hb'e
  have hb'd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ b' :=
    fun v => Manifold.isLocalDiffeomorphAt_of_comp_left hνi (hνd _) (by rw [hb'c]; exact hbd v)
  obtain ⟨i', hi'⟩ := hW.1.isPuncture hb'd (fun v w e => hbi (by rw [← hb'e v, ← hb'e w, e]))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v => by
      refine Manifold.Orientation.PreservesAt.of_comp_left
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hνo (b' v)) ?_
        ((hνd _).contMDiffAt.mdifferentiableAt (by simp))
        ((hb'd v).contMDiffAt.mdifferentiableAt (by simp))
      rw [hb'c]
      exact Manifold.Orientation.preserves_iff_forall_preservesAt.1 hbo v)
    (fun v => by
      rw [hW.2.1]
      refine mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds
        ⟨mem_univ _, ball_subset_ball (by norm_num) (hb' v).1.2⟩)
        (prod_mono subset_rfl ball_subset_closedBall))
    h₁ (by
      rw [hr₁, hκr, hDr, hW.2.1]
      ext q
      have h0 : ν q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_of_mem_nhds (hin q)
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Set.mem_sdiff, mem_prod, mem_univ,
        true_and, mem_closedBall_zero_iff, mem_image] at h0 ⊢
      constructor
      · rintro ⟨hq, -, hn⟩
        exact ⟨hq, fun ⟨v, hv, e⟩ => hn ⟨v, hv, by rw [← e, hb'e]⟩⟩
      · rintro ⟨hq, hn⟩
        exact ⟨hq, h0, fun ⟨v, hv, e⟩ => hn ⟨v, hv, hνi ((hb'e v).trans e)⟩⟩)
    (fun z => hνi ((hi₁ z).trans ((hκi z).trans (hb'e _).symm)))
    (fun y => (ho₁ y).trans (hW.2.2 y).symm)
  refine ⟨U, ?_⟩
  rw [← mk_eq_id_of_isPuncture_ball hD hDr hDo hV, ← hcomp, Hom.mk_eq_mk (hP.equiv hi')]

/-- **`S² × D²` less a small tube is the exterior of the tube followed by the punctured
`S² × D²`.** -/
theorem IsDiscBundle.exists_discBundleTube
    {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    {K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K))
    {W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold} {ι : W.carrier → _}
    (hW : IsDiscBundle W ι) {i : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {P : BordismB (ClosedOrientedManifold.sphere 3) SphereCircle.manifold}
    (hP : W.IsPuncture i P) :
    ∃ (C : BordismB SphereCircle.manifold SphereCircle.manifold) (ιC : _)
      (Q : BordismB SphereCircle.manifold (ClosedOrientedManifold.sphere 3)) (ιQ : _),
      IsDiscBundleTube R K C ιC ∧ IsTubeExterior R Q ιQ ∧
      (Hom.mk Q).comp (Hom.mk P) = Hom.mk C := by
  have := hW.connectedSpace
  have hnT : ∀ a : EuclideanSpace ℝ (Fin 3) × Circle, ‖a.1‖ ≤ 3 / 2 → ‖smallTube R a‖ ≤ 1 / 2 :=
    fun a ha => (norm_smallTube_le R a).trans (by linarith)
  have hnF : ∀ v : EuclideanSpace ℝ (Fin 4), ‖v‖ < 4 →
      fibreBall K v ∈ (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
        ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := fun v hv =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_fibreBall_snd_le K v) (by linarith))⟩
  have hint : ∀ q, q ∈ (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) → range ι ∈ 𝓝 q := fun q hq => by
    rw [hW.2.1]
    exact mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds hq)
      (prod_mono subset_rfl ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall))
  have hout : ∀ v, ‖v‖ < 4 →
      ∀ y, fibreBall K v ≠ SphereDiscModel.collar (0, y) := fun v hv y e => by
    have h1 := (hnF v hv).2
    rw [e, collar_eq (by norm_num), mem_ball_zero_iff] at h1
    simp [norm_circleVector] at h1
    norm_num at h1
  -- cut along the torus
  obtain ⟨-, C, -, ιC, -, -, hC, -, hCr, -, hCi, -, hCo⟩ :=
    hW.1.exists_cut_tube (F := fibreBall K ∘ smallTube R) isRadialCollar_torusCollar
      (fun a => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_smallTube R a)
        (isLocalDiffeomorph_fibreBall K _))
      ((injective_fibreBall K).comp (injective_smallTube R))
      (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun a =>
        Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hK _)
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hR a)
          ((isLocalDiffeomorph_fibreBall K _).contMDiffAt.mdifferentiableAt (by simp))
          ((isLocalDiffeomorph_smallTube R a).contMDiffAt.mdifferentiableAt (by simp)))
      (fun a _ h2 => hint _ (hnF _ (by linarith [hnT a h2.le])))
      (fun x => isEmptyElim x)
      (fun y a ha e => hout _ (by linarith [hnT a ha]) y (e.trans (hW.2.2 y)))
  have hCC : IsDiscBundleTube R K C ιC :=
    ⟨hC, by rw [hCr, hW.2.1], hCi, fun y => (hCo y).trans (hW.2.2 y)⟩
  -- cut along the sphere
  have hsep : ∀ v : EuclideanSpace ℝ (Fin 4), 1 / 2 < ‖v‖ →
      fibreBall K v ∉ (fibreBall K ∘ smallTube R) '' {p | ‖p.1‖ ≤ 1} := fun v hv => by
    rintro ⟨a, (ha : ‖a.1‖ ≤ 1), e⟩
    rw [← injective_fibreBall K e] at hv
    linarith [hnT a (by linarith)]
  have hcl : IsClosed ((fibreBall K ∘ smallTube R) '' {p | ‖p.1‖ ≤ 1}) := by
    refine (IsCompact.image ?_ ((isLocalDiffeomorph_fibreBall K).contMDiff.continuous.comp
      (isLocalDiffeomorph_smallTube R).contMDiff.continuous)).isClosed
    convert (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).prod
      (isCompact_univ (X := Circle)) using 1
    ext a
    simp
  obtain ⟨Q, P', κ, ι₂, hcomp, hQ, hP', hQr, hPr, hQo, hPi, hQi, hPo⟩ :=
    hC.exists_cut_tube (F := fibreBall K) (isRadialCollar_radial (m := 3) (by norm_num))
      (isLocalDiffeomorph_fibreBall K) (injective_fibreBall K) hK
      (fun v h1 h2 => by
        rw [hCr]
        refine mem_of_superset (((isOpen_univ.prod isOpen_ball).sdiff hcl).mem_nhds
          ⟨hnF v (by linarith), hsep v h1⟩) ?_
        rw [hW.2.1]
        exact sdiff_le_sdiff (prod_mono subset_rfl
          ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall))
          (image_mono fun a (ha : ‖a.1‖ < 1) => show ‖a.1‖ ≤ 1 from ha.le))
      (fun y => by
        refine ⟨smallTube R (torusCollar (0, y)), ?_, (hCi y).symm⟩
        have h1 := norm_smallTube_le R (torusCollar (0, y))
        have h2 : ‖(torusCollar (0, y)).1‖ = 1 := by
          rw [torusCollar_zero]
          exact norm_eq_of_mem_sphere _
        rw [h2] at h1
        linarith)
      (fun y v hv e => hout v (by linarith) y (e.trans ((hCo y).trans (hW.2.2 y))))
  have hQQ : IsTubeExterior R Q κ := by
    refine ⟨hQ, ?_, fun y => injective_fibreBall K ((hQi y).trans (hCi y)),
      fun z => (hQo z).trans (by simp [Manifold.radial])⟩
    rw [hQr, hCr, hW.2.1]
    ext v
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Set.mem_sdiff, mem_prod, mem_univ,
      true_and, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨hv, -, hn⟩
      exact ⟨hv, fun ⟨a, ha, e⟩ => hn ⟨a, ha, congrArg (fibreBall K) e⟩⟩
    · rintro ⟨hv, hn⟩
      exact ⟨hv, (norm_fibreBall_snd_le K v).trans (by linarith),
        fun ⟨a, ha, e⟩ => hn ⟨a, ha, injective_fibreBall K e⟩⟩
  refine ⟨C, ιC, Q, κ, hCC, hQQ, ?_⟩
  obtain ⟨σ, hσd, hσi, hσo, hσn, hσid⟩ := Manifold.exists_ballShrink (n := 3)
  have hσb : σ '' ball 0 1 = ball 0 1 :=
    (image_congr fun v hv => hσid v (mem_ball_zero_iff.1 hv).le).trans (image_id _)
  obtain ⟨i', hi'⟩ := hW.1.isPuncture (b := fibreBall K ∘ σ)
    (fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (isLocalDiffeomorph_fibreBall K _))
    ((injective_fibreBall K).comp hσi)
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hK _)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hσo v)
        ((isLocalDiffeomorph_fibreBall K _).contMDiffAt.mdifferentiableAt (by simp))
        ((hσd v).contMDiffAt.mdifferentiableAt (by simp)))
    (fun v => hint _ (hnF _ (by linarith [hσn v]))) hP' (by
      have hsub : smallTube R '' {p | ‖p.1‖ < 1} ⊆ ball 0 1 := by
        rintro _ ⟨a, (ha : ‖a.1‖ < 1), rfl⟩
        rw [mem_ball_zero_iff]
        linarith [hnT a (by linarith)]
      have hset : {v : EuclideanSpace ℝ (Fin 4) | ‖v‖ < 1} = ball 0 1 := by ext v; simp
      rw [hPr, hCr, hset, image_comp (fibreBall K) σ, hσb, Set.sdiff_sdiff,
        image_comp (fibreBall K) (smallTube R),
        union_eq_self_of_subset_left (image_mono hsub)])
    (fun z => (hPi z).trans (by
      rw [comp_apply, hσid _ (by simp)]
      simp [Manifold.radial]))
    (fun y => (hPo y).trans (hCo y))
  rw [Hom.mk_eq_mk (hP.equiv hi'), hcomp]

end BordismB
