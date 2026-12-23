/-
A diffeomorphism of a punctured surface as the restriction of one which permutes discs rigidly.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.Moves
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothClass
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Topology.ShrinkImplant
import Canon.Manifold.Orientation.Euclidean
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Extend

/-!
# Normal form on the discs round the punctures

An orientation-preserving diffeomorphism of a closed surface which permutes finitely many points
becomes, after an isotopy that keeps the points, one which carries parametrised discs round the
points to each other rigidly.  So a diffeomorphism of a punctured surface is isotopic to the
restriction of such a diffeomorphism of the closed surface.

Route: smoothing moves at the punctures (`Canon.exists_smoothing_moves`), then pushes in small
discs, shrunk to the identity by the trick of Alexander.

## Main results

* `Surface.exists_isotopy_permuting_discs`: closed surfaces.
* `Surface.IsOfType.exists_discNormal`: punctured surfaces.
-/

open Set Filter Function Topology Metric TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- **Discs permuted rigidly.** A diffeomorphism of a closed oriented surface permuting finitely
many points is isotopic, keeping the points, to one carrying disjoint discs round them to each
other by the identity of the parameters. -/
theorem exists_isotopy_permuting_discs {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    (o : Manifold.Orientation (𝓡 2) Y) {k : ℕ} {p : Fin k → Y} (hp : Injective p)
    (F₁ : Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y) (hF₁ : o.Preserves o F₁) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i, F₁ (p i) = p (σ i)) :
    ∃ Φ : Fin k → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Y ∞,
      (∀ i, (Φ i).source = univ ∧ Φ i 0 = p i) ∧
      (Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j))) ∧
      ∃ G : ℝ → Y ≃ₜ Y, Continuous (fun q : ℝ × Y => G q.1 q.2) ∧
        Continuous (fun q : ℝ × Y => (G q.1).symm q.2) ∧ (∀ y, G 1 y = y) ∧
        (∀ t i, G t (p i) = p i) ∧
        ∃ F : Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y, o.Preserves o F ∧ (∀ y, F y = (G 0).symm (F₁ y)) ∧
          ∀ i v, ‖v‖ ≤ 2 → F (Φ i v) = Φ (σ i) v := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨V, hV, hVd⟩ := (finite_range p).t2_separation
  choose e hep heV het hes hei _hint heo using fun i =>
    Skein.SurfaceFraming.exists_oriented_chart hfin o BoundarylessManifold.isInteriorPoint
      (x := p i) ((hV (p i)).2.mem_nhds (hV (p i)).1)
  -- a scale at which the diffeomorphism keeps the discs in the planes
  obtain ⟨ε, hε, hεV⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 2 →
      F₁ ((e i).symm (ε • v + e i (p i))) ∈ (e (σ i)).source := by
    have hev : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 2 →
        F₁ ((e i).symm (ε • v + e i (p i))) ∈ (e (σ i)).source := fun i => by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (((e (σ i)).open_source.preimage
          F₁.continuous).preimage (hei i).continuous) (e i (p i)) (by
        rw [mem_preimage, mem_preimage, (e i).left_inv (hep i), hσ]
        exact hep _)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε v hv
      refine hball ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.1.le]
      nlinarith [hε.1, hε.2, norm_nonneg v]
    obtain ⟨ε, h1, h2⟩ := ((eventually_all.2 hev).and (self_mem_nhdsWithin (a := (0 : ℝ)))).exists
    exact ⟨ε, h2, h1⟩
  -- the parametrised planes at that scale
  let Q : Fin k → EuclideanSpace ℝ (Fin 2) → Y := fun i v => (e i).symm (ε • v + e i (p i))
  let Qi : Fin k → Y → EuclideanSpace ℝ (Fin 2) := fun i y => ε⁻¹ • (e i y - e i (p i))
  have hQs : ∀ i v, Q i v ∈ (e i).source := fun i v => (e i).map_target (het i ▸ mem_univ _)
  have hQr : ∀ i, ∀ y ∈ (e i).source, Q i (Qi i y) = y := fun i y hy => by
    simp [Q, Qi, smul_smul, hε.ne', (e i).left_inv hy]
  have hQl : ∀ i v, Qi i (Q i v) = v := fun i v => by
    simp [Q, Qi, smul_smul, hε.ne', (e i).right_inv (het i ▸ mem_univ _)]
  have hQsm : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (Q i) := fun i =>
    (hei i).comp (contMDiff_iff_contDiff.2 ((contDiff_id.const_smul ε).add contDiff_const))
  have hQism : ∀ i, ∀ y ∈ (e i).source, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (Qi i) y := fun i y hy =>
    ((contDiff_id.const_smul ε⁻¹).contMDiff.contMDiffAt).comp y
      (((hes i).contMDiffAt ((e i).open_source.mem_nhds hy)).sub contMDiffAt_const)
  let Φ : Fin k → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Y ∞ := fun i =>
    ⟨⟨Q i, Qi i, univ, (e i).source, fun w _ => hQs i w, fun _ _ => mem_univ _,
      fun w _ => hQl i w, hQr i⟩, isOpen_univ, (e i).open_source, (hQsm i).contMDiffOn,
      fun y hy => (hQism i y hy).contMDiffWithinAt⟩
  have hrange : ∀ i, range (Q i) = (e i).source := fun i =>
    Subset.antisymm (range_subset_iff.2 (hQs i)) fun y hy => ⟨_, hQr i y hy⟩
  have hQloc : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Q i) := fun i v =>
    ⟨Φ i, mem_univ v, fun _ _ => rfl⟩
  have hQe : ∀ i, IsOpenEmbedding (Q i) := fun i =>
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hQsm i).continuous
      (LeftInverse.injective (hQl i)) (hQloc i).isLocalHomeomorph.isOpenMap
  have hdisj : Pairwise fun i j => Disjoint (range (Q i)) (range (Q j)) := fun i j hij => by
    show Disjoint (range (Q i)) (range (Q j))
    rw [hrange, hrange]
    exact (hVd (mem_range_self i) (mem_range_self j) (hp.ne hij)).mono (heV i) (heV j)
  have hQ0 : ∀ i, Q i 0 = p i := fun i => by simp [Q, (e i).left_inv (hep i)]
  -- the planes are positively oriented
  let oE := _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  have hoQ : ∀ i v, (Manifold.Orientation.euclidean 2).PreservesAt o (Q i) v := fun i v => by
    refine (heo i _ (hQs i v)).of_comp_left ?_
      (((hes i).contMDiffAt ((e i).open_source.mem_nhds (hQs i v))).mdifferentiableAt (by simp))
      ((hQsm i).contMDiffAt.mdifferentiableAt (by simp))
    rw [show (e i : Y → EuclideanSpace ℝ (Fin 2)) ∘ Q i = fun w => ε • w + e i (p i) from
      funext fun w => by simp [Q, (e i).right_inv (het i ▸ mem_univ _)]]
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos oE ?_
    have hd : HasFDerivAt (fun w => ε • w + e i (p i))
        (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) v :=
      ((hasFDerivAt_id v).const_smul ε).add_const _
    rw [hd.fderiv]
    show 0 < LinearMap.det (ε • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _))
    rw [LinearMap.det_smul, hfin, LinearMap.det_id]
    positivity
  -- the diffeomorphism in the parameters
  let W : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
  let ψ : Fin k → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i v =>
    Qi (σ i) (F₁ (Q i v))
  have hψQ : ∀ i, ∀ v ∈ W, Q (σ i) (ψ i v) = F₁ (Q i v) := fun i v hv =>
    hQr _ _ (hεV i v (mem_ball_zero_iff.1 hv))
  have hψsm : ∀ i, ∀ v ∈ W, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (ψ i) v := fun i v hv =>
    ContMDiffAt.comp (g := Qi (σ i)) (f := fun w => F₁ (Q i w)) v
      (hQism _ _ (hεV i v (mem_ball_zero_iff.1 hv))) (F₁.contMDiff.comp (hQsm i)).contMDiffAt
  have hψdet : ∀ i, ∀ v ∈ W, 0 < (fderiv ℝ (ψ i) v).det := fun i v hv => by
    refine Canon.det_pos_of_preservesAt_euclidean ((hoQ (σ i) (ψ i v)).of_comp_left ?_
      ((hQsm _).contMDiffAt.mdifferentiableAt (by simp))
      ((hψsm i v hv).mdifferentiableAt (by simp)))
    exact ((hF₁ _).comp (hoQ i v) (F₁.mdifferentiable (by simp) _)
      ((hQsm i).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hv) fun w hw => (hψQ i w hw).symm)
  have hψ0 : ∀ i, ψ i 0 = 0 := fun i => by
    show Qi (σ i) (F₁ (Q i 0)) = 0
    rw [hQ0, hσ, ← hQ0, hQl]
  have hψinj : ∀ i, InjOn (ψ i) W := fun i v hv w hw h =>
    LeftInverse.injective (hQl i) (F₁.injective
      (show F₁ (Q i v) = F₁ (Q i w) by rw [← hψQ i v hv, h, hψQ i w hw]))
  -- straighten on balls of radius two, which the scale makes small
  have hball : ∀ i, ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Manifold.IsSupportedFamily univ Θ ∧ ∀ v, ‖v‖ ≤ 1 → Θ 1 v = ψ i v := fun i => by
    obtain ⟨Θ, hΘ, hΘ1⟩ := Manifold.exists_supportedFamily_eqOn_ball
      (isOpen_ball : IsOpen W) (closedBall_subset_ball one_lt_two)
      (fun v hv => (contMDiffAt_iff_contDiffAt.1 (hψsm i v hv)).contDiffWithinAt) (hψinj i)
      (fun v hv => (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _
        (hψdet i v hv).ne').bijective)
      (hψdet i 0 (mem_ball_self (by norm_num)))
    exact ⟨Θ, hΘ, fun v hv => hΘ1.self_of_nhdsSet v (mem_closedBall_zero_iff.2 hv)⟩
  choose Θ hΘ hΘ1 using hball
  -- the push in the planes
  obtain ⟨Ψs, hΨs, hΨse⟩ : ∃ Ψs : Fin k → Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y,
      (∀ j, Manifold.IsPush o (range (Q j)) (Ψs j)) ∧
        ∀ i z, Ψs (σ i) (Q (σ i) z) = Q (σ i) (Θ i 1 z) := by
    choose Ψ hΨ hΨe using fun j => (hΘ (σ.symm j)).exists_isPush (o := o) oE isOpen_univ
      ((hQsm j).contMDiffOn) (fun z _ => hoQ j z) (LeftInverse.injective (hQl j)).injOn
    refine ⟨Ψ, fun j => by simpa [image_univ] using hΨ j, fun i z => ?_⟩
    rw [hΨe (σ i) z (mem_univ z), σ.symm_apply_apply]
  obtain ⟨Ψ, hΨ, hΨon, hΨoff⟩ := Manifold.exists_isPush_pieces hΨs hdisj
  -- its planar pieces as homeomorphisms, shrunk
  let u : Fin k → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := fun j =>
    let h := (hΘ (σ.symm j)).2.2.1
    { toFun := Θ (σ.symm j) 1
      invFun := h.choose 1
      left_inv := fun x => (h.choose_spec.2 1 x).1
      right_inv := fun x => (h.choose_spec.2 1 x).2
      continuous_toFun := (hΘ (σ.symm j)).1.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := h.choose_spec.1.continuous.comp
        (continuous_const.prodMk continuous_id) }
  have hu0 : ∀ j, u j 0 = 0 := fun j =>
    (hΘ1 _ 0 (by simp)).trans (hψ0 _)
  have hR : ∀ j, ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → u j z = z := fun j => by
    obtain ⟨C, hC, -, hid⟩ := (hΘ (σ.symm j)).2.2.2
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
    exact ⟨R + 1, fun z hz => hid 1 z fun hzC => by
      have := mem_closedBall_zero_iff.1 (hR hzC)
      linarith⟩
  choose R hR using hR
  obtain ⟨G, hG, hGi, hG1, hG0, hGoff, hGfix⟩ :=
    Topology.exists_isotopy_implant_shrink hQe hdisj hu0 hR
  have hΨG : ∀ y, Ψ y = G 0 y := fun y => by
    by_cases hy : ∃ j, y ∈ range (Q j)
    · obtain ⟨j, z, rfl⟩ := hy
      rw [hΨon j _ ⟨z, rfl⟩, hG0]
      obtain ⟨i, rfl⟩ := σ.surjective j
      rw [hΨse]
      show _ = Q (σ i) (Θ (σ.symm (σ i)) 1 z)
      rw [σ.symm_apply_apply]
    · rw [hΨoff y fun j hj => hy ⟨j, hj⟩, hGoff 0 y fun j hj => hy ⟨j, hj⟩]
  let F : Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y := F₁.trans Ψ.symm
  have hFy : ∀ y, F y = (G 0).symm (F₁ y) := fun y => by
    show Ψ.symm (F₁ y) = _
    rw [eq_comm, Homeomorph.symm_apply_eq, ← hΨG, Ψ.apply_symm_apply]
  -- the discs of radius two inside the straightened ones
  have hhalf : ∀ i, ∃ Φ' : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Y ∞,
      Φ'.source = univ ∧ (∀ v, Φ' v = Q i ((2 : ℝ)⁻¹ • v)) := fun i =>
    ⟨⟨⟨fun v => Q i ((2 : ℝ)⁻¹ • v), fun y => (2 : ℝ) • Qi i y, univ, (e i).source,
      fun w _ => hQs i _, fun _ _ => mem_univ _, fun w _ => by simp [hQl, smul_smul],
      fun y hy => by simp [smul_smul, hQr i y hy]⟩, isOpen_univ, (e i).open_source,
      ((hQsm i).comp (contMDiff_iff_contDiff.2 (contDiff_id.const_smul _))).contMDiffOn,
      fun y hy => (((contDiff_id.const_smul (2 : ℝ)).contMDiff.contMDiffAt).comp y
        (hQism i y hy)).contMDiffWithinAt⟩, rfl, fun _ => rfl⟩
  choose Φ' hΦs hΦv using hhalf
  refine ⟨Φ', fun i => ⟨hΦs i, by rw [hΦv, smul_zero, hQ0]⟩, fun i j hij => ?_, G, hG, hGi, hG1,
    fun t i => by rw [← hQ0, hGfix], F, ?_, hFy, fun i v hv => ?_⟩
  · refine (hdisj hij).mono ?_ ?_ <;> rintro _ ⟨v, rfl⟩ <;> exact ⟨_, (hΦv _ v).symm⟩
  · intro y
    exact (hΨ.symm.preserves (F₁ y)).comp (hF₁ y) (Ψ.symm.mdifferentiable (by simp) _)
      (F₁.mdifferentiable (by simp) _)
  · rw [hΦv, hΦv]
    show Ψ.symm (F₁ (Q i _)) = _
    have hv1 : ‖(2 : ℝ)⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_ofNat]
      linarith
    rw [← hψQ i _ (mem_ball_zero_iff.2 (hv1.trans_lt one_lt_two)), ← hΘ1 i _ hv1]
    refine Ψ.injective ?_
    show Ψ (Ψ.symm _) = Ψ _
    rw [Ψ.apply_symm_apply, hΨon (σ i) _ ⟨_, rfl⟩, hΨse]

/-- **Normal form of a diffeomorphism of a punctured surface.** It is isotopic to the restriction
of a diffeomorphism of the closed surface which carries discs round the punctures to each other
by the identity of the parameters. -/
theorem IsOfType.exists_discNormal {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) {g k : ℕ}
    (hS : IsOfType S g 0 k) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hφ : o.Preserves o φ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y)
      (_ : IsManifold (𝓡 2) ∞ Y) (oY : Manifold.Orientation (𝓡 2) Y)
      (Φ : Fin k → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Y ∞)
      (F : Y ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y) (σ : Equiv.Perm (Fin k)) (j : S → Y) (f : S ≃ₜ S)
      (H : ℝ → S ≃ₜ S),
      IsOfType Y g 0 0 ∧ (∀ i, (Φ i).source = univ) ∧
      (Pairwise fun i l => Disjoint (range (Φ i)) (range (Φ l))) ∧ IsOpenEmbedding j ∧
      range j = (range fun i => Φ i 0)ᶜ ∧ oY.Preserves oY F ∧
      (∀ i v, ‖v‖ ≤ 2 → F (Φ i v) = Φ (σ i) v) ∧ (∀ s, j (f s) = F (j s)) ∧
      Continuous (fun a : S × ℝ => H a.2 a.1) ∧
      Continuous (fun a : S × ℝ => (H a.2).symm a.1) ∧ (∀ s, H 0 s = φ s) ∧
      ∀ s, H 1 s = f s := by
  classical
  let Sg : ClosedOriented (standard g) g :=
    ⟨standardOrientation g, isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))⟩
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  have : Infinite (standard g) := by
    refine not_finite_iff_infinite.1 fun h => ?_
    obtain ⟨x⟩ : Nonempty (standard g) := inferInstance
    have hd : Dense ((⊥ : Opens (standard g)) : Set (standard g)) :=
      dense_of_cofinite (toFinite _)
    simpa using hd x
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq (standard g) k
  let U : Opens (standard g) := ⟨(P : Set (standard g))ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  have hUc : (U : Set (standard g))ᶜ = P := compl_compl _
  have hU : ((U : Set (standard g))ᶜ).Finite := hUc ▸ P.finite_toSet
  have hcard : ((U : Set (standard g))ᶜ).ncard = k := by rw [hUc, ncard_coe_finset, hP]
  obtain ⟨Φ₀, hΦ₀⟩ := exists_diffeomorph_of_isOfType_punctured o
    (Sg.orientation.restrictOpens U) hS (hcard ▸ Sg.isOfType.of_finite_compl U hU)
  let fU : U ≃ₜ U := (Φ₀.toHomeomorph.symm.trans φ.toHomeomorph).trans Φ₀.toHomeomorph
  obtain ⟨h, hh⟩ := exists_homeomorph_extension hU fU
  have hmem : ∀ y, y ∈ P ↔ y ∉ U := fun y => not_not.symm
  have hinv : ∀ y, y ∉ U → h y ∉ U := fun y hy hhy => by
    have e := hh (fU.symm ⟨h y, hhy⟩)
    rw [fU.apply_symm_apply] at e
    exact hy (h.injective e ▸ (fU.symm ⟨h y, hhy⟩).2)
  -- smooth off the punctures
  have hiU : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → standard g) :=
    Manifold.isLocalDiffeomorph_subtype_val U
  have hfUd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fU :=
    ((Φ₀.symm.trans φ).trans Φ₀).isLocalDiffeomorph
  have hcomp : (h : standard g → standard g) ∘ Subtype.val = Subtype.val ∘ fU := funext hh
  have hd : ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h x := fun x hx => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (hiU ⟨x, hx⟩) ?_
    rw [hcomp]
    exact IsLocalDiffeomorphAt.comp (𝓡 2) (standard g) (hfUd _) (hiU _)
  have ho : ∀ x ∉ P, Sg.orientation.PreservesAt Sg.orientation h x := fun x hx => by
    refine (Sg.orientation.restrictOpens_preserves U ⟨x, hx⟩).of_comp_right ?_
      ((hd x hx).contMDiffAt.mdifferentiableAt (by simp))
      ((hiU ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp))
    rw [hcomp]
    exact (Sg.orientation.restrictOpens_preserves U _).comp
      ((hΦ₀ _).comp ((hφ _).comp (preserves_diffeomorph_symm Φ₀ hΦ₀ _)
        (φ.mdifferentiable (by simp) _) (Φ₀.symm.mdifferentiable (by simp) _))
        (Φ₀.mdifferentiable (by simp) _) ((φ.mdifferentiable (by simp) _).comp _
          (Φ₀.symm.mdifferentiable (by simp) _)))
      ((hiU _).contMDiffAt.mdifferentiableAt (by simp))
      ((hfUd _).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨D, hD1, hDP, -, hDc, hDic, F₁, hF₁, hF₁o⟩ :=
    Canon.exists_smoothing_moves Sg.orientation P h isOpen_univ (subset_univ _) hd ho
  -- straighten the discs
  let p : Fin k → standard g := fun i => (P.equivFinOfCardEq hP).symm i
  have hpP : ∀ i, p i ∈ P := fun i => Subtype.mem _
  have hps : ∀ y ∈ P, ∃ i, p i = y := fun y hy =>
    ⟨P.equivFinOfCardEq hP ⟨y, hy⟩, by simp [p]⟩
  have hpinj : Injective p :=
    Subtype.val_injective.comp (P.equivFinOfCardEq hP).symm.injective
  have hF₁P : ∀ i, ∃ l, p l = F₁ (p i) := fun i => hps _ (by
    rw [hF₁, hDP 0 _ (hpP i), hmem]
    exact hinv _ ((hmem _).1 (hpP i)))
  choose τ hτ using hF₁P
  have hτinj : Injective τ := fun a b e => hpinj (F₁.injective
    (show F₁ (p a) = F₁ (p b) by rw [← hτ, e, hτ]))
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective τ hτinj.bijective_of_finite
  obtain ⟨Φ, hΦ, hΦd, G, hGc, hGic, hG1, hGfix, F, hFo, hF, hFΦ⟩ :=
    exists_isotopy_permuting_discs Sg.orientation hpinj F₁ hF₁o σ fun i => (hτ i).symm
  have hGU : ∀ t y, y ∈ U → G t y ∈ U ∧ (G t).symm y ∈ U := fun t y hy =>
    ⟨fun hP' => by
      obtain ⟨i, hi⟩ := hps _ hP'
      exact ((hmem _).1 (hpP i)) ((G t).injective ((hGfix t i).trans hi) ▸ hy),
    fun hP' => by
      obtain ⟨i, hi⟩ := hps _ hP'
      have := congrArg (G t) hi
      rw [hGfix, (G t).apply_symm_apply] at this
      exact ((hmem _).1 (hpP i)) (this ▸ hy)⟩
  have hGU' : ∀ t y, y ∈ U ↔ (G t).symm y ∈ U := fun t y =>
    ⟨fun hy => (hGU t y hy).2, fun hy => by simpa using (hGU t _ hy).1⟩
  have hDU : ∀ t y, y ∈ U ↔ D t y ∈ U := fun t y => by
    have hfix : ∀ q ∈ P, D t q = q := hDP t
    exact not_congr ⟨fun hy => (hfix y hy).symm ▸ hy, fun hy =>
      (D t).injective (hfix _ hy) ▸ hy⟩
  have hhU : ∀ y, y ∈ U ↔ h y ∈ U := fun y =>
    ⟨fun hy => hh ⟨y, hy⟩ ▸ (fU _).2, fun hy => not_not.1 fun hy' => hinv y hy' hy⟩
  -- the isotopy
  let HY : ℝ → standard g ≃ₜ standard g := fun t =>
    ((D (1 - t)).trans h).trans (G (1 - t)).symm
  have hHU : ∀ t y, y ∈ U ↔ HY t y ∈ U := fun t y =>
    ((hDU _ y).trans (hhU _)).trans (hGU' _ _)
  let HU : ℝ → U ≃ₜ U := fun t => (HY t).subtype (hHU t)
  let H : ℝ → S ≃ₜ S := fun t => (Φ₀.toHomeomorph.trans (HU t)).trans Φ₀.toHomeomorph.symm
  let j : S → standard g := fun s => (Φ₀ s : standard g)
  have hjH : ∀ t s, j (H t s) = HY t (j s) := fun t s => by
    show ((Φ₀ (Φ₀.symm (HU t (Φ₀ s))) : U) : standard g) = _
    rw [Φ₀.apply_symm_apply]
    rfl
  have hjU : ∀ s, j s ∈ U := fun s => (Φ₀ s).2
  have hje : IsOpenEmbedding j :=
    U.2.isOpenEmbedding_subtypeVal.comp Φ₀.toHomeomorph.isOpenEmbedding
  have hrange : range j = (range fun i => Φ i 0)ᶜ := by
    ext y
    simp only [mem_range, mem_compl_iff, (hΦ _).2, not_exists]
    refine ⟨fun ⟨s, hs⟩ i e => (hmem _).1 (hpP i) (e ▸ hs ▸ hjU s), fun hy => ?_⟩
    have hyU : y ∈ U := fun hyP => by
      obtain ⟨i, hi⟩ := hps y hyP
      exact hy i hi
    exact ⟨Φ₀.symm ⟨y, hyU⟩, congrArg Subtype.val (Φ₀.apply_symm_apply ⟨y, hyU⟩)⟩
  have hcU : ∀ {K : ℝ → standard g → standard g},
      ContinuousOn (fun q : ℝ × standard g => K q.1 q.2) (univ ×ˢ (P : Set (standard g))ᶜ) →
      Continuous fun a : U × ℝ => K a.2 a.1 := fun hK =>
    hK.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      fun a => ⟨mem_univ _, a.1.2⟩
  have hsub : Continuous fun a : S × ℝ => ((Φ₀ a.1 : U), 1 - a.2) :=
    (Φ₀.continuous.comp continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hH : Continuous fun a : S × ℝ => j (H a.2 a.1) := by
    simp only [hjH]
    exact hGic.comp ((continuous_const.sub continuous_snd).prodMk
      (h.continuous.comp ((hcU (K := fun t => D t) hDc).comp hsub)))
  have hHi : Continuous fun a : S × ℝ => j ((H a.2).symm a.1) := by
    have e : ∀ t s, j ((H t).symm s) = (HY t).symm (j s) := fun t s => by
      rw [eq_comm, Homeomorph.symm_apply_eq, ← hjH, Homeomorph.apply_symm_apply]
    simp only [e]
    have h1 : Continuous fun a : S × ℝ => h.symm (G (1 - a.2) (j a.1)) :=
      h.symm.continuous.comp (hGc.comp ((continuous_const.sub continuous_snd).prodMk
        (hje.continuous.comp continuous_fst)))
    exact hDic.comp_continuous ((continuous_const.sub continuous_snd).prodMk h1) fun a =>
      ⟨mem_univ _, fun hP' => (hmem _).1 hP' ((hhU _).2 (by
        simpa using (hGU (1 - a.2) _ (hjU a.1)).1))⟩
  refine ⟨standard g, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Sg.orientation, Φ, F, σ, j, H 1, H, Sg.isOfType, fun i => (hΦ i).1, hΦd, hje,
    hrange, hFo, hFΦ, fun s => ?_, hje.isInducing.continuous_iff.2 hH,
    hje.isInducing.continuous_iff.2 hHi, fun s => hje.injective ?_, fun _ => rfl⟩
  · rw [hjH, hF, hF₁]
    show (G (1 - 1)).symm (h (D (1 - 1) (j s))) = _
    rw [sub_self]
  · rw [hjH]
    show (G (1 - 0)).symm (h (D (1 - 0) (j s))) = _
    rw [sub_zero, hD1, hh (Φ₀ s), Homeomorph.symm_apply_eq, hG1]
    show ((Φ₀ (φ (Φ₀.symm (Φ₀ s))) : U) : standard g) = _
    rw [Φ₀.symm_apply_apply]

end Surface
