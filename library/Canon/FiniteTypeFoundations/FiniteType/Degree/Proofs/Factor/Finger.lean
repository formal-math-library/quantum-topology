/-
A finger from one chart to another off a closed set.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.Positive
import Canon.Lemmas.FiniteTypeFoundations.Topology.FactorOrientation
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A finger off a closed set

In the interior of a cobordism two positive charts meet a closed set in opposite half spaces and
the complement of the set is connected.  A thin square column then runs in the complement from
the face of the one to a face parallel to that of the other: the germs of the charts are carried
into one another by a homeomorphism of compact support, found in a smooth neighbourhood of a path
between them, and a small shift in general position keeps the two ends apart.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_finger`: the column.
-/

open Set Function Filter Topology Metric Module TopologicalSpace TopManifold
open FiniteTypeFoundations.LocalDegree
open Canon (IsIsotopicToIdIn exists_modelSpace_embedding_subset exists_isIsotopicToIdIn_apply_eq
  isIsotopicToIdIn_extendById_of_supported extendById extendById_apply IsSupportedDiffeotopic
  LocalDiffeotopy.exists_isSupportedDiffeotopic_germ LocalDiffeotopy.mem_extendableMaps_of_det_pos)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- A homeomorphism of an open piece which is the identity off a compact set extends by the
identity. -/
theorem exists_homeomorph_extend_fixed {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    [T2Space M] {j : W → M} (hj : IsOpenEmbedding j) (φ : W ≃ₜ W) {A : Set W} (hA : IsCompact A)
    (hφ : ∀ x ∉ A, φ x = x) :
    ∃ G : M ≃ₜ M, (∀ x, G (j x) = j (φ x)) ∧ ∀ y ∉ j '' A, G y = y := by
  have hψ : ∀ x ∉ A, φ.symm x = x := fun x hx => φ.symm_apply_eq.2 (hφ x hx).symm
  let F : (W → W) → M → M := fun f => extend j (j ∘ f) id
  have hF : ∀ f x, F f (j x) = j (f x) := fun f x => hj.injective.extend_apply _ _ x
  have hout : ∀ (f : W → W), (∀ x ∉ A, f x = x) → ∀ y ∉ j '' A, F f y = y := fun f hf y hy => by
    by_cases h : y ∈ range j
    · obtain ⟨x, rfl⟩ := h
      rw [hF, hf x fun hx => hy ⟨x, hx, rfl⟩]
    · exact extend_apply' _ _ _ h
  have hcont : ∀ (f : W → W), Continuous f → (∀ x ∉ A, f x = x) → Continuous (F f) := by
    intro f hf hfA
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases h : y ∈ range j
    · obtain ⟨x, rfl⟩ := h
      rw [ContinuousAt, hF, ← hj.map_nhds_eq, tendsto_map'_iff,
        show F f ∘ j = j ∘ f from funext (hF f)]
      exact (hj.continuous.comp hf).continuousAt
    · have hy : (j '' A)ᶜ ∈ 𝓝 y := (hA.image hj.continuous).isClosed.isOpen_compl.mem_nhds
        fun hy => h (image_subset_range _ _ hy)
      exact continuousAt_id.congr (Filter.eventuallyEq_of_mem hy fun z hz => (hout f hfA z hz).symm)
  have hinv : ∀ f g : W → W, (∀ x, g (f x) = x) → ∀ y, F g (F f y) = y := fun f g h y => by
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      rw [hF, hF, h]
    · rw [show F f y = y from extend_apply' _ _ _ hy]
      exact extend_apply' _ _ _ hy
  exact ⟨⟨⟨F φ, F φ.symm, hinv _ _ φ.symm_apply_apply, hinv _ _ φ.apply_symm_apply⟩,
    hcont φ φ.continuous hφ, hcont φ.symm φ.symm.continuous hψ⟩, hF φ, hout φ hφ⟩

/-- The derivative of a local diffeomorphism of three-space has nonzero determinant. -/
theorem det_fderiv_ne_zero {T : Space → Space} {x : Space}
    (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T x) :
    LinearMap.det (fderiv ℝ T x).toLinearMap ≠ 0 := by
  have hT : DifferentiableAt ℝ T x :=
    mdifferentiableAt_iff_differentiableAt.1 (h.contMDiffAt.mdifferentiableAt (by simp))
  have hI : DifferentiableAt ℝ h.localInverse (T x) :=
    mdifferentiableAt_iff_differentiableAt.1 (h.localInverse_mdifferentiableAt (by simp))
  have e := (hI.hasFDerivAt.comp x hT.hasFDerivAt).congr_of_eventuallyEq
    (h.localInverse_eventuallyEq_left.symm)
  have e' := e.unique (hasFDerivAt_id x)
  intro h0
  have := congrArg (fun L : Space →L[ℝ] Space => LinearMap.det L.toLinearMap) e'
  simp [LinearMap.det_comp, h0] at this

/-- **Two germs which carry the standard classes to one family** at a point of a smooth piece are
carried into one another inside each neighbourhood of it. -/
theorem exists_isIsotopicToIdIn_germ_of_carries {W M : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace Space W] [IsManifold (𝓡 3) ∞ W] [TopologicalSpace M] {j : W → M}
    {ν : ClassFamily 3 M} {B B' : Space → W} {U : Set W}
    (hB : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B 0) (hB' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B' 0)
    (h0 : B 0 = B' 0) (hU : IsOpen U) (hxU : B 0 ∈ U) (hν : ν (j (B 0)) ≠ -ν (j (B 0)))
    (hBc : Carries spaceClass ν (j ∘ B) 0) (hB'c : Carries spaceClass ν (j ∘ B') 0) :
    ∃ g, IsIsotopicToIdIn (𝓡 3) U g ∧ g ∘ B =ᶠ[𝓝 0] B' := by
  obtain ⟨e, he, hemb, heU, he0⟩ := exists_modelSpace_embedding_subset (E := Space) hU hxU
  set b := hB.localInverse with hb
  have hb0 : b (B 0) = 0 := hB.localInverse_left_inv hB.localInverse_mem_target
  -- the transition between the germs keeps the orientation
  set F : Space → Space := b ∘ B' with hFdef
  have hFl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F 0 :=
    hB'.comp _ _ (by rw [← h0]; exact hB.localInverse_isLocalDiffeomorphAt)
  have hF0 : F 0 = 0 := by rw [hFdef, comp_apply, ← h0, hb0]
  obtain ⟨Φ, hΦ0, hΦ⟩ := id hFl
  have hBF : B ∘ F =ᶠ[𝓝 0] B' := by
    have : ∀ᶠ y in 𝓝 (B' 0), B (b y) = y := h0 ▸ hB.localInverse_eventuallyEq_right
    exact hB'.contMDiffAt.continuousAt.tendsto.eventually this
  have hFo : IsOrientationPreservingAt F 0 := by
    refine isOrientationPreservingAt_of_carries_comp (ν := ν) (k := j ∘ B) (k' := j ∘ B')
      Φ.open_source (Φ.contMDiffOn_toFun.continuousOn.congr hΦ)
      ((Φ.toPartialEquiv.injOn).congr fun v hv => (hΦ hv).symm) hΦ0
      (by rw [comp_apply, ← h0]; exact hν) (by rw [hF0]; exact hBc) hB'c ?_
    exact hBF.mono fun v hv => congrArg j hv
  have hFd : DifferentiableAt ℝ F 0 :=
    mdifferentiableAt_iff_differentiableAt.1 (hFl.contMDiffAt.mdifferentiableAt (by simp))
  have hdetF : 0 < LinearMap.det (fderiv ℝ F 0).toLinearMap :=
    lt_of_le_of_ne (not_lt.1 fun hn =>
      not_isOrientationPreservingAt_of_hasFDerivAt hFd.hasFDerivAt hn hFo)
      (det_fderiv_ne_zero hFl).symm
  -- both germs read in the small copy
  set a := (he 0).localInverse with ha
  have ha' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a (e 0) :=
    (he 0).localInverse_isLocalDiffeomorphAt
  have ha0 : a (e 0) = 0 := (he 0).localInverse_left_inv (he 0).localInverse_mem_target
  have hT : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (a ∘ B) 0 := hB.comp _ _ (by rw [← he0]; exact ha')
  set H : Space → Space := fun v => a (B' (b (e v))) with hHdef
  have hbe : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (b ∘ e) 0 :=
    (he 0).comp _ _ (by rw [he0]; exact hB.localInverse_isLocalDiffeomorphAt)
  have hHl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H 0 := by
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (B' ∘ (b ∘ e)) 0 :=
      hbe.comp _ _ (by rw [comp_apply, he0, hb0]; exact hB')
    exact h1.comp _ _ (by rw [comp_apply, comp_apply, he0, hb0, ← h0, ← he0]; exact ha')
  have hH0 : H 0 = 0 := by rw [hHdef]; simp only; rw [he0, hb0, ← h0, ← he0, ha0]
  have hT0 : (a ∘ B) 0 = 0 := by rw [comp_apply, ← he0, ha0]
  have hea : ∀ᶠ y in 𝓝 (B 0), e (a y) = y := he0 ▸ (he 0).localInverse_eventuallyEq_right
  have hTF : H ∘ (a ∘ B) =ᶠ[𝓝 0] (a ∘ B) ∘ F := by
    filter_upwards [hB.contMDiffAt.continuousAt.tendsto.eventually hea,
      hB.localInverse_eventuallyEq_left, hBF] with v h1 h2 h3
    simp only [comp_apply, hHdef] at h2 h3 ⊢
    rw [h1, h2, id, h3]
  have hdet : 0 < LinearMap.det (fderiv ℝ H 0).toLinearMap := by
    have d : ∀ {K : Space → Space}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ K 0 →
        DifferentiableAt ℝ K 0 := fun h =>
      mdifferentiableAt_iff_differentiableAt.1 (h.contMDiffAt.mdifferentiableAt (by simp))
    have dT : HasFDerivAt (a ∘ B) (fderiv ℝ (a ∘ B) 0) (F 0) := hF0.symm ▸ (d hT).hasFDerivAt
    have dH : HasFDerivAt H (fderiv ℝ H 0) ((a ∘ B) 0) := hT0.symm ▸ (d hHl).hasFDerivAt
    have e' := ((dH.comp 0 (d hT).hasFDerivAt).congr_of_eventuallyEq hTF.symm).unique
      (dT.comp 0 hFd.hasFDerivAt)
    have := congrArg (fun L : Space →L[ℝ] Space => LinearMap.det L.toLinearMap) e'
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at this
    rw [mul_comm] at this
    rw [mul_left_cancel₀ (det_fderiv_ne_zero hT) this]
    exact hdetF
  -- the supported diffeotopy
  obtain ⟨Ψ, hΨ0, hΨ⟩ := id hHl
  obtain ⟨δ, ⟨G, hG, hGH⟩, hδ : 0 < δ⟩ := ((LocalDiffeotopy.exists_isSupportedDiffeotopic_germ
    Ψ.open_source hΨ0 (contMDiffOn_iff_contDiffOn.1 (Ψ.contMDiffOn_toFun.congr hΨ)) hH0 hdet
    one_pos).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL, hLe⟩ : ∃ L, IsSupportedDiffeotopic L ∧
      ∀ x ∈ closedBall (0 : Space) δ, L x = δ⁻¹ • x := by
    obtain ⟨L, hL, hLe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
      (A := δ⁻¹ • ContinuousLinearMap.id ℝ Space) (by
        rw [show (δ⁻¹ • ContinuousLinearMap.id ℝ Space).toLinearMap = δ⁻¹ • LinearMap.id from rfl,
          LinearMap.det_smul, LinearMap.det_id, mul_one]
        exact pow_pos (inv_pos.2 hδ) _) δ
    exact ⟨L, hL, fun x hx => by simpa using hLe x hx⟩
  refine ⟨_, isIsotopicToIdIn_extendById_of_supported he hemb.injective heU (hG.comp hL), ?_⟩
  have hTt : Tendsto (a ∘ B) (𝓝 0) (𝓝 0) := by
    have := hT.contMDiffAt.continuousAt.tendsto
    rwa [hT0] at this
  have hB't : Tendsto B' (𝓝 0) (𝓝 (B 0)) := h0 ▸ hB'.contMDiffAt.continuousAt.tendsto
  filter_upwards [hTt.eventually (closedBall_mem_nhds (0 : Space) hδ),
    hB.contMDiffAt.continuousAt.tendsto.eventually hea, hB.localInverse_eventuallyEq_left,
    hB't.eventually hea] with v h1 h2 h3 h4
  simp only [comp_apply, id] at h1 h2 h3 ⊢
  conv_lhs => rw [← h2]
  rw [extendById_apply hemb.injective, comp_apply, hLe _ h1, hGH _ (mem_closedBall_zero_iff.2 (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ, mul_one]
    exact mem_closedBall_zero_iff.1 h1)), smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  simp only [hHdef]
  rw [h2]
  simp only [hb] at *
  rw [h3, h4]

/-- The shift by a vector as a diffeomorphism. -/
theorem isLocalDiffeomorph_add_right (c : Space) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun v : Space => v + c :=
  (⟨Equiv.addRight c, (contDiff_id.add contDiff_const).contMDiff,
    (contDiff_id.add contDiff_const).contMDiff⟩ : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space).isLocalDiffeomorph

/-- A map of an open set of three-space into a smooth piece, recentred and with junk values. -/
theorem exists_isLocalDiffeomorphAt_recentred {W M : Type} [TopologicalSpace W]
    [ChartedSpace Space W] {ι : W → M} {P : Opens Space} {V : Opens P} {g : V → W}
    (hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g) {k : Space → M} (hk : ∀ x : V, ι (g x) = k x)
    (c : Space) {v : Space} (hv : ∃ x : V, ((x : P) : Space) = v + c) :
    ∃ B : Space → W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B v ∧
      ι ∘ B =ᶠ[𝓝 v] fun y => k (y + c) := by
  obtain ⟨x, hx⟩ := hv
  have hval : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z : V => ((z : P) : Space)) x :=
    (V.isLocalDiffeomorph_val x).comp _ _ (P.isLocalDiffeomorph_val _)
  refine ⟨g ∘ hval.localInverse ∘ fun y => y + c, ?_, ?_⟩
  · have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hval.localInverse ∘ fun y => y + c) v :=
      (isLocalDiffeomorph_add_right c v).comp _ _ (hx ▸ hval.localInverse_isLocalDiffeomorphAt)
    exact h1.comp _ _ (hg _)
  · have ht : Tendsto (fun y => y + c) (𝓝 v) (𝓝 ((x : P) : Space)) :=
      hx ▸ (continuous_id.add continuous_const).tendsto v
    filter_upwards [ht.eventually hval.localInverse_eventuallyEq_right] with y hy
    simp only [comp_apply, id] at hy ⊢
    rw [hk, hy]

/-- **General position**: near zero there is a shift which a locally smooth family of points of
the plane misses. -/
theorem exists_shift_notMem {s : Set ℝ} {c : ℝ → ℝ × ℝ}
    (hc : ∀ t ∈ s, ∃ f : ℝ → ℝ × ℝ, ContDiffAt ℝ 1 f t ∧ f =ᶠ[𝓝[s] t] c) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ ball (0 : ℝ × ℝ) r, w ∉ c '' s := by
  have hdim : dimH (c '' s) < finrank ℝ (ℝ × ℝ) := by
    refine lt_of_le_of_lt ((dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
      ((dimH_mono (subset_univ s)).trans_eq Real.dimH_univ)) (by simp)
    obtain ⟨f, hf, he⟩ := hc t ht
    obtain ⟨K, u, hu, hL⟩ := hf.exists_lipschitzOnWith
    refine ⟨K, u ∩ {y | f y = c y}, inter_mem (mem_nhdsWithin_of_mem_nhds hu) he, ?_⟩
    intro x hx y hy
    rw [← hx.2, ← hy.2]
    exact hL hx.1 hy.1
  obtain ⟨w, hw, hwr⟩ := mem_closure_iff_nhds.1
    ((dense_compl_of_dimH_lt_finrank hdim) 0) _ (ball_mem_nhds 0 hr)
  exact ⟨w, hw, hwr⟩


namespace Cobordism

variable {g f : ℕ}

/-- **The germ of one chart is carried to the other off the set**, and the carried axis misses a
shifted segment of the other chart. -/
theorem exists_homeomorph_germ (M : Cobordism g f) {Z : Set M.carrier}
    {ψ β : Space → M.carrier} (hZ : IsClosed Z)
    (hconn : IsPreconnected (manifoldInterior 3 M.carrier \ Z))
    (hψ : IsOpenEmbedding ψ) (hψi : ∀ q, ψ q ∈ manifoldInterior 3 M.carrier)
    (hψc : Carries spaceClass (localClass M.orientation) ψ 0)
    (hψZ : ∀ q, ψ q ∈ Z ↔ 0 ≤ q 2)
    (hβ : IsOpenEmbedding β) (hβi : ∀ q, β q ∈ manifoldInterior 3 M.carrier)
    (hβc : Carries spaceClass (localClass M.orientation) β 0)
    (hβZ : ∀ q, β q ∈ Z ↔ q 2 ≤ 0) (hd : Disjoint (range ψ) (range β)) :
    ∃ (G : M.carrier ≃ₜ M.carrier) (R : ℝ) (w : Space),
      (∀ x ∉ manifoldInterior 3 M.carrier \ Z, G x = x) ∧
      0 < R ∧ w 2 = 0 ∧ ‖w‖ < R / 4 ∧
      (∀ v : Space, ‖v‖ < R → G (β (v + vertical)) = ψ (v - vertical)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 0, G (β (s • vertical)) ≠ ψ (w + z • vertical) := by
  classical
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  set I := manifoldInterior 3 M.carrier with hIdef
  have hI : IsOpen I := isOpen_manifoldInterior hM
  have hO : IsOpen (I \ Z) := hI.sdiff hZ
  have hbO : β vertical ∈ I \ Z := ⟨hβi _, fun h => by
    have := (hβZ _).1 h
    simp [vertical] at this
    linarith⟩
  have haO : ψ (-vertical) ∈ I \ Z :=
    ⟨hψi _, fun h => by have := (hψZ _).1 h; simp [vertical] at this; linarith⟩
  -- the interior is charted, so the two points are joined by a path
  have hch : ∀ p : I, ∃ φ : OpenPartialHomeomorph I Space, p ∈ φ.source := fun p => by
    have : Nonempty I := ⟨p⟩
    rcases hM.exists_chart (p : M.carrier) with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
    · exact ⟨(hI.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Φ, by simpa using hΦ⟩
    · exact absurd ⟨Φ, hΦ, h0⟩ p.2
  choose φI hφI using hch
  let csI : ChartedSpace Space I :=
    { atlas := range φI
      chartAt := φI
      mem_chart_source := hφI
      chart_mem_atlas := mem_range_self }
  have : LocallyPathConnectedSpace I := ChartedSpace.locallyPathConnectedSpace Space I
  let O' : Set I := Subtype.val ⁻¹' (I \ Z)
  have hO' : IsPreconnected O' := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rwa [image_preimage_eq_of_subset fun x hx => ⟨⟨x, hx.1⟩, rfl⟩]
  obtain ⟨γ, hγ⟩ := ((hO.preimage continuous_subtype_val).isConnected_iff_isPathConnected.1
    ⟨⟨⟨β vertical, fun {_} => hβi _⟩, hbO⟩, hO'⟩).joinedIn ⟨β vertical, fun {_} => hβi _⟩ hbO
      ⟨ψ (-vertical), fun {_} => hψi _⟩ haO
  -- a smooth neighbourhood of the path and of the two axes
  let P : Opens Space := ⟨{q | q 2 ≠ 0}, isOpen_ne_fun (continuous_coord 2) continuous_const⟩
  let k : Space → M.carrier := fun q =>
    if 0 < q 2 then β (q - (2 : ℝ) • vertical) else ψ (q + (2 : ℝ) • vertical)
  let jP : P → I := fun q => ⟨k q, by simp only [k]; split_ifs <;> [exact hβi _; exact hψi _]⟩
  have hjP : IsOpenEmbedding jP := by
    refine IsOpenEmbedding.of_comp _ hI.isOpenEmbedding_subtypeVal ?_
    have hloc : ∀ q : P, ∃ (f : Space → M.carrier), IsOpenEmbedding f ∧
        ∀ᶠ y : P in 𝓝 q, k y = f y := fun q => by
      rcases lt_or_gt_of_ne q.2 with h | h
      · refine ⟨_, hψ.comp (Homeomorph.addRight ((2 : ℝ) • vertical)).isOpenEmbedding, ?_⟩
        filter_upwards [((continuous_coord 2).comp continuous_subtype_val).continuousAt.eventually
          (gt_mem_nhds h)] with y hy
        exact if_neg (not_lt.2 (le_of_lt hy))
      · refine ⟨_, hβ.comp (Homeomorph.subRight ((2 : ℝ) • vertical)).isOpenEmbedding, ?_⟩
        filter_upwards [((continuous_coord 2).comp continuous_subtype_val).continuousAt.eventually
          (lt_mem_nhds h)] with y hy
        exact if_pos hy
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun q => ?_)
      (fun a b h => ?_) (IsOpenMap.of_nhds_le fun q => ?_)
    · obtain ⟨f, hf, he⟩ := hloc q
      exact ((hf.continuous.comp continuous_subtype_val).continuousAt).congr (EventuallyEq.symm he)
    · simp only [comp_apply, jP, k] at h
      split_ifs at h with ha hb hb
      · exact Subtype.ext (sub_left_injective (hβ.injective h))
      · exact (disjoint_left.1 hd ⟨_, h.symm⟩ ⟨_, rfl⟩).elim
      · exact (disjoint_left.1 hd ⟨_, h⟩ ⟨_, rfl⟩).elim
      · exact Subtype.ext (add_left_injective _ (hψ.injective h))
    · obtain ⟨f, hf, he⟩ := hloc q
      show 𝓝 (k q) ≤ Filter.map (fun y : P => k y) (𝓝 q)
      rw [show k q = f q from he.self_of_nhds,
        Filter.map_congr (m₂ := f ∘ Subtype.val) he, ← Filter.map_map,
        P.isOpenEmbedding'.map_nhds_eq, hf.map_nhds_eq]
  let seg : Set Space := (fun z : ℝ => z • vertical) '' (Icc 2 3 ∪ Icc (-3) (-2))
  have hK : IsCompact (Subtype.val ⁻¹' seg : Set P) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact (isCompact_Icc.union isCompact_Icc).image (by fun_prop)
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨z • vertical, ?_⟩, rfl⟩
      show (z • vertical : Space) 2 ≠ 0
      rcases hz with hz | hz <;> simp [vertical] <;> linarith [hz.1, hz.2]
  obtain ⟨W, csW, hmfd, hCW, V, gV, hKV, hgV, hgl⟩ := Canon.Smoothing.exists_smoothNeighbourhood
    Canon.Smoothing.handleStraightens hjP hK (isCompact_range γ.continuous) fun x _ => ⟨φI x, hφI x⟩
  let ι : W → M.carrier := fun x => ((x : I) : M.carrier)
  have hι : IsOpenEmbedding ι :=
    hI.isOpenEmbedding_subtypeVal.comp W.2.isOpenEmbedding_subtypeVal
  have hk : ∀ x : V, ι (gV x) = k ((x : P) : Space) := fun x => congrArg Subtype.val (hgV x)
  have hmemV : ∀ z ∈ Icc (2 : ℝ) 3 ∪ Icc (-3) (-2), ∃ x : V, ((x : P) : Space) = z • vertical := by
    intro z hz
    have hzP : (z • vertical : Space) ∈ P := by
      show (z • vertical : Space) 2 ≠ 0
      rcases hz with hz | hz <;> simp [vertical] <;> linarith [hz.1, hz.2]
    exact ⟨⟨⟨_, hzP⟩, hKV (show _ ∈ seg from ⟨z, hz, rfl⟩)⟩, rfl⟩
  -- the two charts in the neighbourhood
  have hBβ : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ c : Space, ∃ B : Space → W,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B (t • vertical - c) ∧
      ι ∘ B =ᶠ[𝓝 (t • vertical - c)] fun y => β (y + c) := fun {t} ht c => by
    obtain ⟨B, hB, he⟩ := exists_isLocalDiffeomorphAt_recentred hgl hk ((2 : ℝ) • vertical + c)
      (v := t • vertical - c) (by
        obtain ⟨x, hx⟩ := hmemV (t + 2) (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        exact ⟨x, hx.trans (by module)⟩)
    refine ⟨B, hB, he.trans ?_⟩
    have hpos : ∀ᶠ y in 𝓝 (t • vertical - c), 0 < (y + ((2 : ℝ) • vertical + c)) 2 :=
      ((continuous_coord 2).comp (continuous_id.add continuous_const)).continuousAt.eventually
        (lt_mem_nhds (by simp [vertical]; linarith [ht.1]))
    filter_upwards [hpos] with y hy
    simp only [k, if_pos hy]
    congr 1
    module
  have hBψ : ∀ {v : Space}, (∃ x : V, ((x : P) : Space) = v - (2 : ℝ) • vertical) → v 2 < 2 →
      ∀ c : Space, ∃ B : Space → W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ B (v - c) ∧
      ι ∘ B =ᶠ[𝓝 (v - c)] fun y => ψ (y + c) := fun {v} hv hv2 c => by
    obtain ⟨B, hB, he⟩ := exists_isLocalDiffeomorphAt_recentred hgl hk (c - (2 : ℝ) • vertical)
      (v := v - c) (by obtain ⟨x, hx⟩ := hv; exact ⟨x, hx.trans (by module)⟩)
    refine ⟨B, hB, he.trans ?_⟩
    have hneg : ∀ᶠ y in 𝓝 (v - c), (y + (c - (2 : ℝ) • vertical)) 2 < 0 :=
      ((continuous_coord 2).comp (continuous_id.add continuous_const)).continuousAt.eventually
        (gt_mem_nhds (by simp [vertical]; linarith))
    filter_upwards [hneg] with y hy
    simp only [k, if_neg (not_lt.2 hy.le)]
    congr 1
    module
  obtain ⟨B, hB, hBe⟩ := hBβ (t := 1) ⟨zero_le_one, le_rfl⟩ vertical
  rw [one_smul, sub_self] at hB hBe
  obtain ⟨B', hB', hB'e⟩ := hBψ (v := -vertical) (by
      obtain ⟨x, hx⟩ := hmemV (-3) (Or.inr ⟨le_rfl, by norm_num⟩)
      exact ⟨x, hx.trans (by module)⟩) (by simp [vertical]; norm_num) (-vertical)
  rw [sub_self] at hB' hB'e
  -- the mover of the point and of the germ
  have : LocallyConnectedSpace W := ChartedSpace.locallyConnectedSpace Space W
  let UW : Set W := ι ⁻¹' (I \ Z)
  have hUW : IsOpen UW := hO.preimage hι.continuous
  have hb0 : ι (B 0) = β vertical := by simpa using hBe.self_of_nhds
  have ha0 : ι (B' 0) = ψ (-vertical) := by simpa using hB'e.self_of_nhds
  let U₁ : Set W := connectedComponentIn UW (B 0)
  have hU₁ : IsOpen U₁ := hUW.connectedComponentIn
  have hbU : B 0 ∈ UW := show ι (B 0) ∈ I \ Z from hb0 ▸ hbO
  have haU₁ : B' 0 ∈ U₁ := by
    let C : Set W := Subtype.val ⁻¹' range γ
    have hC : IsPreconnected C := by
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      have e : (Subtype.val '' C : Set I) = range γ :=
        image_preimage_eq_of_subset fun x hx => ⟨⟨x, hCW hx⟩, rfl⟩
      exact e.symm ▸ isPreconnected_range γ.continuous
    refine hC.subset_connectedComponentIn ?_ (fun x ⟨s, hs⟩ => ?_) ?_
    · exact ⟨0, γ.source.trans (Subtype.ext hb0.symm)⟩
    · show ι x ∈ I \ Z
      rw [show ι x = ((γ s : I) : M.carrier) from congrArg Subtype.val hs.symm]
      exact hγ s
    · exact ⟨1, γ.target.trans (Subtype.ext ha0.symm)⟩
  obtain ⟨g₁, hg₁, hg₁b⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) hU₁
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hbU) haU₁
  obtain ⟨φ₁, hφ₁⟩ := hg₁.exists_diffeomorph
  have hB₁ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g₁ ∘ B) 0 := by
    have := hB.comp _ _ (φ₁.isLocalDiffeomorph (B 0))
    rwa [hφ₁] at this
  -- it keeps the orientation, as it fixes a point of the connected complement
  set ν := localClass M.orientation
  have hνI : IsFamilyOn ν I := isFamilyOn_localClass M.orientation hM
  obtain ⟨Φ₁, -, -, -, hΦ₁, A₁, hA₁, hA₁U, hA₁f⟩ := id hg₁
  obtain ⟨G₁, hG₁, hG₁f⟩ := exists_homeomorph_extend_fixed hι φ₁.toHomeomorph hA₁ fun x hx => by
    show φ₁ x = x
    rw [congrFun hφ₁ x, ← hΦ₁, hA₁f 1 x hx]
  have hA₁O : ι '' A₁ ⊆ I \ Z := by
    rintro _ ⟨x, hx, rfl⟩
    exact connectedComponentIn_subset UW _ (hA₁U hx)
  have hG₁O : ∀ x ∉ I \ Z, G₁ x = x := fun x hx => hG₁f x fun h => hx (hA₁O h)
  have hG₁m : MapsTo G₁ (I \ Z) (I \ Z) := fun x hx => by_contra fun h =>
    h (by rwa [G₁.injective (hG₁O _ h)])
  obtain ⟨p, hpO, hp⟩ : ∃ p ∈ I \ Z, p ∉ ι '' A₁ := by
    by_contra h
    push Not at h
    have hcl : β 0 ∈ closure (I \ Z) := by
      have h1 : Tendsto (fun z : ℝ => β (z • vertical)) (𝓝[>] 0) (𝓝 (β 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((hβ.continuous.comp (by fun_prop : Continuous fun z : ℝ => z • vertical)).tendsto' 0 _
            (by simp))
      refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun z hz => ?_)
      exact ⟨hβi _, fun h => by
        have := (hβZ _).1 h
        simp [vertical] at this
        linarith [mem_Ioi.1 hz]⟩
    rw [subset_antisymm (fun x hx => h x hx) hA₁O,
      (hA₁.image hι.continuous).isClosed.closure_eq] at hcl
    exact (hA₁O hcl).2 ((hβZ 0).2 (by simp))
  have hG₁c : Carries ν ν G₁ (β vertical) := by
    refine carries_of_carries (hνI.mono hO sdiff_subset) hνI hconn
      (G₁.isOpenEmbedding.comp hO.isOpenEmbedding_subtypeVal) (fun x hx => (hG₁m hx).1) hpO
      ((Carries.self ν p).congr ?_) hbO
    filter_upwards [((hA₁.image hι.continuous).isClosed.isOpen_compl.mem_nhds hp)] with x hx
    exact (hG₁f x hx).symm
  have hcar : ∀ {e : Space → M.carrier}, IsOpenEmbedding e →
      (∀ q, e q ∈ I) → Carries spaceClass ν e 0 →
        ∀ c, Carries spaceClass ν (fun y => e (y + c)) 0 :=
    fun {e} he hei hec c => by
      have h := carries_of_carries isFamilyOn_spaceClass hνI isPreconnected_univ
        (he.comp isOpen_univ.isOpenEmbedding_subtypeVal) (fun q _ => hei q) (mem_univ 0) hec
        (mem_univ c)
      exact (carries_spaceClass_translation c 0).comp (by simpa using h)
  have hB₁c : Carries spaceClass ν (ι ∘ (g₁ ∘ B)) 0 := by
    refine ((hcar hβ hβi hβc vertical).comp (by simpa using hG₁c)).congr ?_
    filter_upwards [hBe] with y hy
    simp only [comp_apply] at hy ⊢
    rw [← hy, hG₁]
    exact congrArg ι (congrFun hφ₁ _)
  obtain ⟨g₂, hg₂, hgerm⟩ := exists_isIsotopicToIdIn_germ_of_carries (j := ι) (ν := ν) hB₁ hB'
    hg₁b hU₁ (by rw [comp_apply, hg₁b]; exact haU₁)
    (hνI.ne_neg (show ι _ ∈ I from (_ : I).2)) hB₁c
    ((hcar hψ hψi hψc (-vertical)).congr hB'e.symm)
  obtain ⟨φ, hφ⟩ := (hg₂.comp hg₁).exists_diffeomorph
  obtain ⟨Φ', -, -, -, hΦ', A, hA, hAU, hAf⟩ := id (hg₂.comp hg₁)
  obtain ⟨G, hG, hGf⟩ := exists_homeomorph_extend_fixed hι φ.toHomeomorph hA fun x hx => by
    show φ x = x
    rw [congrFun hφ x, ← hΦ', hAf 1 x hx]
  have hGO : ∀ x ∉ I \ Z, G x = x := fun x hx => hGf x (by
    rintro ⟨y, hy, rfl⟩
    exact hx (connectedComponentIn_subset UW _ (hAU hy)))
  obtain ⟨R, hR, hgermR⟩ : ∃ R > 0, ∀ v : Space, ‖v‖ < R →
      G (β (v + vertical)) = ψ (v - vertical) := by
    have : ∀ᶠ v in 𝓝 (0 : Space), G (β (v + vertical)) = ψ (v - vertical) := by
      filter_upwards [hgerm, hBe, hB'e] with v h1 h2 h3
      simp only [comp_apply] at h1 h2 h3
      rw [← h2, hG, sub_eq_add_neg, ← h3]
      exact congrArg ι ((congrFun hφ _).trans h1)
    obtain ⟨R, hR, hRv⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨R, hR, fun v hv => hRv (by simpa using hv)⟩
  -- a tube round the segment of the second chart lies in the smooth piece
  let VP : Set Space := (fun x : V => ((x : P) : Space) + (2 : ℝ) • vertical) '' univ
  have hVP : IsOpen VP := by
    simp only [VP, image_univ]
    exact ((Homeomorph.addRight ((2 : ℝ) • vertical)).isOpenEmbedding.comp
      (P.2.isOpenEmbedding_subtypeVal.comp V.2.isOpenEmbedding_subtypeVal)).isOpen_range
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, thickening ε ((fun z : ℝ => z • vertical) '' Icc (-1) 0) ⊆ VP := by
    refine (isCompact_Icc.image (by fun_prop)).exists_thickening_subset_open hVP ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := hmemV (z - 2) (Or.inr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    exact ⟨x, trivial, by simp only [hx]; module⟩
  -- general position of the carried axis
  let sect : ℝ → Space := fun s => Function.invFun ψ (G (β (s • vertical)))
  let proj : Space → ℝ × ℝ := fun q => (q 0, q 1)
  let E : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ ∃ q ∈ VP, q 2 ≤ 0 ∧ G (β (s • vertical)) = ψ q}
  have hsect : ∀ s q, G (β (s • vertical)) = ψ q → sect s = q := fun s q h => by
    simp only [sect, h]
    exact Function.leftInverse_invFun hψ.injective q
  have hc : ∀ s ∈ E, ∃ F : ℝ → ℝ × ℝ, ContDiffAt ℝ 1 F s ∧ F =ᶠ[𝓝[E] s] proj ∘ sect := by
    rintro s ⟨hs, q, ⟨x, -, hxq⟩, hq2, hq⟩
    obtain ⟨b₁, hb₁, hb₁e⟩ := hBβ hs 0
    obtain ⟨b₂, hb₂, hb₂e⟩ := hBψ (v := q) ⟨x, eq_sub_of_add_eq hxq⟩ (by linarith) 0
    simp only [sub_zero, add_zero] at hb₁ hb₁e hb₂ hb₂e
    have hpt : φ (b₁ (s • vertical)) = b₂ q := hι.injective (by
      rw [← show G (ι (b₁ (s • vertical))) = ι (φ (b₁ (s • vertical))) from hG _]
      exact (congrArg G hb₁e.self_of_nhds).trans (hq.trans hb₂e.self_of_nhds.symm))
    let K : Space → Space := hb₂.localInverse ∘ φ ∘ b₁
    have hK : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ K (s • vertical) :=
      (hb₁.comp _ _ (φ.isLocalDiffeomorph _)).comp _ _
        (by rw [comp_apply, hpt]; exact hb₂.localInverse_isLocalDiffeomorphAt)
    refine ⟨proj ∘ K ∘ fun u : ℝ => u • vertical, ?_, ?_⟩
    · have h1 : ContDiffAt ℝ 1 K (s • vertical) :=
        (contMDiffAt_iff_contDiffAt.1 hK.contMDiffAt).of_le (by simp)
      exact ((contDiff_piLp_apply (p := 2)).prodMk (contDiff_piLp_apply (p := 2))).contDiffAt.comp
        s (h1.comp s (contDiff_id.smul contDiff_const).contDiffAt)
    · have hline : Tendsto (fun u : ℝ => u • vertical) (𝓝[E] s) (𝓝 (s • vertical)) :=
        tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.smul continuous_const).tendsto s)
      have hφb : Tendsto (φ ∘ b₁) (𝓝 (s • vertical)) (𝓝 (b₂ q)) :=
        hpt ▸ (hb₁.comp _ _ (φ.isLocalDiffeomorph _)).contMDiffAt.continuousAt.tendsto
      have hinv : Tendsto hb₂.localInverse (𝓝 (b₂ q)) (𝓝 q) := by
        have := hb₂.localInverse_contMDiffAt.continuousAt.tendsto
        rwa [hb₂.localInverse_left_inv hb₂.localInverse_mem_target] at this
      filter_upwards [hline.eventually hb₁e,
        hline.eventually (hφb.eventually hb₂.localInverse_eventuallyEq_right),
        hline.eventually ((hinv.comp hφb).eventually hb₂e)] with u h1 h2 h3
      simp only [comp_apply, id] at h1 h2 h3 ⊢
      refine congrArg proj (hsect u _ ?_).symm
      show G (β (u • vertical)) = ψ (K (u • vertical))
      simp only [K, comp_apply]
      rw [← h3, h2, ← h1]
      exact hG _
  obtain ⟨w, hw, hwE⟩ := exists_shift_notMem hc (lt_min (div_pos hR (by norm_num : (0 : ℝ) < 8))
    (half_pos hε))
  obtain ⟨hw0, hw1⟩ : |w.1| < min (R / 8) (ε / 2) ∧ |w.2| < min (R / 8) (ε / 2) :=
    ⟨(norm_fst_le w).trans_lt (mem_ball_zero_iff.1 hw),
      (norm_snd_le w).trans_lt (mem_ball_zero_iff.1 hw)⟩
  let w' : Space := !₂[w.1, w.2, 0]
  have hw' : ‖w'‖ < 2 * min (R / 8) (ε / 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by positivity)]
    simp [w', sq_abs]
    nlinarith [abs_nonneg w.1, abs_nonneg w.2, sq_abs w.1, sq_abs w.2]
  refine ⟨G, R, w', hGO, hR, by simp [w'], hw'.trans_le ?_, hgermR, fun s hs z hz he => hwE ?_⟩
  · linarith [min_le_left (R / 8) (ε / 2)]
  refine ⟨s, ⟨hs, w' + z • vertical, hεV (mem_thickening_iff.2 ⟨_, ⟨z, hz, rfl⟩, ?_⟩),
    by simp [w', vertical]; exact hz.2, he⟩, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_right]
    linarith [min_le_right (R / 8) (ε / 2)]
  · rw [comp_apply, hsect _ _ he]
    simp [proj, w', vertical]

/-- **The finger**: a thin column from the face of `β` to a shifted face of `ψ`, off the set. -/
theorem exists_finger (M : Cobordism g f) {Z : Set M.carrier} {ψ β : Space → M.carrier}
    (hZ : IsClosed Z) (hconn : IsPreconnected (manifoldInterior 3 M.carrier \ Z))
    (hψ : IsOpenEmbedding ψ) (hψi : ∀ q, ψ q ∈ manifoldInterior 3 M.carrier)
    (hψc : Carries spaceClass (localClass M.orientation) ψ 0)
    (hψZ : ∀ q, ψ q ∈ Z ↔ 0 ≤ q 2)
    (hβ : IsOpenEmbedding β) (hβi : ∀ q, β q ∈ manifoldInterior 3 M.carrier)
    (hβc : Carries spaceClass (localClass M.orientation) β 0)
    (hβZ : ∀ q, β q ∈ Z ↔ q 2 ≤ 0) (hd : Disjoint (range ψ) (range β)) :
    ∃ (w : Space) (r : ℝ) (τ : Space → M.carrier), w 2 = 0 ∧ 0 < r ∧
      ContinuousOn τ {q | |q 0| ≤ r ∧ |q 1| ≤ r ∧ q 2 ∈ Icc (0 : ℝ) 1} ∧
      InjOn τ {q | |q 0| ≤ r ∧ |q 1| ≤ r ∧ q 2 ∈ Icc (0 : ℝ) 1} ∧
      (∀ q : Space, |q 0| ≤ r → |q 1| ≤ r →
        (q 2 = 0 → τ q = β q) ∧ (q 2 = 1 → τ q = ψ (w + (q - vertical))) ∧
        (q 2 ∈ Ioo (0 : ℝ) 1 → τ q ∈ manifoldInterior 3 M.carrier \ Z)) := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  obtain ⟨G, R, w, hGO, hR, hw2, hwR, hgerm, hmiss⟩ :=
    M.exists_homeomorph_germ hZ hconn hψ hψi hψc hψZ hβ hβi hβc hβZ hd
  set ρ := min (R / 4) (1 / 4) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρR : ρ ≤ R / 4 := min_le_left _ _
  have hρ1 : ρ ≤ 1 / 4 := min_le_right _ _
  let lam : ℝ → ℝ := fun z => max 0 (min 1 ((z - 1) / ρ + 1))
  have hlam01 : ∀ z, 0 ≤ lam z ∧ lam z ≤ 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlam0 : ∀ z ≤ 1 - ρ, lam z = 0 := fun z hz => max_eq_left ((min_le_right _ _).trans (by
    rw [← le_sub_iff_add_le, div_le_iff₀ hρ]; linarith))
  have hlam1 : ∀ z, 1 ≤ z → lam z = 1 := fun z hz => by
    simp only [lam]
    rw [min_eq_left (by linarith [div_nonneg (sub_nonneg.2 hz) hρ.le]), max_eq_right zero_le_one]
  let T : Space → Space := fun q => q + (q 2) • vertical + lam (2 * q 2) • w
  have hT2 : ∀ q, T q 2 = 2 * q 2 := fun q => by simp [T, hw2, vertical]; ring
  have hTi : Injective T := fun a b h => by
    have h2 : a 2 = b 2 := by
      have := (hT2 a).symm.trans ((congrArg (fun v : Space => v 2) h).trans (hT2 b))
      linarith
    simp only [T, h2] at h
    exact add_right_cancel (add_right_cancel h)
  have hTc : Continuous T := by
    have h2 : Continuous fun q : Space => q 2 := continuous_coord 2
    have hl : Continuous fun q : Space => lam (2 * q 2) := by
      simp only [lam]; fun_prop
    exact (continuous_id.add (h2.smul continuous_const)).add (hl.smul continuous_const)
  let F₁ : Space → M.carrier := fun q => G (β (T q))
  let F₂ : Space → M.carrier := fun q => ψ (T q - (2 : ℝ) • vertical)
  let τ : Space → M.carrier := fun q => if q 2 ≤ 1 / 2 then F₁ q else F₂ q
  have hF₁c : Continuous F₁ := G.continuous.comp (hβ.continuous.comp hTc)
  have hF₂c : Continuous F₂ := hψ.continuous.comp (hTc.sub continuous_const)
  have hF₁i : Injective F₁ := G.injective.comp (hβ.injective.comp hTi)
  have hF₂i : Injective F₂ := hψ.injective.comp ((sub_left_injective).comp hTi)
  have hF : ∀ q, ‖T q - vertical‖ < R → F₁ q = F₂ q := fun q hq => by
    have := hgerm _ hq
    simp only [F₁, F₂, sub_add_cancel] at this ⊢
    rw [this]
    congr 1
    module
  -- the axis
  let axis : Set Space := (fun z : ℝ => z • vertical) '' Icc 0 1
  have hTaxis : ∀ z : ℝ, T (z • vertical) = (2 * z) • vertical + lam (2 * z) • w := fun z => by
    simp [T, vertical]
    module
  have hnear : ∀ z : ℝ, 1 - ρ < 2 * z → 2 * z ≤ 1 → ‖T (z • vertical) - vertical‖ < R :=
    fun z h1 h2 => by
      rw [hTaxis, show (2 * z) • vertical + lam (2 * z) • w - vertical =
        (2 * z - 1) • vertical + lam (2 * z) • w by module]
      refine (norm_add_le _ _).trans_lt ?_
      have hv : ‖vertical‖ = 1 := by simp [vertical, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      rw [norm_smul, norm_smul, hv, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hlam01 _).1, mul_one]
      have := mul_le_of_le_one_left (norm_nonneg w) (hlam01 (2 * z)).2
      have : |2 * z - 1| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  have haxc : IsCompact axis := isCompact_Icc.image (by fun_prop)
  have hax2 : ∀ z : ℝ, (z • vertical : Space) 2 = z := fun z => by simp [vertical]
  have hloc : ∀ p ∈ axis, ∃ F : Space → M.carrier, Continuous F ∧ Injective F ∧ τ =ᶠ[𝓝 p] F := by
    rintro _ ⟨z, -, rfl⟩
    rcases lt_trichotomy z (1 / 2) with h | h | h
    · refine ⟨F₁, hF₁c, hF₁i, ?_⟩
      filter_upwards [(continuous_coord 2).continuousAt.eventually
        (gt_mem_nhds (show (z • vertical : Space) 2 < 1 / 2 by rw [hax2]; exact h))] with q hq
      exact if_pos (le_of_lt hq)
    · refine ⟨F₁, hF₁c, hF₁i, ?_⟩
      have : ∀ᶠ q in 𝓝 (z • vertical), ‖T q - vertical‖ < R :=
        ((hTc.sub continuous_const).norm).continuousAt.eventually
          (gt_mem_nhds (hnear z (by linarith) (by linarith)))
      filter_upwards [this] with q hq
      simp only [τ]
      split_ifs
      · rfl
      · exact (hF q hq).symm
    · refine ⟨F₂, hF₂c, hF₂i, ?_⟩
      filter_upwards [(continuous_coord 2).continuousAt.eventually
        (lt_mem_nhds (show 1 / 2 < (z • vertical : Space) 2 by rw [hax2]; exact h))] with q hq
      exact if_neg (not_le.2 hq)
  have hinj : InjOn τ axis := by
    have key : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ 1 / 2 → 1 / 2 < b →
        F₁ (a • vertical) ≠ F₂ (b • vertical) := by
      intro a b ha hb ha2 hb2 h
      rcases le_or_gt (2 * a) (1 - ρ) with h1 | h1
      · simp only [F₁, F₂, hTaxis, hlam0 _ h1, zero_smul, add_zero, hlam1 (2 * b) (by linarith),
          one_smul] at h
        refine hmiss (2 * a) ⟨by linarith [ha.1], by linarith⟩ (2 * b - 2)
          ⟨by linarith, by linarith [hb.2]⟩ (h.trans ?_)
        congr 1
        module
      · rw [hF _ (hnear a h1 (by linarith))] at h
        have := congrArg (fun v : Space => v 2) (hF₂i h)
        simp only [hax2] at this
        linarith
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    simp only [τ, hax2] at h
    split_ifs at h with h1 h2 h2
    · exact hF₁i h
    · exact absurd h (key a b ha hb h1 (not_le.1 h2))
    · exact absurd h.symm (key b a hb ha h2 (not_le.1 h1))
    · exact hF₂i h
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet haxc
    (fun p hp => by obtain ⟨F, hFc, -, he⟩ := hloc p hp; exact hFc.continuousAt.congr he.symm)
    (fun p hp => by
      obtain ⟨F, -, hFi, he⟩ := hloc p hp
      exact ⟨_, he, fun a ha b hb h => hFi (ha.symm.trans (h.trans hb))⟩)
  have hcnhds : ∀ᶠ q in 𝓝ˢ axis, ContinuousAt τ q := eventually_nhdsSet_iff_forall.2 fun p hp => by
    obtain ⟨F, hFc, -, he⟩ := hloc p hp
    exact (eventually_eventually_nhds.2 he).mono fun q hq =>
      hFc.continuousAt.congr (EventuallyEq.symm hq)
  obtain ⟨O, hO, haxO, hOt⟩ := mem_nhdsSet_iff_exists.1 (inter_mem ht hcnhds)
  obtain ⟨δ, hδ, hδO⟩ := haxc.exists_thickening_subset_open hO haxO
  have hcol : {q : Space | |q 0| ≤ δ / 4 ∧ |q 1| ≤ δ / 4 ∧ q 2 ∈ Icc (0 : ℝ) 1} ⊆ O := by
    rintro q ⟨h0, h1, h2⟩
    refine hδO (mem_thickening_iff.2 ⟨_, ⟨q 2, h2, rfl⟩, ?_⟩)
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_lt' hδ]
    simp [vertical, sq_abs]
    nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), sq_abs (q 0), sq_abs (q 1)]
  refine ⟨w, δ / 4, τ, hw2, by linarith, fun q hq => (hOt (hcol hq)).2.continuousWithinAt,
    htinj.mono fun q hq => (hOt (hcol hq)).1, fun q _ _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have hTq : T q = q := by simp [T, h, hlam0 0 (by linarith)]
    simp only [τ, h, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), F₁, hTq]
    exact hGO _ fun hO' => hO'.2 ((hβZ q).2 (le_of_eq h))
  · simp only [τ, h, if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2), F₂, T, hlam1 (2 * 1) (by norm_num)]
    congr 1
    module
  · simp only [τ]
    split_ifs with h'
    · by_contra hn
      have e := hGO _ hn
      rw [G.injective e] at hn
      exact hn ⟨hβi _, fun hZ' => by have := (hβZ _).1 hZ'; rw [hT2] at this; linarith [h.1]⟩
    · refine ⟨hψi _, fun hZ' => ?_⟩
      have := (hψZ _).1 hZ'
      simp [hT2, vertical] at this
      linarith [h.2]

end Cobordism

end FiniteTypeFoundations
