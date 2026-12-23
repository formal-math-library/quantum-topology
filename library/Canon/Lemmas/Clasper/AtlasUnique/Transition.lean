/-
The transition between two parametrisations of a neighbourhood of a flat piece.
-/
import Canon.Lemmas.Manifold.CapDomain
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Mathlib.Topology.Separation.Hausdorff

/-!
# Transitions between parametrisations

Two orientation-preserving parametrisations `q`, `q'` of open subsets of an oriented 3-manifold by
subsets of `ℝ × ℂ` differ, where both apply, by a local diffeomorphism with positive Jacobian.  If
both carry the same piece of the plane of height `0` onto the same set, the transition restricts
to a diffeomorphism of that piece, which preserves its interior and its frontier.

## Main results

* `Clasper.exists_spaceTransition`: the transition.
* `Clasper.det_eq_of_plane`: the Jacobian of a map preserving the plane of height `0`.
* `Clasper.exists_planeTransition`: the transition in the plane.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- A map of `ℝ × ℂ` which preserves its orientation at a point has positive Jacobian there. -/
theorem det_fderiv_pos_of_preservesAt {F : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}
    (h : Manifold.Orientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) F p) :
    0 < (fderiv ℝ F p).det := by
  obtain ⟨A, hA, hAo⟩ := h
  let B : (ℝ × ℂ) ≃ₗ[ℝ] ℝ × ℂ := A
  have hB : (B : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) = (fderiv ℝ F p : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) := by
    refine LinearMap.ext fun v => ?_
    have := hA v
    rwa [mfderiv_eq_fderiv] at this
  have h1 : _root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) B Manifold3.stdOrientationRealComplex =
      Manifold3.stdOrientationRealComplex :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  have h2 := (_root_.Orientation.map_eq_iff_det_pos _ B (by simp)).1 h1
  rwa [hB] at h2

/-- The Jacobian of a linear map of `ℝ × ℂ` which carries the plane of height `0` into itself. -/
theorem det_eq_of_plane (A : ℝ × ℂ →L[ℝ] ℝ × ℂ) (hA : ∀ v : ℂ, (A (0, v)).1 = 0) :
    A.det = (A (1, 0)).1 *
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (A.comp (ContinuousLinearMap.inr ℝ ℝ ℂ))).det := by
  rw [Manifold.det_eq_complexCross, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix,
    Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, Manifold.complexCross, hA]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {q q' : ℝ × ℂ → M} {W W' : Set (ℝ × ℂ)}
  (hW : IsOpen W) (hq : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ q W)
  (hor : ∀ p ∈ W, Manifold.Orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex) o q p) (hinj : InjOn q W)
  (hW' : IsOpen W') (hq' : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ q' W')
  (hor' : ∀ p ∈ W', Manifold.Orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) o q' p)

include hW hq hor in
/-- An orientation-preserving parametrisation is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_orientation {p : ℝ × ℂ} (hp : p ∈ W) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ q p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hW.mem_nhds hp] with y hy using hq.contMDiffAt (hW.mem_nhds hy)
  · obtain ⟨A, hA, -⟩ := hor p hp
    have : (mfderiv 𝓘(ℝ, ℝ × ℂ) I q p : _ → _) = A := funext fun v => (hA v).symm
    rw [this]
    exact A.bijective

include hW hq hor hinj hW' hq' hor' in
/-- **The transition** from `q'` to `q`. -/
theorem exists_spaceTransition :
    ∃ F : ℝ × ℂ → ℝ × ℂ, IsOpen (W' ∩ q' ⁻¹' (q '' W)) ∧
      ContDiffOn ℝ ∞ F (W' ∩ q' ⁻¹' (q '' W)) ∧
      (∀ p ∈ W' ∩ q' ⁻¹' (q '' W), F p ∈ W ∧ q (F p) = q' p ∧ 0 < (fderiv ℝ F p).det) ∧
      ∀ p ∈ W', ∀ r ∈ W, q r = q' p → F p = r := by
  have hlocal : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ q p :=
    fun p hp => isLocalDiffeomorphAt_of_orientation hW hq hor hp
  have hopen : IsOpen (W' ∩ q' ⁻¹' (q '' W)) := hq'.continuousOn.isOpen_inter_preimage hW'
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt hW hlocal)
  have hsm : ∀ p ∈ W' ∩ q' ⁻¹' (q '' W),
      ContDiffAt ℝ ∞ (fun p => invFunOn q W (q' p)) p := fun p hp => by
    obtain ⟨r, hr, he⟩ := hp.2
    have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn hW hinj hr (hlocal r hr)).contMDiffAt
    rw [he] at h1
    exact contMDiffAt_iff_contDiffAt.1
      (h1.comp p (hq'.contMDiffAt (hW'.mem_nhds hp.1)))
  refine ⟨fun p => invFunOn q W (q' p), hopen, fun p hp => (hsm p hp).contDiffWithinAt,
    fun p hp => ⟨invFunOn_mem hp.2, invFunOn_eq hp.2, ?_⟩,
    fun p _ r hr he => by simp only [← he]; exact hinj.leftInvOn_invFunOn hr⟩
  refine det_fderiv_pos_of_preservesAt ?_
  have hmem : invFunOn q W (q' p) ∈ W := invFunOn_mem hp.2
  refine Manifold.Orientation.PreservesAt.of_comp_left (f := fun p => invFunOn q W (q' p))
    (hor _ hmem) ?_ ((hq.contMDiffAt (hW.mem_nhds hmem)).mdifferentiableAt
    (by simp)) ((hsm p hp).contMDiffAt.mdifferentiableAt (by simp))
  refine (hor' p hp.1).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hp] with y hy
  exact (invFunOn_eq hy.2).symm

variable [T2Space M] (hinj' : InjOn q' W') {A : Set ℂ} (hA : IsCompact A)
  (hAc : A ⊆ closure (interior A)) (hAW : ∀ z ∈ A, ((0 : ℝ), z) ∈ W ∧ ((0 : ℝ), z) ∈ W')
  (himg : q '' {p | p.1 = 0 ∧ p.2 ∈ A} = q' '' {p | p.1 = 0 ∧ p.2 ∈ A})

omit [T2Space M] in
include hW hq hor hinj hW' hq' hor' hinj' hA hAc hAW himg in
/-- **The transition in the plane.** -/
theorem exists_planeTransition :
    ∃ (U : Set ℂ) (φ : ℂ → ℂ), IsOpen U ∧ A ⊆ U ∧ ContDiffOn ℝ ∞ φ U ∧ InjOn φ U ∧
      (∀ z ∈ U, (fderiv ℝ φ z).det ≠ 0) ∧ φ '' A = A ∧ φ '' interior A = interior A ∧
      φ '' frontier A = frontier A ∧ (∀ z ∈ A, q (0, φ z) = q' (0, z)) ∧
      ∀ z ∈ U, ∀ r ∈ W, q r = q' (0, z) → φ z = r.2 := by
  obtain ⟨F, hopen, hF, hFp, hFu⟩ := exists_spaceTransition hW hq hor hinj hW' hq' hor'
  let φ : ℂ → ℂ := fun z => (F (0, z)).2
  let U₀ : Set ℂ := (fun z : ℂ => ((0 : ℝ), z)) ⁻¹' (W' ∩ q' ⁻¹' (q '' W))
  have hU₀ : IsOpen U₀ := hopen.preimage (by fun_prop)
  have hmem : ∀ z ∈ A, ∃ w ∈ A, F (0, z) = (0, w) ∧ q (0, w) = q' (0, z) := fun z hz => by
    have : q' (0, z) ∈ q '' {p | p.1 = 0 ∧ p.2 ∈ A} := by
      rw [himg]; exact ⟨(0, z), ⟨rfl, hz⟩, rfl⟩
    obtain ⟨⟨a, w⟩, ⟨rfl, hw⟩, he⟩ := this
    exact ⟨w, hw, hFu _ (hAW z hz).2 _ (hAW w hw).1 he, he⟩
  have hAU₀ : A ⊆ U₀ := fun z hz => by
    obtain ⟨w, hw, -, he⟩ := hmem z hz
    exact ⟨(hAW z hz).2, ⟨_, (hAW w hw).1, he⟩⟩
  have hφs : ContDiffOn ℝ ∞ φ U₀ :=
    contDiff_snd.comp_contDiffOn (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz => hz)
  have hφA : φ '' A = A := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, he, -⟩ := hmem z hz
      simpa [φ, he] using hw
    · have : q (0, w) ∈ q' '' {p | p.1 = 0 ∧ p.2 ∈ A} := by
        rw [← himg]; exact ⟨(0, w), ⟨rfl, hw⟩, rfl⟩
      obtain ⟨⟨a, z⟩, ⟨rfl, hz⟩, he⟩ := this
      refine ⟨z, hz, ?_⟩
      simp only [φ, hFu _ (hAW z hz).2 _ (hAW w hw).1 he.symm]
  have hφinj : InjOn φ A := fun z hz z' hz' he => by
    obtain ⟨w, -, hw, hq₁⟩ := hmem z hz
    obtain ⟨w', -, hw', hq₂⟩ := hmem z' hz'
    simp only [φ, hw, hw'] at he
    subst he
    exact congrArg Prod.snd (hinj' (hAW z hz).2 (hAW z' hz').2 (hq₁.symm.trans hq₂))
  -- the differential at the points of the piece
  let ιc : ℂ →L[ℝ] ℝ × ℂ := ContinuousLinearMap.inr ℝ ℝ ℂ
  have hd : ∀ z ∈ U₀, HasFDerivAt φ
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ F (0, z)).comp ιc)) z := fun z hz => by
    have h1 : HasFDerivAt F (fderiv ℝ F (ιc z)) (ιc z) :=
      ((hF.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hz)).hasFDerivAt
    exact (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp z (h1.comp z ιc.hasFDerivAt)
  have hplane : ∀ z ∈ A, ∀ v : ℂ, (fderiv ℝ F (0, z) (0, v)).1 = 0 := by
    intro z hz v
    have hc : ContinuousOn (fun z : ℂ => (fderiv ℝ F ((0 : ℝ), z) (0, v)).1) U₀ :=
      continuous_fst.comp_continuousOn
        (((hF.continuousOn_fderiv_of_isOpen hopen (by simp)).comp
          (by fun_prop : Continuous fun z : ℂ => ((0 : ℝ), z)).continuousOn
            fun y hy => hy).clm_apply
          continuousOn_const)
    have h0 : EqOn (fun z : ℂ => (fderiv ℝ F ((0 : ℝ), z) (0, v)).1) (fun _ => 0) (interior A) := by
      intro y hy
      have hyU := hAU₀ (interior_subset hy)
      have h1 : HasFDerivAt F (fderiv ℝ F (ιc y)) (ιc y) :=
        ((hF.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hyU)).hasFDerivAt
      have h2 := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp y (h1.comp y ιc.hasFDerivAt)
      have h3 : HasFDerivAt (fun w => (F (ιc w)).1) (0 : ℂ →L[ℝ] ℝ) y :=
        (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (by
          filter_upwards [isOpen_interior.mem_nhds hy] with w hw
          obtain ⟨w', -, he, -⟩ := hmem w (interior_subset hw)
          simp [ιc, he])
      exact DFunLike.congr_fun (h2.unique h3) v
    exact (h0.of_subset_closure (hc.mono hAU₀) continuousOn_const interior_subset hAc) hz
  have hdetA : ∀ z ∈ A, (fderiv ℝ φ z).det ≠ 0 := fun z hz h0 => by
    have h := (hFp _ (hAU₀ hz)).2.2
    rw [det_eq_of_plane _ (hplane z hz), ← (hd z (hAU₀ hz)).fderiv, h0, mul_zero] at h
    exact lt_irrefl _ h
  let U₁ : Set ℂ := {z ∈ U₀ | (fderiv ℝ φ z).det ≠ 0}
  have hU₁ : IsOpen U₁ :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hφs.continuousOn_fderiv_of_isOpen hU₀ (by simp))).isOpen_inter_preimage hU₀
      isOpen_compl_singleton
  have hlocinj : ∀ z ∈ A, ∃ u ∈ 𝓝 z, InjOn φ u := by
    intro z hz
    have hstrict := (hφs.contDiffAt (hU₀.mem_nhds (hAU₀ hz))).hasStrictFDerivAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    let L : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ)
      (hdetA z hz)).toContinuousLinearEquiv
    have hL : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ φ z := ContinuousLinearMap.ext fun v => rfl
    rw [← hL] at hstrict
    exact ⟨_, (hstrict.toOpenPartialHomeomorph φ).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source, (hstrict.toOpenPartialHomeomorph φ).injOn⟩
  obtain ⟨T, hT, hTinj⟩ := hφinj.exists_mem_nhdsSet hA
    (fun z hz => (hφs.continuousOn.continuousAt (hU₀.mem_nhds (hAU₀ hz)))) hlocinj
  obtain ⟨U₂, hU₂, hAU₂, hU₂T⟩ := mem_nhdsSet_iff_exists.1 hT
  have hAU₁ : A ⊆ U₁ := fun z hz => ⟨hAU₀ hz, hdetA z hz⟩
  let U : Set ℂ := U₁ ∩ U₂
  have hAU : A ⊆ U := subset_inter hAU₁ hAU₂
  have hUinj : InjOn φ U := hTinj.mono (inter_subset_right.trans hU₂T)
  have hopenmap : ∀ S ⊆ U, IsOpen S → IsOpen (φ '' S) := by
    intro S hS hSo
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hz₁ : z ∈ U₁ := (hS hz).1
    have hstrict := (hφs.contDiffAt (hU₀.mem_nhds hz₁.1)).hasStrictFDerivAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    let L : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ)
      hz₁.2).toContinuousLinearEquiv
    have hL : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ φ z := ContinuousLinearMap.ext fun v => rfl
    rw [← hL] at hstrict
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (hSo.mem_nhds hz)
  have hsub : φ '' interior A ⊆ interior A := interior_maximal
    ((image_mono interior_subset).trans hφA.le)
    (hopenmap _ (interior_subset.trans hAU) isOpen_interior)
  have hint : φ '' interior A = interior A := by
    refine Subset.antisymm hsub fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := hφA.ge (interior_subset hw)
    refine ⟨z, mem_interior_iff_mem_nhds.2 ?_, rfl⟩
    have hcont := hφs.continuousOn.continuousAt (hU₀.mem_nhds (hAU₀ hz))
    filter_upwards [hcont.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hw),
      (hU₁.inter hU₂).mem_nhds (hAU hz)] with y hy hyU
    obtain ⟨y', hy', he⟩ := hφA.ge (show φ y ∈ A from hy)
    rwa [← hUinj (hAU hy') hyU he]
  refine ⟨U, φ, hU₁.inter hU₂, hAU, hφs.mono fun z hz => hz.1.1, hUinj, fun z hz => hz.1.2, hφA,
    hint, ?_, fun z hz => ?_, fun z hz r hr he => ?_⟩
  · have hAcl : IsClosed A := hA.isClosed
    rw [hAcl.frontier_eq, (hUinj.mono hAU).image_sdiff_subset interior_subset, hint, hφA]
  · obtain ⟨w, -, he, hq₁⟩ := hmem z hz
    simpa [φ, he] using hq₁
  · simp only [φ, hFu _ hz.1.1.1 r hr he]

end Clasper
