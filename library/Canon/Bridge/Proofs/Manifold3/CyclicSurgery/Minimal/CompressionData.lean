/-
Compressions with their defining functions, and the weight of compressed closed surfaces.
-/
import Canon.Bridge.Proofs.Waldhausen.SurgeryWeight
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep

/-!
# Compressions for the minimality of a cyclic filling

A surface that is not π₁-injective has a compression with a rim that bounds no disc in it and
with the function that cuts out the compressed surface, which is needed to compress the capped
surface in the filling in the same chart. In a manifold without boundary a compression along any
rim does not raise the weight.

## Main results

* `Manifold3.CyclicSurgery.exists_compressionData_of_not_isPi1Injective`
* `Manifold3.CyclicSurgery.surfaceWeight_compressed_le_of_boundary_eq_empty`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

open Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A surface that is not π₁-injective has a compression chart with a compression function, with
rim bounding no disc in the surface; the compressed surface is smooth and smaller. -/
theorem exists_compressionData_of_not_isPi1Injective (hS : IsSmoothTwoSidedSurface S)
    (hinj : ¬ Canon.IsPi1Injective S) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) (F : M → ℝ),
      IsCompressionChart S e ∧ IsCompressionFunction e F ∧
        IsSmoothTwoSidedSurface (compressed S e) ∧
        ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0})) ∧
        surfaceMeasure (compressed S e) < surfaceMeasure S := by
  obtain ⟨N, _, _, _, _, ι, W, H, Fd, hι, he, hrangeι, hW, hH, hzero, hreg, hF, hFW, γ, hγ, hγn⟩ :=
    hS.exists_sideDisc_boundaryless hinj
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hφr, hrim, hdG, hind, hδ, hδn⟩ :=
    exists_smooth_levelDisc hW hH hreg hF hFW γ hγ hγn
  have hιO : IsOpen (ι '' O) := he.isOpenMap _ hO
  obtain ⟨G', hG', hGι⟩ := hι.exists_contMDiffOn_image he.injective hO hG
  obtain ⟨H', hH', hHι⟩ := hι.exists_contMDiffOn_image he.injective hO (hH.mono hOW)
  have hιI : ι '' O ⊆ (𝓡∂ 3).interior M := (image_subset_range _ _).trans hrangeι.le
  have hG'e : ∀ y, G' (ι y) = G y := congrFun hGι
  have hH'e : ∀ y, H' (ι y) = H y := congrFun hHι
  have hφO : ∀ p, φ p ∈ O := fun p => (hφr.le ⟨p, rfl⟩).1
  -- the differentials move along the local diffeomorphism
  have hd : ∀ {f : M → ℝ} {f₀ : N → ℝ}, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (ι '' O) → f ∘ ι = f₀ →
      ∀ y ∈ O, ∀ v : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ y v : ℝ) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ι y) (hι.mfderivToContinuousLinearEquiv (by simp) y v) :=
    fun hf hf₀ y hy v => hf₀ ▸ hι.mfderiv_comp_eq
      ((hf.contMDiffAt (hιO.mem_nhds ⟨y, hy, rfl⟩)).mdifferentiableAt (by simp)) v
  obtain ⟨e, F, hce, hcF, hcφ, -⟩ := exists_compressionChart_of_levelDisc (S := S) hιO hιI hG' hH'
    (by
      rintro _ ⟨y, hy, rfl⟩
      rw [hH'e]
      exact ⟨fun h => (hzero.ge h).2, fun h => hzero.le ⟨hOW hy, h⟩⟩)
    (φ₀ := ι ∘ φ) (he.continuous.comp hφ) (he.injective.comp hφi)
    (by
      rw [range_comp, hφr]
      ext x
      constructor
      · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨mem_image_of_mem ι h1, (hG'e y).trans h2, (hH'e y).symm ▸ h3⟩
      · rintro ⟨⟨y, hy, rfl⟩, h2, h3⟩
        rw [hG'e] at h2
        rw [hH'e] at h3
        exact ⟨y, ⟨hy, h2, h3⟩, rfl⟩)
    (fun p => by rw [comp_apply, hH'e]; exact hrim p)
    (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨v, hv⟩ := hdG _ ⟨p, rfl⟩
      exact ⟨_, fun h => hv ((hd hG' hGι _ (hφO p) v).trans h)⟩)
    (by
      rintro _ ⟨p, rfl⟩ h0
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (φ p) v ≠ (0 : ℝ) := by
        by_contra! h
        exact hreg _ (hOW (hφO p)) ((hH'e _).symm.trans h0) (ContinuousLinearMap.ext h)
      exact ⟨_, fun h => hv ((hd hH' hHι _ (hφO p) v).trans h)⟩)
    (by
      rintro _ ⟨p, rfl⟩ h0
      obtain ⟨v, hv0, hv⟩ := hind _ ⟨p, rfl⟩ ((hH'e _).symm.trans h0)
      exact ⟨_, (hd hH' hHι _ (hφO p) v).symm.trans hv0,
        fun h => hv ((hd hG' hGι _ (hφO p) v).trans h)⟩)
  -- the rim is essential in the inside part of the surface
  let k : ↥(S ∩ (𝓡∂ 3).interior M) → N := fun x => (hrangeι.ge x.2.2).choose
  have hk : ∀ x, ι (k x) = x := fun x => (hrangeι.ge x.2.2).choose_spec
  let kc : C(↥(S ∩ (𝓡∂ 3).interior M), {y // y ∈ W ∧ H y = 0}) :=
    ⟨fun x => ⟨k x, hzero.ge (show ι (k x) ∈ S by rw [hk]; exact x.2.1)⟩,
      (he.isInducing.continuous_iff.2 (by
        rw [show ι ∘ k = Subtype.val from funext hk]
        exact continuous_subtype_val)).subtype_mk _⟩
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(S ∩ (𝓡∂ 3).interior M)) :=
    ⟨fun z => ⟨ι (δ z).1, hzero.le (δ z).2, hrangeι ▸ mem_range_self _⟩,
      (he.continuous.comp (continuous_subtype_val.comp δ.continuous)).subtype_mk _⟩
  have hR : ¬ R.Nullhomotopic := fun hn => hδn (by
    rw [show δ = kc.comp R from ContinuousMap.ext fun z =>
      Subtype.ext (he.injective (hk (R z)).symm)]
    exact hn.comp_right kc)
  have hno : ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0})) := by
    convert hS.not_boundsDiscIn_of_not_nullhomotopic R hR using 2
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, rfl : t = 0⟩, rfl⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      show ι (δ ⟨y, hy⟩).1 = _
      rw [hδ]
      exact (hcφ ⟨y, sphere_subset_closedBall hy⟩).symm
    · rintro ⟨z, rfl⟩
      refine ⟨((z : EuclideanSpace ℝ (Fin 2)), 0), ⟨z.2, rfl⟩, ?_⟩
      show _ = ι (δ z).1
      rw [hδ]
      exact hcφ ⟨z, sphere_subset_closedBall z.2⟩
  have hS' := hce.isSmoothTwoSidedSurface hS hcF
  exact ⟨e, F, hce, hcF, hS', hno,
    hce.surfaceMeasure_compressed_lt hS hS' hno hS'.nonempty_homeomorph_sphere⟩

/-- In a manifold without boundary a compression along any rim does not raise the weight. -/
theorem surfaceWeight_compressed_le_of_boundary_eq_empty (hbd : (𝓡∂ 3).boundary M = ∅)
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M} (he : IsCompressionChart S e)
    (hS : IsSmoothTwoSidedSurface S) (hS' : IsSmoothTwoSidedSurface (compressed S e)) :
    surfaceWeight (compressed S e) ≤ surfaceWeight S := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := isCompact_iff_compactSpace.1 hS.1.isCompact
  have := isCompact_iff_compactSpace.1 hS'.1.isCompact
  have hempty : ∀ {A : Set M}, IsSmoothTwoSidedSurface A → manifoldBoundary 2 A = ∅ :=
    fun hA => eq_empty_of_forall_notMem fun x hx => by
      have hx' := (hA.mem_boundary_iff x).1 hx
      rw [manifoldBoundary_eq_boundary, hbd] at hx'
      exact hx'
  obtain ⟨j, p, q, hcut⟩ := he.exists_isCutAndCap fun y _ =>
    not_not.1 fun h => (hempty hS').le h
  exact WaldhausenSphere.IsCutAndCap.surfaceWeight_le hcut hS.isTopologicalManifoldWithBoundary
    hS'.isTopologicalManifoldWithBoundary (hempty hS) (hempty hS')
    hS'.nonempty_homeomorph_sphere

end Manifold3.CyclicSurgery

end
