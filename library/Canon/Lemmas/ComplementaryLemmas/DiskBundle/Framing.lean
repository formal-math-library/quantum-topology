import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Correction
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.CubeSlab
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Flat
import Canon.Lemmas.ComplementaryLemmas.DiskBundle.Vertical

/-!
# Framings of the vertical tangent bundle

The coordinates in the chosen local trivialisations frame the vertical tangent bundle of a clutched
disk bundle only if the clutching diffeomorphism is the identity. If a framing of an iterate of a
disk bundle is put together from copies of `τ`, then `τ` is a framing.

## Main results

* `ComplementaryLemmas.eq_one_of_isVerticalFraming_refl`: the coordinates are no framing.
* `ComplementaryLemmas.IsIteration.isVerticalFraming`: the framing of the bundle and that of its iterate.
-/

open Set Filter Metric Bundle Manifold
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {d : ℕ}

/-- A diffeomorphism of the disk with derivative the identity is the identity. -/
theorem DiskBundle.eq_one_of_fderiv (g : diffDiskBoundary d)
    (h : ∀ v, fderiv ℝ (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v = .id ℝ _) : g = 1 := by
  obtain ⟨⟨φ, hφ⟩, hg⟩ := g.2
  have hd : Differentiable ℝ (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) := by
    rw [← hφ]
    exact φ.contDiff.differentiable (by simp)
  have hc (v) : (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v - v =
      (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) 0 - 0 := by
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hd.sub differentiable_id) (fun w ↦ ?_) v 0
    rw [((hd w).hasFDerivAt.sub (hasFDerivAt_id w)).fderiv, h, sub_self]
  refine Subtype.ext (Equiv.ext fun w ↦ ?_)
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin d)) with _ | _
  · exact Subsingleton.elim _ _
  · obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) zero_le_one
    have h0 := hg.self_of_nhdsSet v fun h ↦ (mem_ball_zero_iff.1 h).ne hv
    have h1 := hc v
    rw [h0, sub_self] at h1
    exact sub_eq_zero.1 ((hc w).trans h1.symm)

/-- The coordinates in the chosen local trivialisations frame the vertical tangent bundle of the
bundle clutched by `g` only if `g` is the identity. -/
theorem eq_one_of_isVerticalFraming_refl (g : diffDiskBoundary d)
    (h : IsVerticalFraming (DiskBundle.clutched 𝓘(ℝ, ℝ)
      ⟨projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩ g)
        fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) : g = 1 := by
  refine DiskBundle.eq_one_of_fderiv g fun L ↦ ContinuousLinearMap.ext fun ξ ↦ ?_
  let p : C(ℝ, unitInterval) := ⟨projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
  let Z := DiskBundle.clutched 𝓘(ℝ, ℝ) p g
  let m (b : ℝ) : diffDiskBoundary d := if decide (1 / 2 ≤ (p b : ℝ)) then g else 1
  let G (q : ℝ × ℝ) : Z.toFiberBundleCore.TotalSpace :=
    ⟨q.1, (m q.1 : Equiv.Perm (EuclideanSpace ℝ (Fin d))) (L + q.2 • ξ)⟩
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 d)) ∞ G := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ L + q.2 • ξ :=
      contDiff_const.add (contDiff_snd.smul contDiff_const)
    exact (DiskBundle.clutchedDiffeomorph 𝓘(ℝ, ℝ) p g).contMDiff.comp
      (contDiff_fst.contMDiff.prodMk h1.contMDiff)
  let X (b : ℝ) : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 d)) Z.toFiberBundleCore.TotalSpace :=
    tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 d)) G ⟨((b, 0) : ℝ × ℝ), ((0, 1) : ℝ × ℝ)⟩
  have hX : Continuous X := (DiskBundle.continuous_tangentMap_const hG (0, 1)).comp
    (continuous_id.prodMk continuous_const)
  have hd (b : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 d)) G (b, 0) _ :=
    (hG.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hX1 (b : ℝ) : X b ∈ verticalTangentBundle (𝓘(ℝ, ℝ).prod (𝓡 d))
      Z.toFiberBundleCore.TotalSpace 𝓘(ℝ, ℝ) fun x ↦ x.proj := by
    refine DiskBundle.mem_verticalTangentBundle_iff.2 ?_
    have h1 := (DiskBundle.hasMFDerivAt_bundleProj (G (b, 0))).comp (b, 0) (hd b)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ((fun x ↦ x.proj) ∘ G) (b, 0)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) := hasFDerivAt_fst.hasMFDerivAt
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ ↦ A (0, 1)) (hasMFDerivAt_unique h1 h2)
  have hX2 (b : ℝ) : (show ℝ × EuclideanSpace ℝ (Fin d) from (X b).2).2 =
      fderiv ℝ (m b : Equiv.Perm (EuclideanSpace ℝ (Fin d))) L ξ := by
    obtain ⟨ψ, hψ⟩ := (m b).2.1
    have h1 := (DiskBundle.hasMFDerivAt_snd_localTriv (G (b, 0))).comp (b, 0) (hd b)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ L + q.2 • ξ)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ξ) (b, 0) :=
      (hasFDerivAt_snd.smul_const ξ).const_add L
    have h3 : HasFDerivAt (m b : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
        (fderiv ℝ (m b : Equiv.Perm (EuclideanSpace ℝ (Fin d))) L) (L + (0 : ℝ) • ξ) := by
      rw [zero_smul, add_zero, ← hψ]
      exact (ψ.contDiff.differentiable (by simp) L).hasFDerivAt
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 d)
        ((fun x ↦ (Z.toFiberBundleCore.localTriv (Z.indexAt (G (b, 0)).proj) x).2) ∘ G) (b, 0)
        ((fderiv ℝ (m b : Equiv.Perm (EuclideanSpace ℝ (Fin d))) L).comp
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ξ)) := by
      refine (h3.comp (b, 0) h2).hasMFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
      exact congrArg (m b : Equiv.Perm (EuclideanSpace ℝ (Fin d)))
        (Equiv.symm_apply_apply (m q.1 : Equiv.Perm (EuclideanSpace ℝ (Fin d))) _)
    have h5 := congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ A (0, 1))
      (hasMFDerivAt_unique h1 h4)
    exact h5.trans (congrArg (fderiv ℝ (m b : Equiv.Perm (EuclideanSpace ℝ (Fin d))) L)
      (one_smul ℝ ξ))
  have hc : Continuous fun b ↦ fderiv ℝ (m b : Equiv.Perm (EuclideanSpace ℝ (Fin d))) L ξ :=
    (h.continuousOn.comp_continuous hX hX1).congr hX2
  have hp (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) : (p b : ℝ) = b :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hb)
  have h1 : Tendsto (fun b ↦ fderiv ℝ (m b : Equiv.Perm (EuclideanSpace ℝ (Fin d))) L ξ)
      (𝓝[<] (1 / 2)) (𝓝 ξ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with b hb
    have hm : m b = 1 := by
      simp only [m, hp b ⟨hb.1.le, hb.2.le.trans (by norm_num)⟩, hb.2.not_ge, decide_false]
      rfl
    rw [hm]
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ A ξ)
      (fderiv_id (𝕜 := ℝ) (x := L))).symm
  have h2 := tendsto_nhds_unique ((hc.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds) h1
  have hm : m (1 / 2) = g := by
    simp only [m, hp (1 / 2) ⟨by norm_num, by norm_num⟩, le_refl, decide_true, if_true]
  rwa [hm] at h2

section Iteration

variable {k N : ℕ} [NeZero k] {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanQuadrant k) B] [IsManifold (modelWithCornersEuclideanQuadrant k) ∞ B]
  {cube : Diffeomorph (modelWithCornersEuclideanQuadrant k)
    (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡∂ 1) B (I^(Fin k)) ∞}
  {Z Z' : _root_.DiskBundle (modelWithCornersEuclideanQuadrant k) B d}
  {Φ : Fin N → Z.toFiberBundleCore.TotalSpace → Z'.toFiberBundleCore.TotalSpace}
  {τ : Z.toFiberBundleCore.TotalSpace → EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  {τ' : Z'.toFiberBundleCore.TotalSpace → EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- A map of disk bundles takes vertical tangent vectors to vertical tangent vectors. -/
theorem IsIteration.mapsTo_tangentMap (h : IsIteration cube N Z Z' Φ) (j : Fin N) :
    MapsTo (tangentMap ((modelWithCornersEuclideanQuadrant k).prod (𝓡 d))
        ((modelWithCornersEuclideanQuadrant k).prod (𝓡 d)) (Φ j))
      (verticalTangentBundle _ _ (modelWithCornersEuclideanQuadrant k) fun x ↦ x.proj)
      (verticalTangentBundle _ _ (modelWithCornersEuclideanQuadrant k) fun x ↦ x.proj) := by
  intro w hw
  have hs : ContMDiff (modelWithCornersEuclideanQuadrant k) (modelWithCornersEuclideanQuadrant k) ∞
      fun b ↦ cube.symm (DiskBundle.cubeSlab N j (cube b)) :=
    cube.symm.contMDiff.comp ((contMDiff_cubeSlab j).comp cube.contMDiff)
  have h1 := (DiskBundle.hasMFDerivAt_bundleProj (Φ j w.proj)).comp w.proj
    ((h.isDiskBundleMap j).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (hs.mdifferentiableAt (by simp)).hasMFDerivAt.comp w.proj
    (DiskBundle.hasMFDerivAt_bundleProj w.proj)
  have h3 : (fun x : Z'.toFiberBundleCore.TotalSpace ↦ x.proj) ∘ Φ j =
      (fun b ↦ cube.symm (DiskBundle.cubeSlab N j (cube b))) ∘ fun x ↦ x.proj :=
    funext (h.isDiskBundleMap j).proj
  rw [h3] at h1
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) →L[ℝ]
    EuclideanSpace ℝ (Fin k) ↦ L w.2) (hasMFDerivAt_unique h1 h2)
  let D : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    mfderiv (modelWithCornersEuclideanQuadrant k) (modelWithCornersEuclideanQuadrant k)
      (fun b ↦ cube.symm (DiskBundle.cubeSlab N j (cube b))) w.proj.proj
  exact DiskBundle.mem_verticalTangentBundle_iff.2 (Eq.trans h4
    ((congrArg D (DiskBundle.mem_verticalTangentBundle_iff.1 hw)).trans (map_zero D)))

/-- If a framing of an iterate is put together from copies of `τ`, then `τ` is a framing. -/
theorem IsIteration.isVerticalFraming (h : IsIteration cube N Z Z' Φ)
    (hτ : IsIteratedFraming Φ τ τ') (hτ' : IsVerticalFraming Z' τ') : IsVerticalFraming Z τ := by
  obtain ⟨j, -, -⟩ := h.exists_eq ⟨cube.symm fun _ ↦ 0, (0 : EuclideanSpace ℝ (Fin d))⟩
  have h1 := ContMDiffOn.comp hτ'
    ((h.isDiskBundleMap j).contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).contMDiffOn
    (h.mapsTo_tangentMap j)
  refine ContMDiffOn.congr h1 fun w hw ↦ ?_
  have h2 : (show EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) from w.2) = (0, w.2.2) :=
    Prod.ext (DiskBundle.mem_verticalTangentBundle_iff.1 hw) rfl
  refine (hτ j w.proj w.2.2).symm.trans ?_
  rw [← h2]
  rfl

end Iteration

end ComplementaryLemmas
