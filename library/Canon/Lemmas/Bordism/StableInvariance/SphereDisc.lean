/-
A positive ball in the tube of a sphere.
-/
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap

/-!
# A ball in `S² × D²`

## Main results

* `Manifold.exists_sphereDiscBall`: an orientation-preserving partial diffeomorphism of `ℝ⁴`,
  defined everywhere, into `S² × ℝ²` with second coordinate of norm less than `1 / 2`.
-/

open Set Function Filter Topology Metric Module Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The inverse of an injective local diffeomorphism agrees near each value with the local
inverse. -/
theorem invFun_eventuallyEq_localInverse {E E' H H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [Nonempty M]
    {f : M → M'} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x) (hi : Injective f) :
    invFun f =ᶠ[𝓝 (f x)] hf.localInverse := by
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source] with y hy
  refine hi ?_
  rw [invFun_eq ⟨_, hf.localInverse_right_inv hy⟩, hf.localInverse_right_inv hy]

/-- An injective local diffeomorphism is a partial diffeomorphism defined everywhere. -/
theorem exists_partialDiffeomorph_of_injective {E E' H H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [Nonempty M]
    {f : M → M'} (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f) :
    ∃ Φ : PartialDiffeomorph I J M M' ∞, Φ.source = univ ∧ (Φ : M → M') = f :=
  ⟨{ toFun := f
     invFun := invFun f
     source := univ
     target := range f
     map_source' := fun x _ => ⟨x, rfl⟩
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun x _ => leftInverse_invFun hi x
     right_inv' := fun _ hy => invFun_eq hy
     open_source := isOpen_univ
     open_target := hf.isOpenMap.isOpen_range
     contMDiffOn_toFun := hf.contMDiff.contMDiffOn
     contMDiffOn_invFun := by
       rintro _ ⟨x, rfl⟩
       exact ((hf x).localInverse_contMDiffAt.congr_of_eventuallyEq
         (invFun_eventuallyEq_localInverse (hf x) hi)).contMDiffWithinAt },
    rfl, rfl⟩

/-- A positive ball in `S² × D²`. -/
theorem exists_sphereDiscBall :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) (EuclideanSpace ℝ
        (Fin 4)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞,
      Φ.source = univ ∧ (Orientation.euclidean 4).Preserves
        ((sphereOrientation 2).prod (Orientation.euclidean 2)) Φ ∧ ∀ v, ‖(Φ v).2‖ < 1 / 2 := by
  obtain ⟨σ, -, hσd, hσi, -, hσr, -⟩ := exists_neckShrink (n := 1) one_pos
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2)) := by simp
  let L : (EuclideanSpace ℝ (Fin 4)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.ofFinrankEq hfr
  let Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ :=
    { toFun := toSphere
      invFun := toPlane
      source := univ
      target := {v | (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1}
      map_source' := fun q _ => toSphere_third_ne q
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => toPlane_toSphere q
      right_inv' := fun _ hv => toSphere_toPlane hv
      open_source := isOpen_univ
      open_target := isOpen_ne_fun ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
        continuous_const
      contMDiffOn_toFun := contMDiff_toSphere.contMDiffOn
      contMDiffOn_invFun := fun _ hv => (contMDiffAt_toPlane hv).contMDiffWithinAt }
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w => (1 / 8 : ℝ) • σ w
  have hg : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ g :=
      fun w =>
    IsLocalDiffeomorphAt.comp _ _ (hσd w)
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := (EuclideanSpace ℝ (Fin 2)))
        (Units.mk0 (1 / 8 : ℝ) (by norm_num))).toDiffeomorph.isLocalDiffeomorph _)
  let f : EuclideanSpace ℝ (Fin 4) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace
      ℝ (Fin 2) := fun v => (toSphere (L v).1, g (L v).2)
  have hfd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ f := fun v => by
    have hL : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞ L := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact L.toDiffeomorph.isLocalDiffeomorph
    exact IsLocalDiffeomorphAt.comp _ _ (hL v) (IsLocalDiffeomorphAt.prodMap
      (⟨Ψ, mem_univ _, fun _ _ => rfl⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞
          toSphere
        (L v).1) (hg (L v).2))
  have hfi : Injective f := fun v w e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact L.injective (Prod.ext
      ((toPlane_toSphere _).symm.trans ((congrArg toPlane e1).trans (toPlane_toSphere _)))
      (hσi (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 8 : ℝ) ≠ 0) e2)))
  have hfn : ∀ v, ‖(f v).2‖ < 1 / 2 := fun v => by
    have : ‖σ (L v).2‖ < 2 := mem_ball_zero_iff.1 (hσr.subset ⟨_, rfl⟩)
    show ‖(1 / 8 : ℝ) • σ (L v).2‖ < 1 / 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  let o := (sphereOrientation 2).prod (Orientation.euclidean 2)
  let oE := Orientation.euclidean 4
  obtain ⟨F, hFd, hFi, hFn, hFo⟩ : ∃ F : EuclideanSpace ℝ (Fin 4) → Metric.sphere
      (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ F ∧ Injective F ∧
        (∀ v, ‖(F v).2‖ < 1 / 2) ∧ oE.Preserves o F := by
    rcases Orientation.preservesAt_or_neg oE o
      ((hfd 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact ⟨f, hfd, hfi, hfn, Orientation.preserves_of_connected hfd h⟩
    · let r : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4)) :=
          (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
      let D : (EuclideanSpace ℝ (Fin 4)) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), 𝓘(ℝ, EuclideanSpace ℝ
          (Fin 4))⟯ (EuclideanSpace ℝ (Fin 4)) := r.toContinuousLinearEquiv.toDiffeomorph
      have hr : oE.PreservesAt (-oE) r 0 := by
        refine ⟨r.toLinearEquiv, fun u => ?_, ?_⟩
        · have hd : HasFDerivAt (r : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
              (r.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] (EuclideanSpace ℝ
              (Fin 4))) 0 :=
            r.toContinuousLinearEquiv.hasFDerivAt
          exact (DFunLike.congr_fun hd.hasMFDerivAt.mfderiv u).symm
        · refine (Orientation.reindex_finCongr_self _ _).trans ?_
          refine (congrArg (fun F : (EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)) =>
            _root_.Orientation.map _ F BordismB.stdOrientation) ?_).trans
            (Orientation.map_smul_reflection_eq_neg
              (x := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))) (by simp) one_ne_zero
                  one_pos
              BordismB.stdOrientation)
          ext v : 1
          simp [r]
      have hfrd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ (f ∘ r) :=
          fun v =>
        IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph v) (hfd _)
      refine ⟨f ∘ r, hfrd, hfi.comp r.injective, fun v => hfn _,
        Orientation.preserves_of_connected hfrd (x₀ := 0) ?_⟩
      have hf0 : (-oE).PreservesAt o f (r 0) := by
        rw [map_zero]
        exact Orientation.preservesAt_neg_left_iff.2 h
      exact Orientation.PreservesAt.comp hf0 hr ((hfd _).contMDiffAt.mdifferentiableAt (by simp))
        (D.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨Φ, hΦs, hΦ⟩ := exists_partialDiffeomorph_of_injective hFd hFi
  exact ⟨Φ, hΦs, by rw [hΦ]; exact hFo, fun v => by rw [hΦ]; exact hFn v⟩

end Manifold
