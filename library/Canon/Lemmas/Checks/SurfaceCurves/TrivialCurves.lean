/-
The trivial components of a link in a surface are the contractible ones.
-/
import Canon.Lemmas.Checks.SurfaceCurves.BoundaryDiscs
import Canon.Lemmas.Export.Skein.CurveInDisc
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Lemmas.Surface.NormalCurve.FilledExists

/-!
# Trivial and contractible curves of a smooth surface

Przytycki (Fundamentals of Kauffman bracket skein modules, Theorem 3.1) describes a basis of the
skein module of an `I`-bundle over a surface `F`, orientable or not, as the links in `F` without
contractible components, and in its proof as the links without trivial components.  The
definition `Surface.IsSmoothMulticurve` asks that no component bounds a smooth disc.  This file
proves that the three conditions agree on every surface, orientable or not, compact or not, with
or without boundary.

## Main statements

* `Checks.exists_isOrientableB_opens`: an embedded disc of a surface has an orientable
  neighbourhood.
* `Checks.boundsSmoothDisk_iff_isContractibleCurve`: a smooth simple closed curve bounds a
  smooth disc exactly when it is null-homotopic.
* `Checks.isSmoothMulticurve_iff_not_isContractibleCurve`: smooth multicurves are the finite
  disjoint unions of smooth simple closed curves without contractible components.
-/

open scoped Manifold ContDiff
open Set Metric Topology TopologicalSpace Surface

noncomputable section

namespace Checks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

open Manifold.TwistedIBundle in
/-- An embedded disc of a surface has an orientable neighbourhood: it lifts to the orientation
double cover, whose projection is injective near the lift. -/
theorem exists_isOrientableB_opens {f : closedBall (0 : ℂ) 1 → S} (hf : IsEmbedding f) :
    ∃ U : Opens S, range f ⊆ U ∧ Manifold.IsOrientableB (𝓡∂ 2) U := by
  have : IsManifold (𝓡∂ 2) 1 S := .of_le (n := ∞) (by simp)
  have hc : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have := hc.contractibleSpace ⟨0, by simp⟩
  have := Convex.locallyPathConnectedSpace ℂ hc
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨ξ, hξ⟩ := Cover.surjective_proj (I := 𝓡∂ 2) (f ⟨0, by simp⟩)
  have hp := Cover.isCoveringMap_proj (I := 𝓡∂ 2) (S := S)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ _ ξ hξ
  have hFp : ∀ z, Cover.proj (F z) = f z := fun z => congrFun hF z
  have hinj : InjOn (Cover.proj (I := 𝓡∂ 2) (S := S)) (range F) := by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
    rw [hFp, hFp] at h
    exact congrArg F (hf.injective h)
  obtain ⟨O, hO, hFO, hOi⟩ := hinj.exists_isOpen_superset (isCompact_range F.continuous)
    (fun _ _ => Cover.continuous_proj.continuousAt) fun ζ _ => by
      obtain ⟨e, he, hep⟩ := hp.isLocalHomeomorph ζ
      exact ⟨e.source, e.open_source.mem_nhds he, hep ▸ e.injOn⟩
  have he : IsOpenEmbedding fun ζ : O => Cover.proj (ζ : Cover (𝓡∂ 2) S) :=
    (hp.isLocalHomeomorph.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      |>.isOpenEmbedding_of_injective (injOn_iff_injective.1 hOi)
  refine ⟨⟨_, he.isOpen_range⟩, ?_, .of_continuous_injective (I' := 𝓡∂ 2)
    (f := fun u => (he.toHomeomorph.symm u : Cover (𝓡∂ 2) S)) ?_ ?_ ⟨Cover.orientation⟩⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨⟨F z, hFO (mem_range_self z)⟩, hFp z⟩
  · exact continuous_subtype_val.comp he.toHomeomorph.symm.continuous
  · exact Subtype.val_injective.comp he.toHomeomorph.symm.injective

/-- **Trivial and contractible curves are the same.**  On a smooth surface, orientable or not,
compact or not, with or without boundary, a smooth simple closed curve bounds a smooth disc
exactly when it is null-homotopic. -/
theorem boundsSmoothDisk_iff_isContractibleCurve {C : Set S} (hC : IsSmoothSimpleClosedCurve C) :
    BoundsSmoothDisk C ↔ IsContractibleCurve C := by
  refine ⟨BoundsSmoothDisk.isContractibleCurve, fun h => ?_⟩
  obtain ⟨γ, hsm, hper, himm, hinj, hint, rfl⟩ := hC
  -- a disc bounded by the curve and an orientable neighbourhood of it
  obtain ⟨f, hf, hfC⟩ := boundsDisk_iff_isContractibleCurve.2 h
  obtain ⟨U, hfU, ⟨o⟩⟩ := exists_isOrientableB_opens hf
  have hγf : ∀ t, γ t ∈ range f := fun t => by
    obtain ⟨z, -, hz⟩ := hfC.ge (mem_range_self t)
    exact ⟨z, hz⟩
  have hsys : IsCurveSystem fun (_ : Fin 1) t => (⟨γ t, hfU (hγf t)⟩ : U) := by
    refine IsCurveSystem.of_coe_opens ⟨fun _ => hsm, fun _ => hper, fun _ t h0 => ?_,
      fun i j t t' h => ⟨Subsingleton.elim i j, hinj t t' h⟩, fun _ => hint⟩
    have h1 := himm t
    rw [h0] at h1
    exact one_ne_zero (α := ℝ) (h1 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
  -- in the neighbourhood the curve is contracted along the disc
  let w : ℝ → closedBall (0 : ℂ) 1 := fun t => hf.toHomeomorph.symm ⟨γ t, hγf t⟩
  have hw : Continuous w := hf.toHomeomorph.symm.continuous.comp (hsm.continuous.subtype_mk _)
  have hwf : ∀ t, f (w t) = γ t := fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨γ t, hγf t⟩)
  let r : ℝ → ℝ := fun u => projIcc (0 : ℝ) 1 zero_le_one (1 - u)
  have hr : Continuous r := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have hrw : ∀ u t, r u • (w t : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u t => by
    have hu : r u ∈ Icc (0 : ℝ) 1 := Subtype.prop _
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hu.1]
    exact mul_le_one₀ hu.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 (w t).2)
  have hnull : LoopHomotopic (fun t => (⟨γ t, hfU (hγf t)⟩ : U))
      fun _ => ⟨f ⟨0, by simp⟩, hfU (mem_range_self _)⟩ := by
    refine ⟨fun p => ⟨f ⟨r p.1 • (w p.2 : ℂ), hrw p.1 p.2⟩, hfU (mem_range_self _)⟩,
      (hf.continuous.comp (Continuous.subtype_mk ?_ _)).subtype_mk _, fun t => ?_, fun t => ?_,
      fun u t => ?_⟩
    · exact (hr.comp continuous_fst).smul
        (continuous_subtype_val.comp (hw.comp continuous_snd))
    · simp [r, hwf]
    · simp [r]
    · simp [w, hper t]
  have hdisc := Export.boundsSmoothDisk_of_image_val_opens
    ((hsys.boundsSmoothDisk_range_iff o 0).2 ⟨_, hnull⟩)
  rwa [← range_comp] at hdisc

/-- **Links without contractible components.**  A subset of a surface, orientable or not, is a
smooth multicurve exactly when it is the union of finitely many disjoint smooth simple closed
curves none of which is contractible. -/
theorem isSmoothMulticurve_iff_not_isContractibleCurve {C : Set S} :
    IsSmoothMulticurve C ↔ ∃ (n : ℕ) (c : Fin n → Set S),
      (∀ i, IsSmoothSimpleClosedCurve (c i) ∧ ¬ IsContractibleCurve (c i)) ∧
      Pairwise (Function.onFun Disjoint c) ∧ C = ⋃ i, c i :=
  exists_congr fun _ => exists_congr fun _ => and_congr_left' <| forall_congr' fun _ =>
    and_congr_right fun h => not_congr (boundsSmoothDisk_iff_isContractibleCurve h)

end Checks
