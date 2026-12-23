/-
The surface of a Heegaard diagram orients the three-manifold.
-/
import Canon.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.DiagramOfTopological
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceCrossing
import Canon.Lemmas.FloerAnalysis.OrientedArea
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.SmoothSign
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.SurfacePush
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Orientations of three-manifolds read on Heegaard surfaces

The surface of a Heegaard diagram is oriented as the boundary of the lower handlebody.  So a
homeomorphism of the manifolds of two diagrams which near one point of the surface is over a
diffeomorphism of the surfaces with their orientations, and keeps the sides, has local degree one.
In dimension three it is homotopic to a diffeomorphism, which therefore preserves orientation.

## Main results

* `FloerAnalysis.TwoHandleLink.preserves_of_planeLift`: positive balls.
* `FloerAnalysis.TwoHandleLink.exists_diffeomorph_of_hasLocalSign`: homeomorphic oriented manifolds.
* `FloerAnalysis.TwoHandleLink.exists_diffeomorph_of_surface`: **the diffeomorphism.**
-/

open Set Filter Function Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TwoHandleLink

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Ball

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M} {ι : S → M} {ψ : E3 → M} {κ : ℂ → S}

/-- The plane of a positive ball around a point of a Heegaard surface is positive on it. -/
theorem det_planeLift_pos (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hi : Injective ψ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ψ) (h₁ : ∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0)
    (h₂ : ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) (hκ : ι ∘ κ = ψ ∘ MOV.plane) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨κ', hκ', hd, hne⟩ := MOV.exists_planeLift h hψ h₁ h₂
  obtain rfl : κ' = κ := funext fun w => h.isEmbedding.injective (congrFun (hκ'.trans hκ.symm) w)
  obtain ⟨c, c', hc, hc', hx⟩ := MOV.exists_isHeegaardCrossing_of_ball h hψ hi ho h₁ h₂ hκ hd
  have := h.frame c c' 1 1 1 (by rw [hc]; exact hne _ one_ne_zero)
    (by rw [hc']; exact hne _ Complex.I_ne_zero) hx
  rw [hc, hc'] at this
  rw [Units.val_one, Int.cast_one, one_mul] at this
  exact lt_of_lt_of_eq this (det_eq_im_conj_mul _).symm

/-- A ball around a point of a Heegaard surface whose plane is positive on it is positive. -/
theorem preserves_of_planeLift (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hi : Injective ψ) (h₁ : ∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0)
    (h₂ : ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) (hκ : ι ∘ κ = ψ ∘ MOV.plane)
    (hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 : ℂ →L[ℝ] ℂ).det) :
    (Manifold.Orientation.euclidean 3).Preserves o ψ := by
  have hbij : ∀ v, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ v) := fun v =>
    ((hψ v).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hC1 : ContMDiffOn (𝓡 3) (𝓡 3) 1 ψ univ := (hψ.contMDiff.of_le (by simp)).contMDiffOn
  have hext : ∀ {o : Manifold.Orientation (𝓡 3) M},
      (Manifold.Orientation.euclidean 3).PreservesAt o ψ 0 →
        (Manifold.Orientation.euclidean 3).Preserves o ψ := fun hp v =>
    Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ hC1 (fun y _ => hbij y) (mem_univ 0) hp (mem_univ v)
  refine hext ((Manifold.Orientation.preservesAt_or_neg _ o (hbij 0)).resolve_right fun hp => ?_)
  -- otherwise the mirror image is positive
  have hneg : (-(Manifold.Orientation.euclidean 3)).Preserves o ψ := by
    rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact hext hp
  have hpos := det_planeLift_pos (κ := κ ∘ fun w => -starRingEnd ℂ w) h
    (isLocalDiffeomorph_comp_equiv hψ mirrorFirst) (hi.comp mirrorFirst.injective)
    (hneg.comp preserves_mirrorFirst (hψ.contMDiff.mdifferentiable (by simp))
      (mirrorFirst.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp)))
    (fun v => by rw [comp_apply, h₁, mirrorFirst_two]) (fun v => by rw [comp_apply, h₂,
      mirrorFirst_two]) (by
      rw [← comp_assoc, hκ]
      funext w
      simp only [comp_apply]
      congr 1
      ext i
      fin_cases i <;> simp [MOV.plane_apply, mirrorFirst]
      ring)
  obtain ⟨κ', hκ', hd, -⟩ := MOV.exists_planeLift h hψ h₁ h₂
  obtain rfl : κ' = κ := funext fun w => h.isEmbedding.injective (congrFun (hκ'.trans hκ.symm) w)
  let R : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ)
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ' 0
  let L' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (κ' ∘ R) 0
  have hL : L' = L.comp R := by
    have hR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R 0 := R.differentiableAt.mdifferentiableAt
    have := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (g := κ') (0 : ℂ) (by rwa [map_zero]) hR
    rw [map_zero, mfderiv_eq_fderiv, R.fderiv] at this
    exact this
  have h1 : 0 < L'.det := hpos
  have h2 : 0 < L.det := hdet
  rw [hL, det_eq_im_conj_mul] at h1
  rw [det_eq_im_conj_mul] at h2
  simp [R] at h1 h2
  linarith

end Ball

attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- **Homeomorphic oriented three-manifolds.**  A homeomorphism of closed connected oriented
three-manifolds which keeps the sign of one map gives an orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_of_hasLocalSign {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [PreconnectedSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} (h : Y ≃ₜ M)
    {f : E3 → Y} {U : Set E3} (hU : IsOpen U) (h0 : (0 : E3) ∈ U) (hc : ContinuousOn f U)
    (hi : InjOn f U) (hs : o.HasLocalSign f 0 1) (hs' : oM.HasLocalSign (h ∘ f) 0 1) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o.Preserves oM Φ := by
  obtain ⟨Φ, -, hΦ⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic h isClosed_empty
    (empty_subset _)
  refine ⟨Φ, (o.preserves_or_neg_of_diffeomorph oM Φ).resolve_right fun hn => ?_⟩
  have hh : o.HomeomorphPreserves (-oM) h :=
    ((BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves Φ).1 hn).of_homotopic
      (m := 2) one_le_two hΦ
  have hneg := (hs.comp_homeomorphPreserves (hc.continuousAt (hU.mem_nhds h0))
    BoundarylessManifold.isInteriorPoint hh).neg
  rw [Manifold.Orientation.neg_neg] at hneg
  exact absurd (hs'.unique hU (h.continuous.comp_continuousOn hc) (h.injective.comp_injOn hi) h0
    hneg) (by norm_num)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
  [CompactSpace Y'] [ChartedSpace E3 Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The surface orients the manifold.**  Let the surfaces of two diagrams be identified with their
orientations, and a part of the manifold of the first diagram lie in a third manifold.  A
homeomorphism of the manifold of the second diagram onto the third one which near a point of the
surface is over the identification, with the two handlebodies on the same sides, gives an
orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_of_surface (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    {f : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (hf : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det)
    {W : TopologicalSpace.Opens Y} {e : W → M} (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (hei : Injective e)
    {oW : Manifold.Orientation (𝓡 3) W} (hoW : oW.Preserves o Subtype.val)
    (hoe : oW.Preserves oM e) (Φ : Y' ≃ₜ M) {A B : Set M} (hA : ∀ y, Φ y ∈ A ↔ y ∈ D'.lowerBody)
    (hB : ∀ y, Φ y ∈ B ↔ y ∈ D'.upperBody) {y₀ : W} (hy₀ : (y₀ : Y) ∈ range D.inclusion)
    (hloc : ∀ᶠ y in 𝓝 y₀, (e y ∈ A ↔ (y : Y) ∈ D.lowerBody) ∧
      (e y ∈ B ↔ (y : Y) ∈ D.upperBody) ∧
      ∀ x, D.inclusion x = y → Φ (D'.inclusion (f x)) = e y) :
    ∃ Ψ : Y' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o'.Preserves oM Ψ := by
  have hι := D.isDiagram.complexStructure
  have hι' := D'.isDiagram.complexStructure
  obtain ⟨x₀, hx₀⟩ := hy₀
  -- the collars and a small ball
  obtain ⟨C, hC, hCi, hC0, hCl, hCu⟩ := FurtherNotions.KnotFloer.exists_surfaceCollar D
  obtain ⟨C', hC', hCi', hC0', hCl', hCu'⟩ := FurtherNotions.KnotFloer.exists_surfaceCollar D'
  obtain ⟨ψ, hψ, hψi, hψo, -, hψN, hψ₁, hψ₂⟩ := exists_ball_at_surface hι x₀ (inter_mem
    (hx₀ ▸ W.isOpenEmbedding'.image_mem_nhds.2 hloc)
    (hC0 x₀ ▸ hC.isOpenMap.range_mem_nhds (x₀, 0)))
  choose w hw hwψ using fun v => (hψN (mem_range_self v)).1
  choose G hG using fun v => (hψN (mem_range_self v)).2
  obtain ⟨κ, hκ, hκd, -⟩ := MOV.exists_planeLift hι hψ hψ₁ hψ₂
  have hκpos := det_planeLift_pos hι hψ hψi hψo hψ₁ hψ₂ hκ
  -- the ball of the other manifold over the same part of the surface
  have hCG : C ∘ G = ψ := funext hG
  have hGc : Continuous G := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    hC.contMDiff.continuous hCi hC.isOpenMap).isEmbedding.continuous_iff.2
      (hCG ▸ hψ.contMDiff.continuous)
  have hGd : IsLocalDiffeomorph (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ G := fun v =>
    .of_comp_left hGc.continuousAt (hC _) (hCG ▸ hψ v)
  have hGp : ∀ z, G (MOV.plane z) = (κ z, 0) := fun z =>
    hCi ((hG _).trans ((congrFun hκ z).symm.trans (hC0 _).symm))
  let ψ' : E3 → Y' := fun v => C' (f (G v).1, (G v).2)
  have hψ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ' := fun v =>
    ((hGd v).comp _ _ ((f.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph _)).comp _ _
      (hC' _)
  have hψi' : Injective ψ' := fun v v' h => by
    have h' := hCi' h
    refine hψi ?_
    rw [← hG, ← hG, show G v = G v' from Prod.ext (f.injective (congrArg Prod.fst h'))
      (congrArg Prod.snd h' :)]
  have hψ₁' : ∀ v, ψ' v ∈ D'.lowerBody ↔ v 2 ≤ 0 := fun v => by
    rw [← hψ₁, ← hG]
    exact (hCl' _ _).trans (hCl _ _).symm
  have hψ₂' : ∀ v, ψ' v ∈ D'.upperBody ↔ 0 ≤ v 2 := fun v => by
    rw [← hψ₂, ← hG]
    exact (hCu' _ _).trans (hCu _ _).symm
  have hκ' : ∀ z, D'.inclusion (f (κ z)) = ψ' (MOV.plane z) := fun z => by
    show _ = C' (f (G (MOV.plane z)).1, (G (MOV.plane z)).2)
    rw [hGp, hC0']
  have hψo' : (Manifold.Orientation.euclidean 3).Preserves o' ψ' := by
    refine preserves_of_planeLift (κ := f ∘ κ) hι' hψ' hψi' hψ₁' hψ₂' (funext hκ') ?_
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0
    let Df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ 0)
    have hdet : 0 < (Df.comp L).det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (hf (κ 0)) hκpos
    rw [mfderiv_comp (0 : ℂ) (f.contMDiff.mdifferentiable (by simp) _) hκd]
    exact hdet
  -- the two balls in the third manifold
  have hd : ∀ᶠ v in 𝓝 (0 : E3), ContinuousAt ψ' v :=
    Eventually.of_forall fun v => hψ'.contMDiff.continuous.continuousAt
  have hs' : o'.HasLocalSign ψ' 0 1 := Manifold.Orientation.hasLocalSign_of_preservesAt (hψo' 0)
    (hψ'.mdifferentiable (by simp) 0) hd
  have hwψ' : Subtype.val ∘ w = ψ := funext hwψ
  have hwc : Continuous w := IsEmbedding.subtypeVal.continuous_iff.2
    (hwψ' ▸ hψ.contMDiff.continuous)
  have hWl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : W → Y) :=
    Manifold.isLocalDiffeomorph_subtype_val W
  have hwd : MDifferentiableAt (𝓡 3) (𝓡 3) w 0 := (IsLocalDiffeomorphAt.of_comp_left
    hwc.continuousAt (hWl _) (hwψ' ▸ hψ 0)).mdifferentiableAt (by simp)
  have hwi : Injective w := .of_comp (hwψ' ▸ hψi)
  have hs : oM.HasLocalSign (e ∘ w) 0 1 := by
    have hwo : (Manifold.Orientation.euclidean 3).PreservesAt oW w 0 :=
      .of_comp_left (hoW _) (hwψ' ▸ hψo 0) (hWl.mdifferentiable (by simp) _) hwd
    exact Manifold.Orientation.hasLocalSign_of_preservesAt ((hoe _).comp hwo
      (he.mdifferentiable (by simp) _) hwd) ((he.mdifferentiable (by simp) _).comp 0 hwd)
      (Eventually.of_forall fun v => (he.continuous.comp hwc).continuousAt)
  have := hι'.isHeegaardSplitting.connectedSpace
  refine exists_diffeomorph_of_hasLocalSign Φ isOpen_univ (mem_univ _)
    hψ'.contMDiff.continuous.continuousOn hψi'.injOn hs' ?_
  refine BorderedFloer.Gluing.hasLocalSign_of_eq_on_plane (A := A) (B := B) isOpen_univ (mem_univ _)
    (he.continuous.comp hwc).continuousOn (hei.comp hwi).injOn isOpen_univ (mem_univ _)
    (Φ.continuous.comp hψ'.contMDiff.continuous).continuousOn
    (fun v _ => (hw v).1.trans (by rw [hwψ, hψ₁])) (fun v _ => (hw v).2.1.trans (by rw [hwψ, hψ₂]))
    (fun v _ => (hA _).trans (hψ₁' v)) (fun v _ => (hB _).trans (hψ₂' v))
    (Eventually.of_forall fun v hv => ?_) hs
  have hvp : v = MOV.plane ⟨v 0, v 1⟩ := by
    rw [MOV.plane_apply]
    ext i
    fin_cases i <;> simp [hv]
  refine Eq.trans ?_ ((hw v).2.2 (κ ⟨v 0, v 1⟩) ?_)
  · rw [comp_apply, hκ', ← hvp]
  · rw [hwψ]
    exact (congrFun hκ _).trans (congrArg ψ hvp.symm)

end FloerAnalysis.TwoHandleLink
end
