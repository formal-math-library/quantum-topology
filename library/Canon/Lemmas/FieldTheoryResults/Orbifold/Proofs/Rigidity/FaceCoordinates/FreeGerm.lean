/-
The coordinates at a free face read in its collar.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CommonCrossing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeCollar

/-!
# A free face in its collar

Around the barycentre of a free face a chart that is once differentiable up to the face is a germ
on half space in the coordinates of the collar over a smooth chart of the surface tangent to the
face.  This germ keeps the plane, fixes it to first order and goes up.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_faceGerm`
-/

open Set Filter Metric Function
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- A half ball is a neighbourhood of its centre in the half space. -/
theorem half_mem_nhdsWithin (R : ℝ) (hR : 0 < R) :
    ball (0 : ℝ × ℝ × ℝ) R ∩ {w | 0 ≤ w.2.2} ∈ 𝓝[{w : ℝ × ℝ × ℝ | 0 ≤ w.2.2}] 0 :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hR)) self_mem_nhdsWithin

/-- A half ball has unique derivatives. -/
theorem uniqueDiffOn_halfBall (R : ℝ) :
    UniqueDiffOn ℝ (ball (0 : ℝ × ℝ × ℝ) R ∩ {w | 0 ≤ w.2.2}) := by
  have h := uniqueDiffOn_ball_inter true (0 : ℝ × ℝ × ℝ) R
  simpa [halfSpace] using h

variable {F X : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {c : EuclideanHalfSpace 1 × F → X}

/-- **A free face in its collar.** -/
theorem exists_faceGerm
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    {M : ℝ × ℝ × ℝ → X} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hM : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 M (ball 0 R₀ ∩ {w | 0 ≤ w.2.2}))
    (hMb : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) M
      (ball 0 R₀ ∩ {w | 0 ≤ w.2.2}) 0))
    {g₀ : ℝ × ℝ → F} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0)
    (hgb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0))
    (hplane : ∀ᶠ z : ℝ × ℝ in 𝓝 0, M (z.1, z.2, 0) = c (Manifold.halfLineMk 0, g₀ z)) :
    ∃ (Φg : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) F ∞) (g : ℝ × ℝ → F) (Rg R : ℝ)
      (coord : X → ℝ × ℝ × ℝ) (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ),
      0 < Rg ∧ 0 < R ∧ R ≤ R₀ ∧ EqOn g Φg Φg.source ∧ closedBall 0 Rg ⊆ Φg.source ∧
      g 0 = g₀ 0 ∧ mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0 ∧
      (∀ p ∈ ball (0 : ℝ × ℝ × ℝ) Rg, 0 ≤ p.2.2 → coord (collarChart c g p) = p) ∧
      IsOpen (collarChart c g '' (ball (0 : ℝ × ℝ × ℝ) Rg ∩ {p | 0 ≤ p.2.2})) ∧
      (∀ x ∈ collarChart c g '' (ball (0 : ℝ × ℝ × ℝ) Rg ∩ {p | 0 ≤ p.2.2}),
        ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ coord x) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (collarChart c g)
        (ball (0 : ℝ × ℝ × ℝ) Rg ∩ {p | 0 ≤ p.2.2}) ∧
      (∀ p ∈ ball (0 : ℝ × ℝ × ℝ) Rg, 0 < p.2.2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (collarChart c g) p) ∧
      ContDiffOn ℝ 1 (coord ∘ M) (ball 0 R ∩ {w | 0 ≤ w.2.2}) ∧ coord (M 0) = 0 ∧
      (∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R, w.2.2 = 0 → (coord (M w)).2.2 = 0) ∧
      (∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ w.2.2 → coord (M w) ∈ ball 0 Rg ∧
        0 ≤ (coord (M w)).2.2 ∧ collarChart c g (coord (M w)) = M w) ∧
      HasFDerivWithinAt (coord ∘ M) D {w : ℝ × ℝ × ℝ | 0 ≤ w.2.2} 0 ∧
      (∀ a b, D (a, b, 0) = (a, b, 0)) ∧ 0 < (D (0, 0, 1)).2.2 := by
  obtain ⟨g, φ, ψ, hloc, hφ0, -, hφc, hφd, -, hgφ⟩ := exists_smooth_tangent_germ hg hgb
  obtain ⟨Φg, h0g, hΦg⟩ := id hloc
  obtain ⟨Rg, hRg, hRgsrc⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Φg.open_source.mem_nhds h0g)
  obtain ⟨coord, hcoord, hopen, hsm, hC, hCi⟩ :=
    exists_collar_coordinates hc hinj Φg hΦg hRgsrc
  set H : Set (ℝ × ℝ × ℝ) := {w | 0 ≤ w.2.2}
  set C := collarChart c g
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ ball 0 Rg ∩ H := ⟨mem_ball_self hRg, le_refl (0 : ℝ)⟩
  have hgg : g 0 = g₀ 0 := by rw [← hgφ.self_of_nhds.1, hφ0]
  have hM0 : M 0 = C 0 := by
    have h := hplane.self_of_nhds
    simp only [Prod.fst_zero, Prod.snd_zero, ← hgg] at h
    exact h
  have hdg : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0 := by
    have hev : g₀ =ᶠ[𝓝 0] g ∘ φ := hgφ.mono fun z hz => hz.1.symm
    have hg' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (φ 0) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) := by
      rw [hφ0]
      exact (hloc.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hev.mfderiv_eq, (hg'.comp 0 hφd.hasFDerivAt.hasMFDerivAt).mfderiv]
    exact (ContinuousLinearMap.comp_id _).symm
  -- the radius
  have hVin : ∀ᶠ w in 𝓝[ball (0 : ℝ × ℝ × ℝ) R₀ ∩ H] 0, M w ∈ C '' (ball 0 Rg ∩ H) :=
    (hM.continuousOn 0 ⟨mem_ball_self hR₀, le_refl (0 : ℝ)⟩).tendsto.eventually_mem
      (hopen.mem_nhds (hM0 ▸ mem_image_of_mem _ h0))
  rw [eventually_nhdsWithin_iff] at hVin
  have hpl : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, M (w.1, w.2.1, 0) =
      c (Manifold.halfLineMk 0, g₀ (w.1, w.2.1)) ∧ g (φ (w.1, w.2.1)) = g₀ (w.1, w.2.1) ∧
        ‖φ (w.1, w.2.1)‖ < Rg := by
    have ht : Tendsto (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) :=
      (show Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1) by fun_prop).tendsto' 0 0 rfl
    have hn : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖φ z‖ < Rg :=
      (hφc.continuousAt.norm).eventually (gt_mem_nhds (by simpa [hφ0] using hRg))
    exact ht.eventually (hplane.and ((hgφ.mono fun z hz => hz.1).and hn))
  obtain ⟨R, hR, hRR, hwin, hwpl⟩ : ∃ R > (0 : ℝ), R ≤ R₀ ∧
      (∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R, w ∈ ball 0 R₀ ∩ H → M w ∈ C '' (ball 0 Rg ∩ H)) ∧
      ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R, w.2.2 = 0 → coord (M w) =
        ((φ (w.1, w.2.1)).1, (φ (w.1, w.2.1)).2, 0) := by
    obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff_ball.1 (hVin.and hpl)
    refine ⟨min R R₀, lt_min hR hR₀, min_le_right _ _,
      fun w hw => (h w (ball_subset_ball (min_le_left _ _) hw)).1, fun w hw hw0 => ?_⟩
    obtain ⟨-, h1, h2, h3⟩ := h w (ball_subset_ball (min_le_left _ _) hw)
    rw [show w = (w.1, w.2.1, 0) from Prod.ext rfl (Prod.ext rfl hw0), h1, ← h2]
    refine hcoord ((φ (w.1, w.2.1)).1, (φ (w.1, w.2.1)).2, 0) ?_ le_rfl
    rw [mem_ball_zero_iff]
    simpa [Prod.norm_def] using h3
  have hsubR : ball (0 : ℝ × ℝ × ℝ) R ∩ H ⊆ ball 0 R₀ ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball hRR)
  have hback : ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ w.2.2 → coord (M w) ∈ ball 0 Rg ∧
      0 ≤ (coord (M w)).2.2 ∧ C (coord (M w)) = M w := fun w hw hw0 => by
    obtain ⟨p, ⟨hp, hp0⟩, he⟩ := hwin w hw ⟨ball_subset_ball hRR hw, hw0⟩
    rw [← he, hcoord p hp hp0]
    exact ⟨hp, hp0, rfl⟩
  have hMR : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 M (ball 0 R ∩ H) := hM.mono hsubR
  have hΦc : ContDiffOn ℝ 1 (coord ∘ M) (ball 0 R ∩ H) := fun w hw =>
    contMDiffWithinAt_iff_contDiffWithinAt.1
      (((hsm _ (hwin w hw.1 (hsubR hw))).of_le (by simp)).comp_contMDiffWithinAt w (hMR w hw))
  have h0R : (0 : ℝ × ℝ × ℝ) ∈ ball 0 R ∩ H := ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  have hd := ((hΦc 0 h0R).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  set D := fderivWithin ℝ (coord ∘ M) (ball 0 R ∩ H) 0
  have hΦ0 : coord (M 0) = 0 := by rw [hM0]; exact hcoord 0 h0.1 h0.2
  have hDH : HasFDerivWithinAt (coord ∘ M) D H 0 :=
    hd.mono_of_mem_nhdsWithin (half_mem_nhdsWithin R hR)
  have hfix : ∀ a b, D (a, b, 0) = (a, b, 0) := by
    set up : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
    have h1 : HasFDerivAt ((coord ∘ M) ∘ up) (D.comp up) (0 : ℝ × ℝ) :=
      hasFDerivWithinAt_univ.1 ((by simpa using hDH :
        HasFDerivWithinAt (coord ∘ M) D H (up 0)).comp (0 : ℝ × ℝ)
          up.hasFDerivAt.hasFDerivWithinAt fun u _ => le_refl (0 : ℝ))
    have h2 : HasFDerivAt (fun u : ℝ × ℝ => up (φ u))
        (up.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (0 : ℝ × ℝ) :=
      (show HasFDerivAt up up (φ 0) from up.hasFDerivAt).comp 0 hφd.hasFDerivAt
    have hev : (coord ∘ M) ∘ up =ᶠ[𝓝 0] fun u => up (φ u) := by
      filter_upwards [(up.continuous.tendsto' 0 0 (map_zero up)).eventually
        (eventually_mem_set.2 (ball_mem_nhds (0 : ℝ × ℝ × ℝ) hR))] with u hu
      exact hwpl (up u) hu rfl
    intro a b
    have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L (a, b))
      (h1.unique (h2.congr_of_eventuallyEq hev))
    simpa [up] using this
  refine ⟨Φg, g, Rg, R, coord, D, hRg, hR, hRR, hΦg, hRgsrc, hgg, hdg, hcoord, hopen, hsm, hC, hCi,
    hΦc, hΦ0, fun w hw hw0 => by rw [hwpl w hw hw0], hback, hDH, hfix, ?_⟩
  -- the derivative goes up
  have hDinj : Injective D := by
    have hCd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C (ball 0 Rg ∩ H)
        ((coord ∘ M) 0) := by
      rw [show (coord ∘ M) 0 = 0 from hΦ0]
      exact (hC 0 h0).mdifferentiableWithinAt (by simp)
    have hcomp := hCd.hasMFDerivWithinAt.comp 0 hd.hasMFDerivWithinAt
      fun w hw => ⟨(hback w hw.1 hw.2).1, (hback w hw.1 hw.2).2.1⟩
    have hM' := hcomp.congr_of_eventuallyEq (f₁ := M)
      (eventually_nhdsWithin_of_forall fun w hw => ((hback w hw.1 hw.2).2.2).symm)
      ((hback 0 h0R.1 h0R.2).2.2).symm
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (ball (0 : ℝ × ℝ × ℝ) R ∩ H) 0 :=
      (uniqueDiffOn_halfBall R 0 h0R).uniqueMDiffWithinAt
    have hMd := ((hM 0 (hsubR h0R)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt.mono
      hsubR
    intro x y hxy
    refine hMb ?_
    rw [← hMd.mfderivWithin hu, hM'.mfderivWithin hu]
    exact congrArg (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C (ball 0 Rg ∩ H)
      ((coord ∘ M) 0)) hxy
  have hne : (D (0, 0, 1)).2.2 ≠ 0 := fun h => by
    have he : D (0, 0, 1) = D ((D (0, 0, 1)).1, (D (0, 0, 1)).2.1, 0) := by
      rw [hfix]
      exact Prod.ext rfl (Prod.ext rfl h)
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hDinj he)
  refine lt_of_le_of_ne ?_ (Ne.symm hne)
  -- a limit of quotients that are not negative
  have hline : HasDerivWithinAt (fun s : ℝ => (coord (M (0, 0, s))).2.2) (D (0, 0, 1)).2.2
      (Ici 0) 0 := by
    have hs : HasDerivWithinAt (fun s : ℝ => ((0, 0, s) : ℝ × ℝ × ℝ)) (0, 0, 1) (Ici 0) 0 :=
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_const 0 (0 : ℝ)).prodMk
        (hasDerivAt_id 0))).hasDerivWithinAt
    have hDH' : HasFDerivWithinAt (coord ∘ M) D H ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := hDH
    have h3 : HasFDerivWithinAt (fun w => (coord (M w)).2.2)
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp D) H
        ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasFDerivWithinAt
          ((0 : ℝ), (0 : ℝ), (0 : ℝ)) hDH'
    exact h3.comp_hasDerivWithinAt 0 hs fun s (hs : 0 ≤ s) => hs
  have hne' : (𝓝[Ici (0 : ℝ) \ {0}] 0).NeBot := by
    rw [Ici_sdiff_left]
    exact nhdsGT_neBot 0
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hline) ?_
  have hbl : ∀ᶠ s in 𝓝 (0 : ℝ), ((0, 0, s) : ℝ × ℝ × ℝ) ∈ ball 0 R :=
    (show Continuous fun s : ℝ => ((0, 0, s) : ℝ × ℝ × ℝ) by fun_prop).continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (mem_ball_self hR))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hbl] with s hs hs'
  rw [slope_def_field]
  refine div_nonneg ?_ (by simpa using hs.1)
  have h00 : (coord (M (0, 0, 0))).2.2 = 0 := by
    rw [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl, hΦ0]
    rfl
  rw [h00, sub_zero]
  exact (hback _ hs' hs.1).2.1

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
