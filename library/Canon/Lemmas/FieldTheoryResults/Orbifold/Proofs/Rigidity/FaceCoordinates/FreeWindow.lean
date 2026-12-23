/-
The end of a trace to a free face in the coordinates of a collar.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CommonCrossing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeShift

/-!
# A window at a free end

A trace to a face whose point runs along a segment of a collar over the barycentre is, in the
coordinates of the collar and near its end, a curve along the axis with falling depth, framed by
the first direction.

Route: the germ of the face in the collar goes up, so the depth falls at the end, hence near it.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.mfderiv_curve_eq`: curves with one image.
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_freeWindow`: the window.
-/

open Set Filter Metric Function
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- Two maps send the velocities of two curves with one image to one vector. -/
theorem mfderiv_curve_eq {f g : ℝ × ℝ × ℝ → X} {x y : ℝ → ℝ × ℝ × ℝ} {x' y' : ℝ × ℝ × ℝ}
    {s : Set ℝ} {u : ℝ} (hs : UniqueDiffWithinAt ℝ s u) (hus : u ∈ s)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (x u))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g (y u))
    (hx : HasDerivWithinAt x x' s u) (hy : HasDerivWithinAt y y' s u)
    (h : f ∘ x =ᶠ[𝓝[s] u] g ∘ y) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (x u) x' : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g (y u) y' := by
  have h1 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt u hx.hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := hg.hasMFDerivAt.comp_hasMFDerivWithinAt u hy.hasFDerivWithinAt.hasMFDerivWithinAt
  have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs
  have e := (h2.congr_of_eventuallyEq h (h.self_of_nhdsWithin hus)).mfderivWithin hu
  rw [h1.mfderivWithin hu] at e
  have hv : ∀ v : ℝ × ℝ × ℝ, ContinuousLinearMap.toSpanSingleton ℝ v (1 : ℝ) = v := fun v => by
    simp
  have e' : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (x u)
      (ContinuousLinearMap.toSpanSingleton ℝ x' (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g (y u)
        (ContinuousLinearMap.toSpanSingleton ℝ y' (1 : ℝ)) :=
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1) e
  rwa [hv, hv] at e'

/-- **A window at a free end.** -/
theorem exists_freeWindow {Tc C : ℝ × ℝ × ℝ → X} {j : Fin 4} {K : Set (ℝ × ℝ × ℝ)}
    {z n : ℝ → ℝ × ℝ × ℝ} (hz : IsLegTrace K j 1 z n) (hend : z 1 = faceDiffeo j 0)
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R Rg : ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ (ball 0 R ∩ {w | 0 ≤ w.2.2})) (hΦ0 : Φ 0 = 0)
    (hM : ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ w.2.2 → Φ w ∈ ball (0 : ℝ × ℝ × ℝ) Rg ∧
      0 ≤ (Φ w).2.2 ∧ C (Φ w) = Tc (faceDiffeo j w))
    (hinj : InjOn C (ball (0 : ℝ × ℝ × ℝ) Rg ∩ {w | 0 ≤ w.2.2}))
    (hC : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) Rg, 0 < p.2.2 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C p ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C p))
    {D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hD : HasFDerivWithinAt Φ D {w : ℝ × ℝ × ℝ | 0 ≤ w.2.2} 0)
    (hfix : ∀ a b, D (a, b, 0) = (a, b, 0)) (hpos : 0 < (D (0, 0, 1)).2.2)
    {Γ : ℝ → X} {Θ : ℝ → EuclideanSpace ℝ (Fin (2 + 1))}
    (hΓ : ∀ u ∈ Ico (0 : ℝ) 1, Tc (z u) = Γ u)
    (hΘ : ∀ u ∈ Ico (0 : ℝ) 1,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Tc (z u) (n u) : EuclideanSpace ℝ (Fin (2 + 1))) =
        Θ u)
    (hcol : ∀ ε > (0 : ℝ), ∀ᶠ u in 𝓝[<] (1 : ℝ), ∃ s ∈ Ioo 0 ε, Γ u = C (0, 0, s) ∧
      Θ u = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C ((0 : ℝ), (0 : ℝ), s)
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
    (hRg : 0 < Rg) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁R : R₁ ≤ R) (hR₂ : 0 < R₂) :
    ∃ (σ : ℝ → ℝ) (l₀ : ℝ), 0 < l₀ ∧ l₀ < 1 ∧ ContDiffOn ℝ 1 σ (Icc l₀ 1) ∧ σ 1 = 0 ∧
      (∀ u ∈ Icc l₀ 1, derivWithin σ (Icc l₀ 1) u < 0 ∧ σ u < R₂ ∧
        (faceDiffeo j).symm (z u) ∈ ball (0 : ℝ × ℝ × ℝ) R₁ ∧
        0 ≤ ((faceDiffeo j).symm (z u)).2.2) ∧
      ∀ u ∈ Ico l₀ 1, 0 < σ u ∧ 0 < ((faceDiffeo j).symm (z u)).2.2 ∧
        Φ ((faceDiffeo j).symm (z u)) = (0, 0, σ u) ∧
        DifferentiableAt ℝ Φ ((faceDiffeo j).symm (z u)) ∧
        fderiv ℝ Φ ((faceDiffeo j).symm (z u)) (faceInverse j (n u)) = (1, 0, 0) ∧
        Γ u = C (0, 0, σ u) ∧
        Θ u = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C ((0 : ℝ), (0 : ℝ), σ u)
          ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  set H : Set (ℝ × ℝ × ℝ) := {w | 0 ≤ w.2.2}
  set w : ℝ → ℝ × ℝ × ℝ := fun u => (faceDiffeo j).symm (z u) with hw
  have hwC : ContDiffOn ℝ 1 w (Icc 0 1) :=
    ((faceDiffeo j).symm.contMDiff.contDiff.of_le (by simp)).comp_contDiffOn hz.contDiffOn
  have hw1 : w 1 = 0 := by simp only [hw, hend, Diffeomorph.symm_apply_apply]
  have hwd : ∀ u ∈ Ico (0 : ℝ) 1, 0 < (w u).2.2 := fun u hu => by
    show 0 < 4 * DualModel.bary (z u) j
    linarith [hz.mem u hu j]
  have hwH : ∀ u ∈ Icc (0 : ℝ) 1, w u ∈ H := fun u hu => by
    rcases hu.2.lt_or_eq with h | rfl
    · exact (hwd u ⟨hu.1, h⟩).le
    · show 0 ≤ (w 1).2.2
      rw [hw1]
      rfl
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hball : ∀ᶠ u in 𝓝[Icc 0 1] (1 : ℝ), w u ∈ ball (0 : ℝ × ℝ × ℝ) R₁ :=
    ((hwC.continuousOn 1 h01).tendsto.eventually_mem (by rw [hw1]; exact ball_mem_nhds 0 hR₁))
  set σ : ℝ → ℝ := fun u => (Φ (w u)).2.2 with hσdef
  -- an interval where the curve is in the domain
  obtain ⟨a, ha, haball⟩ : ∃ a ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc a 1, w u ∈ ball (0 : ℝ × ℝ × ℝ) R₁ := by
    rw [eventually_nhdsWithin_iff] at hball
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hball
    refine ⟨max (1 / 2) (1 - δ / 2), ⟨lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) (by linarith)⟩, fun u hu => ?_⟩
    have h1 := le_max_left (1 / 2 : ℝ) (1 - δ / 2)
    have h2 := le_max_right (1 / 2 : ℝ) (1 - δ / 2)
    refine h ?_ ⟨by linarith [hu.1], hu.2⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
    linarith [hu.1]
  have hsub : Icc a 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ha.1.le
  have hmaps : MapsTo w (Icc a 1) (ball 0 R ∩ H) := fun u hu =>
    ⟨ball_subset_ball hR₁R (haball u hu), hwH u (hsub hu)⟩
  have hΦw : ContDiffOn ℝ 1 (fun u => Φ (w u)) (Icc a 1) := hΦ.comp (hwC.mono hsub) hmaps
  have hσC : ContDiffOn ℝ 1 σ (Icc a 1) :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hΦw
  have hud := uniqueDiffOn_Icc ha.2
  have ha1 : (1 : ℝ) ∈ Icc a 1 := right_mem_Icc.2 ha.2.le
  -- the depth falls at the end
  have hσd1 : derivWithin σ (Icc a 1) 1 < 0 := by
    obtain ⟨hd, hneg⟩ := hz.faceCoord.1 1 h01
    have hD' : HasFDerivWithinAt Φ D H (w 1) := by rw [hw1]; exact hD
    have h1 := hD'.comp_hasDerivWithinAt (1 : ℝ) (hd.mono hsub) fun u hu => (hmaps hu).2
    have h2 : HasDerivWithinAt σ (D (faceInverse j (derivWithin z (Icc 0 1) 1))).2.2 (Icc a 1) 1 :=
      h1.snd.snd
    rw [h2.derivWithin (hud 1 ha1)]
    set x := faceInverse j (derivWithin z (Icc 0 1) 1)
    rw [show x = (x.1, x.2.1, 0) + x.2.2 • (0, 0, 1) by ext <;> simp, map_add, map_smul, hfix]
    simpa using mul_neg_of_neg_of_pos hneg hpos
  have hσ1 : σ 1 = 0 := by simp [hσdef, hw1, hΦ0]
  have hneg : ∀ᶠ u in 𝓝[Icc a 1] (1 : ℝ), derivWithin σ (Icc a 1) u < 0 ∧ σ u < R₂ ∧ σ u < Rg :=
    (((hσC.continuousOn_derivWithin hud le_rfl) 1 ha1).tendsto.eventually
      (gt_mem_nhds hσd1)).and <| ((hσC.continuousOn 1 ha1).tendsto.eventually
        (gt_mem_nhds (by rw [hσ1]; exact hR₂))).and
      ((hσC.continuousOn 1 ha1).tendsto.eventually (gt_mem_nhds (by rw [hσ1]; exact hRg)))
  obtain ⟨l₀, hl₀, hl₀neg, hl₀col⟩ : ∃ l₀ ∈ Ioo a 1,
      (∀ u ∈ Icc l₀ 1, derivWithin σ (Icc a 1) u < 0 ∧ σ u < R₂ ∧ σ u < Rg) ∧
      ∀ u ∈ Ico l₀ 1, ∃ s ∈ Ioo 0 Rg, Γ u = C (0, 0, s) ∧
        Θ u = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C ((0 : ℝ), (0 : ℝ), s)
          ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    have h' := hcol Rg hRg
    rw [eventually_nhdsWithin_iff] at hneg h'
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hneg.and h')
    have h2 := le_max_right ((a + 1) / 2) (1 - δ / 2)
    have h1 := le_max_left ((a + 1) / 2) (1 - δ / 2)
    have hd : ∀ u ∈ Icc (max ((a + 1) / 2) (1 - δ / 2)) 1, dist u 1 < δ := fun u hu => by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
      linarith [hu.1]
    exact ⟨_, ⟨by linarith [ha.2], max_lt (by linarith [ha.2]) (by linarith)⟩,
      fun u hu => (h (hd u hu)).1 ⟨by linarith [hu.1, ha.2], hu.2⟩,
      fun u hu => (h (hd u ⟨hu.1, hu.2.le⟩)).2 hu.2⟩
  have hl : Icc l₀ 1 ⊆ Icc a 1 := Icc_subset_Icc_left hl₀.1.le
  have hσd : ∀ u ∈ Icc l₀ 1, derivWithin σ (Icc l₀ 1) u = derivWithin σ (Icc a 1) u := fun u hu =>
    (((hσC.differentiableOn one_ne_zero) u (hl hu)).hasDerivWithinAt.mono hl).derivWithin
      (uniqueDiffOn_Icc hl₀.2 u hu)
  refine ⟨σ, l₀, ha.1.trans hl₀.1, hl₀.2, hσC.mono hl, hσ1, fun u hu => ?_, fun u hu => ?_⟩
  · exact ⟨hσd u hu ▸ (hl₀neg u hu).1, (hl₀neg u hu).2.1, haball u (hl hu), (hmaps (hl hu)).2⟩
  have hu' : u ∈ Icc a 1 := hl ⟨hu.1, hu.2.le⟩
  have hu0 : u ∈ Ico (0 : ℝ) 1 := ⟨(hsub hu').1, hu.2⟩
  obtain ⟨hwR, hwH'⟩ := hmaps hu'
  obtain ⟨hΦb, hΦn, hCΦ⟩ := hM (w u) hwR hwH'
  obtain ⟨s, hs, hΓs, hΘs⟩ := hl₀col u hu
  have hzw : faceDiffeo j (w u) = z u := (faceDiffeo j).apply_symm_apply _
  have haxis : Φ (w u) = (0, 0, s) := by
    refine hinj ⟨hΦb, hΦn⟩ ⟨?_, hs.1.le⟩ ?_
    · simpa [mem_ball_zero_iff, Prod.norm_def, abs_of_pos hs.1, hs.1.le, max_eq_right hs.1.le]
        using hs.2
    · rw [hCΦ, hzw, hΓ u hu0, hΓs]
  have hσs : σ u = s := by simp [hσdef, haxis]
  have hpos' := hwd u hu0
  have hnhds : ball (0 : ℝ × ℝ × ℝ) R ∩ H ∈ 𝓝 (w u) :=
    inter_mem (isOpen_ball.mem_nhds hwR) (halfSpace_mem_nhds hpos')
  have hΦd : DifferentiableAt ℝ Φ (w u) := (hΦ.contDiffAt hnhds).differentiableAt one_ne_zero
  obtain ⟨hCd, hCi⟩ := hC (Φ (w u)) hΦb (by rw [haxis]; exact hs.1)
  have hev : Tc =ᶠ[𝓝 (z u)] C ∘ Φ ∘ (faceDiffeo j).symm := by
    filter_upwards [((faceDiffeo j).symm.continuous.continuousAt (x := z u)).eventually_mem hnhds]
      with y hy
    exact ((hM _ hy.1 hy.2).2.2.trans (congrArg Tc ((faceDiffeo j).apply_symm_apply y))).symm
  have hTd := (hCd.hasMFDerivAt.comp (z u) ((hΦd.hasFDerivAt.comp (z u)
    (hasFDerivAt_faceDiffeo_symm j (z u))).hasMFDerivAt)).mfderiv
  have hN : fderiv ℝ Φ (w u) (faceInverse j (n u)) = (1, 0, 0) := by
    refine hCi ?_
    have h := hΘ u hu0
    rw [hev.mfderiv_eq] at h
    rw [hΘs] at h
    have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C (Φ (w u)) :
        (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) C ((0 : ℝ), (0 : ℝ), s) := by
      rw [haxis]
    exact ((congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L (n u))
      hTd).symm.trans h).trans
      (congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L (1, 0, 0)) e).symm
  exact ⟨hσs ▸ hs.1, hpos', by rw [hσs]; exact haxis, hΦd, hN, by rw [hσs]; exact hΓs,
    by rw [hσs]; exact hΘs⟩

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
