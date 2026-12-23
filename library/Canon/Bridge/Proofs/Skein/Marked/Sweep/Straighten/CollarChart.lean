/-
Smooth coordinates near a boundary circle and the coordinates of curves which leave it.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Wall
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Coords
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension

/-!
# Charts of a collar

A smooth strip with immersive boundary line has smooth local inverses, also at the boundary.  A
curve which leaves the boundary circle transversally has smooth coordinates near its end, with
depth of nonzero speed.

## Main definitions and results

* `Skein.MarkedBridge.IsCollarStrip.exists_localInverse`: smooth local inverses.
* `Skein.MarkedBridge.IsCollarStrip.exists_curveCoords`: coordinates of a curve near its end.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

namespace IsCollarStrip

variable (h : IsCollarStrip S π)
include h

/-- A strip has a smooth inverse near every point, up to the boundary circle. -/
theorem exists_localInverse {p : ℝ × ℝ} (hp : p ∈ stripDomain) :
    ∃ (W : Set S.carrier) (κ : S.carrier → ℝ × ℝ), IsOpen W ∧ π p ∈ W ∧ κ (π p) = p ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ κ W ∧ ∀ y ∈ W, κ y ∈ stripDomain ∧ π (κ y) = y := by
  set χ := extChartAt (𝓡∂ 2) (π p)
  obtain ⟨D, hD, hDe⟩ := continuousOn_iff'.1 h.smooth.continuousOn _
    (isOpen_extChartAt_source (I := 𝓡∂ 2) (π p))
  set D' : Set (ℝ × ℝ) := D ∩ {z | z.2 < 2}
  have hpD : p ∈ D := (hDe.subset ⟨mem_extChartAt_source (π p), hp⟩).1
  have hD' : D' ∩ {z | 0 ≤ z.2} = π ⁻¹' χ.source ∩ stripDomain := by
    rw [hDe]
    ext z
    exact ⟨fun hz => ⟨hz.1.1, trivial, hz.2, hz.1.2⟩, fun hz => ⟨⟨hz.1, hz.2.2.2⟩, hz.2.2.1⟩⟩
  have hn : D' ∩ {z : ℝ × ℝ | 0 ≤ z.2} ∈ 𝓝[stripDomain] p := by
    rw [hD', hDe]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hpD)) self_mem_nhdsWithin
  have hφ : ContDiffOn ℝ ∞ (χ ∘ π) (D' ∩ {z : ℝ × ℝ | 0 ≤ z.2}) := by
    rw [hD']
    refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp ?_
      (h.smooth.mono inter_subset_right) fun y hy => hy.1)
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hu : UniqueDiffWithinAt ℝ stripDomain p := uniqueDiffOn_stripDomain p hp
  have hder : HasFDerivWithinAt (χ ∘ π)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain p : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      stripDomain p := by
    have h1 := (((h.smooth p hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).2
    simpa [writtenInExtChartAt, χ, chartAt_self_eq, Function.comp_def] using h1
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain p
  have hL : Bijective L.toLinearMap := h.bijective_mfderivWithin hp
  obtain ⟨A, hA⟩ : ∃ A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = L :=
    ⟨(LinearEquiv.ofBijective _ hL).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨O, g, hO, hpO, hOD, hinv, hg⟩ := Manifold.HalfSpace.exists_contDiffOn_leftInverse
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (e₀ := ((0 : ℝ), (1 : ℝ))) rfl
    (hD.inter (isOpen_lt continuous_snd continuous_const)) (u₀ := p) ⟨hpD, hp.2.2⟩ hp.2.1
    (φ := χ ∘ π) hφ (A := A) (hA ▸ hder.mono_of_mem_nhdsWithin
      (mem_of_superset self_mem_nhdsWithin fun z hz => ⟨trivial, hz.2, hz.1.2⟩))
  have hOs : O ∩ stripDomain = O ∩ {z | (0 : ℝ) ≤ z.2} := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2.1⟩, fun hz => ⟨hz.1, trivial, hz.2, (hOD hz.1).2⟩⟩
  have hsrc : ∀ z ∈ O ∩ stripDomain, π z ∈ χ.source := fun z hz =>
    (hD'.subset ⟨hOD hz.1, hz.2.2.1⟩).1
  refine ⟨π '' (O ∩ stripDomain), g ∘ χ, h.strip.isOpen_image O hO, ⟨p, ⟨hpO, hp⟩, rfl⟩,
    hinv p hpO hp.2.1, ?_, ?_⟩
  · refine hg.contMDiffOn.comp (contMDiffOn_extChartAt.mono ?_) ?_
    · rw [← extChartAt_source (I := 𝓡∂ 2)]
      exact image_subset_iff.2 hsrc
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hOs.subset hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have e : g (χ (π z)) = z := hinv z hz.1 hz.2.2.1
    exact ⟨by simpa only [comp_apply, e] using hz.2, by simp only [comp_apply, e]⟩

/-- The boundary line goes into the bottom line of the charts of the surface. -/
theorem mfderivWithin_line_zero (θ : ℝ) :
    EuclideanSpace.proj (0 : Fin 2)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0) ((1 : ℝ), (0 : ℝ))) = 0 := by
  set x := π (θ, 0)
  have hmem : ∀ t : ℝ, (t, (0 : ℝ)) ∈ stripDomain := fun t => ⟨trivial, le_rfl, two_pos⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, (0 : ℝ))) θ
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
    ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const 0 θ)).hasMFDerivAt
  have h2 := ((h.smooth _ (hmem θ)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp θ
    (h1.hasMFDerivWithinAt (s := univ)) fun t _ => hmem t
  obtain ⟨L, hL, h2'⟩ : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      L 1 = mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0) ((1 : ℝ), (0 : ℝ)) ∧
      HasFDerivAt (fun t : ℝ => extChartAt (𝓡∂ 2) x (π (t, 0))) L θ := by
    refine ⟨_, ?_, hasFDerivWithinAt_univ.1 ((hasMFDerivWithinAt_iff_hasFDerivWithinAt).1
      ((mdifferentiableAt_extChartAt (I := 𝓡∂ 2) (x := x)
        (mem_chart_source _ x)).hasMFDerivAt.comp_hasMFDerivWithinAt θ h2))⟩
    show mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x) x _ = _
    rw [mfderiv_extChartAt_self]
    rfl
  have h3 : HasFDerivAt (fun t : ℝ => extChartAt (𝓡∂ 2) x (π (t, 0)) 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp L) θ :=
    (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp θ h2'
  have h0 : extChartAt (𝓡∂ 2) x x 0 = 0 := by
    have hb : (𝓡∂ 2).IsBoundaryPoint x := (h.strip.mem_boundary_iff _ (hmem θ)).2 rfl
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
      at hb
    exact hb.symm
  have hmin : IsLocalMin (fun t : ℝ => extChartAt (𝓡∂ 2) x (π (t, 0)) 0) θ :=
    Eventually.of_forall fun t => by
      have := mem_range_self (f := (𝓡∂ 2)) ((chartAt (EuclideanHalfSpace 2) x) (π (t, 0)))
      rw [range_modelWithCornersEuclideanHalfSpace] at this
      show extChartAt (𝓡∂ 2) x (π (θ, 0)) 0 ≤ _
      exact h0.trans_le this
  have h4 := hmin.hasFDerivAt_eq_zero h3
  rw [← hL]
  exact congrArg (fun L => L (1 : ℝ)) h4

/-- A curve which leaves the circle transversally has smooth coordinates near its end, and its
depth has nonzero speed there. -/
theorem exists_curveCoords {γ : ℝ → S.carrier} {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) {θ : ℝ} (h0 : γ e = π (θ, 0))
    (hv : EuclideanSpace.proj (0 : Fin 2) (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ (Icc 0 1) e (1 : ℝ)) ≠ 0) :
    ∃ (η : ℝ) (c : ℝ → ℝ × ℝ), 0 < η ∧ ContDiff ℝ ∞ c ∧ c e = (θ, 0) ∧
      deriv (fun t => (c t).2) e ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ η → c t ∈ stripDomain ∧ γ t = π (c t) := by
  obtain ⟨W, κ, hW, hpW, hκp, hκ, hκW⟩ :=
    h.exists_localInverse (p := (θ, 0)) ⟨trivial, le_rfl, two_pos⟩
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγ.continuousOn e he).preimage_mem_nhdsWithin (hW.mem_nhds (h0 ▸ hpW)))
  obtain ⟨a, b, hab, hJ, hJn⟩ : ∃ a b : ℝ, a < b ∧
      Icc a b ⊆ Icc 0 1 ∩ γ ⁻¹' W ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ η / 2 → t ∈ Icc a b := by
    refine ⟨max 0 (e - η / 2), min 1 (e + η / 2), ?_, fun t ht => ?_, fun t ht hte => ?_⟩
    · rcases he with ⟨he0, he1⟩
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨one_pos, by linarith⟩, by linarith, by linarith⟩
    · have h' : t ∈ Icc (0 : ℝ) 1 :=
        ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
      refine ⟨h', hsub ⟨?_, h'⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right 0 (e - η / 2)).trans ht.1,
        ht.2.trans (min_le_right 1 (e + η / 2))]
    · obtain ⟨h1, h2⟩ := abs_le.1 hte
      exact ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
  have hc₀ : ContDiffOn ℝ ∞ (κ ∘ γ) (Icc a b) := contMDiffOn_iff_contDiffOn.1
    (hκ.comp (hγ.mono (hJ.trans inter_subset_left)) fun t ht => (hJ ht).2)
  obtain ⟨c, hc, hceq⟩ := Canon.exists_contDiff_eqOn_Icc hab hc₀
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ η / 2 → c t ∈ stripDomain ∧ γ t = π (c t) := by
    intro t ht hte
    rw [hceq (hJn t ht hte)]
    exact ⟨(hκW _ (hJ (hJn t ht hte)).2).1, (hκW _ (hJ (hJn t ht hte)).2).2.symm⟩
  have hce : c e = (θ, 0) := by
    rw [hceq (hJn e he (by rw [sub_self, abs_zero]; positivity))]
    exact (congrArg κ h0).trans hκp
  refine ⟨η / 2, c, half_pos hη, hc, hce, fun hd => hv ?_, hloc⟩
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] e, |t - e| ≤ η / 2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds e (half_pos hη))] with t ht
    exact (Real.dist_eq t e ▸ Metric.mem_ball.1 ht).le
  have key := mfderivWithin_comp_coords (I := 𝓡∂ 2) h.smooth (γ := γ) (c := c)
    (uniqueDiffOn_Icc zero_lt_one e he) he
    (by filter_upwards [hev, self_mem_nhdsWithin] with t h1 h2 using (hloc t h2 h1).1)
    ((hc.differentiable (by simp)) e).differentiableWithinAt
    (by filter_upwards [hev, self_mem_nhdsWithin] with t h1 h2 using (hloc t h2 h1).2)
  have hd2 : (derivWithin c (Icc (0 : ℝ) 1) e).2 = 0 := by
    rw [((hc.differentiable (by simp)) e).derivWithin (uniqueDiffOn_Icc zero_lt_one e he)]
    have := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt e
      ((hc.differentiable (by simp)) e).hasDerivAt).deriv
    exact this.symm.trans hd
  rw [key, hce]
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0)
  set v := derivWithin c (Icc (0 : ℝ) 1) e
  have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [hd2])
  show L v 0 = 0
  rw [hv', map_smul, PiLp.smul_apply,
    show L ((1 : ℝ), (0 : ℝ)) 0 = 0 from h.mfderivWithin_line_zero θ, smul_zero]

end IsCollarStrip

end Skein.MarkedBridge
