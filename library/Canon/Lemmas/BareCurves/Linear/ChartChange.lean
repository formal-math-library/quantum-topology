/-
Holomorphic changes of the coordinates of a Riemann surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms

/-!
# Changes of coordinates

The differentials of two coordinates of a Riemann surface with boundary differ by a factor that is
holomorphic, also at the boundary.

## Main results

* `BareCurves.exists_chartDeriv_eq_mul`: the factor.
* `BareCurves.dbar_smul_apply`: the product rule for holomorphic factors.
* `BareCurves.exists_unitField`: a smooth field on which the differential of a coordinate is one.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ}

/-- The differentials of two coordinates are proportional. -/
theorem chartDeriv_eq_mul {q q' r : S} (hr : r ∈ (extChartAt (𝓡∂ 2) q).source)
    (hr' : r ∈ (extChartAt (𝓡∂ 2) q').source) (v : EuclideanSpace ℝ (Fin 2)) :
    chartDeriv q' r v =
      planeEquiv (tangentCoordChange (𝓡∂ 2) q q' r (planeEquiv.symm 1)) * chartDeriv q r v := by
  have h : ∀ w : EuclideanSpace ℝ (Fin 2), w = (planeEquiv w).re • planeEquiv.symm 1 +
      (planeEquiv w).im • turn (planeEquiv.symm 1) := fun w => by
    refine planeEquiv.injective ?_
    rw [map_add, map_smul, map_smul, planeEquiv_turn, planeEquiv.apply_symm_apply]
    apply Complex.ext <;> simp
  have h1 : tangentCoordChange (𝓡∂ 2) r q' r v =
      tangentCoordChange (𝓡∂ 2) q q' r (tangentCoordChange (𝓡∂ 2) r q r v) :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source r, hr⟩, hr'⟩).symm
  simp only [chartDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [h1, h (tangentCoordChange (𝓡∂ 2) r q r v)]
  simp only [map_add, map_smul, tangentCoordChange_turn hr hr', planeEquiv_turn,
    planeEquiv.apply_symm_apply]
  simp only [Complex.real_smul]
  ring

/-- **Changes of coordinates** have holomorphic derivatives. -/
theorem exists_chartDeriv_eq_mul {q q' p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source)
    (hp' : p ∈ (extChartAt (𝓡∂ 2) q').source) :
    ∃ (t : S → ℂ) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ),
      (∀ᶠ r in 𝓝 p, ∀ v, chartDeriv q' r v = t r * chartDeriv q r v) ∧
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) t p L ∧ ∀ v, L (turn v) = Complex.I * L v := by
  set R := range (𝓡∂ 2) with hR
  set F := extChartAt (𝓡∂ 2) q' ∘ (extChartAt (𝓡∂ 2) q).symm with hF
  set w₀ := extChartAt (𝓡∂ 2) q p with hw₀
  have hRu : UniqueDiffOn ℝ R := (𝓡∂ 2).uniqueDiffOn
  have hw : w₀ ∈ R := mem_range_self _
  have hmem : w₀ ∈ ((extChartAt (𝓡∂ 2) q).symm ≫ extChartAt (𝓡∂ 2) q').source := by
    refine ⟨(extChartAt (𝓡∂ 2) q).map_source hp, ?_⟩
    show (extChartAt (𝓡∂ 2) q).symm w₀ ∈ (extChartAt (𝓡∂ 2) q').source
    rwa [(extChartAt (𝓡∂ 2) q).left_inv hp]
  have hFs : ContDiffWithinAt ℝ ∞ F R w₀ := contDiffWithinAt_ext_coord_change q' q hmem
  have hd : HasFDerivWithinAt (fderivWithin ℝ F R) (fderivWithin ℝ (fderivWithin ℝ F R) R w₀) R
      w₀ :=
    ((hFs.fderivWithin_right hRu (m := ∞) le_rfl hw).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  have hsymm : IsSymmSndFDerivWithinAt ℝ F R w₀ :=
    hFs.isSymmSndFDerivWithinAt (by simpa using ENat.LEInfty.out) hRu
      ((𝓡∂ 2).range_subset_closure_interior hw) hw
  set D := fderivWithin ℝ (fderivWithin ℝ F R) R w₀ with hD
  have hd' (v : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivWithinAt (fun w => fderivWithin ℝ F R w v) (D.flip v) R w₀ :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v).hasFDerivAt.comp_hasFDerivWithinAt
      w₀ hd
  have hturn (x v : EuclideanSpace ℝ (Fin 2)) : D x (turn v) = turn (D x v) := by
    have h1 := turn.hasFDerivAt.comp_hasFDerivWithinAt w₀ (hd' v)
    have h2 : ∀ᶠ w in 𝓝[R] w₀, turn (fderivWithin ℝ F R w v) = fderivWithin ℝ F R w (turn v) := by
      have h3 := (continuousAt_extChartAt_symm' (I := 𝓡∂ 2) hp).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓡∂ 2) q').mem_nhds
          (((extChartAt (𝓡∂ 2) q).left_inv hp).symm ▸ hp'))
      filter_upwards [extChartAt_target_mem_nhdsWithin' hp, mem_nhdsWithin_of_mem_nhds h3]
        with w h4 h5
      have h6 := tangentCoordChange_turn ((extChartAt (𝓡∂ 2) q).map_target h4) h5 v
      rw [tangentCoordChange_def, (extChartAt (𝓡∂ 2) q).right_inv h4] at h6
      exact h6.symm
    exact (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => M x)
      ((hRu w₀ hw).eq (h1.congr_of_eventuallyEq (h2.mono fun w h => h.symm)
        (h2.self_of_nhdsWithin hw).symm) (hd' (turn v)))).symm
  refine ⟨fun r => planeEquiv (tangentCoordChange (𝓡∂ 2) q q' r (planeEquiv.symm 1)),
    planeEquiv.toContinuousLinearMap.comp ((D.flip (planeEquiv.symm 1)).comp
      (tangentCoordChange (𝓡∂ 2) p q p)), ?_, ?_, fun v => ?_⟩
  · filter_upwards [(isOpen_extChartAt_source (I := 𝓡∂ 2) q).mem_nhds hp,
      (isOpen_extChartAt_source (I := 𝓡∂ 2) q').mem_nhds hp'] with r h h' v
    exact chartDeriv_eq_mul h h' v
  · have h1 := planeEquiv.hasFDerivAt.comp_hasFDerivWithinAt w₀ (hd' (planeEquiv.symm 1))
    have h3 : p ∈ (chartAt (EuclideanHalfSpace 2) q).source := by rwa [extChartAt_source] at hp
    have h2 := hasMFDerivAt_extChartAt (I := 𝓡∂ 2) h3
    rw [mfderiv_chartAt_eq_tangentCoordChange h3] at h2
    exact (h1.hasMFDerivWithinAt.comp p h2.hasMFDerivWithinAt
      (fun r _ => mem_range_self _)).hasMFDerivAt univ_mem
  · have h1 := hsymm (turn (tangentCoordChange (𝓡∂ 2) p q p v)) (planeEquiv.symm 1)
    have h2 := hsymm (tangentCoordChange (𝓡∂ 2) p q p v) (planeEquiv.symm 1)
    show planeEquiv (D (tangentCoordChange (𝓡∂ 2) p q p (turn v)) (planeEquiv.symm 1)) =
      Complex.I * planeEquiv (D (tangentCoordChange (𝓡∂ 2) p q p v) (planeEquiv.symm 1))
    rw [tangentCoordChange_turn (mem_extChartAt_source p) hp, h1, hturn, planeEquiv_turn, h2]

omit [BorderedRiemannSurface S] in
/-- The product rule for holomorphic factors. -/
theorem dbar_smul_apply {t : S → ℂ} {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} {z : S → Fin n → ℂ}
    {p : S} (ht : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) t p L) (hL : ∀ v, L (turn v) = Complex.I * L v)
    (hz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p) (v : EuclideanSpace ℝ (Fin 2)) :
    dbar (fun q => t q • z q) p v = t p • dbar z p v := by
  have h1 := hz.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) (fun q => t q • z q) p _ :=
    ⟨ht.1.smul h1.1, ht.2.smul h1.2⟩
  have h0 := extChartAt_to_inv (I := 𝓡∂ 2) p
  have h3 (v : EuclideanSpace ℝ (Fin 2)) : mvfderiv (𝓡∂ 2) (fun q => t q • z q) p v =
      t p • mvfderiv (𝓡∂ 2) z p v + L v • z p := by
    refine (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => M v)
      h2.mfderiv).trans ?_
    exact congrArg₂ (fun (a : ℂ) (b : Fin n → ℂ) => a • mvfderiv (𝓡∂ 2) z p v + L v • b)
      (congrArg t h0) (congrArg z h0)
  have h4 (z : S → Fin n → ℂ) : dbar z p v =
      mvfderiv (𝓡∂ 2) z p v + Complex.I • mvfderiv (𝓡∂ 2) z p (turn v) := rfl
  rw [h4, h4, h3, h3, hL, mul_smul, smul_add, smul_add, smul_smul Complex.I Complex.I,
    Complex.I_mul_I, neg_one_smul, smul_comm Complex.I (t p)]
  abel

/-- The vector on which the differential of the coordinate is one extends to a smooth field. -/
theorem exists_unitField (q : S) : ∃ V : S → EuclideanSpace ℝ (Fin 2),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle (𝓡∂ 2) S)) ∧
      ∀ᶠ p in 𝓝 q, p ∈ (extChartAt (𝓡∂ 2) q).source ∧ V p = unitVector q p := by
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) q).mem_iff.1
    (extChartAt_source_mem_nhds (I := 𝓡∂ 2) q)
  refine ⟨fun p => ρ p • unitVector q p, ?_, ?_⟩
  · refine ContMDiffOn.smul_section_of_tsupport (V := TangentSpace (𝓡∂ 2) (M := S))
      (s := fun p => unitVector q p) ρ.contMDiff.contMDiffOn (isOpen_extChartAt_source q) hρ ?_
    rw [extChartAt_source]
    refine ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2))
      q).contMDiffOn_section_baseSet_iff).2 ?_
    refine (contMDiffOn_const (c := planeEquiv.symm 1)).congr fun p hp => ?_
    have hp' : p ∈ (extChartAt (𝓡∂ 2) q).source := by
      rw [extChartAt_source]
      exact hp
    exact (tangentCoordChange_comp ⟨⟨hp', mem_extChartAt_source _⟩, hp'⟩).trans
      (tangentCoordChange_self hp')
  · filter_upwards [ρ.eventuallyEq_one, extChartAt_source_mem_nhds (I := 𝓡∂ 2) q] with p h1 h2
    exact ⟨h2, by rw [h1, Pi.one_apply, one_smul]⟩

end BareCurves
