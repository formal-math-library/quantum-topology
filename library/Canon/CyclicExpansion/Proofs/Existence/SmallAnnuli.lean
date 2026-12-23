import Canon.CyclicExpansion.Proofs.Existence.FibreRelation
import Canon.CyclicExpansion.Proofs.Existence.SideBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleBand

/-!
# Small annuli and annuli about curves

Two nearby points of an oriented surface lie on the two sides of a small oriented annulus, and
disjoint curves have disjoint oriented annuli about them.

## Main results

* `Canon.AnnulusBand.exists_smallBand`
* `Canon.CurveSystem.exists_annuli`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff Real

namespace Canon

open Skein.Torus (planeManifoldOrientation planeOrientation)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- The diagonal map of the plane with entries `a`, `b`. -/
def planeScale (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem planeScale_apply (a b : ℝ) (p : ℝ × ℝ) :
    planeScale a b p = (a * p.1, b * p.2) := rfl

/-- An annular band is an annulus with an oriented parameter, possibly after one axis of its
parameter is reflected. -/
theorem IsAnnularBand.exists_annulusBand (o : ManifoldOrientation (𝓡 2) X) {f : ℝ × ℝ → X}
    (hf : IsAnnularBand (𝓡 2) f) {a b : ℝ} (ha : a * a = 1) (hab : a * b = -1) :
    ∃ B : AnnulusBand o, B.toFun = f ∨ B.toFun = f ∘ planeScale a b := by
  have hcd : ∀ y, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 f y := fun y =>
    hf.contMDiff.contMDiffAt.of_le (by simp)
  rcases preservesOrientationAt_or_neg (o := planeManifoldOrientation) (o' := o)
    (hf.bijective_mfderiv 0) with h | h
  · exact ⟨⟨f, hf.contMDiff, fun s t => hf.periodic t s, hf.injective_mod,
      fun y => h.of_isPreconnected isPreconnected_univ (fun y _ => hcd y)
        (fun y _ => hf.bijective_mfderiv y) (mem_univ _) (mem_univ y)⟩, .inl rfl⟩
  · have hneg : ∀ y, PreservesOrientationAt planeManifoldOrientation (-o) f y := fun y =>
      h.of_isPreconnected isPreconnected_univ (fun y _ => hcd y)
        (fun y _ => hf.bijective_mfderiv y) (mem_univ _) (mem_univ y)
    have hD : ∀ y, PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation)
        (planeScale a b) y := fun y => by
      change PreservesOrientation
        (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeScale a b) y).toLinearMap planeOrientation
          (-planeOrientation)
      rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeScale a b) y = planeScale a b from
        (mfderiv_eq_fderiv (𝕜 := ℝ)).trans (ContinuousLinearMap.fderiv _)]
      have hdet : LinearMap.det (planeScale a b).toLinearMap = -1 := by
        rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, planeScale, hab]
      refine (preservesOrientation_or_neg ?_ _ _).resolve_left fun hp => ?_
      · exact (Module.End.isUnit_iff (planeScale a b).toLinearMap).1
          ((LinearMap.isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact isUnit_one.neg))
      · have := (preservesOrientation_self_iff_det_pos _ _).1 hp
        linarith
    have hDs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (planeScale a b) :=
      (planeScale a b).contDiff.contMDiff
    refine ⟨⟨f ∘ planeScale a b, hf.contMDiff.comp hDs, fun s t => ?_, fun p q hpq => ?_,
      fun y => ?_⟩, .inr rfl⟩
    · simp only [comp_apply, planeScale_apply, mul_add, mul_one]
      rcases mul_self_eq_one_iff.1 ha with rfl | rfl
      · exact hf.periodic _ _
      · rw [← hf.periodic (-1 * t + -1), neg_add_cancel_right]
    · obtain ⟨hs, k, hk⟩ := hf.injective_mod _ _ hpq
      simp only [planeScale_apply] at hs hk
      have hb : b ≠ 0 := fun h0 => by simp [h0] at hab
      refine ⟨mul_left_cancel₀ hb hs, ?_⟩
      rcases mul_self_eq_one_iff.1 ha with rfl | rfl
      · exact ⟨k, by linarith⟩
      · exact ⟨-k, by push_cast; linarith⟩
    · exact PreservesOrientationAt.comp (preservesOrientationAt_neg_left_iff.2 (hneg _)) (hD y)
        (hf.contMDiff.mdifferentiableAt (by simp)) (hDs.mdifferentiableAt (by simp))

/-- Points near a point lie with it on the two sides of a small annulus. -/
theorem AnnulusBand.exists_smallBand (o : ManifoldOrientation (𝓡 2) X) {p : X} {U : Set X}
    (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ q ∈ V, q ≠ p → ∃ B : AnnulusBand o, range B.toFun ⊆ U ∧
      B.toFun (0, -(1 / 4)) = p ∧ B.toFun (0, 1 / 4) = q := by
  set φ := extChartAt (𝓡 2) p
  have hz : φ p ∈ φ.target := φ.map_source (mem_extChartAt_source p)
  have hpre : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ p) :=
    inter_mem ((isOpen_extChartAt_target (I := 𝓡 2) p).mem_nhds hz)
      ((continuousAt_extChartAt_symm (I := 𝓡 2) p).preimage_mem_nhds
        (by rwa [φ.left_inv (mem_extChartAt_source p)]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  set a := Real.arctan (1 / 4) with ha'
  have ha : 0 < a := Real.arctan_pos.2 (by norm_num)
  set ε := min δ (δ / (1 + 16 / a))
  have hε : 0 < ε := lt_min hδ (by positivity)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) ε, inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt (I := 𝓡 2) p).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)),
    fun q hq => ?_, fun q hq hne => ?_⟩
  · have := (hball (Metric.ball_subset_ball (min_le_left _ _) hq.2)).2
    simpa [φ.left_inv hq.1] using this
  set d := φ q - φ p with hd'
  have hd : d ≠ 0 := fun h => hne (φ.injOn hq.1 (mem_extChartAt_source p) (sub_eq_zero.1 h))
  set w : ℂ := Complex.orthonormalBasisOneI.repr.symm d with hw'
  have hw : w ≠ 0 := fun h => hd (by
    rw [← Complex.orthonormalBasisOneI.repr.apply_symm_apply d, ← hw', h, map_zero])
  -- the plane placed in the chart
  let T : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun v =>
    φ p + (2⁻¹ : ℝ) • d + Complex.orthonormalBasisOneI.repr
      ((((2 - v.1 : ℝ) : ℂ) + (v.2 : ℂ) * Complex.I) * ((2 / a : ℝ) * w))
  have hTd : ContDiff ℝ ∞ T := contDiff_const.add (Complex.orthonormalBasisOneI.repr.contDiff.comp
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).mul contDiff_const))
  have hTinj : Injective T := fun u v huv => by
    have h := mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hw)
      (Complex.orthonormalBasisOneI.repr.injective (add_left_cancel huv))
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact Prod.ext h1 h2
  set g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun v => T (CircleBand.band 2 v)
  have hg_mem : ∀ v, g v ∈ Metric.ball (φ p) δ := fun v => by
    set c := CircleBand.band 2 v
    obtain ⟨hr1, hr2⟩ := CircleBand.radius_mem 2 v.2
    have hr : |CircleBand.radius 2 v.2| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith [Real.pi_le_four]
    have hc1 : |c.1| ≤ 3 := by
      refine le_trans ?_ hr
      rw [show c.1 = CircleBand.radius 2 v.2 * Real.cos (2 * π * v.1) from rfl, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hc2 : |c.2| ≤ 3 := by
      refine le_trans ?_ hr
      rw [show c.2 = CircleBand.radius 2 v.2 * Real.sin (2 * π * v.1) from rfl, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hn : ‖((2 - c.1 : ℝ) : ℂ) + (c.2 : ℂ) * Complex.I‖ ≤ 8 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [abs_sub (2 : ℝ) c.1, abs_two (α := ℝ)]
    have hwd : ‖w‖ = ‖d‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map d
    have hdε : ‖d‖ < δ / (1 + 16 / a) := by
      have := hq.2
      rw [mem_preimage, mem_ball_iff_norm] at this
      exact this.trans_le (min_le_right _ _)
    rw [mem_ball_iff_norm]
    change ‖φ p + (2⁻¹ : ℝ) • d + _ - φ p‖ < δ
    rw [add_assoc, add_sub_cancel_left]
    refine ((norm_add_le _ _).trans ?_).trans_lt ((lt_div_iff₀ (by positivity)).1 hdε)
    rw [LinearIsometryEquiv.norm_map, norm_mul, norm_mul, Complex.norm_real, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / a), hwd, mul_add, mul_one,
      show ‖d‖ * (16 / a) = 8 * (2 / a * ‖d‖) by ring]
    gcongr
    linarith [norm_nonneg d]
  have hband : IsAnnularBand (𝓡 2) fun v => φ.symm (g v) := by
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g :=
      (hTd.comp (CircleBand.contDiff_band 2)).contMDiff
    refine ⟨(contMDiffOn_extChartAt_symm (I := 𝓡 2) p).comp_contMDiff hs fun v =>
      (hball (hg_mem v)).1, fun x s => ?_, fun u v huv => ?_, fun v => ?_⟩
    · change φ.symm (T _) = φ.symm (T _)
      rw [(CircleBand.isAnnularBand_band (c := 2) (by norm_num)).periodic]
    · exact (CircleBand.isAnnularBand_band (c := 2) (by norm_num)).injective_mod u v
        (hTinj (φ.symm.injOn (hball (hg_mem u)).1 (hball (hg_mem v)).1 huv))
    · have hTD : ∀ y, Bijective (fderiv ℝ T y) := fun y => by
        let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
          (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv :
            ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
            (((ContinuousLinearMap.mul ℝ ℂ).flip ((2 / a : ℝ) * w)).comp
              (-Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
                ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
                  (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))))
        have hlin : ∀ u, T u = T 0 + L u := fun u => by
          simp only [T, L, ContinuousLinearMap.comp_apply]
          simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Complex.ofReal_zero, zero_mul,
            add_zero, ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv,
            add_assoc, ← map_add]
          congr 1
          congr 1
          simp only [ContinuousLinearMap.comp_apply, add_apply,
            neg_apply, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.mul_apply', ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, Complex.ofReal_sub]
          push_cast
          ring_nf
        have hT' : HasFDerivAt T L y := by
          rw [show T = fun u => T 0 + L u from funext hlin]
          exact L.hasFDerivAt.const_add _
        rw [hT'.fderiv]
        have hi : Injective L := fun u v huv => hTinj (by rw [hlin u, hlin v, huv])
        exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := L.toLinearMap) (by simp)).1 hi⟩
      have hsy : MDifferentiableAt (𝓡 2) (𝓡 2) φ.symm (g v) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) p).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 2) p).mem_nhds (hball (hg_mem v)).1)).mdifferentiableAt
          (by simp)
      rw [show (fun v => φ.symm (g v)) = φ.symm ∘ g from rfl,
        mfderiv_comp v hsy (hs.mdifferentiableAt (by simp))]
      rw [ContinuousLinearMap.coe_comp]
      refine Bijective.comp ?_ ?_
      · have h := (isInvertible_mfderivWithin_extChartAt_symm (hball (hg_mem v)).1).bijective
        rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
      · change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g v)
        rw [mfderiv_eq_fderiv, show g = T ∘ CircleBand.band 2 from rfl,
          fderiv_comp v (hTd.differentiable (by simp) _)
            ((CircleBand.contDiff_band 2).differentiable (by simp) _)]
        have hb := (CircleBand.isAnnularBand_band (c := 2) (by norm_num)).bijective_mfderiv v
        rw [mfderiv_eq_fderiv] at hb
        exact (hTD _).comp hb
  obtain ⟨B, hB⟩ := hband.exists_annulusBand o (a := -1) (b := 1) (by norm_num) (by norm_num)
  have hB0 : ∀ s, B.toFun (0, s) = φ.symm (g (0, s)) := fun s => by
    rcases hB with h | h <;> simp [h]
  have hg0 : ∀ s : ℝ, g (0, s) =
      φ p + (2⁻¹ : ℝ) • d + ((Real.arctan s / 4 * (2 / a)) : ℝ) • d := fun s => by
    change T _ = _
    simp only [T, CircleBand.band, CircleBand.radius, mul_zero, Real.cos_zero, Real.sin_zero,
      mul_one, Complex.ofReal_zero, zero_mul, add_zero]
    rw [show ((2 - (2 - Real.arctan s / 4) : ℝ) : ℂ) * (((2 / a : ℝ) : ℂ) * w) =
        ((Real.arctan s / 4 * (2 / a) : ℝ)) • w by rw [Complex.real_smul]; push_cast; ring,
      map_smul, hw', LinearIsometryEquiv.apply_symm_apply]
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    rcases hB with h | h <;> rw [h] <;> exact (hball (hg_mem _)).2
  · rw [hB0, hg0, Real.arctan_neg, ← ha', add_assoc, ← add_smul,
      show (2⁻¹ : ℝ) + -a / 4 * (2 / a) = 0 by field_simp; ring, zero_smul, add_zero]
    exact φ.left_inv (mem_extChartAt_source p)
  · rw [hB0, hg0, ← ha', add_assoc, ← add_smul,
      show (2⁻¹ : ℝ) + a / 4 * (2 / a) = 1 by field_simp; ring, one_smul, hd', add_sub_cancel]
    exact φ.left_inv hq.1

omit [IsManifold (𝓡 2) ∞ X] in
/-- A point has points arbitrarily near it. -/
theorem neBot_nhdsWithin_compl_singleton (p : X) : (𝓝[≠] p).NeBot := by
  refine ⟨fun h => ?_⟩
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) p
  have hp := mem_chart_source (EuclideanSpace ℝ (Fin 2)) p
  have : {p} ∈ 𝓝 p := by
    rw [nhdsWithin, ← empty_mem_iff_bot, mem_inf_principal] at h
    exact mem_of_superset h fun x hx => not_not.1 fun hne => hx hne
  have hn : φ '' {p} ∈ 𝓝 (φ p) := φ.map_nhds_eq hp ▸ image_mem_map this
  rw [image_singleton] at hn
  exact not_isOpen_singleton (φ p) (isOpen_iff_mem_nhds.2 (by rintro _ rfl; exact hn))

variable [T2Space X]

/-- The curves of a system have disjoint annuli about them. -/
theorem CurveSystem.exists_annuli (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X) :
    ∃ B : Fin C.numCurves → AnnulusBand o,
      (∀ i t, (B i).toFun (t, 0) = C.curve i t) ∧
      Pairwise (Disjoint on fun i => range (B i).toFun) := by
  obtain ⟨e, he, hd⟩ := C.exists_bands o
  choose B hB using fun i => (he i).1.exists_annulusBand o (a := 1) (b := -1) (by norm_num)
    (by norm_num)
  refine ⟨B, fun i t => ?_, fun i j hij => (hd hij).mono ?_ ?_⟩
  · rcases hB i with h | h <;> simp [h, (he i).2]
  all_goals
    rintro _ ⟨v, rfl⟩
    first
      | (rcases hB i with h | h <;> rw [h] <;> exact ⟨_, rfl⟩)
      | (rcases hB j with h | h <;> rw [h] <;> exact ⟨_, rfl⟩)

end Canon

end
