/-
Right-hand sides of the strip read at the middle corner of the triangle, exactly.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerSections
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationEquation

/-!
# Right-hand sides read at the middle corner

With a bounded lead field `A` on the triangle, a right-hand side of the strip gives one of the
triangle on the points early at the middle corner: its value at the coordinates of the point
times the factor of the derivative there.  The map backwards uses the inverse factor, and both
are bounded by the bound of `A` alone.

## Main definitions

* `FarFloer.Signs.IsBoundedLead`: bounded continuous lead fields.
* `FarFloer.Signs.cornerExtensionValue`, `FarFloer.Signs.cornerRestrictionValue`: the two maps.

## Main results

* `FarFloer.Signs.map_holoMap_restrict_le`: the change of the weighted measures on a part.
* `FarFloer.Signs.coeFn_cornerExtensionValue`, `FarFloer.Signs.coeFn_cornerRestrictionValue`: the
  values.
* `FarFloer.Signs.exists_norm_cornerValue_le`: the bound.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleStrip halfPlanePoint cornerPoint cornerCoordinate
  cornerDerivative)
open Complex (equivRealProdCLM)
open scoped Real ENNReal NNReal ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : ℝ}

/-- The interior points of the strip before the time `-4`. -/
def earlyZone : Set (ℝ × ℝ) :=
  {u | u ∈ interior strip ∧ u.2 < -4}

/-- A lead field that is continuous inside the strip and bounded by `a` there. -/
structure IsBoundedLead (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (a : ℝ) : Prop where
  continuousOn : ContinuousOn A (interior strip)
  norm_le : ∀ x ∈ interior strip, ‖A x‖ ≤ a

/-- A change of variable with a controlled Jacobian carries the weighted measure on a part of the
open strip to a multiple of the weighted measure. -/
theorem map_holoMap_restrict_le {C C' : Finset ℝ} {T S : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T complexStrip) (hTm : MapsTo T complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) {Z : Set (ℝ × ℝ)} (hZ : MeasurableSet Z)
    (hZs : Z ⊆ interior strip) {M : ℝ≥0}
    (hw : ∀ x ∈ Z, puncturedDensity C x ≤ M * (puncturedDensity C' (holoMap T x) *
      ‖deriv T (equivRealProdCLM.symm x)‖ ^ 2)) :
    Measure.map (holoMap T) ((puncturedMeasure C).restrict Z) ≤
      (M : ℝ≥0∞) • puncturedMeasure C' := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hd : ∀ x ∈ Z, HasFDerivAt (holoMap T)
      (planeMul (deriv T (equivRealProdCLM.symm x))) x := fun x hx =>
    hasFDerivAt_holoMap ((hT _ (mem_interior_strip_iff.1 (hZs hx))).differentiableAt
      (isOpen_complexStrip.mem_nhds (mem_interior_strip_iff.1 (hZs hx)))).hasDerivAt
  have hm : AEMeasurable (holoMap T) ((puncturedMeasure C).restrict Z) :=
    ContinuousOn.aemeasurable (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hZ
  have hi : InjOn (holoMap T) Z := fun x hx x' hx' he => by
    have := congrArg (fun w => S (equivRealProdCLM.symm w)) he
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
      hST (mem_interior_strip_iff.1 (hZs hx)), hST (mem_interior_strip_iff.1 (hZs hx'))] at this
    exact equivRealProdCLM.symm.injective this
  refine Measure.le_iff.2 fun s hs => ?_
  obtain ⟨t, htA, htm, hts⟩ : ∃ t, t ⊆ Z ∩ holoMap T ⁻¹' s ∧ MeasurableSet t ∧
      (puncturedMeasure C).restrict Z (holoMap T ⁻¹' s) = puncturedMeasure C t := by
    obtain ⟨t, hts, ht, hte⟩ := (hm.nullMeasurable hs).exists_measurable_subset_ae_eq
    refine ⟨Z ∩ t, inter_subset_inter_right _ hts, hZ.inter ht, ?_⟩
    rw [← measure_congr hte, Measure.restrict_apply ht, inter_comm]
  rw [Measure.map_apply_of_aemeasurable hm hs, hts, Measure.smul_apply, smul_eq_mul,
    puncturedMeasure, puncturedMeasure, withDensity_apply _ htm, withDensity_apply _ hs,
    Measure.restrict_restrict_of_subset fun x hx => interior_subset (hZs (htA hx).1),
    Measure.restrict_restrict hs]
  calc ∫⁻ x in t, ENNReal.ofReal (puncturedDensity C x)
      ≤ ∫⁻ x in t, (M : ℝ≥0∞) *
          (ENNReal.ofReal |(planeMul (deriv T (equivRealProdCLM.symm x))).det| *
            ENNReal.ofReal (puncturedDensity C' (holoMap T x))) := by
        refine setLIntegral_mono' htm fun x hx => ?_
        rw [det_planeMul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg,
          mul_comm (‖_‖ ^ 2)]
        exact ENNReal.ofReal_le_ofReal (hw x (htA hx).1)
    _ = (M : ℝ≥0∞) * ∫⁻ y in holoMap T '' t, ENNReal.ofReal (puncturedDensity C' y) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume htm
            (fun x hx => (hd x (htA hx).1).hasFDerivWithinAt) (hi.mono fun x hx => (htA hx).1)]
    _ ≤ _ := by
        refine mul_le_mul_right (lintegral_mono_set (image_subset_iff.2 fun x hx => ?_)) _
        refine ⟨(htA hx).2, interior_subset (mem_interior_strip_iff.2 ?_)⟩
        rw [holoMap, ContinuousLinearEquiv.symm_apply_apply]
        exact hTm (mem_interior_strip_iff.1 (hZs (htA hx).1))

/-- The two zones are open and correspond. -/
theorem earlyCornerZone_zones :
    IsOpen earlyCornerZone ∧ IsOpen earlyZone ∧ MapsTo cornerCoordinate earlyCornerZone earlyZone ∧
      MapsTo cornerPoint earlyZone earlyCornerZone := by
  have hc : ContinuousOn cornerCoordinate (interior strip) := fun x hx => by
    rw [← holoMap_cornerRead]
    exact (hasFDerivAt_holoMap (cornerRead_spec.2.2 _
      (mem_interior_strip_iff.1 hx))).continuousAt.continuousWithinAt
  refine ⟨hc.isOpen_inter_preimage isOpen_interior
      (isOpen_lt continuous_snd (continuous_const (y := (-4 : ℝ)))),
    isOpen_interior.inter (isOpen_lt continuous_snd continuous_const),
    fun x hx => ⟨(cornerCoordinate_interior hx.1).1, hx.2⟩, fun u hu => ⟨(cornerPoint_interior
      hu.1).1, ?_⟩⟩
  rw [cornerCoordinate_cornerPoint_interior hu.1]
  exact hu.2

/-- **The factors are bounded and inverse**, and the densities compare, early at the corner. -/
theorem cornerBack_spec {u : ℝ × ℝ} (hu : u ∈ earlyZone) :
    cornerScale (cornerPoint u) * cornerBack u = 1 ∧ ‖cornerScale (cornerPoint u)‖ ≤ 2 ∧
      ‖cornerBack u‖ ≤ 8 ∧
      puncturedDensity ({0} : Finset ℝ) (cornerPoint u) * ‖cornerDerivative u‖ ^ 2 ≤ 64 ∧
      1 ≤ 4 * (puncturedDensity ({0} : Finset ℝ) (cornerPoint u) * ‖cornerDerivative u‖ ^ 2) := by
  obtain ⟨hu, ht⟩ := hu
  obtain ⟨hne, hr, heq⟩ := cornerDeriv_cornerPoint hu (by linarith)
  obtain ⟨n₁, n₂⟩ := norm_cornerRatio_le (q := u) (by linarith)
  have hz := (cornerPoint_interior hu).1
  set c := cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint u))
  have hsize : cornerSize 0 (equivRealProdCLM.symm (cornerPoint u)) < 1 / 2 := by
    obtain ⟨-, -, hle, hs⟩ := earlyCornerZone_spec hz
      (by rw [cornerCoordinate_cornerPoint_interior hu]; linarith)
    rw [cornerCoordinate_cornerPoint_interior hu] at hle
    rw [hs]
    exact (exp_height_le (by linarith)).trans_lt (by norm_num)
  have hsize0 : cornerSize 0 (equivRealProdCLM.symm (cornerPoint u)) ≠ 0 :=
    (interior_strip_subset (C := ({0} : Finset ℝ)) hz).2 0 (Finset.mem_singleton_self 0)
  have hc3 : 1 / 3 ≤ ‖c‖ := one_third_le_norm_cornerDeriv hsize hsize0
  have hρ : puncturedDensity ({0} : Finset ℝ) (cornerPoint u) = 1 + ‖c‖ ^ 2 :=
    puncturedDensity_singleton _
  have hD : ‖cornerDerivative u‖ = ‖cornerRatio u‖ / ‖c‖ := by
    rw [heq, norm_mul, norm_inv, div_eq_mul_inv]
  set P := puncturedDensity ({0} : Finset ℝ) (cornerPoint u) * ‖cornerDerivative u‖ ^ 2 with hP
  have hPe : P = (1 / ‖c‖ ^ 2 + 1) * ‖cornerRatio u‖ ^ 2 := by
    rw [hP, hρ, hD, div_pow]
    field_simp
  have h9 : 1 / ‖c‖ ^ 2 ≤ 9 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hPle : P ≤ 64 := by
    rw [hPe]
    calc (1 / ‖c‖ ^ 2 + 1) * ‖cornerRatio u‖ ^ 2 ≤ (9 + 1) * 2 ^ 2 := by gcongr
      _ ≤ 64 := by norm_num
  have hPge : 1 ≤ 4 * P := by
    rw [hPe]
    have : 0 ≤ 1 / ‖c‖ ^ 2 := by positivity
    nlinarith
  have hback : ‖cornerBack u‖ ^ 2 = P := by
    rw [cornerBack, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, unscale,
      Real.sq_sqrt (zero_le_one.trans (one_le_puncturedDensity _ _)), hP, mul_comm]
  have hne' : cornerDerivative u ≠ 0 := cornerDerivative_interior_ne_zero hu
  have hinv : cornerScale (cornerPoint u) * cornerBack u = 1 := by
    rw [cornerScale, cornerCoordinate_cornerPoint_interior hu, cornerBack,
      show ∀ a b : ℂ, a * (cornerDerivative u)⁻¹ * (cornerDerivative u * b) =
        a * b * ((cornerDerivative u)⁻¹ * cornerDerivative u) from fun a b => by ring,
      inv_mul_cancel₀ hne', mul_one, ← Complex.ofReal_mul, (scale_spec _ _).2.2,
      Complex.ofReal_one]
  refine ⟨hinv, ?_, ?_, hPle, hPge⟩
  · have h : ‖cornerScale (cornerPoint u)‖ * ‖cornerBack u‖ = 1 := by
      rw [← norm_mul, hinv, norm_one]
    have hb : 1 / 2 ≤ ‖cornerBack u‖ := by nlinarith [norm_nonneg (cornerBack u)]
    nlinarith [norm_nonneg (cornerScale (cornerPoint u))]
  · nlinarith [norm_nonneg (cornerBack u)]

/-- The weight is continuous inside the strip. -/
theorem continuousOn_unscale :
    ContinuousOn (unscale ({0} : Finset ℝ)) (interior strip) ∧
      ContinuousOn (scale ({0} : Finset ℝ)) (interior strip) := by
  have h : ContinuousOn (unscale ({0} : Finset ℝ)) (interior strip) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_puncturedDensity.mono interior_strip_subset)
  exact ⟨h, h.inv₀ fun x _ => (Real.sqrt_pos.2
    (zero_lt_one.trans_le (one_le_puncturedDensity _ _))).ne'⟩

/-- The factor of a continuous derivative and a continuous lead field is continuous. -/
theorem continuousOn_leadFactor {s : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℂ}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hκ : ContinuousOn κ s)
    (hB : ContinuousOn B s) : ContinuousOn (fun x => cornerFactor (B x) (κ x)) s := by
  simp only [cornerFactor]
  exact ((Complex.continuous_re.comp_continuousOn hκ).smul continuousOn_const).sub
    ((Complex.continuous_im.comp_continuousOn hκ).smul hB)

/-- **Extension of right-hand sides is a substitution.** -/
theorem isSubstitution_cornerExtensionValue (hA : IsBoundedLead A a) :
    IsSubstitution (puncturedMeasure ({0} : Finset ℝ)) (puncturedMeasure (∅ : Finset ℝ))
      earlyCornerZone cornerCoordinate (fun x => cornerFactor (A x) (cornerScale x)) (64 : ℝ≥0)
      (2 * (1 + a)).toNNReal := by
  obtain ⟨hZ, -, hmap, -⟩ := earlyCornerZone_zones
  have hc : ContinuousOn cornerCoordinate earlyCornerZone := fun x hx => by
    rw [← holoMap_cornerRead]
    exact (hasFDerivAt_holoMap (cornerRead_spec.2.2 _
      (mem_interior_strip_iff.1 hx.1))).continuousAt.continuousWithinAt
  refine ⟨hZ.measurableSet, hc.aemeasurable hZ.measurableSet, ?_, ?_, ?_⟩
  · rw [← holoMap_cornerRead]
    refine map_holoMap_restrict_le (fun z hz =>
      (cornerRead_spec.2.2 z hz).differentiableAt.differentiableWithinAt) cornerRead_spec.1
      cornerRead_spec.2.1 hZ.measurableSet (fun x hx => hx.1) fun x hx => ?_
    have hz := mem_interior_strip_iff.1 hx.1
    rw [(cornerRead_spec.2.2 _ hz).deriv, ContinuousLinearEquiv.apply_symm_apply]
    have hpd : puncturedDensity (∅ : Finset ℝ) (holoMap cornerRead x) = 1 := by
      simp [puncturedDensity]
    obtain ⟨-, -, -, hle, -⟩ := cornerBack_spec (hmap hx)
    rw [cornerPoint_cornerCoordinate_interior hx.1] at hle
    rw [hpd, one_mul, norm_inv, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by
      have := norm_pos_iff.2 (cornerDerivative_interior_ne_zero (hmap hx).1)
      positivity)]
    exact_mod_cast hle
  · refine (continuousOn_leadFactor ?_ (hA.continuousOn.mono fun x hx => hx.1)).aestronglyMeasurable
      hZ.measurableSet
    refine (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_unscale.2.mono fun x hx => hx.1)).mul
      (ContinuousOn.inv₀ (contDiffOn_cornerDerivative.continuousOn.comp hc fun x hx =>
        show (cornerCoordinate x).2 < 0 by linarith [hx.2]) fun x hx =>
          cornerDerivative_interior_ne_zero (hmap hx).1)
  · filter_upwards [ae_restrict_mem hZ.measurableSet] with x hx
    rw [← norm_toNNReal]
    refine Real.toNNReal_le_toNNReal ((norm_cornerFactor_le _ _).trans ?_)
    obtain ⟨-, h, -⟩ := cornerBack_spec (hmap hx)
    rw [cornerPoint_cornerCoordinate_interior hx.1] at h
    exact mul_le_mul h (add_le_add le_rfl (hA.norm_le x hx.1)) (by positivity) zero_le_two

/-- **Restriction of right-hand sides is a substitution.** -/
theorem isSubstitution_cornerRestrictionValue (hA : IsBoundedLead A a) :
    IsSubstitution (puncturedMeasure (∅ : Finset ℝ)) (puncturedMeasure ({0} : Finset ℝ))
      earlyZone cornerPoint (fun u => cornerFactor (A (cornerPoint u)) (cornerBack u))
      (4 : ℝ≥0) (8 * (1 + a)).toNNReal := by
  obtain ⟨-, hR, -, hmap⟩ := earlyCornerZone_zones
  have hc : ContinuousOn cornerPoint earlyZone := contDiffOn_cornerPoint.continuousOn.mono
    fun u hu => show u.2 < 0 by linarith [hu.2]
  refine ⟨hR.measurableSet, hc.aemeasurable hR.measurableSet, ?_, ?_, ?_⟩
  · rw [← holoMap_cornerWrite]
    refine map_holoMap_restrict_le (fun z hz =>
      (cornerWrite_spec.2.2 z hz).differentiableAt.differentiableWithinAt) cornerWrite_spec.1
      cornerWrite_spec.2.1 hR.measurableSet (fun u hu => hu.1) fun u hu => ?_
    rw [(cornerWrite_spec.2.2 _ (mem_interior_strip_iff.1 hu.1)).deriv,
      ContinuousLinearEquiv.apply_symm_apply, holoMap_cornerWrite,
      show puncturedDensity (∅ : Finset ℝ) u = 1 by simp [puncturedDensity]]
    exact_mod_cast (cornerBack_spec hu).2.2.2.2
  · refine (continuousOn_leadFactor ((contDiffOn_cornerDerivative.continuousOn.mono fun u hu =>
      show u.2 < 0 by linarith [hu.2]).mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_unscale.1.comp hc fun u hu => (hmap hu).1)))
      (hA.continuousOn.comp hc fun u hu => (hmap hu).1)).aestronglyMeasurable hR.measurableSet
  · filter_upwards [ae_restrict_mem hR.measurableSet] with u hu
    rw [← norm_toNNReal]
    exact Real.toNNReal_le_toNNReal ((norm_cornerFactor_le _ _).trans
      (mul_le_mul (cornerBack_spec hu).2.2.1 (add_le_add le_rfl (hA.norm_le _ (hmap hu).1))
        (by positivity) (by norm_num)))

/-- A right-hand side of the strip read at the middle corner. -/
def cornerExtensionValue (hA : IsBoundedLead A a) :
    Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) :=
  substitution (isSubstitution_cornerExtensionValue hA)

/-- A right-hand side of the triangle read in the coordinates of the middle corner. -/
def cornerRestrictionValue (hA : IsBoundedLead A a) :
    Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) :=
  substitution (isSubstitution_cornerRestrictionValue hA)

/-- The values of an extended right-hand side. -/
theorem coeFn_cornerExtensionValue (hA : IsBoundedLead A a)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) :
    ⇑(cornerExtensionValue hA f) =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
      earlyCornerZone.indicator fun x =>
        cornerFactor (A x) (cornerScale x) (f (cornerCoordinate x)) :=
  coeFn_substitution _ f

/-- The values of a restricted right-hand side. -/
theorem coeFn_cornerRestrictionValue (hA : IsBoundedLead A a)
    (g : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) :
    ⇑(cornerRestrictionValue hA g) =ᵐ[puncturedMeasure (∅ : Finset ℝ)]
      earlyZone.indicator fun u =>
        cornerFactor (A (cornerPoint u)) (cornerBack u) (g (cornerPoint u)) :=
  coeFn_substitution _ g

variable (d p) in
/-- **The bound** depends on that of the lead field alone. -/
theorem exists_norm_cornerValue_le (a : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hA : IsBoundedLead A a),
      ‖(cornerExtensionValue hA : Lp (Fin d → ℂ) p _ →L[ℝ] _)‖ ≤ C ∧
        ‖(cornerRestrictionValue hA : Lp (Fin d → ℂ) p _ →L[ℝ] _)‖ ≤ C := by
  refine ⟨max ((2 * (1 + a)).toNNReal * ((64 : ℝ≥0) : ℝ) ^ (1 / p).toReal)
    ((8 * (1 + a)).toNNReal * ((4 : ℝ≥0) : ℝ) ^ (1 / p).toReal), le_max_of_le_left (by positivity),
    fun A hA => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    unfold cornerExtensionValue substitution
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  · refine le_trans ?_ (le_max_right _ _)
    unfold cornerRestrictionValue substitution
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end FarFloer.Signs
