/-
Potentials glued at the middle corner are potentials.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Corner

/-!
# Potentials glued at the middle corner

For static pieces and long necks the two fields that meet in the neck agree there, so the glued
field is a potential with the end of the outer piece at the middle corner and those of the triangle
at the two others.

## Main results

* `FarFloer.Signs.exists_isTrianglePotential_cornerGlueField`: the glued potential.
-/

open Set Filter Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate cornerDerivative
  cornerCoordinate_cornerPoint exists_forall_norm_cornerPoint_lt scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b b' c : Fin d → ℝ} {R : ℝ}
  {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A field that near each point is one of two smooth fields is smooth. -/
theorem contDiffWithinAt_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K f : ℝ × ℝ → F} {A U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (hU : U ∈ 𝓝 p)
    (hA : triangleStrip ∩ U ⊆ A) (hf : ContDiffOn ℝ ∞ f A)
    (h : EqOn K f (triangleStrip ∩ U)) : ContDiffWithinAt ℝ ∞ K triangleStrip p :=
  (contDiffWithinAt_inter hU).1
    (((hf p (hA ⟨hp, mem_of_mem_nhds hU⟩)).mono hA).congr h (h ⟨hp, mem_of_mem_nhds hU⟩))

/-- **Potentials glued at the middle corner.** -/
theorem exists_isTrianglePotential_cornerGlueField (hS : IsTrianglePotential a b c S)
    (hR : IsTriangleStaticPotential a b c R S) (hS' : IsPotential b' b S')
    (hR' : IsStatic b' b R S') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, IsTrianglePotential a b' c (cornerGlueField S S' T) := by
  obtain ⟨Rc, hRc⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  have hR1 : 1 ≤ R := hR.1
  refine ⟨|Rc| + R + 1, fun T hT => ?_⟩
  rw [ge_iff_le] at hT
  have hT0 : 1 ≤ T := by linarith [abs_nonneg Rc]
  -- early times at the middle corner are small points
  have hsmall : ∀ x ∈ triangleStrip, (cornerCoordinate x).2 ≤ -T → x.1 < 1 / 8 ∧ |x.2| < 1 / 8 := by
    intro x hx hq
    have hs := fst_lt_half_of_snd_cornerCoordinate_neg hx (by linarith)
    have hn := hRc (cornerCoordinate x) (by linarith [le_abs_self Rc])
    rw [cornerPoint_cornerCoordinate hx hs] at hn
    exact ⟨(le_abs_self _).trans_lt ((norm_fst_le x).trans_lt hn), (norm_snd_le x).trans_lt hn⟩
  refine ⟨fun p hp => ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge (1 / 8 : ℝ) p.1 with h8 | h8
    · refine contDiffWithinAt_of_eventuallyEq (A := triangleStrip) (U := {x | (1 / 8 : ℝ) < x.1}) hp
        ((isOpen_lt continuous_const continuous_fst).mem_nhds h8) inter_subset_left hS.contDiffOn
        fun x hx => if_neg fun hq => ?_
      exact absurd (hsmall x hx.1 hq).1 (not_lt.2 (le_of_lt hx.2))
    have hhalf : triangleStrip ∩ {x | x.1 < 1 / 2} ∈ 𝓝[triangleStrip] p :=
      inter_mem_nhdsWithin _ ((isOpen_lt continuous_fst continuous_const).mem_nhds
        (show p.1 < 1 / 2 by linarith))
    have hcont : ContinuousWithinAt (fun x => (cornerCoordinate x).2) triangleStrip p :=
      continuous_snd.continuousAt.comp_continuousWithinAt
        ((contDiffOn_cornerCoordinate.continuousOn p
          ⟨hp, show p.1 < 1 / 2 by linarith⟩).mono_of_mem_nhdsWithin hhalf)
    rcases lt_or_ge (cornerCoordinate p).2 (-R) with hq | hq
    · set A := triangleStrip ∩ {x | x.1 < 1 / 2} ∩ {x | (cornerCoordinate x).2 < -R}
      have hA : A ∈ 𝓝[triangleStrip] p :=
        inter_mem hhalf (hcont.preimage_mem_nhdsWithin (Iio_mem_nhds hq))
      have hk : ContDiffOn ℝ ∞ (fun x => (conj (cornerDerivative (cornerCoordinate x)))⁻¹) A :=
        (conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
          (contDiffOn_cornerDerivative.comp (contDiffOn_cornerCoordinate.mono inter_subset_left)
            fun x hx => show (cornerCoordinate x).2 < 0 by
              linarith [show (cornerCoordinate x).2 < -R from hx.2])).inv fun x hx =>
          (map_ne_zero (starRingEnd ℂ)).2 (cornerDerivative_ne_zero
            (show (cornerCoordinate x).2 < 0 by
              linarith [show (cornerCoordinate x).2 < -R from hx.2]))
      have hf : ContDiffOn ℝ ∞ (fun x =>
          (scaleBy (conj (cornerDerivative (cornerCoordinate x)))⁻¹
            (FloerAnalysis.Gauge.mulI d)).comp (S' (stripPointAtCorner T x))) A :=
        (((reCLM.contDiff.comp_contDiffOn hk).smul contDiffOn_const).add
          ((imCLM.contDiff.comp_contDiffOn hk).smul contDiffOn_const)).clm_comp
          (hS'.contDiffOn.comp
            ((contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).comp_contDiffOn
              (contDiffOn_cornerCoordinate.mono inter_subset_left))
            fun x hx => ⟨(cornerCoordinate_mem hx.1.1 hx.1.2).1.1, mem_univ _⟩)
      have he : cornerGlueField S S' T =ᶠ[𝓝[triangleStrip] p] fun x =>
          (scaleBy (conj (cornerDerivative (cornerCoordinate x)))⁻¹
            (FloerAnalysis.Gauge.mulI d)).comp (S' (stripPointAtCorner T x)) := by
        filter_upwards [hA] with x hx
        simp only [cornerGlueField]
        split_ifs with hc
        · rfl
        have hx2 : (cornerCoordinate x).2 < 0 := by
          linarith [show (cornerCoordinate x).2 < -R from hx.2]
        have hb := (hR.2 (cornerCoordinate x).1 (cornerCoordinate x).2).2.2
          (cornerCoordinate_mem hx.1.1 hx.1.2).1.1 (le_of_lt hx.2)
        simp only [cornerPotential, cornerPoint_cornerCoordinate hx.1.1 hx.1.2] at hb
        rw [show S' (stripPointAtCorner T x) = diagI b from (hR' _ _).2
            (show R ≤ (cornerCoordinate x).2 + 2 * T by linarith [not_le.1 hc, abs_nonneg Rc]),
          ← hb, ← ContinuousLinearMap.comp_assoc, scaleBy_mulI_comp,
          inv_mul_cancel₀ ((map_ne_zero _).2 (cornerDerivative_ne_zero hx2))]
        exact ContinuousLinearMap.ext fun v => by simp [scaleBy_mulI_apply]
      exact ((hf p (mem_of_mem_nhdsWithin hp hA)).mono_of_mem_nhdsWithin hA).congr_of_eventuallyEq
        he (he.eq_of_nhdsWithin hp)
    · have he : cornerGlueField S S' T =ᶠ[𝓝[triangleStrip] p] S := by
        filter_upwards [hcont.preimage_mem_nhdsWithin
          (Ioi_mem_nhds (show -T < (cornerCoordinate p).2 by linarith [abs_nonneg Rc]))] with x hx
        exact if_neg (not_le.2 hx)
      exact (hS.contDiffOn p hp).congr_of_eventuallyEq he (he.eq_of_nhdsWithin hp)
  · refine ((EndLimit.const (diagI a) (-1)).congr (T₀ := R) fun p hp ht => ?_).convergesAtEnd
    simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul] at ht
    rw [cornerGlueField, if_neg fun hq => ?_]
    · exact (hR.2 p.1 p.2).1 (by linarith)
    · linarith [abs_lt.1 (hsmall p ⟨hp, fun h => by
        rw [mem_singleton_iff.1 h] at ht; simp at ht; linarith⟩ hq).2]
  · refine ((EndLimit.const (diagI b') (-1)).congr (T₀ := 3 * T) fun q hq ht => ?_).convergesAtEnd
    simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul] at ht
    have hq2 : q.2 < 0 := by linarith
    simp only [cornerPotential, cornerGlueField, stripPointAtCorner,
      cornerCoordinate_cornerPoint hq2 hq.1, if_pos (show q.2 ≤ -T by linarith)]
    rw [← ContinuousLinearMap.comp_assoc, scaleBy_mulI_comp,
      mul_inv_cancel₀ ((map_ne_zero _).2 (cornerDerivative_ne_zero hq2)),
      (hR' q.1 _).1 (show q.2 + 2 * T ≤ -R by linarith [abs_nonneg Rc])]
    exact ContinuousLinearMap.ext fun v => by simp [scaleBy_mulI_apply]
  · refine ((EndLimit.const (diagI c) 1).congr (T₀ := R) fun p hp ht => ?_).convergesAtEnd
    simp only [Units.val_one, Int.cast_one, one_mul] at ht
    rw [cornerGlueField, if_neg fun hq => ?_]
    · exact (hR.2 p.1 p.2).2.1 ht
    · linarith [abs_lt.1 (hsmall p ⟨hp, fun h => by
        rw [mem_singleton_iff.1 h] at ht; simp at ht; linarith⟩ hq).2]

end FarFloer.Signs
