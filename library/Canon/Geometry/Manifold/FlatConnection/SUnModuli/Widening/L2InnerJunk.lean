import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.MeasureTheory.ChartDetermined
import Mathlib.LinearAlgebra.Complex.FiniteDimensional


open Bundle MeasureTheory Complex Manifold
open scoped Manifold InnerProductSpace

noncomputable section

namespace FlatConnection.SUnModuli.Widening.L2InnerJunk

def flatFormC : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (innerSL ℝ (E := ℂ)).comp (Complex.I • ContinuousLinearMap.id ℝ ℂ)

def flatForm (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := flatFormC

lemma flatFormC_apply (v w : ℂ) : flatFormC v w = v.re * w.im - v.im * w.re := by
  change ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]; ring

lemma inner_sq_of_orthonormal (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    (a.re * b.im - a.im * b.re) ^ 2 = 1 := by
  rw [Complex.inner] at hab
  simp only [mul_re, conj_re, conj_im] at hab
  have ha' : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a; rw [ha, Complex.normSq_apply] at this; linarith
  have hb' : b.re ^ 2 + b.im ^ 2 = 1 := by
    have := Complex.sq_norm b; rw [hb, Complex.normSq_apply] at this; linarith
  linear_combination (b.re ^ 2 + b.im ^ 2) * ha' + hb' - (a.re * b.re + a.im * b.im) * hab

lemma det_flatForm :
    Matrix.det (fun i j => flatFormC (stdOrthonormalBasis ℝ ℂ i) (stdOrthonormalBasis ℝ ℂ j)) =
      (1 : ℝ) ^ 2 := by
  set b := stdOrthonormalBasis ℝ ℂ
  set e := finCongr Complex.finrank_real_complex
  refine (Matrix.det_reindex_self e (Matrix.of fun i j => flatFormC (b i) (b j))).symm.trans ?_
  rw [Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, flatFormC_apply]
  have h := inner_sq_of_orthonormal (b (e.symm 0)) (b (e.symm 1)) (b.orthonormal.1 _)
    (b.orthonormal.1 _) (b.orthonormal.2 (by simp [e]))
  linear_combination h

def flatLiouville : LiouvilleMeasure 𝓘(ℝ, ℂ) flatForm where
  μ := volume.withDensity fun _ => ENNReal.ofReal 1
  map_chart x := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, PartialEquiv.refl_target,
      PartialEquiv.refl_coe, Measure.restrict_univ, Measure.map_id]
    congr 1
    funext y
    have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
      exact mfderiv_id
    rw [← Real.sqrt_sq zero_le_one, ← det_flatForm, hm]
    rfl

theorem l2Inner_one_one_eq_zero :
    l2Inner (L := Trivial ℂ ℂ) flatForm (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) = 0 ∧
      (∀ z : ℂ, ⟪(fun _ => (1 : ℂ) : ℂ → ℂ) z, (fun _ => (1 : ℂ) : ℂ → ℂ) z⟫_ℂ = 1) ∧
      ¬ CompactSpace ℂ := by
  refine ⟨?_, fun _ => by simp, fun _ => noncompact_univ ℂ isCompact_univ⟩
  have hv : liouvilleVolume flatForm = flatLiouville.μ :=
    le_antisymm (iSup_le fun vol => (Measure.ext_of_map_extChartAt 𝓘(ℝ, ℂ) fun x =>
      (vol.map_chart x).trans (flatLiouville.map_chart x).symm).le)
      (le_iSup (fun v : LiouvilleMeasure 𝓘(ℝ, ℂ) flatForm => v.μ) flatLiouville)
  rw [l2Inner, hv]
  change ∫ _, ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ ∂(volume.withDensity fun _ : ℂ => ENNReal.ofReal 1) = 0
  rw [ENNReal.ofReal_one, show (fun _ : ℂ => (1 : ENNReal)) = 1 from rfl, withDensity_one,
    integral_const]
  have hinf : (volume : Measure ℂ) Set.univ = ⊤ := measure_univ_of_isAddLeftInvariant _
  simp [Measure.real, hinf]

end FlatConnection.SUnModuli.Widening.L2InnerJunk
