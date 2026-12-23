/-
Complex structures tamed by invariant skew forms, and scaling them to `i`.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeLinear
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori

/-!
# Tamed complex structures

A skew form on `ℂ^d` that is invariant under `i` and positive on the pairs `(v, i v)` is the form
of a Hermitian metric.  The structures that it tames can be scaled to `i` among themselves, and
those for which the real vectors are isotropic have no real invariant vector.

## Main definitions and results

* `FloerAnalysis.Orientation.IsTamingForm β`: such a form.
* `FloerAnalysis.Orientation.IsTamedBy β A`: a structure tamed by it.
* `FloerAnalysis.Orientation.IsTamedBy.scale`: scaling.
* `FloerAnalysis.Orientation.edgeTest`: the imaginary parts of a vector and of its image.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
  {A M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A skew form, invariant under `i` and positive on `(v, i v)`. -/
structure IsTamingForm (β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) : Prop where
  skew : ∀ v w, β v w = -β w v
  map_smul_I : ∀ v w : Fin d → ℂ, β (Complex.I • v) (Complex.I • w) = β v w
  pos : ∀ v : Fin d → ℂ, v ≠ 0 → 0 < β v (Complex.I • v)

/-- The real vectors are isotropic for the form. -/
def IsIsotropicReal (β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) : Prop :=
  ∀ v w : Fin d → ℂ, (∀ k, (v k).im = 0) → (∀ k, (w k).im = 0) → β v w = 0

/-- The complex structure `A` is tamed by the taming form `β`. -/
structure IsTamedBy (β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ)
    (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  form : IsTamingForm β
  sq : A * A = -1
  pos : ∀ v, v ≠ 0 → 0 < β v (A v)

/-- The symmetric form of a taming form. -/
def symmetricForm (β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  β.bilinearComp (ContinuousLinearMap.id ℝ _) (Scaling.mulI (Fin d → ℂ))

/-- The value of the symmetric form. -/
theorem symmetricForm_apply (β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (v w : Fin d → ℂ) :
    symmetricForm β v w = β v (Complex.I • w) :=
  rfl

/-- The symmetric form is symmetric, invariant and positive. -/
theorem IsTamingForm.symmetricForm_spec (h : IsTamingForm β) :
    (∀ v w, symmetricForm β v w = symmetricForm β w v) ∧
      (∀ v w, symmetricForm β (Complex.I • v) (Complex.I • w) = symmetricForm β v w) ∧
      ∀ v, v ≠ 0 → 0 < symmetricForm β v v := by
  refine ⟨fun v w => ?_, fun v w => h.map_smul_I v _, h.pos⟩
  rw [symmetricForm_apply, symmetricForm_apply, ← h.map_smul_I w (Complex.I • v), smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg]
  exact h.skew v _

/-- Multiplication by `i` is tamed by every taming form. -/
theorem IsTamingForm.isTamedBy_mulI (h : IsTamingForm β) :
    IsTamedBy β (Scaling.mulI (Fin d → ℂ)) :=
  ⟨h, Scaling.mulI_mul_mulI, h.pos⟩

namespace IsTamedBy

/-- A tamed structure is in the domain of scaling. -/
theorem isUnit (h : IsTamedBy β A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (A + Scaling.mulI (Fin d → ℂ)) ∧ IsUnit (1 + t • Scaling.deviation A) := by
  obtain ⟨hs, hI, hp⟩ := h.form.symmetricForm_spec
  have hA : ∀ v, v ≠ 0 → 0 < symmetricForm β (Complex.I • v) (A v) := fun v hv => by
    rw [symmetricForm_apply, h.form.map_smul_I]
    exact h.pos v hv
  exact ⟨Scaling.isUnit_add_mulI_of_pos _ hp hA,
    Scaling.isUnit_one_add_smul_deviation _ hs hI hp h.sq hA ht⟩

/-- Scaling keeps a structure tamed. -/
theorem scale (h : IsTamedBy β A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTamedBy β (Scaling.scaleToI t A) := by
  obtain ⟨hs, hI, hp⟩ := h.form.symmetricForm_spec
  have hA : ∀ v, v ≠ 0 → 0 < symmetricForm β (Complex.I • v) (A v) := fun v hv => by
    rw [symmetricForm_apply, h.form.map_smul_I]
    exact h.pos v hv
  refine ⟨h.form, Scaling.scaleToI_mul_self (h.isUnit ht).2, fun v hv => ?_⟩
  have h1 := Scaling.scaleToI_pos _ hs hI hp h.sq hA ht hv
  rwa [symmetricForm_apply, h.form.map_smul_I] at h1

/-- The pullback by a complex linear isomorphism tames the conjugated structure. -/
theorem conj (h : IsTamedBy β A) (hM : IsUnit M)
    (hMI : ∀ v, M (Complex.I • v) = Complex.I • M v) :
    IsTamedBy (β.bilinearComp M M) (Ring.inverse M * A * M) := by
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.1 hM).1
  have hne : ∀ v, v ≠ 0 → M v ≠ 0 := fun v hv e => hv (hinj (e.trans (map_zero M).symm))
  have hc : ∀ v, M ((Ring.inverse M * A * M) v) = A (M v) := fun v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hM) (A (M v))
  refine ⟨⟨fun v w => h.form.skew _ _, fun v w => ?_, fun v hv => ?_⟩, ?_, fun v hv => ?_⟩
  · simp only [ContinuousLinearMap.bilinearComp_apply, hMI, h.form.map_smul_I]
  · simp only [ContinuousLinearMap.bilinearComp_apply, hMI]
    exact h.form.pos _ (hne v hv)
  · refine ContinuousLinearMap.ext fun v => hinj ?_
    show M ((Ring.inverse M * A * M) ((Ring.inverse M * A * M) v)) = M (-v)
    rw [hc, hc, map_neg]
    exact DFunLike.congr_fun h.sq (M v)
  · simp only [ContinuousLinearMap.bilinearComp_apply, hc]
    exact h.pos _ (hne v hv)

/-- Scaling commutes with conjugation by a complex linear isomorphism. -/
theorem scaleToI_conj (h : IsTamedBy β A) (hM : IsUnit M)
    (hMI : ∀ v, M (Complex.I • v) = Complex.I • M v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Scaling.scaleToI t (Ring.inverse M * A * M) =
      Ring.inverse M * Scaling.scaleToI t A * M := by
  obtain ⟨u, rfl⟩ := hM
  have hu : (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * Scaling.mulI (Fin d → ℂ) =
      Scaling.mulI (Fin d → ℂ) * ↑u⁻¹ := by
    have e : (u : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) * Scaling.mulI (Fin d → ℂ) =
        Scaling.mulI (Fin d → ℂ) * u := ContinuousLinearMap.ext hMI
    exact (Units.eq_inv_mul_iff_mul_eq u).2 (by rw [← mul_assoc, e, mul_assoc, u.mul_inv, mul_one])
      |>.symm
  simpa [Ring.inverse_unit] using
    Scaling.scaleToI_conj u⁻¹ hu t (h.isUnit ht).1 (h.isUnit ht).2

end IsTamedBy

/-- The vector of the imaginary parts of `v`, plus `i` times that of `A v`. -/
def edgeTest (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.proj k)) +
      (Scaling.mulI ℂ).comp
        (Complex.ofRealCLM.comp (Complex.imCLM.comp ((ContinuousLinearMap.proj k).comp A)))

/-- The value of the test. -/
theorem edgeTest_apply (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ) (k : Fin d) :
    edgeTest A v k = ((v k).im : ℂ) + Complex.I * ((A v k).im : ℂ) :=
  rfl

/-- The test depends continuously on the structure. -/
theorem continuous_edgeTest : Continuous (edgeTest (d := d)) := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun k => ?_
  simp only [edgeTest_apply]
  exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp
    (Complex.continuous_im.comp ((continuous_apply k).comp
      (ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).continuous))))

/-- A tamed structure with isotropic real vectors moves every real vector off the real ones. -/
theorem IsTamedBy.isUnit_edgeTest (h : IsTamedBy β A) (hiso : IsIsotropicReal β) :
    IsUnit (edgeTest A) := by
  refine Scaling.isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have hk : ∀ k, (v k).im = 0 ∧ (A v k).im = 0 := fun k => by
    have e := congrFun hv k
    rw [edgeTest_apply] at e
    simpa [Complex.ext_iff] using e
  by_contra hne
  exact (h.pos v hne).ne' (hiso v (A v) (fun k => (hk k).1) fun k => (hk k).2)

/-- The imaginary parts of a vector and of its image bound the vector where the test is
invertible. -/
theorem norm_le_of_isUnit_edgeTest (hA : IsUnit (edgeTest A)) (v : Fin d → ℂ) :
    ‖v‖ ≤ ‖Ring.inverse (edgeTest A)‖ *
      (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A v)‖) := by
  have e : Ring.inverse (edgeTest A) (edgeTest A v) = v :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hA) v
  conv_lhs => rw [← e]
  refine ((Ring.inverse (edgeTest A)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_)
      (norm_nonneg _))
  rw [edgeTest_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real]
    exact norm_le_pi_norm (TorusChart.coordIm d v) k
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact norm_le_pi_norm (TorusChart.coordIm d (A v)) k

end FloerAnalysis.Orientation
