/-
An integral of three differentials for the volume of a frame, computed in a parametrisation.
-/
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.FrameVolume
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three differentials in a parametrisation

For smooth functions `φ`, `h 0`, `h 1`, `h 2` on a closed oriented three-manifold with a positive
frame `e`, `φ` supported in the image of an injective differentiable parametrisation `g` of the
constant sign `σ`, the integral of `φ det (e k (h j))` for the volume of the frame is `σ` times
the integral of `φ ∘ g` times the Jacobian determinant of `h ∘ g`
(`HeegaardFloer.integral_det_frameDeriv_eq`).
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module MeasureTheory

noncomputable section

namespace HeegaardFloer

/-- The sign of a family for the orientation of a basis is that of its determinant. -/
theorem frameSign_eq_sign_det {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    {o : _root_.Orientation ℝ V ι} (ho : b.orientation = o) {v : ι → V} (hv : b.det v ≠ 0) :
    frameSign o v = SignType.sign (b.det v) := by
  have := Module.Finite.of_basis b
  have hT : ⇑(b.constr ℝ v) ∘ ⇑b = v := funext fun i => b.constr_basis ℝ v i
  have hd : LinearMap.det (b.constr ℝ v) = b.det v := by
    conv_rhs => rw [← hT, b.det_comp, b.det_self, mul_one]
  rw [← hT, frameSign_comp_basis o b _ (hd ▸ hv), frameSign_basis_of_eq ho, hd, mul_one, hT]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The differential of a function as a form of degree one. -/
def differentialForm (f : M → ℝ) (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ 0
    (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) f x)

/-- The three-form `φ dh₀ ∧ dh₁ ∧ dh₂`. -/
def tripleForm (φ : M → ℝ) (h : Fin 3 → M → ℝ) (x : M) : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  φ x • wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differentialForm (h 0))
    (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differentialForm (h 1)) (differentialForm (h 2))) x

omit [IsManifold I ∞ M] in
/-- The value of the three-form is a determinant. -/
theorem tripleForm_apply (φ : M → ℝ) (h : Fin 3 → M → ℝ) (x : M) (v : Fin 3 → TangentSpace I x) :
    tripleForm φ h x v =
      φ x * (Matrix.of fun j k => differentialForm (h j) x ![v k]).det := by
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rw [tripleForm, ContinuousAlternatingMap.smul_apply, wedgeOne_apply_two, wedgeOne_apply_one,
    wedgeOne_apply_one, wedgeOne_apply_one, Matrix.det_fin_three, smul_eq_mul]
  simp only [ContinuousLinearMap.mul_apply', Matrix.of_apply]
  ring

omit [IsManifold I ∞ M] in
/-- The value of the differential. -/
theorem differentialForm_apply (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    differentialForm f x ![v] = mfderiv I 𝓘(ℝ) f x v := rfl

variable [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Three differentials in a parametrisation.**  Let `φ` vanish off the image under `g` of
`U`, on which `g` is injective and differentiable and sends the standard basis to frames of the
sign `σ`.  Then the integral of `φ det (e k (h j))` for the volume of the positive frame `e` is
`σ` times the integral over `U` of `φ (g z) det (∂ (h j ∘ g) / ∂ z k)`. -/
theorem integral_det_frameDeriv_eq (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {h : Fin 3 → M → ℝ}
    (hh : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (h j))
    {g : EuclideanSpace ℝ (Fin 3) → M} {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I g z) (hinj : InjOn g U)
    (hsupp : ∀ x, φ x ≠ 0 → x ∈ g '' U) {σ : ℝ}
    (hσ : ∀ z ∈ U, 0 < σ * (he.toBasisAt (mem_univ (g z))).det fun k =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I g z (EuclideanSpace.single k 1))
    (hσ1 : σ = 1 ∨ σ = -1) :
    ∫ x, φ x * (Matrix.of fun j k => frameDeriv e k (h j) x).det ∂frameVolume e =
      σ * ∫ z in U, φ (g z) * (Matrix.of fun j k =>
        fderiv ℝ (h j ∘ g) z (EuclideanSpace.single k 1)).det := by
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hval : ∀ x, tripleForm φ h x ![e 0 x, e 1 x, e 2 x] =
      φ x * (Matrix.of fun j k => frameDeriv e k (h j) x).det := fun x => by
    rw [tripleForm_apply]
    congr 2
    ext j k
    fin_cases k <;> rfl
  have hcont : ContinuousInCharts I (tripleForm (I := I) φ h) := by
    refine continuousInCharts_of_frame I (fun x => he.toBasisAt (mem_univ x)) (fun i => ?_) ?_
    · simp only [IsLocalFrameOn.toBasisAt_coe]
      exact (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
    · have h2 : (fun x => tripleForm φ h x (he.toBasisAt (mem_univ x))) = fun x =>
          φ x * (Matrix.of fun j k => frameDeriv e k (h j) x).det := by
        funext x
        rw [tripleForm_apply]
        congr 2
        ext j k
        simp only [Matrix.of_apply, differentialForm_apply, IsLocalFrameOn.toBasisAt_coe]
        rfl
      rw [h2]
      exact hφ.continuous.mul (Continuous.matrix_det (continuous_matrix fun j k =>
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) (hh j)).continuous))
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr hfr.symm)).toBasis with hbdef
  have hb : ∀ i, b i = EuclideanSpace.single (Fin.cast hfr i) 1 := fun i => by
    simp [hbdef, finCongr_symm]
  have hbv : b.addHaar = volume :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr hfr.symm)).addHaar_eq_volume
  have hleft : ∫ x, φ x * (Matrix.of fun j k => frameDeriv e k (h j) x).det ∂frameVolume e =
      Manifold.integral I o (tripleForm (I := I) φ h) := by
    rw [integral_eq_integral_frameVolume_three I o he ho hcont]
    simp only [hval]
  rw [hleft, integral_eq_setIntegral_of_null I o hcont hfr.symm b hU hg hinj ?_, hbv,
    ← integral_const_mul]
  · refine setIntegral_congr_fun hU fun z hz => ?_
    set x := g z
    set v : Fin 3 → TangentSpace I x := fun k =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I g z (EuclideanSpace.single k 1)
    have hv : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I g z (b (Fin.cast hfr.symm i))) =
        v := by
      funext i
      simp [v, hb]
    have hv' : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I g z (b i)) =
        v ∘ Fin.cast hfr := by
      funext i
      simp [v, hb]
    have hdet : ((he.toBasisAt (mem_univ x)).reindex (finCongr hfr.symm)).det (v ∘ Fin.cast hfr) =
        (he.toBasisAt (mem_univ x)).det v := by
      rw [Basis.det_reindex]
      congr 1
    have hpos := hσ z hz
    have hne : (he.toBasisAt (mem_univ x)).det v ≠ 0 := fun h0 => by
      simp only [v, x] at h0
      rw [h0, mul_zero] at hpos
      exact lt_irrefl _ hpos
    show frameSign (o.toFun x) _ • tripleForm φ h x _ = _
    rw [hv, hv', frameSign_eq_sign_det _ (ho x) (hdet.symm ▸ hne), hdet, tripleForm_apply,
      smul_eq_mul]
    have hs : (SignType.sign ((he.toBasisAt (mem_univ x)).det v) : ℝ) = σ := by
      rcases hσ1 with rfl | rfl
      · rw [one_mul] at hpos
        rw [sign_pos hpos]
        rfl
      · rw [neg_one_mul, Left.neg_pos_iff] at hpos
        rw [sign_neg hpos]
        rfl
    rw [hs]
    congr 3
    ext j k
    simp only [Matrix.of_apply, v]
    have hc := mfderiv_comp z ((hh j x).mdifferentiableAt (by simp)) (hg z hz)
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (EuclideanSpace.single k 1)) (mfderiv_eq_fderiv.symm.trans hc)
    exact this.symm
  · intro x
    refine measure_mono_null (fun y hy => ?_) measure_empty
    obtain ⟨-, hne, hmem⟩ := hy
    refine absurd (hsupp _ fun h0 => hne ?_) hmem
    rw [tripleForm, h0, zero_smul]

end HeegaardFloer
