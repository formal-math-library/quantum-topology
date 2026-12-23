import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.TwoDim

open Bundle MeasureTheory VectorField Complex Manifold
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FlatConnection.SUnModuli.Widening.RicciPotentialPlane

/-- Multiplication by `i` on `ℂ`, as a real linear map. -/
def mulI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ

@[simp] lemma mulI_apply (v : ℂ) : mulI v = Complex.I * v := rfl

/-- The flat area form `(v, w) ↦ Im(v̄ w) = ⟪i v, w⟫_ℝ` on `ℂ`. -/
def flatFormC : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (innerSL ℝ (E := ℂ)).comp mulI

/-- The flat area form as a field of bilinear forms on the tangent spaces of `ℂ`. -/
def flatForm (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := flatFormC

lemma flatFormC_apply (v w : ℂ) : flatFormC v w = v.re * w.im - v.im * w.re := by
  change ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]; ring

lemma mvfderiv_eq_fderiv (g : ℂ → ℝ) (x : ℂ) : mvfderiv 𝓘(ℝ, ℂ) g x = fderiv ℝ g x := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  rfl

lemma lieBracketWithin_univ_apply (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ X Y .univ x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [lieBracketWithin_univ, lieBracket_eq]

lemma mlieBracket_apply (X Y : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z) (x : ℂ) :
    mlieBracket 𝓘(ℝ, ℂ) X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact lieBracketWithin_univ_apply X Y x

lemma nijenhuis_mulI (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ (fun y => Complex.I * X y) (fun y => Complex.I * Y y) .univ x -
      Complex.I * lieBracketWithin ℝ (fun y => Complex.I * X y) Y .univ x -
      Complex.I * lieBracketWithin ℝ X (fun y => Complex.I * Y y) .univ x -
      lieBracketWithin ℝ X Y .univ x = 0 := by
  have h (Z : ℂ → ℂ) : fderiv ℝ (fun y => Complex.I * Z y) x = Complex.I • fderiv ℝ Z x := by
    rw [show (fun y => Complex.I * Z y) = Complex.I • Z from rfl, fderiv_const_smul_field]; rfl
  simp only [lieBracketWithin_univ, lieBracket_eq, h, smul_apply, smul_eq_mul]
  linear_combination (fderiv ℝ X x (Y x) - fderiv ℝ Y x (X x)) * I_mul_I

attribute [local instance] Complex.finrank_real_complex_fact

/-- The area form `dx ∧ dy` on `ℂ` as a continuous alternating map. -/
def areaForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  Complex.orientation.volumeForm.mkContinuous 1 fun m => by
    simpa only [Real.norm_eq_abs, one_mul] using Complex.orientation.abs_volumeForm_apply_le m

lemma areaForm_apply (v w : ℂ) : areaForm ![v, w] = v.re * w.im - v.im * w.re := by
  change Complex.orientation.volumeForm ![v, w] = _
  rw [← Complex.orientation.areaForm_to_volumeForm, Complex.areaForm]
  simp only [mul_im, conj_re, conj_im]; ring

/-- Every alternating 3-form on the real plane `ℂ` vanishes. -/
lemma alternating_three_eq_zero (f : ℂ [⋀^Fin 3]→L[ℝ] ℝ) : f = 0 := by
  ext v
  have hv : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [Complex.finrank_real_complex, Fintype.card_fin] at this
    omega
  exact f.toAlternatingMap.map_linearDependent v hv

/-- `dx ∧ dy` as a symplectic form on `ℂ`. -/
def flatSymplectic : SymplecticForm 𝓘(ℝ, ℂ) ℂ where
  toFun _ := areaForm
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, ℂ) ℂ (fun _ => areaForm) x = fun _ => areaForm := by
      funext y
      have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
          ContinuousLinearMap.id ℝ ℂ := by
        rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
        exact mfderiv_id
      simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ, hm]
      rfl
    rw [h]
    exact contDiffWithinAt_const
  closed x := alternating_three_eq_zero _
  nondegenerate x (v : ℂ) hv := by
    have h := hv (Complex.I * v)
    change areaForm ![v, Complex.I * v] = 0 at h
    rw [areaForm_apply] at h
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add] at h
    show v = (0 : ℂ)
    exact Complex.ext (by rw [zero_re]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])
      (by rw [zero_im]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])

/-- The flat Kähler structure `(ℂ, dx ∧ dy, i)`. -/
def flatKahler : KahlerStructure 𝓘(ℝ, ℂ) flatForm where
  J _ := mulI
  contMDiff_J X hX := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
    exact mulI.contDiff.comp hX
  J_J x (v : ℂ) := by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  symplecticForm := flatSymplectic
  symplecticForm_apply x (v w : ℂ) := by
    change areaForm ![v, w] = flatFormC v w
    rw [areaForm_apply, flatFormC_apply]
  Ω_J x (v w : ℂ) := by
    change flatFormC (Complex.I * v) (Complex.I * w) = flatFormC v w
    simp only [flatFormC_apply, mul_re, mul_im, I_re, I_im]; ring
  Ω_pos x (v : ℂ) hv := by
    change 0 < flatFormC v (Complex.I * v)
    rw [flatFormC_apply]
    simp only [mul_re, mul_im, I_re, I_im]
    have := Complex.normSq_pos.mpr (show v ≠ 0 from hv)
    rw [Complex.normSq_apply] at this
    nlinarith
  nijenhuis X Y hX hY x := by
    simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact nijenhuis_mulI X Y x

lemma differentiableAt_of_mdifferentiableAt {σ : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z} {x : ℂ}
    (h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun z => (⟨z, σ z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) x) : DifferentiableAt ℝ σ x := by
  have h' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => σ z) x :=
    ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := 1)).mdifferentiableAt
      (by norm_num)).comp x h
  exact mdifferentiableAt_iff_differentiableAt.mp h'

/-- The flat connection `∇ = d` on the tangent bundle of `ℂ`. -/
def flatTCov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) where
  toFun σ z := fderiv ℝ (σ : ℂ → ℂ) z
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => fderiv_add (differentiableAt_of_mdifferentiableAt hσ)
        (differentiableAt_of_mdifferentiableAt hσ')
      leibniz := fun {σ g x} hσ hg _ => by
        rw [mvfderiv_eq_fderiv]
        exact fderiv_smul (mdifferentiableAt_iff_differentiableAt.mp hg)
          (differentiableAt_of_mdifferentiableAt hσ) }

/-- Product rule for `y ↦ DZ(y)(Y y)`. -/
lemma fderiv_fderiv_clm_apply {Z Y : ℂ → ℂ} (hZ : ContDiff ℝ ∞ Z) (hY : ContDiff ℝ ∞ Y)
    (x v : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ Z y (Y y)) x v =
      fderiv ℝ (fderiv ℝ Z) x v (Y x) + fderiv ℝ Z x (fderiv ℝ Y x v) := by
  have hZ' : DifferentiableAt ℝ (fderiv ℝ Z) x :=
    (contDiff_infty_iff_fderiv.mp hZ).2.differentiable (by simp) x
  rw [(hZ'.hasFDerivAt.clm_apply (hY.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

/-- `d` is flat: `∇_X∇_Y Z − ∇_Y∇_X Z − ∇_{[X,Y]} Z = 0` (symmetry of `D²Z`). -/
lemma flat_curvature {Z X Y : ℂ → ℂ} (hZ : ContDiff ℝ ∞ Z) (hX : ContDiff ℝ ∞ X)
    (hY : ContDiff ℝ ∞ Y) (x : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ Z y (Y y)) x (X x) -
      fderiv ℝ (fun y => fderiv ℝ Z y (X y)) x (Y x) -
      fderiv ℝ Z x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) = 0 := by
  have hs := (hZ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [fderiv_fderiv_clm_apply hZ hY, fderiv_fderiv_clm_apply hZ hX, map_sub]
  linear_combination hs

/-- `d(ω(Y, JZ)) = ω(dY, JZ) + ω(Y, J dZ)` for the constant form `ω`. -/
lemma flat_metric {Y Z : ℂ → ℂ} {x : ℂ} (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (v : ℂ) :
    fderiv ℝ (fun y => flatFormC (Y y) (Complex.I * Z y)) x v =
      flatFormC (fderiv ℝ Y x v) (Complex.I * Z x) +
        flatFormC (Y x) (Complex.I * fderiv ℝ Z x v) := by
  have hIZ : DifferentiableAt ℝ (fun y => Complex.I * Z y) x :=
    (differentiableAt_const _).mul hZ
  have hD : fderiv ℝ (fun y => Complex.I * Z y) x v = Complex.I * fderiv ℝ Z x v := by
    rw [fderiv_const_mul hZ]; rfl
  rw [flatFormC.fderiv_of_bilinear hY hIZ]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply]
  change flatFormC (Y x) (fderiv ℝ (fun y => Complex.I * Z y) x v) +
    flatFormC (fderiv ℝ Y x v) (Complex.I * Z x) = _
  rw [hD, add_comm]

/-- The Levi-Civita connection `d` of the flat Kähler plane, with curvature `0`. -/
def flatKahlerConnection : KahlerConnection flatKahler where
  cov := flatTCov
  contMDiff_cov X Y hX hY := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
    exact (contDiff_infty_iff_fderiv.mp hY).2.clm_apply hX
  torsion_eq_zero := by
    rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y x _ _
    rw [mlieBracket_apply]
    rfl
  cov_metric Y Z hY hZ x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY hZ
    rw [mfderiv_eq_fderiv]
    exact flat_metric (hY.differentiable (by simp) x) (hZ.differentiable (by simp) x) v
  cov_J Y hY x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY
    change fderiv ℝ (fun y => mulI ((Y : ℂ → ℂ) y)) x v = mulI (fderiv ℝ (Y : ℂ → ℂ) x v)
    have h := (mulI.hasFDerivAt.comp x (hY.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg (fun f => f v) h
  R _ := 0
  R_apply X Y Z hX hY hZ x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY hZ
    rw [mlieBracket_apply]
    exact (flat_curvature hZ hX hY x).symm

/-- For an orthonormal pair `a, b` of `ℂ`, `(dx ∧ dy)(a, b)² = 1`. -/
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

/-- The Liouville measure of the flat area form on `ℂ`: Lebesgue measure (density `1`). -/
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

/-- Widening witness: on the flat Kähler plane `(ℂ, dx ∧ dy, i)` with its Lebesgue Liouville
measure, `F = 0` is a Ricci potential for the Ricci form `0` at `n = 0`, while the source's
standing assumption that the manifold is compact fails for `ℂ`. The witness is degenerate: the
Ricci form, `n` and `F` vanish.
Catalogue: qt-def-ricci-potential. -/
theorem isRicciPotential_plane :
    IsRicciPotential flatKahler flatLiouville 0 0 0 ∧ ¬ CompactSpace ℂ := by
  refine ⟨⟨⟨inferInstance, flatKahlerConnection, fun x v w => ?_⟩, contMDiff_const, integral_zero _ _,
    fun X Y _ _ x => ?_⟩, fun _ => noncompact_univ ℂ isCompact_univ⟩
  · change (0 : ℝ) = LinearMap.trace ℝ ℂ ((mulI).comp (0 : ℂ →L[ℝ] ℂ)) / 2
    simp
  · have h0 (y : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (0 : ℂ → ℝ) y = 0 := mfderiv_const
    have h1 (Z : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y) :
        (fun y => -(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (0 : ℂ → ℝ) y) (flatKahler.J y (Z y))) =
          fun _ => 0 := by
      funext y; rw [h0]; exact neg_zero
    have hddc : ddc flatKahler 0 X Y x = 0 := by
      unfold ddc
      simp only []
      erw [h1 X, h1 Y, h0]
      change (0 : ℝ) - 0 - -0 = 0
      norm_num
    rw [hddc]
    simp

end FlatConnection.SUnModuli.Widening.RicciPotentialPlane
