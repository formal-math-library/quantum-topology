import Canon.Lemmas.Bordism.FlatConnection
import Canon.Lemmas.Gauge.TrivializationForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Smooth trivial bundles over flat space and the rotations of the plane

Ingredients of the flat model of a differential structure, kept free of the definitions that use
them.

* `PrincipalBundle.isSmooth_trivial`: with the charts of the product the trivial bundle is a
  smooth principal bundle.
* `FlatFrame.contMDiff_frame`: the frames of a smooth family of orthogonal matrices depend
  smoothly on the parameter.
* `FlatFrame.mfderiv_inner_frame`: the derivative of the pairing of a moving frame with a
  vector field of flat space.
* `FlatFrame.contMDiff_circleRotation`, `FlatFrame.mfderiv_circleRotation_exp`: the rotation
  matrix of a point of the circle is smooth, and its derivative along `Circle.exp` at `0` is the
  quarter turn.
-/

open Bundle MulOpposite Set Manifold
open scoped ContDiff

noncomputable section

universe u

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (B G : Type u) [TopologicalSpace B] [ChartedSpace HB B] [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [ContinuousMul G]

/-- The charts of the product on the total space of the trivial bundle. -/
@[reducible] def trivialChartedSpace : ChartedSpace (ModelProd HB H) (trivial B G).E :=
  inferInstanceAs (ChartedSpace (ModelProd HB H) (B × G))

attribute [local instance] trivialChartedSpace

/-- With the charts of the product the total space of the trivial bundle is a smooth manifold. -/
theorem isManifold_trivial [IsManifold IB ∞ B] [IsManifold I ∞ G] :
    IsManifold (IB.prod I) ∞ (trivial B G).E :=
  inferInstanceAs (IsManifold (IB.prod I) ∞ (B × G))

/-- With the charts of the product the trivial bundle is a smooth principal bundle. -/
theorem isSmooth_trivial [IsManifold IB ∞ B] [LieGroup I ∞ G]
    [IsManifold (IB.prod I) ∞ (trivial B G).E] :
    (trivial B G).IsSmooth IB I (IB.prod I) where
  contMDiff_proj := contMDiff_fst (M := B) (N := G)
  exists_trivialization b :=
    ⟨trivialTrivialization B G, mem_univ b, fun _ _ _ ↦ rfl, contMDiffOn_id (M := B × G),
      contMDiffOn_id (M := B × G)⟩
  contMDiff_smul :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd) :
      ContMDiff ((IB.prod I).prod I) (IB.prod I) ∞ fun x : (B × G) × G ↦ (x.1.1, x.1.2 * x.2))

end PrincipalBundle

namespace FlatFrame

variable {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace H' Q]

/-- A map into the tangent bundle of a vector space is smooth when the base point and the vector
are. -/
theorem contMDiff_tangent_mk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Q → F}
    (hf : ContMDiff I' 𝓘(ℝ, F) ∞ f) (hg : ContMDiff I' 𝓘(ℝ, F) ∞ g) :
    ContMDiff I' 𝓘(ℝ, F).tangent ∞ fun q ↦ (⟨f q, g q⟩ : TangentBundle 𝓘(ℝ, F) F) := by
  intro q
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hf q, ?_⟩
  simpa [trivializationAt_model_space_apply] using hg q

/-- The frames of a smooth family of orthogonal matrices at a smooth family of points depend
smoothly on the parameter. -/
theorem contMDiff_frame {f : Q → EuclideanSpace ℝ (Fin n)}
    {A : Q → Matrix.orthogonalGroup (Fin n) ℝ}
    (hf : ContMDiff I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (hA : ∀ k i, ContMDiff I' 𝓘(ℝ, ℝ) ∞ fun q ↦ (A q : Matrix (Fin n) (Fin n) ℝ) k i) (i : Fin n) :
    ContMDiff I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)).tangent ∞ fun q ↦
      (⟨f q, ofMatrix (f q) (A q) i⟩ :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) := by
  refine contMDiff_tangent_mk hf ?_
  have h : (fun q ↦ (show EuclideanSpace ℝ (Fin n) from ofMatrix (f q) (A q) i)) =
      fun q ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun k ↦
        (A q : Matrix (Fin n) (Fin n) ℝ) k i := funext fun q ↦ ofMatrix_eq (f q) (A q) i
  show ContMDiff I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    (fun q ↦ (show EuclideanSpace ℝ (Fin n) from ofMatrix (f q) (A q) i))
  rw [h]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.contMDiff.comp
    (contMDiff_pi_space.2 fun k ↦ hA k i)

/-- The derivative of the pairing of the frame `A(p) h(q)` with a vector field `Y` at the point
`f q`, at a parameter `p` where `h p = 1`: the `i`-th pairing changes by the derivative of `Y`
paired with the `i`-th vector, and by the sum of the derivatives of the entries `h j i` times the
pairings with the `j`-th vectors. -/
theorem mfderiv_inner_frame {f : Q → EuclideanSpace ℝ (Fin n)}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {h : Q → Matrix.orthogonalGroup (Fin n) ℝ} {p : Q}
    (hf : MDifferentiableAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p)
    (hh : ∀ j i, MDifferentiableAt I' 𝓘(ℝ, ℝ) (fun q ↦ (h q : Matrix (Fin n) (Fin n) ℝ) j i) p)
    (hp : h p = 1) {Y : (x : EuclideanSpace ℝ (Fin n)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x}
    (hY : MDiffAt (T% Y) (f p)) (i : Fin n) (v : TangentSpace I' p) :
    mfderiv I' 𝓘(ℝ, ℝ) (fun q ↦ inner ℝ (ofMatrix (f q) (A * h q) i) (Y (f q))) p v =
      inner ℝ (ofMatrix (f p) A i) (leviCivita (EuclideanSpace ℝ (Fin n)) Y (f p)
        (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p v)) +
      ∑ j, @id ℝ (mfderiv I' 𝓘(ℝ, ℝ) (fun q ↦ (h q : Matrix (Fin n) (Fin n) ℝ) j i) p v) *
        inner ℝ (ofMatrix (f p) A j) (Y (f p)) := by
  classical
  let c : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    WithLp.toLp 2 fun k ↦ (A : Matrix (Fin n) (Fin n) ℝ) k j
  let Y' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ Y x
  let φ : Fin n → Q → ℝ := fun j q ↦ innerSL ℝ (c j) (Y' (f q))
  have hfun : (fun q ↦ inner ℝ (ofMatrix (f q) (A * h q) i) (Y (f q))) =
      fun q ↦ ∑ j, (h q : Matrix (Fin n) (Fin n) ℝ) j i * φ j q := by
    funext q
    change inner ℝ (show EuclideanSpace ℝ (Fin n) from ofMatrix (f q) (A * h q) i) (Y' (f q)) = _
    rw [ofMatrix_eq]
    simp only [φ, c, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Submonoid.coe_mul, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hY' : DifferentiableAt ℝ Y' (f p) := differentiableAt_of_mdifferentiableAt hY
  have hφ : ∀ j, HasMFDerivAt I' 𝓘(ℝ, ℝ) (φ j) p
      (((innerSL ℝ (c j)).comp (fderiv ℝ Y' (f p))).comp
        (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p)) := fun j ↦
    (((innerSL ℝ (c j)).hasFDerivAt.comp (f p) hY'.hasFDerivAt).hasMFDerivAt).comp p
      hf.hasMFDerivAt
  have hsum := HasMFDerivAt.sum (t := Finset.univ) (f := fun j q ↦
    (h q : Matrix (Fin n) (Fin n) ℝ) j i * φ j q) (z := p)
    fun j _ ↦ (hh j i).hasMFDerivAt.mul (hφ j)
  rw [hfun]
  have hs : (fun q ↦ ∑ j, (h q : Matrix (Fin n) (Fin n) ℝ) j i * φ j q) =
      ∑ j, fun q ↦ (h q : Matrix (Fin n) (Fin n) ℝ) j i * φ j q :=
    funext fun q ↦ (Finset.sum_apply q Finset.univ fun j q ↦
      (h q : Matrix (Fin n) (Fin n) ℝ) j i * φ j q).symm
  rw [hs]
  refine (DFunLike.congr_fun hsum.mfderiv v).trans ?_
  refine (sum_apply (F := E' →L[ℝ] ℝ) Finset.univ _ v).trans ?_
  have hA : ∀ j, (show EuclideanSpace ℝ (Fin n) from ofMatrix (f p) A j) = c j := fun j ↦
    ofMatrix_eq (f p) A j
  change ∑ j, ((h p : Matrix (Fin n) (Fin n) ℝ) j i *
      inner ℝ (c j) (fderiv ℝ Y' (f p) (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p v)) +
        inner ℝ (c j) (Y' (f p)) *
          @id ℝ (mfderiv I' 𝓘(ℝ, ℝ) (fun q ↦ (h q : Matrix (Fin n) (Fin n) ℝ) j i) p v)) =
    inner ℝ (show EuclideanSpace ℝ (Fin n) from ofMatrix (f p) A i)
      (fderiv ℝ Y' (f p) (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p v)) +
      ∑ j, @id ℝ (mfderiv I' 𝓘(ℝ, ℝ) (fun q ↦ (h q : Matrix (Fin n) (Fin n) ℝ) j i) p v) *
        inner ℝ (show EuclideanSpace ℝ (Fin n) from ofMatrix (f p) A j) (Y' (f p))
  simp only [hA, hp, Finset.sum_add_distrib, OneMemClass.coe_one, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

attribute [local instance] finrank_real_complex_fact'

/-- The entries of the rotation matrix of a point of the circle are smooth. -/
theorem contMDiff_circleRotation (j i : Fin 2) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      fun z : Circle ↦ (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) j i := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hre := Complex.reCLM.contMDiff.comp hc
  have him := Complex.imCLM.contMDiff.comp hc
  fin_cases j <;> fin_cases i
  · exact hre
  · exact him.neg
  · exact him
  · exact hre

/-- Along `Circle.exp` at `0` the entries of the rotation matrix have as derivatives the entries
of the quarter turn. -/
theorem mfderiv_circleRotation_exp (j i : Fin 2) :
    @id ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun z : Circle ↦ (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) j i) 1
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ))) =
      (quarterTurn : Matrix (Fin 2) (Fin 2) ℝ) j i := by
  have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (0 : ℝ)
    ((contMDiff_circleRotation j i).mdifferentiableAt (by simp) (x := 1))
    ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)) Circle.exp_zero (1 : ℝ)
  refine (congrArg (@id ℝ) h.symm).trans ?_
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ _ (0 : ℝ) 1 = _
  rw [fderiv_eq_smul_deriv, one_smul]
  have he : ((fun z : Circle ↦ (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) j i) ∘ Circle.exp) =
      fun t : ℝ ↦ !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] j i := by
    funext t
    simp [coe_circleRotation, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  rw [he, coe_quarterTurn]
  fin_cases j <;> fin_cases i <;>
    simp [(Real.hasDerivAt_cos 0).deriv, (Real.hasDerivAt_sin 0).deriv]

end FlatFrame
