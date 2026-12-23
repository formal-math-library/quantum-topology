import Canon.FloerAnalysis.Energy
import Canon.Lemmas.HeegaardFloer.StripMap
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex

/-!
# Tests of the energy of a map

The energy for a Euclidean target is computed on linear maps, which fixes the norm, the factor one
half and the measure; it vanishes on constant maps, can be infinite, grows with the domain, and is
unchanged by an injective holomorphic change of the variable; in particular the strip and the disc
give the same energy.  For a metric that varies from point to point it reads the metric at the image.
-/

namespace FloerAnalysis

namespace EnergySanity

open MeasureTheory

open scoped Manifold ContDiff ENNReal


/-- The Euclidean metric of an inner product space, as a smooth metric. -/
noncomputable def euclidean (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F fun x : F => TangentSpace 𝓘(ℝ, F) x where
  inner := (riemannianMetricVectorSpace F).inner
  symm := (riemannianMetricVectorSpace F).symm
  pos := (riemannianMetricVectorSpace F).pos
  isVonNBounded := (riemannianMetricVectorSpace F).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace F).contMDiff.of_le le_top

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A linear map into a Euclidean space has as energy half the sum of the squared lengths of the
images of `1` and `i`, times the area. -/
theorem energy_linear (L : ℂ →L[ℝ] F) (Ω : Set ℂ) :
    energy (euclidean F) Ω L =
      2⁻¹ * (ENNReal.ofReal (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) * volume Ω) := by
  have h : ∀ (z v : ℂ),
      (euclidean F).inner (L z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) L z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) L z v) = ‖L v‖ ^ 2 := by
    intro z v
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact real_inner_self_eq_norm_sq (L v)
  simp only [energy, h, setLIntegral_const]

/-- The energy of the identity of the plane is the area. -/
theorem energy_identity (Ω : Set ℂ) : energy (euclidean ℂ) Ω id = volume Ω := by
  have h := energy_linear (ContinuousLinearMap.id ℝ ℂ) Ω
  simp only [ContinuousLinearMap.coe_id'] at h
  rw [h]
  norm_num
  rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The energy of the real part is half the area: one of the two directions is killed. -/
theorem energy_re (Ω : Set ℂ) : energy (euclidean ℝ) Ω Complex.re = 2⁻¹ * volume Ω := by
  refine (energy_linear Complex.reCLM Ω).trans ?_
  simp

/-- The energy of the imaginary part is half the area as well. -/
theorem energy_im (Ω : Set ℂ) : energy (euclidean ℝ) Ω Complex.im = 2⁻¹ * volume Ω := by
  refine (energy_linear Complex.imCLM Ω).trans ?_
  simp

/-- On the unit disc the identity has energy `π`. -/
theorem energy_identity_ball :
    energy (euclidean ℂ) (Metric.ball 0 1) id = ENNReal.ofReal Real.pi := by
  rw [energy_identity, Complex.volume_ball]
  simp [ENNReal.ofReal, Real.toNNReal_of_nonneg Real.pi_pos.le]
  rfl

/-- The energy of the identity of the whole plane is infinite. -/
theorem energy_identity_univ : energy (euclidean ℂ) Set.univ id = ⊤ := by
  rw [energy_identity]
  exact measure_univ_of_isAddLeftInvariant _

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x)

/-- A constant map has no energy. -/
theorem energy_const (Ω : Set ℂ) (x : M) : energy g Ω (fun _ => x) = 0 := by
  have h : ∀ z (v : TangentSpace 𝓘(ℝ, ℂ) z),
      g.inner x (mfderiv 𝓘(ℝ, ℂ) I (fun _ : ℂ => x) z v)
        (mfderiv 𝓘(ℝ, ℂ) I (fun _ : ℂ => x) z v) = 0 := by
    intro z v
    rw [mfderiv_const]
    exact congrFun (congrArg DFunLike.coe (map_zero (g.inner x))) _
  rw [energy, show (fun z : ℂ => ENNReal.ofReal
      (g.inner x (mfderiv 𝓘(ℝ, ℂ) I (fun _ : ℂ => x) z (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I (fun _ : ℂ => x) z (1 : ℂ)) +
      g.inner x (mfderiv 𝓘(ℝ, ℂ) I (fun _ : ℂ => x) z Complex.I)
        (mfderiv 𝓘(ℝ, ℂ) I (fun _ : ℂ => x) z Complex.I))) = fun _ => 0 from
      funext fun z => by rw [h z (1 : ℂ), h z Complex.I, add_zero, ENNReal.ofReal_zero]]
  simp

/-- The energy grows with the domain. -/
theorem energy_mono {Ω Ω' : Set ℂ} (h : Ω ⊆ Ω') (u : ℂ → M) :
    energy g Ω u ≤ energy g Ω' u :=
  mul_le_mul_right (lintegral_mono_set h) _

/-- Rotating and scaling the two arguments multiplies the sum of two squared lengths by the
squared factor. -/
theorem inner_rotate (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) (D : ℂ →L[ℝ] E)
    (a b : ℝ) :
    B (D (a • (1 : ℂ) + b • Complex.I)) (D (a • (1 : ℂ) + b • Complex.I)) +
        B (D ((-b) • (1 : ℂ) + a • Complex.I)) (D ((-b) • (1 : ℂ) + a • Complex.I)) =
      (a * a + b * b) * (B (D 1) (D 1) + B (D Complex.I) (D Complex.I)) := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB (D Complex.I) (D 1)]
  ring

/-- The energy is unchanged by an injective holomorphic change of the variable. -/
theorem energy_comp_holomorphic {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {φ φ' : ℂ → ℂ}
    (hφ : ∀ z ∈ Ω, HasDerivAt φ (φ' z) z) (hinj : Set.InjOn φ Ω) {u : ℂ → M}
    (hu : ∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℂ) I u (φ z)) :
    energy g Ω (u ∘ φ) = energy g (φ '' Ω) u := by
  rw [energy, energy, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hΩ
    (fun z hz => ((hφ z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj]
  congr 1
  refine setLIntegral_congr_fun hΩ fun z hz => ?_
  set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I u (φ z) with hD
  have hφz := ((hφ z hz).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have hcomp : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) I (u ∘ φ) z v = D (v * φ' z) := by
    intro v
    rw [((hu z hz).hasMFDerivAt.comp z hφz).mfderiv]
    rfl
  have hdet : |((ContinuousLinearMap.toSpanSingleton ℂ (φ' z)).restrictScalars ℝ).det| =
      Complex.normSq (φ' z) := by
    rw [ContinuousLinearMap.det, show
      (((ContinuousLinearMap.toSpanSingleton ℂ (φ' z)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (φ' z) from LinearMap.ext fun v => mul_comm v _,
      ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]
  obtain ⟨a, ha⟩ : ∃ a, (φ' z).re = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (φ' z).im = b := ⟨_, rfl⟩
  have hone : φ' z = (φ' z).re • (1 : ℂ) + (φ' z).im • Complex.I := by
    simp
  have hi : Complex.I * φ' z = (-(φ' z).im) • (1 : ℂ) + (φ' z).re • Complex.I := by
    simp [Complex.ext_iff]
  rw [hcomp, hcomp, hdet, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  congr 1
  simp only [Function.comp_apply, one_mul]
  rw [Complex.normSq_apply]
  conv_lhs => rw [hi, ha, hb, hone, ha, hb]
  rw [ha, hb]
  exact inner_rotate (E := E) (g.inner (u (φ z))) (g.symm (u (φ z))) D _ _

/-- The energy of a disc is that of the strip `0 < s < 1` in the coordinates `s + i t`. -/
theorem energy_strip {u : ℂ → M}
    (hu : ∀ z ∈ Metric.ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℝ, ℂ) I u z) :
    energy g {w : ℂ | 0 < w.re ∧ w.re < 1} (u ∘ HeegaardFloer.stripMap) =
      energy g (Metric.ball 0 1) u := by
  have hE : ∀ w : ℂ, 0 < w.re ∧ w.re < 1 →
      Complex.exp (Real.pi * Complex.I * w) + Complex.I ≠ 0 :=
    fun w hw => HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hw.1.le hw.2.le
  have hinv : ∀ w : ℂ, 0 < w.re ∧ w.re < 1 →
      HeegaardFloer.stripInv (HeegaardFloer.stripMap w) = w := by
    intro w hw
    rw [HeegaardFloer.stripInv, HeegaardFloer.halfPlanePoint_stripMap (hE w hw),
      Complex.log_exp (by simp; nlinarith [Real.pi_pos]) (by simp; nlinarith [Real.pi_pos]),
      mul_div_cancel_left₀ _ (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero)]
  have himg : HeegaardFloer.stripMap '' {w : ℂ | 0 < w.re ∧ w.re < 1} = Metric.ball 0 1 := by
    ext z
    rw [mem_ball_zero_iff]
    exact ⟨fun ⟨w, hw, h⟩ => h ▸ HeegaardFloer.norm_stripMap_lt hw.1 hw.2,
      fun hz => ⟨HeegaardFloer.stripInv z, ⟨HeegaardFloer.re_stripInv_pos hz,
        HeegaardFloer.re_stripInv_lt_one hz⟩, HeegaardFloer.stripMap_stripInv hz⟩⟩
  rw [← himg] at hu ⊢
  exact energy_comp_holomorphic g
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).measurableSet
    (fun w hw => HeegaardFloer.hasDerivAt_stripMap (hE w hw))
    (fun w hw w' hw' h => by rw [← hinv w hw, h, hinv w' hw'])
    fun w hw => hu _ ⟨w, hw, rfl⟩

/-- The energy over two disjoint measurable sets is the sum of the two energies, so that a disc
cut into pieces distributes its energy among them. -/
theorem energy_union {Ω Ω' : Set ℂ} (hΩ' : MeasurableSet Ω') (h : Disjoint Ω Ω') (u : ℂ → M) :
    energy g (Ω ∪ Ω') u = energy g Ω u + energy g Ω' u := by
  rw [energy, energy, energy, lintegral_union hΩ' h, mul_add]

end Manifold

section Weighted

open Bundle

set_option synthInstance.maxHeartbeats 200000 in
/-- The coefficient `1 + x²` of a metric of the line, as a form, is smooth. -/
theorem contDiff_weight :
    ContDiff ℝ ∞ fun b : ℝ => (1 + b ^ 2) • ContinuousLinearMap.mul ℝ ℝ :=
  ((ContinuousLinearMap.contDiff (F := ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.mul ℝ ℝ))).comp
    ((contDiff_const (c := (1 : ℝ))).add (contDiff_id.pow 2) :
      ContDiff ℝ ∞ fun b : ℝ => 1 + b ^ 2) :)

set_option backward.isDefEq.respectTransparency false in
/-- The metric `(1 + x²) dx²` of the line. -/
noncomputable def weighted :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x where
  inner x := ((1 + x ^ 2) • ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  symm x v w := by
    exact congrArg ((1 + x ^ 2) * ·) (mul_comm (G := ℝ) v w)
  pos x v hv := mul_pos (a := 1 + (x : ℝ) ^ 2) (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x))
    (mul_self_pos.2 hv)
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : ℝ | (1 + x ^ 2) * (v * v) < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ ℝ 1).subset fun v hv => ?_
    simp only [Set.mem_ofPred_eq] at hv
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith [sq_nonneg (x * v), sq_nonneg v]
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contDiff_weight.contMDiff.contMDiffAt using 1
    ext y
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- The metric is read at the point `u z`: for `(1 + x²) dx²` the translates `re + c` of the real
part have energy one half of the integral of `1 + (re + c)²`. -/
theorem energy_weighted (c : ℝ) (Ω : Set ℂ) :
    energy weighted Ω (fun z => z.re + c) =
      2⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal (1 + (z.re + c) ^ 2) := by
  have h : ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z : ℂ => z.re + c) z = Complex.reCLM := by
    intro z
    rw [mfderiv_eq_fderiv]
    exact (Complex.reCLM.hasFDerivAt.add_const c).fderiv
  simp only [energy, h]
  congr 1
  refine lintegral_congr fun z => ?_
  congr 1
  have e : ∀ x v : ℝ, weighted.inner x v v = (1 + x ^ 2) * (v * v) := fun x v => rfl
  refine (congrArg₂ (· + ·) (e (z.re + c) (Complex.re 1))
    (e (z.re + c) (Complex.re Complex.I))).trans ?_
  simp

end Weighted

end EnergySanity

end FloerAnalysis
