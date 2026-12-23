import Canon.Geometry.Manifold.ChernSimons.Wilson
import Canon.Lemmas.ComplementaryLemmas.ChernSimons.TorusAction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Set Complex
open scoped Manifold ContDiff Real

noncomputable section
attribute [local instance] LieRing.ofAssociativeRing Matrix.normedAddCommGroup Matrix.normedSpace

namespace ChernSimons.Sanity

section Action
variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}
  (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)

/-- At the Dirac measure on the trivial connection, `Z_k(M) = 1` (`CS(0) = 0`). -/
theorem wittenPartitionFunction_dirac_zero [CompactSpace M]
    [MeasurableSpace (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))]
    [MeasurableSingletonClass (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))] (k : ℕ+) :
    wittenPartitionFunction tr V (Measure.dirac 0) k = 1 := by
  have hc : ∀ (x : M) (u : TangentSpace (𝓡 3) x) (a : ι),
      GaugeField.coeff (⟨0, 0⟩ : GaugeField ι M) x u a = 0 := fun x u a ↦ by
    show ((0 : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ) = 0
    simp
  have hz : csForm tr (⟨0, 0⟩ : GaugeField ι M) = fun _ _ _ _ ↦ 0 := by
    funext x u v z
    simp [csForm, hc]
  have hn : (⟨0, -0⟩ : GaugeField ι M) = ⟨0, 0⟩ := by rw [neg_zero]
  simp only [wittenPartitionFunction, integral_dirac, chernSimonsAction, hn, hz]
  simp [OrientedVolume.integral, OrientedVolumeN.integral]

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] in
/-- `d0 = 0`. -/
theorem dForm_zero_apply (x : M) (v z : TangentSpace (𝓡 3) x) (b : ι) :
    dForm (0 : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) x v z b = 0 := by
  have h : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ) (0 : Fin 1)
        ((0 : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) ((extChartAt (𝓡 3) x).symm y) ∘L
          mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) = fun _ ↦ 0 := by
    funext y
    ext w
    rfl
  rw [dForm, h, extDeriv, fderiv_const_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  rfl

/-- `∫_M f` in the standard frame, `∫_M f = ∫_M f(∂₁, ∂₂, ∂₃)/ν(∂₁, ∂₂, ∂₃) dμ`. -/
theorem orientedIntegral_frame
    (f : ∀ x : M, TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → ℂ) :
    V.integral f = ∫ x, f x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) / (V.ν x fun i ↦ EuclideanSpace.single i 1 : ℂ) ∂V.μ := by
  simp only [OrientedVolume.integral, OrientedVolumeN.integral, Complex.real_smul,
    Complex.ofReal_inv, div_eq_inv_mul]

/-- A real integrand has a real integral. -/
theorem integral_ofReal_eq_re
    (f : ∀ x : M, TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → ℝ) :
    V.integral (fun x u v z ↦ (f x u v z : ℂ)) =
      ((V.integral fun x u v z ↦ (f x u v z : ℂ)).re : ℂ) := by
  simp only [orientedIntegral_frame, ← Complex.ofReal_div]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- Agreement with `chernSimonsAction` (Gukov's complex action): at `s = 0` on the real field
`⟨A, 0⟩` it is `2πk` times the `(1/8π²)`-normalised integral, `(k/8π) · 2 ∫ csForm =
(k/4π) ∫ csForm`. -/
theorem chernSimonsAction_real_eq (k : ℕ+)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) :
    chernSimonsAction tr V ((k : ℕ) : ℤ) 0 ⟨A, 0⟩ =
      ((2 * π * (k : ℕ) * ((OrientedVolume.integral V fun x u v z ↦
        ((csForm tr ⟨A, 0⟩ x u v z).re : ℂ)).re / (8 * π ^ 2)) : ℝ) : ℂ) := by
  have hc : ∀ (x : M) (u : TangentSpace (𝓡 3) x) (a : ι),
      GaugeField.coeff (⟨A, 0⟩ : GaugeField ι M) x u a = A x u a := fun x u a ↦ by
    show (A x u a : ℂ) + I * ((0 : ℝ) : ℂ) = _
    simp
  have hr : csForm tr ⟨A, 0⟩ = fun x u v z ↦ ((csForm tr ⟨A, 0⟩ x u v z).re : ℂ) := by
    funext x u v z
    refine Complex.ext (by simp) ?_
    simp [csForm, hc, dForm_zero_apply, Complex.mul_im]
  have hn : (⟨A, -0⟩ : GaugeField ι M) = ⟨A, 0⟩ := by rw [neg_zero]
  have hπ := Real.pi_ne_zero
  rw [chernSimonsAction, hn, hr]
  simp only [Complex.ofReal_re]
  rw [integral_ofReal_eq_re V (fun x u v z ↦ (csForm tr ⟨A, 0⟩ x u v z).re), Complex.ofReal_re]
  push_cast
  field_simp
  ring

/-- Agreement with `partitionFunction`: Witten's `Z_k(M)` is the library's partition function at
`s = 0` for the push-forward of `DA` along the real fields `A ↦ ⟨A, 0⟩`. -/
theorem wittenPartitionFunction_eq_partitionFunction [CompactSpace M]
    [MeasurableSpace (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))]
    [MeasurableSpace (GaugeField ι M)]
    (hf : MeasurableEmbedding fun A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ) ↦
      (⟨A, 0⟩ : GaugeField ι M))
    (DA : Measure (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))) (k : ℕ+) :
    wittenPartitionFunction tr V DA k =
      partitionFunction tr V (DA.map fun A ↦ (⟨A, 0⟩ : GaugeField ι M)) ((k : ℕ) : ℤ) 0 := by
  rw [partitionFunction, hf.integral_map]
  unfold wittenPartitionFunction
  congr 1

/-- **Example.** On the flat torus some connection has the action `π`, and the measure concentrated
at it gives the value `e^{iπ} = -1`. -/
theorem wittenPartitionFunction_torus :
    ∃ (V : OrientedVolume (Manifold.FlatTorus 3) ComplementaryLemmas.TorusAction.orientation) (c : ℝ),
      chernSimonsAction ComplementaryLemmas.TorusAction.gauge V 1 0
        ⟨ComplementaryLemmas.TorusAction.field c, 0⟩ = π ∧
      letI : MeasurableSpace (∀ x : Manifold.FlatTorus 3,
        TangentSpace (𝓡 3) x →L[ℝ] (Fin 4 → ℝ)) := ⊤
      wittenPartitionFunction ComplementaryLemmas.TorusAction.gauge V
        (Measure.dirac (ComplementaryLemmas.TorusAction.field c)) 1 = -1 := by
  obtain ⟨V, hV⟩ := ComplementaryLemmas.TorusAction.exists_chernSimonsAction_eq
  obtain ⟨c, hc⟩ := hV π
  refine ⟨V, c, hc, ?_⟩
  let _ : MeasurableSpace (∀ x : Manifold.FlatTorus 3,
    TangentSpace (𝓡 3) x →L[ℝ] (Fin 4 → ℝ)) := ⊤
  rw [wittenPartitionFunction, integral_dirac, PNat.one_coe, Nat.cast_one, hc, mul_comm,
    exp_pi_mul_I]

end Action

section Orbit
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The orbit under the trivial group is `{P}`. -/
theorem coadjointOrbit_bot (P : Matrix n n R) : Matrix.coadjointOrbit ⊥ P = {P} := by
  ext X
  simp only [Matrix.coadjointOrbit, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp
  · rintro rfl
    exact ⟨1, by simp⟩

/-- A scalar matrix is fixed by conjugation: its orbit is a point, for every `G`. -/
theorem coadjointOrbit_smul_one (G : Subgroup (GL n R)) (c : R) :
    Matrix.coadjointOrbit G (c • 1) = {c • 1} := by
  ext X
  simp only [Matrix.coadjointOrbit, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Subgroup.coe_inv, Units.inv_mul]
  · rintro rfl
    exact ⟨1, by simp⟩

/-- Non-instance: `1` is not conjugate to the rank-one projection `diag(1, 0)` (determinants). -/
theorem one_not_mem_coadjointOrbit (G : Subgroup (GL (Fin 2) ℚ)) :
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∉ Matrix.coadjointOrbit G !![1, 0; 0, 0] := by
  rintro ⟨g, hg⟩
  have := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of] at this
  simp at this

/-- Agreement with Mathlib: the orbit of `P` under `G` acting through `ConjAct (GL n R)`
(`g • P = g P g⁻¹`). -/
theorem coadjointOrbit_eq_orbit (G : Subgroup (GL n R)) (P : Matrix n n R) :
    Matrix.coadjointOrbit G P =
      MulAction.orbit (G.map (ConjAct.toConjAct : GL n R ≃* ConjAct (GL n R)).toMonoidHom) P := by
  ext X
  simp only [Matrix.coadjointOrbit, mem_range, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨⟨_, Subgroup.mem_map_of_mem _ (g⁻¹ : G).2⟩, ?_⟩
    show ConjAct.toConjAct ((g⁻¹ : G) : GL n R) • P = _
    rw [ConjAct.units_smul_def]
    simp
  · rintro ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hc
    refine ⟨(⟨g, hg⟩ : G)⁻¹, ?_⟩
    show _ = ConjAct.toConjAct g • P
    rw [ConjAct.units_smul_def]
    simp

end Orbit

section Geometric

/-- `[[1, 0], [1, 1]]`. -/
def pathB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 1]
/-- `[[0, 1], [0, 1]]`. -/
def pathD : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 1]
/-- `[[1, 0], [-1, 1]]`. -/
def pathB' : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 1]
/-- `[[1, -1], [0, 0]]`. -/
def pathD' : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 0, 0]

/-- The shear path `g(t) = pathB + t • pathD = [[1, t], [1, 1 + t]]`, with inverse
`pathB' + t • pathD'`. -/
def shearPath (t : ℝ) : (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
  ⟨⟨pathB + t • pathD, pathB' + t • pathD',
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [pathB, pathD, pathB', pathD', Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [pathB, pathD, pathB', pathD', Matrix.mul_apply, Fin.sum_univ_two]; ring⟩,
    Subgroup.mem_top _⟩

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- A constant field has vanishing geometric action. -/
theorem geometricAction_const (P : Matrix n n ℂ) (c : G) (t₀ t₁ : ℝ) :
    geometricAction P (fun _ ↦ c) t₀ t₁ = 0 := by
  have h : ∀ t, deriv (fun _ : ℝ ↦ ((c : GL n ℂ) : Matrix n n ℂ)) t = 0 := fun t ↦ deriv_const t _
  simp [geometricAction, h]

/-- `Tr ∫₀¹ P dg g⁻¹ = 1` for `P = diag(0, 1)` on the shear path (`Tr ∫ P g⁻¹dg` gives `0`). -/
theorem geometricAction_shearPath : geometricAction !![0, 0; 0, 1] shearPath 0 1 = 1 := by
  have hd : ∀ t : ℝ, deriv (fun s ↦ ((shearPath s : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      t = pathD := fun t ↦
    (HasDerivAt.const_add pathB (HasDerivAt.smul_const (hasDerivAt_id t) pathD)).deriv.trans
      (one_smul ℝ pathD)
  have hi : ∀ t : ℝ, ((((shearPath t)⁻¹ : (⊤ : Subgroup (GL (Fin 2) ℂ))) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      pathB' + t • pathD' := fun t ↦ rfl
  have ht : ∀ t : ℝ, (!![0, 0; 0, 1] * pathD * (pathB' + t • pathD')).trace = 1 := by
    intro t
    simp [Matrix.trace_fin_two, pathD, pathB', pathD']
  simp only [geometricAction, hd, hi, ht]
  simp

/-- The Wilson-line exponent at a constant field `c` and constant `A₀ = a`. -/
theorem wilsonObservable_dirac_const [MeasurableSpace (ℝ → G)] [MeasurableSingletonClass (ℝ → G)]
    (P a : Matrix n n ℂ) (c : G) (t₀ t₁ : ℝ) :
    wilsonObservable (Measure.dirac fun _ ↦ c) P (fun _ ↦ a) t₀ t₁ = exp (-(I * (((t₁ - t₀ : ℝ) : ℂ) *
      (a * ((((c⁻¹ : G) : GL n ℂ) : Matrix n n ℂ) * P * ((c : GL n ℂ) : Matrix n n ℂ))).trace))) :=
    by
  simp [wilsonObservable, lineAction, geometricAction_const, integral_dirac]

/-- `T = g⁻¹ P g` (not `g P g⁻¹`, not `P`): with `g ≡ [[1,0],[1,1]]`, `P = diag(0,1)`,
`A₀ = E₁₂` on `[0, 1]`, `W = e^{-i}`. -/
theorem wilsonObservable_shear [MeasurableSpace (ℝ → (⊤ : Subgroup (GL (Fin 2) ℂ)))]
    [MeasurableSingletonClass (ℝ → (⊤ : Subgroup (GL (Fin 2) ℂ)))] :
    wilsonObservable (Measure.dirac fun _ ↦ shearPath 0) !![0, 0; 0, 1]
      (fun _ ↦ !![0, 1; 0, 0]) 0 1 = exp (-I) := by
  rw [wilsonObservable_dirac_const]
  have hi : ((((shearPath 0)⁻¹ : (⊤ : Subgroup (GL (Fin 2) ℂ))) : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      pathB' + (0 : ℝ) • pathD' := rfl
  have h : ((shearPath 0 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      pathB + (0 : ℝ) • pathD := rfl
  rw [hi, h]
  simp [Matrix.trace_fin_two, pathB, pathB']

end Geometric

section Gauge
variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

omit [DecidableEq n] in
/-- The product rule for matrix-valued functions of time. -/
theorem deriv_matrix_mul {A B : ℝ → Matrix n n ℂ} {t : ℝ} (hA : DifferentiableAt ℝ A t)
    (hB : DifferentiableAt ℝ B t) :
    deriv (fun s ↦ A s * B s) t = deriv A t * B t + A t * deriv B t := by
  have h1 : ∀ i j, HasDerivAt (fun s ↦ A s i j) (deriv A t i j) t := fun i ↦
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hA.hasDerivAt i)
  have h2 : ∀ i j, HasDerivAt (fun s ↦ B s i j) (deriv B t i j) t := fun i ↦
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hB.hasDerivAt i)
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (h1 i k).fun_mul (h2 k j)
  rw [Finset.sum_add_distrib] at h
  exact h

/-- The inverse of a continuous path of matrices is continuous. -/
theorem continuous_coe_inv {g : ℝ → G} (hg : Continuous fun t ↦ ((g t : GL n ℂ) : Matrix n n ℂ)) :
    Continuous fun t ↦ ((((g t)⁻¹ : G) : GL n ℂ) : Matrix n n ℂ) := by
  have h : (fun t ↦ ((((g t)⁻¹ : G) : GL n ℂ) : Matrix n n ℂ)) = fun t ↦
      (((g t : GL n ℂ) : Matrix n n ℂ).det)⁻¹ • ((g t : GL n ℂ) : Matrix n n ℂ).adjugate := by
    funext t
    rw [Subgroup.coe_inv, Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (hg.matrix_det.inv₀ fun t ↦ (Matrix.isUnits_det_units (g t : GL n ℂ)).ne_zero).smul
    hg.matrix_adjugate

/-- The exponent of a vertical Wilson line as one integral. -/
theorem lineAction_eq_integral (P : Matrix n n ℂ) {a₀ : ℝ → Matrix n n ℂ} {g : ℝ → G}
    (hg : ContDiff ℝ 1 fun t ↦ ((g t : GL n ℂ) : Matrix n n ℂ)) (ha : Continuous a₀) (t₀ t₁ : ℝ) :
    lineAction P a₀ g t₀ t₁ = ∫ t in t₀..t₁,
      ((P * deriv (fun s ↦ ((g s : GL n ℂ) : Matrix n n ℂ)) t *
        (((g t)⁻¹ : G) : GL n ℂ)).trace -
      (a₀ t * ((((g t)⁻¹ : G) : GL n ℂ) * P * ((g t : GL n ℂ) : Matrix n n ℂ))).trace) := by
  have hi := continuous_coe_inv hg.continuous
  refine (intervalIntegral.integral_sub ?_ ?_).symm
  · exact (((continuous_const.matrix_mul (hg.continuous_deriv le_rfl)).matrix_mul
      hi).matrix_trace).intervalIntegrable _ _
  · exact ((ha.matrix_mul ((hi.matrix_mul continuous_const).matrix_mul
      hg.continuous)).matrix_trace).intervalIntegrable _ _

/-- **The exponent of a vertical Wilson line is gauge invariant**: it does not change under
`A₀ ↦ h⁻¹ A₀ h + h⁻¹ dh/dt`, `g ↦ g h`. -/
theorem lineAction_gauge (P : Matrix n n ℂ) {a₀ : ℝ → Matrix n n ℂ} {g h : ℝ → G}
    (hg : ContDiff ℝ 1 fun t ↦ ((g t : GL n ℂ) : Matrix n n ℂ))
    (hh : ContDiff ℝ 1 fun t ↦ ((h t : GL n ℂ) : Matrix n n ℂ)) (ha : Continuous a₀) (t₀ t₁ : ℝ) :
    lineAction P (fun t ↦ (((h t)⁻¹ : G) : GL n ℂ) * a₀ t * ((h t : GL n ℂ) : Matrix n n ℂ) +
      (((h t)⁻¹ : G) : GL n ℂ) * deriv (fun s ↦ ((h s : GL n ℂ) : Matrix n n ℂ)) t)
      (fun t ↦ g t * h t) t₀ t₁ = lineAction P a₀ g t₀ t₁ := by
  have hgh : ContDiff ℝ 1 fun t ↦ (((g t * h t : G) : GL n ℂ) : Matrix n n ℂ) := by
    refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    exact ContDiff.sum fun k _ ↦ (contDiff_pi.1 (contDiff_pi.1 hg i) k).mul
      (contDiff_pi.1 (contDiff_pi.1 hh k) j)
  have hi := continuous_coe_inv hh.continuous
  have hc : Continuous fun t ↦ ((((h t)⁻¹ : G) : GL n ℂ) : Matrix n n ℂ) * a₀ t *
      ((h t : GL n ℂ) : Matrix n n ℂ) + ((((h t)⁻¹ : G) : GL n ℂ) : Matrix n n ℂ) *
        deriv (fun s ↦ ((h s : GL n ℂ) : Matrix n n ℂ)) t :=
    ((hi.matrix_mul ha).matrix_mul hh.continuous).add (hi.matrix_mul (hh.continuous_deriv le_rfl))
  rw [lineAction_eq_integral P hgh hc, lineAction_eq_integral P hg ha]
  congr 1
  funext t
  have hd := deriv_matrix_mul (hg.differentiable one_ne_zero t) (hh.differentiable one_ne_zero t)
  simp only [Subgroup.coe_mul, Units.val_mul, mul_inv_rev, hd]
  generalize deriv (fun s ↦ ((g s : GL n ℂ) : Matrix n n ℂ)) t = g'
  generalize deriv (fun s ↦ ((h s : GL n ℂ) : Matrix n n ℂ)) t = h'
  have hUV : ((h t : GL n ℂ) : Matrix n n ℂ) * (((h t)⁻¹ : G) : GL n ℂ) = 1 :=
    (h t : GL n ℂ).mul_inv
  generalize ((h t : GL n ℂ) : Matrix n n ℂ) = U at hUV ⊢
  generalize ((((h t)⁻¹ : G) : GL n ℂ) : Matrix n n ℂ) = V at hUV ⊢
  generalize ((g t : GL n ℂ) : Matrix n n ℂ) = X
  generalize ((((g t)⁻¹ : G) : GL n ℂ) : Matrix n n ℂ) = Y
  have h1 : P * (g' * U + X * h') * (V * Y) = P * g' * Y + P * X * h' * V * Y := by
    rw [mul_add, add_mul]
    congr 1
    · rw [← mul_assoc, ← mul_assoc, mul_assoc (P * g') U V, hUV, mul_one]
    · simp only [mul_assoc]
  have h2 : ((V * a₀ t * U + V * h') * (V * Y * P * (X * U))).trace =
      (a₀ t * (Y * P * X)).trace + (P * X * h' * V * Y).trace := by
    have hc (Z : Matrix n n ℂ) : (V * Z * U).trace = Z.trace := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, hUV, one_mul]
    rw [add_mul, Matrix.trace_add]
    congr 1
    · rw [← hc (a₀ t * (Y * P * X))]
      congr 1
      calc V * a₀ t * U * (V * Y * P * (X * U)) = V * a₀ t * (U * V) * (Y * P * X) * U := by
            simp only [mul_assoc]
        _ = V * (a₀ t * (Y * P * X)) * U := by rw [hUV, mul_one, mul_assoc V]
    · calc (V * h' * (V * Y * P * (X * U))).trace = (V * (h' * V * Y * (P * X)) * U).trace := by
            simp only [mul_assoc]
        _ = (P * X * h' * V * Y).trace := by
            rw [hc, Matrix.trace_mul_comm]
            simp only [mul_assoc]
  rw [h1, h2, Matrix.trace_add]
  ring

/-- **The vertical Wilson line observable is gauge invariant**, for a measure on paths which is
invariant under the translation by `h` and for which almost all paths are `C¹`. -/
theorem wilsonObservable_gauge [MeasurableSpace (ℝ → G)] {Dg : Measure (ℝ → G)} (P : Matrix n n ℂ)
    {a₀ : ℝ → Matrix n n ℂ} {h : ℝ → G}
    (hh : ContDiff ℝ 1 fun t ↦ ((h t : GL n ℂ) : Matrix n n ℂ)) (ha : Continuous a₀)
    (hD : MeasurePreserving (fun (g : ℝ → G) t ↦ g t * h t) Dg Dg)
    (hm : MeasurableEmbedding fun (g : ℝ → G) t ↦ g t * h t)
    (hg : ∀ᵐ g ∂Dg, ContDiff ℝ 1 fun t ↦ ((g t : GL n ℂ) : Matrix n n ℂ)) (t₀ t₁ : ℝ) :
    wilsonObservable Dg P (fun t ↦ (((h t)⁻¹ : G) : GL n ℂ) * a₀ t * ((h t : GL n ℂ) : Matrix n n ℂ) +
      (((h t)⁻¹ : G) : GL n ℂ) * deriv (fun s ↦ ((h s : GL n ℂ) : Matrix n n ℂ)) t) t₀ t₁ =
      wilsonObservable Dg P a₀ t₀ t₁ := by
  unfold wilsonObservable
  rw [← hD.integral_comp hm]
  exact integral_congr_ae (hg.mono fun g hg ↦ by simp only [lineAction_gauge P hg hh ha])

/-- Gauge invariance of the exponent for `GL₂(ℂ)`. -/
theorem lineAction_gauge_two (P : Matrix (Fin 2) (Fin 2) ℂ) (a₀ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (g h : ℝ → (⊤ : Subgroup (GL (Fin 2) ℂ)))
    (hg : ContDiff ℝ 1 fun t ↦ ((g t : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
    (hh : ContDiff ℝ 1 fun t ↦ ((h t : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
    (ha : Continuous a₀) :
    lineAction P (fun t ↦ (((h t)⁻¹ : (⊤ : Subgroup (GL (Fin 2) ℂ))) : GL (Fin 2) ℂ) * a₀ t *
        ((h t : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) +
      (((h t)⁻¹ : (⊤ : Subgroup (GL (Fin 2) ℂ))) : GL (Fin 2) ℂ) *
        deriv (fun s ↦ ((h s : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) t)
      (fun t ↦ g t * h t) 0 1 = lineAction P a₀ g 0 1 :=
  lineAction_gauge P hg hh ha 0 1

/-- **Example.** For the group `ℂˣ` and `P = √-1 m`, the constant path gives the Wilson line
`exp (m ∫ A₀ dt)` of the character of weight `m`. -/
theorem wilsonObservable_one_dim [MeasurableSpace (ℝ → (⊤ : Subgroup (GL (Fin 1) ℂ)))]
    [MeasurableSingletonClass (ℝ → (⊤ : Subgroup (GL (Fin 1) ℂ)))] (m : ℤ) (a : ℂ) (t₀ t₁ : ℝ) :
    wilsonObservable (G := (⊤ : Subgroup (GL (Fin 1) ℂ))) (Measure.dirac fun _ ↦ 1) !![I * m]
      (fun _ ↦ !![a]) t₀ t₁ = exp (m * (a * ((t₁ - t₀ : ℝ) : ℂ))) := by
  rw [wilsonObservable_dirac_const]
  congr 1
  simp [Matrix.trace_fin_one]
  linear_combination (-(m * a * (t₁ - t₀)) : ℂ) * I_sq

end Gauge

section Vertical
variable {S n : Type*} [Fintype n]

/-- The contour crosses the zero-time surface at `(z, 0)`, `z` the marked point. -/
theorem VerticalWilsonLine.contour_zero (W : VerticalWilsonLine S n) :
    W.contour 0 = (W.markedPoint, 0) :=
  W.vertical 0

/-- Non-instance: a contour standing still in time is not vertical. -/
theorem VerticalWilsonLine.contour_ne_const (W : VerticalWilsonLine S n) (p : S × ℝ) :
    W.contour ≠ fun _ ↦ p := by
  intro h
  have a := congrArg Prod.snd (W.vertical 0)
  have b := congrArg Prod.snd (W.vertical 1)
  rw [h] at a b
  simp only at a b
  rw [a] at b
  norm_num at b

/-- A vertical Wilson line is determined by its marked point and its representation. -/
theorem VerticalWilsonLine.ext_markedPoint (W W' : VerticalWilsonLine S n)
    (h : W.markedPoint = W'.markedPoint) (hw : W.weight = W'.weight) : W = W' := by
  obtain ⟨c, hc, w, _⟩ := W
  obtain ⟨c', hc', w', _⟩ := W'
  simp only [VerticalWilsonLine.markedPoint] at h
  simp only at hw
  subst hw
  congr 1
  funext t
  rw [hc t, hc' t, h]

/-- The weight of a vertical Wilson line has vanishing off-diagonal entries: the entry
`(0, 1)` of every weight in `M₂(ℂ)` is `0`.
Catalogue: qt-def-vertical-wilson-line-and-marked-point. -/
theorem VerticalWilsonLine.weight_zero_one
    (W : VerticalWilsonLine (EuclideanSpace ℝ (Fin 2)) (Fin 2)) : W.weight 0 1 = 0 :=
  W.weight_isDiag (by decide)

/-- Non-instance: the nilpotent `[[0, 1], [0, 0]]` is the weight of no vertical Wilson line.
Catalogue: qt-def-vertical-wilson-line-and-marked-point. -/
theorem VerticalWilsonLine.not_exists_weight_nilpotent :
    ¬ ∃ W : VerticalWilsonLine (EuclideanSpace ℝ (Fin 2)) (Fin 2), W.weight = !![0, 1; 0, 0] := by
  rintro ⟨W, hW⟩
  have h := VerticalWilsonLine.weight_zero_one W
  rw [hW] at h
  exact one_ne_zero h

end Vertical

section Monodromy
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem zero_conn_apply {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (x : S) (v : TangentSpace (𝓡 2) x) :
    (0 : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ) x v = 0 := rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (σ : HQFT.ManifoldOrientation (𝓡 2) S)

/-- The loop around `z` closes up after one unit of time. -/
theorem loopAround_one (z : S) (r : ℝ) : loopAround σ z r 1 = loopAround σ z r 0 := by
  simp [loopAround]

/-- The trivial connection has trivial monodromy. -/
theorem monodromy_zero (z : S) (r : ℝ) :
    monodromy σ (0 : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ) z r = 1 := by
  obtain ⟨h0, hd⟩ := Classical.epsilon_spec (p := fun U : ℝ → Matrix n n ℂ ↦ U 0 = 1 ∧ ∀ t,
    HasDerivAt U (U t * (0 : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ)
      (loopAround σ z r t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (loopAround σ z r) t (1 : ℝ))) t)
    ⟨fun _ ↦ 1, rfl, fun t ↦ (hasDerivAt_const t (1 : Matrix n n ℂ)).congr_deriv
      (by rw [ChernSimons.Sanity.zero_conn_apply, Matrix.mul_zero])⟩
  have hd' : ∀ t, HasDerivAt _ (0 : Matrix n n ℂ) t := fun t ↦
    (hd t).congr_deriv (by rw [ChernSimons.Sanity.zero_conn_apply, Matrix.mul_zero])
  exact (is_const_of_deriv_eq_zero (fun t ↦ (hd' t).differentiableAt)
    (fun t ↦ (hd' t).deriv) 1 0).trans h0

/-- If `A(Γ'(t)) ≡ X` along the loop, the monodromy is `exp X` (`U(t) = exp(tX)` is the
unique solution of `U' = U X`, `U(0) = 1`). -/
theorem monodromy_of_const (A : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ) (z : S)
    (r : ℝ) (X : Matrix n n ℂ)
    (hA : ∀ t, A (loopAround σ z r t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (loopAround σ z r) t (1 : ℝ)) = X) :
    monodromy σ A z r = NormedSpace.exp X := by
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.linftyOpNormedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedSpace
  let : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix n n ℂ) := (inferInstance : CompleteSpace (n → n → ℂ))
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X))
      (NormedSpace.exp (t • X) * X) t := fun t ↦ hasDerivAt_exp_smul_const X t
  unfold monodromy
  set p : (ℝ → Matrix n n ℂ) → Prop := fun U ↦ U 0 = 1 ∧ ∀ t, HasDerivAt U
    (U t * A (loopAround σ z r t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (loopAround σ z r) t (1 : ℝ))) t with hp
  have hs : p (Classical.epsilon p) := Classical.epsilon_spec
    ⟨fun t ↦ NormedSpace.exp (t • X), by simp, fun t ↦ by rw [hA]; exact hE t⟩
  generalize Classical.epsilon p = U at hs ⊢
  obtain ⟨h0, hd⟩ := hs
  simp only [hA] at hd
  have hL : LipschitzWith ‖X‖₊ fun U : Matrix n n ℂ ↦ U * X :=
    LipschitzWith.of_dist_le_mul fun U V ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← sub_mul, coe_nnnorm, mul_comm]
      exact norm_mul_le _ _
  have key := ODE_solution_unique_of_mem_Icc (v := fun _ U ↦ U * X) (s := fun _ ↦ univ)
    (a := -1) (b := 2) (t₀ := 0) (fun _ _ ↦ hL.lipschitzOnWith)
    (by norm_num) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hd t) (fun _ _ ↦ mem_univ _)
    (fun t _ ↦ (hE t).continuousAt.continuousWithinAt) (fun t _ ↦ hE t) (fun _ _ ↦ mem_univ _)
    (by simpa using h0)
  simpa using key (show (1 : ℝ) ∈ Icc (-1) 2 by norm_num)

end Monodromy

section Flat
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (σ : HQFT.ManifoldOrientation (𝓡 2) S)

/-- The zero connection with zero sources satisfies the constraint. -/
theorem isModifiedFlat_zero (k : ℕ+) {m : ℕ} (z : Fin m → S) :
    IsModifiedFlat σ k (0 : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ) z 0 := by
  have h0' : ∀ (p : S) (v : EuclideanSpace ℝ (Fin 2)),
      (0 : TangentSpace (𝓡 2) p →L[ℝ] Matrix n n ℂ) v = 0 := fun _ _ ↦ rfl
  intro x f _ _ _
  simp only [Pi.zero_apply, h0']
  simp

/-- Non-instance: the zero connection violates the constraint at a marked point carrying a
nonzero `T` (test with a bump function equal to `1` at `z`). -/
theorem not_isModifiedFlat_zero_source [T2Space S] (k : ℕ+) (z : S) (T : Matrix n n ℂ)
    (hT : T ≠ 0) :
    ¬ IsModifiedFlat σ k (0 : ∀ x : S, TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ)
      (fun _ : Fin 1 ↦ z) (fun _ ↦ T) := by
  intro h
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction (𝓡 2) z) := inferInstance
  obtain ⟨-, heq⟩ := h z f f.contMDiff f.hasCompactSupport f.tsupport_subset_chartAt_source
  have h0' : ∀ (p : S) (v : EuclideanSpace ℝ (Fin 2)),
      (0 : TangentSpace (𝓡 2) p →L[ℝ] Matrix n n ℂ) v = 0 := fun _ _ ↦ rfl
  simp only [Pi.zero_apply, h0'] at heq
  simp [SmoothBumpFunction.eq_one, Real.pi_ne_zero, hT] at heq

end Flat

section Curvature
variable {n : Type*} [Fintype n]

/-- On the model space `ℝ²` every tangent coordinate change is the identity. -/
theorem tangentCoordChange_euclidean_eq_id (x y z : EuclideanSpace ℝ (Fin 2)) :
    tangentCoordChange (𝓡 2) x y z = ContinuousLinearMap.id ℝ _ := by
  rw [tangentCoordChange_def]
  simp [chartAt_self_eq]

/-- An orientation of `ℝ²` has constant sign. -/
theorem orientation_sign_eq (σ : HQFT.ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 2)) : σ.sign y = σ.sign 0 := by
  have hl : IsLocallyConstant σ.sign := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [σ.eventually_coherent x] with y hy
    rw [tangentCoordChange_euclidean_eq_id] at hy
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one] at hy
    rcases Int.units_eq_one_or (σ.sign x) with h | h <;>
      rcases Int.units_eq_one_or (σ.sign y) with h' | h' <;> simp only [h, h'] at hy ⊢ <;>
      norm_num at hy
  exact hl.eq_const 0 ▸ rfl

/-- The integral of a directional derivative of a bump function on `ℝ²` vanishes. -/
theorem integral_fderiv_contDiffBump (f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : ∫ y, fderiv ℝ f y v = 0 := by
  have hd : Continuous fun y ↦ fderiv ℝ f y v :=
    ((f.contDiff (n := 1)).continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk continuous_const)
  have hi := hd.integrable_of_hasCompactSupport (μ := volume)
    (f.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f)
    (g := fun _ ↦ (1 : ℝ)) (v := v) (by simpa using hi) (by simp) (by simpa using f.integrable)
    (fun y _ ↦ ((f.contDiff (n := 1)).differentiable one_ne_zero) y) (fun _ _ ↦ by fun_prop)
  simp at h
  exact h

/-- The curvature `F = dA + A ∧ A` is seen: a connection on `ℝ²` with constant chart expression
`X dx + Y dy` and `[X, Y] ≠ 0` is not flat (test with a bump `f`: the `df ∧ A` terms integrate
to `0`, leaving `± (∫ f) [X, Y] ≠ 0`). -/
theorem not_isModifiedFlat_of_apply_eq
    (σ : HQFT.ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (k : ℕ+)
    (A : ∀ x : EuclideanSpace ℝ (Fin 2), TangentSpace (𝓡 2) x →L[ℝ] Matrix n n ℂ)
    (X Y : Matrix n n ℂ) (hXY : X * Y ≠ Y * X)
    (hA : ∀ p (v : TangentSpace (𝓡 2) p), A p v = v.ofLp 0 • X + v.ofLp 1 • Y) :
    ¬ IsModifiedFlat σ k A (![] : Fin 0 → EuclideanSpace ℝ (Fin 2)) ![] := by
  have : CompleteSpace (Matrix n n ℂ) := (inferInstance : CompleteSpace (n → n → ℂ))
  intro h
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨-, heq⟩ := h 0 f f.contDiff.contMDiff f.hasCompactSupport (by simp [chartAt_self_eq])
  simp only [Finset.univ_eq_empty, Finset.sum_empty, smul_zero, add_zero] at heq
  have key : ∫ y in (extChartAt (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2))).target,
      ((σ.sign 0 : ℤ) : ℝ) • (f y • (X * Y - Y * X) -
        (fderiv ℝ f y (EuclideanSpace.single 0 1) • Y -
          fderiv ℝ f y (EuclideanSpace.single 1 1) • X)) = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans heq
    repeat erw [hA]
    simp [orientation_sign_eq σ, chartAt_self_eq]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ] at key
  have hd : ∀ v, Integrable (fun y ↦ fderiv ℝ f y v) := fun v ↦
    (((f.contDiff (n := 1)).continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)
  rw [integral_smul, integral_sub (f := fun y ↦ f y • (X * Y - Y * X))
    (g := fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1) • Y -
      fderiv ℝ f y (EuclideanSpace.single 1 1) • X) (f.integrable.smul_const _)
    (((hd _).smul_const _).sub ((hd _).smul_const _)),
    integral_sub ((hd _).smul_const _) ((hd _).smul_const _), integral_smul_const,
    integral_smul_const, integral_smul_const, integral_fderiv_contDiffBump,
    integral_fderiv_contDiffBump, zero_smul, zero_smul, sub_zero, sub_zero] at key
  have hs : ((σ.sign 0 : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (σ.sign 0) with h | h <;> simp [h]
  rcases smul_eq_zero.1 key with h | h
  · exact hs h
  rcases smul_eq_zero.1 h with h | h
  · exact f.integral_pos.ne' h
  · exact hXY (sub_eq_zero.1 h)

/-- Non-instance (curvature term): the constant connection `X dx + Y dy` on `ℝ²` with
`XY ≠ YX` violates the constraint without sources. It passes if `F`, the commutator `[A₁, A₂]`
or the sign `s` is dropped from the definition. -/
theorem not_isModifiedFlat_const_of_commute_ne
    (σ : HQFT.ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (k : ℕ+)
    (X Y : Matrix n n ℂ) (hXY : X * Y ≠ Y * X) :
    ¬ IsModifiedFlat σ k (fun _ ↦ (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).smulRight X +
      (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).smulRight Y)
      (![] : Fin 0 → EuclideanSpace ℝ (Fin 2)) ![] :=
  not_isModifiedFlat_of_apply_eq σ k _ X Y hXY fun _ _ ↦ rfl

end Curvature

section Correlator
variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}
  (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {S : Type*} (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix n n ℂ) (e : S × ℝ → M)
  [MeasurableSpace (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))] [MeasurableSpace (ℝ → G)]

/-- Without Wilson lines the correlator is Witten's partition function. -/
theorem correlator_nil [CompactSpace M] (DA : Measure (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)))
    (Dg : Measure (ℝ → G)) (k : ℕ+) (t₀ t₁ : ℝ) :
    correlator tr V ρ e DA Dg k (![] : Fin 0 → VerticalWilsonLine S n) t₀ t₁ =
      wittenPartitionFunction tr V DA k := by
  unfold wittenPartitionFunction
  simp only [correlator, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- At point masses the correlator is `e^{i S^tot}`: the two forms of (2.17)-(2.19) agree. -/
theorem correlator_dirac
    [MeasurableSingletonClass (∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))]
    [MeasurableSingletonClass (ℝ → G)] (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))
    (g : ℝ → G) (k : ℕ+) {m : ℕ} (W : Fin m → VerticalWilsonLine S n) (t₀ t₁ : ℝ) :
    correlator tr V ρ e (Measure.dirac A) (Measure.dirac g) k W t₀ t₁ =
      exp (I * totalAction tr V ρ e k W t₀ t₁ A fun _ ↦ g) := by
  simp [correlator, totalAction, wilsonObservable, integral_dirac, mul_add, Complex.exp_add,
    Finset.mul_sum, Complex.exp_sum]

end Correlator

section Inhabitants

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-- The standard orientation of the plane `ℝ²` (preferred chart the identity, sign `+1`). -/
def planeOrientation : HQFT.ManifoldOrientation (𝓡 2) 𝔼 where
  sign _ := 1
  eventually_coherent x := Filter.Eventually.of_forall fun y ↦ by
    rw [tangentCoordChange_euclidean_eq_id]
    simp

@[simp] theorem planeOrientation_sign (y : 𝔼) : planeOrientation.sign y = 1 := rfl

/-- `σ₃ = diag(1, -1)`, the orbit point `P` of the first Wilson line. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `σ₃` is not scalar: its co-adjoint orbit is not a point (cf. `coadjointOrbit_smul_one`). -/
theorem sigma3_ne_smul_one (c : ℂ) : sigma3 ≠ c • 1 := by
  intro h
  have h0 : sigma3 0 0 = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 := by rw [h]
  have h1 : sigma3 1 1 = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 := by rw [h]
  simp [sigma3] at h0 h1
  subst h0
  norm_num at h1

/-- `σ₃ ≠ -σ₃`: the two Wilson lines carry different orbit points. -/
theorem sigma3_ne_neg : sigma3 ≠ -sigma3 := by
  intro h
  have h0 : sigma3 0 0 = (-sigma3) 0 0 := by rw [← h]
  norm_num [sigma3] at h0

/-- `σ₃` is diagonal. -/
theorem sigma3_isDiag : sigma3.IsDiag := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [sigma3] at h ⊢

/-- The vertical Wilson line `t ↦ (e₀, t)` of `ℝ² × ℝ` with orbit point `σ₃`. -/
def wilsonLine₀ : VerticalWilsonLine 𝔼 (Fin 2) where
  contour t := (EuclideanSpace.single 0 1, t)
  vertical _ := rfl
  weight := sigma3
  weight_isDiag := sigma3_isDiag

/-- The vertical Wilson line `t ↦ (e₁, t)` of `ℝ² × ℝ` with orbit point `-σ₃`. -/
def wilsonLine₁ : VerticalWilsonLine 𝔼 (Fin 2) where
  contour t := (EuclideanSpace.single 1 1, t)
  vertical _ := rfl
  weight := -sigma3
  weight_isDiag := Matrix.isDiag_neg_iff.2 sigma3_isDiag

/-- The two lines as a family (the `W` of `totalAction` and `correlator`). -/
def wilsonLines : Fin 2 → VerticalWilsonLine 𝔼 (Fin 2) := ![wilsonLine₀, wilsonLine₁]

theorem wilsonLine₀_markedPoint : wilsonLine₀.markedPoint = EuclideanSpace.single 0 1 := rfl

theorem wilsonLine₁_markedPoint : wilsonLine₁.markedPoint = EuclideanSpace.single 1 1 := rfl

/-- The two lines stand at distinct marked points of the surface. -/
theorem wilsonLine₀_markedPoint_ne : wilsonLine₀.markedPoint ≠ wilsonLine₁.markedPoint := by
  intro h
  have := congrArg (fun v : 𝔼 ↦ v 0) h
  simp [wilsonLine₀_markedPoint, wilsonLine₁_markedPoint] at this

/-- The two lines carry different (and non-scalar) orbit points. -/
theorem wilsonLine₀_weight_ne : wilsonLine₀.weight ≠ wilsonLine₁.weight := sigma3_ne_neg

/-- Degenerate: no marked point, the zero `GL₂(ℂ)`-connection on `ℝ²` at level `2`. -/
def emptyMarkedConnection :
    MarkedConnection planeOrientation (⊤ : Subgroup (GL (Fin 2) ℂ))
      (⊤ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) 2 (Function.Embedding.ofIsEmpty : Fin 0 ↪ 𝔼) 0
      where
  conn := 0
  mem _ _ := Submodule.mem_top
  contMDiffOn _ _ := by
    show ContMDiffOn _ _ _ (fun _ ↦ (0 : ℂ)) _
    exact contMDiffOn_const
  orbitPt := 0
  mem_orbit i := i.elim0
  flat := isModifiedFlat_zero planeOrientation 2 _

end Inhabitants

namespace Vortex

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-- The standard basis vectors `e₀ = (1, 0)`, `e₁ = (0, 1)`. -/
def e (i : Fin 2) : 𝔼 := EuclideanSpace.single i 1

/-- The vector `(a, b) ∈ ℝ²`. -/
def vec (a b : ℝ) : 𝔼 := a • e 0 + b • e 1

theorem vec_apply₀ (a b : ℝ) : vec a b 0 = a := by simp [vec, e]

theorem vec_apply₁ (a b : ℝ) : vec a b 1 = b := by simp [vec, e]

theorem smul_vec (r a b : ℝ) : r • vec a b = vec (r * a) (r * b) := by
  simp [vec, smul_add, smul_smul]

theorem e_zero_ne_e_one : e 0 ≠ e 1 := fun h ↦ by
  have := congrArg (fun v : 𝔼 ↦ v 0) h
  simp [e] at this

theorem single_zero_zero : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : 𝔼) 0 = 1 := by simp
theorem single_zero_one : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : 𝔼) 1 = 0 := by simp
theorem single_one_zero : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : 𝔼) 0 = 0 := by simp
theorem single_one_one : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : 𝔼) 1 = 1 := by simp

/-- `|w|² = w₀² + w₁²`, written without norms. -/
def nsq (w : 𝔼) : ℝ := w 0 ^ 2 + w 1 ^ 2

theorem nsq_vec (a b : ℝ) : nsq (vec a b) = a ^ 2 + b ^ 2 := by
  simp [nsq, vec_apply₀, vec_apply₁]

theorem contDiff_nsq : ContDiff ℝ ∞ nsq :=
  ((EuclideanSpace.proj (0 : Fin 2) : 𝔼 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 2) : 𝔼 →L[ℝ] ℝ).contDiff.pow 2)

theorem nsq_pos {w : 𝔼} (hw : w ≠ 0) : 0 < nsq w := by
  rcases (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1))).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hw
    have h' := h.symm
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h'
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa using (pow_eq_zero_iff two_ne_zero).1 h'.1
    · simpa using (pow_eq_zero_iff two_ne_zero).1 h'.2

theorem nsq_ne_zero {w : 𝔼} (hw : w ≠ 0) : nsq w ≠ 0 := (nsq_pos hw).ne'

/-- `dθ_p = ((y - p)₀ dy₁ - (y - p)₁ dy₀) / |y - p|²` at `y` (zero at `y = p`). -/
def angleForm (p y : 𝔼) : 𝔼 →L[ℝ] ℝ :=
  ((y - p) 0 / nsq (y - p)) • (EuclideanSpace.proj (1 : Fin 2) : 𝔼 →L[ℝ] ℝ) -
    ((y - p) 1 / nsq (y - p)) • (EuclideanSpace.proj (0 : Fin 2) : 𝔼 →L[ℝ] ℝ)

theorem angleForm_apply (p y v : 𝔼) :
    angleForm p y v = (y - p) 0 / nsq (y - p) * v 1 - (y - p) 1 / nsq (y - p) * v 0 := rfl

theorem contDiffOn_coeff (p : 𝔼) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun y : 𝔼 ↦ (y - p) i / nsq (y - p)) {y | y ≠ p} := by
  refine ContDiffOn.div ?_ ?_ fun y hy ↦ nsq_ne_zero (sub_ne_zero.2 hy)
  · exact ((EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn
  · exact (contDiff_nsq.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- On the tangent bundle of the plane, `(y, v) ↦ dθ_p(y)(v)` is smooth off `p`. -/
theorem contMDiffOn_angleForm (p : 𝔼) {s : Set 𝔼} (hs : ∀ y ∈ s, y ≠ p) :
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 2) 𝔼 ↦ angleForm p q.1 q.2) {q | q.1 ∈ s} := by
  have hproj : ContMDiffOn (𝓡 2).tangent (𝓡 2) ∞ (fun q : TangentBundle (𝓡 2) 𝔼 ↦ q.1)
      {q | q.1 ∈ s} := (Bundle.contMDiff_proj (TangentSpace (𝓡 2))).contMDiffOn
  have hc : ∀ i : Fin 2, ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 2) 𝔼 ↦ (q.1 - p) i / nsq (q.1 - p)) {q | q.1 ∈ s} := fun i ↦
    (contMDiffOn_iff_contDiffOn.2 (contDiffOn_coeff p i)).comp hproj fun q hq ↦ hs q.1 hq
  have hv : ∀ i : Fin 2, ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 2) 𝔼 ↦ (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ) q.2) := fun i ↦
    (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).contMDiff.comp
      (contMDiff_snd_tangentBundle_modelSpace 𝔼 (𝓡 2))
  refine ContMDiffOn.congr (f := fun q : TangentBundle (𝓡 2) 𝔼 ↦
      (q.1 - p) 0 / nsq (q.1 - p) * (EuclideanSpace.proj (1 : Fin 2) : 𝔼 →L[ℝ] ℝ) q.2 -
        (q.1 - p) 1 / nsq (q.1 - p) * (EuclideanSpace.proj (0 : Fin 2) : 𝔼 →L[ℝ] ℝ) q.2)
    (((hc 0).mul (hv 1).contMDiffOn).sub ((hc 1).mul (hv 0).contMDiffOn))
    fun q _ ↦ angleForm_apply p q.1 q.2

variable {m : ℕ}

/-- The scalar `Σ_i c_i dθ_{z_i}(y)(v)`. -/
def coeff (z : Fin m → 𝔼) (c : Fin m → ℝ) (y v : 𝔼) : ℝ := ∑ i, c i * angleForm (z i) y v

/-- `A(y) = ω(y) ⊗ T`, `ω = Σ_i c_i dθ_{z_i}`, as a map on `ℝ²` (the tangent space at `y`). -/
def vortexForm (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ) (y : 𝔼) :
    𝔼 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (∑ i, c i • angleForm (z i) y).smulRight T

theorem vortexForm_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ)
    (y v : 𝔼) : vortexForm T z c y v = coeff z c y v • T := by
  simp [vortexForm, coeff, _root_.sum_apply]

/-- The connection `A = Σ_i c_i dθ_{z_i} ⊗ T` with sources `c_i T` at the points `z_i`. -/
def vortexConn (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ) (y : 𝔼) :
    TangentSpace (𝓡 2) y →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  vortexForm T z c y

theorem vortexConn_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ)
    (y v : 𝔼) : vortexConn T z c y v = coeff z c y v • T :=
  vortexForm_apply T z c y v

/-- `A` is smooth off the marked points. -/
theorem contMDiffOn_vortexConn (T : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → 𝔼) (c : Fin m → ℝ)
    (i j : Fin 2) :
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℂ) ∞
      (fun v : TangentBundle (𝓡 2) 𝔼 ↦ vortexConn T z c v.1 v.2 i j) {v | v.1 ∉ range z} := by
  show ContMDiffOn (𝓡 2).tangent 𝓘(ℝ, ℂ) ∞
    (fun v : TangentBundle (𝓡 2) 𝔼 ↦ vortexForm T z c v.1 v.2 i j) {v | v.1 ∉ range z}
  have h : ∀ v : TangentBundle (𝓡 2) 𝔼, vortexForm T z c v.1 v.2 i j =
      ContinuousLinearMap.toSpanSingleton ℝ (T i j) (∑ l, c l * angleForm (z l) v.1 v.2) :=
    fun v ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) (vortexForm_apply T z c v.1 v.2)
  refine ContMDiffOn.congr (f := fun v : TangentBundle (𝓡 2) 𝔼 ↦
      ContinuousLinearMap.toSpanSingleton ℝ (T i j) (∑ l, c l * angleForm (z l) v.1 v.2)) ?_
    fun v _ ↦ h v
  refine (ContinuousLinearMap.toSpanSingleton ℝ (T i j)).contMDiff.comp_contMDiffOn ?_
  refine contMDiffOn_finsetSum fun l _ ↦ ?_
  exact (contMDiffOn_const (c := c l)).mul
    (contMDiffOn_angleForm (z l) (s := {y | y ∉ range z}) fun y hy h ↦ hy ⟨l, h.symm⟩)

/-- The unit vector `u θ = (cos θ, sin θ)`. -/
def u (θ : ℝ) : 𝔼 := vec (Real.cos θ) (Real.sin θ)

theorem nsq_u (θ : ℝ) : nsq (u θ) = 1 := by rw [u, nsq_vec, Real.cos_sq_add_sin_sq]

theorem u_ne_zero (θ : ℝ) : u θ ≠ 0 := fun h ↦ by
  have := nsq_u θ
  rw [h] at this
  simp [nsq] at this

theorem continuous_u : Continuous u :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

theorem norm_e (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

theorem norm_u_le (θ : ℝ) : ‖u θ‖ ≤ 2 := by
  have h0 : ‖Real.cos θ • e 0‖ ≤ 1 := by
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    exact Real.abs_cos_le_one θ
  have h1 : ‖Real.sin θ • e 1‖ ≤ 1 := by
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
    exact Real.abs_sin_le_one θ
  calc ‖u θ‖ ≤ ‖Real.cos θ • e 0‖ + ‖Real.sin θ • e 1‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

theorem smul_u_apply₀ (r θ : ℝ) : (r • u θ) 0 = r * Real.cos θ := by rw [u, smul_vec, vec_apply₀]

theorem smul_u_apply₁ (r θ : ℝ) : (r • u θ) 1 = r * Real.sin θ := by rw [u, smul_vec, vec_apply₁]

theorem nsq_smul_u (r θ : ℝ) : nsq (r • u θ) = r ^ 2 := by
  rw [u, smul_vec, nsq_vec, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- `ℝ × ℝ ≃ᵐ ℝ²`, `(a, b) ↦ (a, b)`, volume preserving. -/
def toE : ℝ × ℝ ≃ᵐ 𝔼 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem toE_apply (q : ℝ × ℝ) : toE q = vec q.1 q.2 := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [vec_apply₀]
    rfl
  · rw [vec_apply₁]
    rfl

theorem toE_measurePreserving : MeasurePreserving toE volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm _).comp
    ((volume_preserving_finTwoArrow ℝ).symm _)

theorem integral_toE (g : 𝔼 → ℝ) : ∫ y, g y = ∫ q : ℝ × ℝ, g (toE q) :=
  (toE_measurePreserving.integral_comp' g).symm

theorem integrable_toE_iff (g : 𝔼 → ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ g (toE q)) ↔ Integrable g :=
  toE_measurePreserving.integrable_comp_emb toE.measurableEmbedding

/-- The radial derivative `∂_r f(r u_θ) = Df(r u_θ)(u_θ)` in polar coordinates. -/
def rad (f : 𝔼 → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f (p.1 • u p.2) (u p.2)

theorem hasDerivAt_rad {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (θ r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (r • u θ)) (rad f (r, θ)) r := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r • u θ) ((1 : ℝ) • u θ) r :=
    (hasDerivAt_id' r).smul_const (u θ)
  rw [one_smul] at h1
  exact ((hf.differentiable one_ne_zero) (r • u θ)).hasFDerivAt.comp_hasDerivAt r h1

/-- The polar integrand `r · (y · ∇f(y)) / |y|²` at `y = r u_θ` is the radial derivative. -/
theorem polar_integrand (f : 𝔼 → ℝ) (p : ℝ × ℝ) (hr : 0 < p.1) :
    p.1 • ((toE (polarCoord.symm p) 0 * fderiv ℝ f (toE (polarCoord.symm p)) (e 0) +
      toE (polarCoord.symm p) 1 * fderiv ℝ f (toE (polarCoord.symm p)) (e 1)) /
        nsq (toE (polarCoord.symm p))) = rad f p := by
  have hr' : p.1 ≠ 0 := hr.ne'
  have hy : toE (polarCoord.symm p) = p.1 • u p.2 := by
    rw [polarCoord_symm_apply, toE_apply, u, smul_vec]
  have hu : ∀ D : 𝔼 →L[ℝ] ℝ, D (u p.2) = Real.cos p.2 * D (e 0) + Real.sin p.2 * D (e 1) := by
    intro D
    rw [u, vec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hy, rad, hu, smul_u_apply₀, smul_u_apply₁, nsq_smul_u, smul_eq_mul]
  field_simp

/-- Outside a large disc a compactly supported `f` and its derivative vanish. -/
theorem exists_nsq_bound {f : 𝔼 → ℝ} (hc : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y, R < nsq y → f y = 0 ∧ fderiv ℝ f y = 0 := by
  obtain ⟨C, hC⟩ :=
    hc.isCompact.exists_bound_of_continuousOn contDiff_nsq.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have hy' : y ∉ tsupport f := fun h ↦ by
    have := hC y h
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (nsq y), le_max_left C 0]
  exact ⟨image_eq_zero_of_notMem_tsupport hy',
    image_eq_zero_of_notMem_tsupport fun h ↦ hy' (tsupport_fderiv_subset (𝕜 := ℝ) h)⟩

theorem continuous_rad {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (rad f) := by
  unfold rad
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_fst.smul (continuous_u.comp continuous_snd))).clm_apply
    (continuous_u.comp continuous_snd)

/-- The radial derivative is integrable on the polar domain `(0, ∞) × (-π, π)`. -/
theorem integrableOn_rad {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    IntegrableOn (rad f) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
  obtain ⟨R, hR0, hR⟩ := exists_nsq_bound hc
  obtain ⟨M, hM⟩ :=
    (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hzero : ∀ p : ℝ × ℝ, R + 1 < p.1 → rad f p = 0 := by
    intro p hp
    have : R < nsq (p.1 • u p.2) := by
      rw [nsq_smul_u]
      nlinarith
    rw [rad, (hR _ this).2]
    simp
  have hs : IntegrableOn (rad f) (Icc 0 (R + 1) ×ˢ Ioo (-π) π) := by
    refine Measure.integrableOn_of_bounded ?_ (continuous_rad hf).aestronglyMeasurable
      (M := M * 2) (ae_of_all _ fun p ↦ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · calc ‖rad f p‖ ≤ ‖fderiv ℝ f (p.1 • u p.2)‖ * ‖u p.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * 2 := mul_le_mul (hM _) (norm_u_le p.2) (norm_nonneg _)
            ((norm_nonneg (fderiv ℝ f (p.1 • u p.2))).trans (hM (p.1 • u p.2)))
  have ht : IntegrableOn (rad f) (Ioi (R + 1) ×ˢ Ioo (-π) π) := by
    refine integrableOn_zero.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    exact (hzero p hp.1).symm
  refine (hs.union ht).mono_set fun p hp ↦ ?_
  rcases le_or_gt p.1 (R + 1) with h | h
  · exact Or.inl ⟨⟨hp.1.le, h⟩, hp.2⟩
  · exact Or.inr ⟨h, hp.2⟩

/-- `∫_{(0,∞) × (-π,π)} ∂_r f(r u_θ) dr dθ = -2π f(0)`. -/
theorem integral_rad {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, rad f p = -(2 * π) * f 0 := by
  have hint := integrableOn_rad hf hc
  have hinner : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), rad f (r, θ) = -f 0 := by
    intro θ
    have hemb : Topology.IsClosedEmbedding (fun r : ℝ ↦ r • u θ) :=
      LinearMap.isClosedEmbedding_of_injective (f := LinearMap.toSpanSingleton ℝ 𝔼 (u θ))
        (LinearMap.ker_toSpanSingleton (R := ℝ) (M := 𝔼) (u_ne_zero θ))
    have hg : ContDiff ℝ 1 fun r : ℝ ↦ f (r • u θ) := hf.comp (contDiff_id.smul contDiff_const)
    have hgc : HasCompactSupport fun r : ℝ ↦ f (r • u θ) := hc.comp_isClosedEmbedding hemb
    have hd : (fun r : ℝ ↦ rad f (r, θ)) = deriv fun r : ℝ ↦ f (r • u θ) :=
      funext fun r ↦ ((hasDerivAt_rad hf θ r).deriv).symm
    rw [hd, hgc.integral_Ioi_deriv_eq hg 0]
    simp
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (by rw [Measure.prod_restrict]; exact hint)]
  simp_rw [hinner]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
  ring

/-- `∫_{ℝ²} (y · ∇f(y)) / |y|² dy = -2π f(0)` for a compactly supported `C¹` function `f`. -/
theorem integral_radial_zero {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ y : 𝔼, (y 0 * fderiv ℝ f y (e 0) + y 1 * fderiv ℝ f y (e 1)) / nsq y =
      -(2 * π) * f 0 := by
  rw [integral_toE, ← integral_comp_polarCoord_symm, polarCoord_target, ← integral_rad hf hc]
  exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    fun p hp ↦ polar_integrand f p hp.1

theorem integrable_radial_zero {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable fun y : 𝔼 ↦ (y 0 * fderiv ℝ f y (e 0) + y 1 * fderiv ℝ f y (e 1)) / nsq y := by
  rw [← integrable_toE_iff, ← integrableOn_univ,
    ← integrableOn_congr_set_ae polarCoord_source_ae_eq_univ,
    ← polarCoord.symm_image_target_eq_source,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn,
    polarCoord_target]
  refine (integrableOn_rad hf hc).congr_fun (fun p hp ↦ ?_)
    (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  exact (polar_integrand f p hp.1).symm

/-- `∫_{ℝ²} ((y - p) · ∇f(y)) / |y - p|² dy = -2π f(p)`: the angle form around `p` has
distributional exterior derivative `2π δ_p`. -/
theorem integral_radial {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (p : 𝔼) :
    ∫ y : 𝔼, ((y - p) 0 * fderiv ℝ f y (e 0) + (y - p) 1 * fderiv ℝ f y (e 1)) / nsq (y - p) =
      -(2 * π) * f p := by
  have hg : ContDiff ℝ 1 fun w : 𝔼 ↦ f (w + p) := hf.comp (contDiff_id.add contDiff_const)
  have hgc : HasCompactSupport fun w : 𝔼 ↦ f (w + p) :=
    hc.comp_isClosedEmbedding (Homeomorph.addRight p).isClosedEmbedding
  have key := integral_radial_zero hg hgc
  simp only [fderiv_comp_add_right, zero_add] at key
  rw [← key]
  conv_rhs => rw [← integral_sub_right_eq_self _ p]
  congr 1
  funext y
  simp only [sub_add_cancel]

theorem integrable_radial {f : 𝔼 → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (p : 𝔼) :
    Integrable fun y : 𝔼 ↦
      ((y - p) 0 * fderiv ℝ f y (e 0) + (y - p) 1 * fderiv ℝ f y (e 1)) / nsq (y - p) := by
  have hg : ContDiff ℝ 1 fun w : 𝔼 ↦ f (w + p) := hf.comp (contDiff_id.add contDiff_const)
  have hgc : HasCompactSupport fun w : 𝔼 ↦ f (w + p) :=
    hc.comp_isClosedEmbedding (Homeomorph.addRight p).isClosedEmbedding
  have key := (integrable_radial_zero hg hgc).comp_sub_right p
  simpa only [fderiv_comp_add_right, sub_add_cancel] using key

/-- `∂₀f ω(e₁) - ∂₁f ω(e₀) = Σ_i c_i ((y - z_i) · ∇f) / |y - z_i|²` for `ω = Σ_i c_i dθ_{z_i}`. -/
theorem density_eq (z : Fin m → 𝔼) (c : Fin m → ℝ) (f : 𝔼 → ℝ) (y : 𝔼) :
    fderiv ℝ f y (EuclideanSpace.single 0 1) * coeff z c y (EuclideanSpace.single 1 1) -
      fderiv ℝ f y (EuclideanSpace.single 1 1) * coeff z c y (EuclideanSpace.single 0 1) =
    ∑ i, c i * (((y - z i) 0 * fderiv ℝ f y (e 0) + (y - z i) 1 * fderiv ℝ f y (e 1)) /
      nsq (y - z i)) := by
  simp only [coeff, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [angleForm_apply, angleForm_apply, single_one_one, single_one_zero, single_zero_zero,
    single_zero_one, e, e]
  ring

/-- Two multiples of one matrix commute: `A ∧ A = 0` for `A = ω ⊗ T`. -/
theorem smul_comm_sub (a b : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (a • T) * (b • T) - (b • T) * (a • T) = 0 := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b, sub_self]

end Vortex

namespace Vortex

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

variable {m : ℕ}

/-- `A = Σ_i c_i dθ_{z_i} ⊗ T` with `k c_i = -μ_i` solves `F + (2π/k) Σ_i (μ_i T) δ(z - z_i) = 0`
as currents (AGS (2.21)): `A ∧ A = 0`, and `-∫ df ∧ A = 2π Σ_i c_i f(z_i) T`.
Catalogue: qt-def-modified-flatness-constraint-with-marked-points. -/
theorem isModifiedFlat_vortexConn (T : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ+) (z : Fin m ↪ 𝔼)
    (c μ : Fin m → ℝ) (hck : ∀ i, ((k : ℕ) : ℝ) * c i = -μ i) :
    IsModifiedFlat planeOrientation k (vortexConn T z c) z (fun i ↦ μ i • T) := by
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    (inferInstance : CompleteSpace (Fin 2 → Fin 2 → ℂ))
  have hk : ((k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
  intro x f hf hc _
  have hf' : ContDiff ℝ 1 f := (contMDiff_iff_contDiff.1 hf).of_le (mod_cast le_top)
  have hA : ∀ (y v : 𝔼), vortexConn T z c y v = coeff z c y v • T := vortexConn_apply T z c
  have hint : Integrable fun y : 𝔼 ↦
      fderiv ℝ f y (EuclideanSpace.single 0 1) * coeff z c y (EuclideanSpace.single 1 1) -
        fderiv ℝ f y (EuclideanSpace.single 1 1) * coeff z c y (EuclideanSpace.single 0 1) := by
    simp only [density_eq]
    exact integrable_finsetSum _ fun i _ ↦ (integrable_radial hf' hc (z i)).const_mul (c i)
  have hI : ∫ y : 𝔼, (fderiv ℝ f y (EuclideanSpace.single 0 1) *
        coeff z c y (EuclideanSpace.single 1 1) -
      fderiv ℝ f y (EuclideanSpace.single 1 1) * coeff z c y (EuclideanSpace.single 0 1)) =
      ∑ i, c i * (-(2 * π) * f (z i)) := by
    simp only [density_eq]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_radial hf' hc (z i)).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_radial hf' hc]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, id_eq, PartialEquiv.refl_target, tangentCoordChange_euclidean_eq_id,
    ContinuousLinearMap.coe_id, ContinuousLinearMap.id_apply, LinearMap.det_id, sign_one,
    SignType.coe_one, planeOrientation_sign, Units.val_one, Int.cast_one, mul_one, one_smul,
    integrableOn_univ, setIntegral_univ, hA, smul_comm_sub, smul_zero, zero_sub, smul_smul,
    ← sub_smul]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp only [Matrix.neg_apply, Matrix.smul_apply]
    exact (hint.smul_const (T i j)).neg
  · rw [integral_neg, integral_smul_const, hI, Finset.smul_sum, ← neg_smul,
      ← Finset.sum_neg_distrib, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_smul, ← add_smul]
    have hμ : μ i = -(((k : ℕ) : ℝ) * c i) := by rw [hck i, neg_neg]
    have h2 : 2 * π / ((k : ℕ) : ℝ) * (f (z i) * -(((k : ℕ) : ℝ) * c i)) =
        -(2 * π * f (z i) * c i) := by
      rw [mul_neg, mul_neg, neg_inj, div_mul_eq_mul_div, div_eq_iff hk]
      ring
    rw [hμ]
    convert zero_smul ℝ T using 2
    rw [h2]
    ring

/-- The point of `ℑ(I₁, …, I_m)` with marked points `z_i` and orbit points `μ_i • T` in `GL₂(ℂ)`
at level `k`: the connection `A = -(1/k) Σ_i μ_i dθ_{z_i} ⊗ T`.
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
def vortex (T : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ+) (z : Fin m ↪ 𝔼) (μ : Fin m → ℝ) :
    MarkedConnection planeOrientation (⊤ : Subgroup (GL (Fin 2) ℂ))
      (⊤ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) k z (fun i ↦ μ i • T) where
  conn := vortexConn T z fun i ↦ -μ i / ((k : ℕ) : ℝ)
  mem _ _ := Submodule.mem_top
  contMDiffOn := contMDiffOn_vortexConn T z _
  orbitPt i := μ i • T
  mem_orbit _ := ⟨1, by simp⟩
  flat := isModifiedFlat_vortexConn T k z _ μ fun i ↦
    mul_div_cancel₀ (-μ i) (by exact_mod_cast k.ne_zero)

/-- The marked points `e₀`, `e₁` (those of the vertical Wilson lines `wilsonLine₀`,
`wilsonLine₁`). -/
def twoPoints : Fin 2 ↪ 𝔼 where
  toFun := ![e 0, e 1]
  inj' := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
      Fin.forall_fin_two.2 ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩
    · exact absurd h e_zero_ne_e_one
    · exact absurd h.symm e_zero_ne_e_one

/-- The orbit points `σ₃`, `-σ₃` of the two Wilson lines. -/
def twoWeights : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ ![(1 : ℝ), -1] i • sigma3

end Vortex

/-- Example (AGS §2.2, prose after (2.22)): a point of `ℑ(I₁, I₂)` on the plane `ℝ²` with the
two marked points `e₀ = (1, 0)`, `e₁ = (0, 1)` of the vertical Wilson lines `wilsonLine₀`,
`wilsonLine₁`, orbit points `σ₃ = diag(1, -1)` and `-σ₃` in `GL₂(ℂ)` (non-scalar, so their
orbits are not points), level `2`: the connection `A = -(1/2)(σ₃ dθ_{e₀} - σ₃ dθ_{e₁})`, smooth
off the marked points and not zero, solving `F + π (σ₃ δ(z - e₀) - σ₃ δ(z - e₁)) = 0` as
currents. A copy of `twoVortex`.
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
def twoVortex_prepWitness : MarkedConnection planeOrientation (⊤ : Subgroup (GL (Fin 2) ℂ))
    (⊤ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)) 2 Vortex.twoPoints Vortex.twoWeights :=
  Vortex.vortex sigma3 2 Vortex.twoPoints ![1, -1]

/-- Test (non-degeneracy): the two marked points of `twoVortex_prepWitness` carry different
orbit coordinates, `σ₃` and `-σ₃`.
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
theorem twoVortex_prepWitness_orbitPt_ne :
    twoVortex_prepWitness.orbitPt 0 ≠ twoVortex_prepWitness.orbitPt 1 := by
  have h0 : twoVortex_prepWitness.orbitPt 0 = sigma3 := by
    show (![(1 : ℝ), -1] 0) • sigma3 = sigma3
    simp
  have h1 : twoVortex_prepWitness.orbitPt 1 = -sigma3 := by
    show (![(1 : ℝ), -1] 1) • sigma3 = -sigma3
    simp
  rw [h0, h1]
  exact sigma3_ne_neg

/-- Test (non-degeneracy): the connection of `twoVortex_prepWitness` is not zero: at `(2, 0)` on
`e₁` it is `-(3/10) σ₃` (`dθ_{e₀} = 1`, `dθ_{e₁} = 2/5` there).
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
theorem twoVortex_prepWitness_conn_apply :
    twoVortex_prepWitness.conn (Vortex.vec 2 0) (Vortex.e 1) = (-(3 / 10) : ℝ) • sigma3 := by
  show Vortex.vortexConn sigma3 Vortex.twoPoints
    (fun i ↦ -(![(1 : ℝ), -1] i) / (((2 : ℕ+) : ℕ) : ℝ)) (Vortex.vec 2 0) (Vortex.e 1) = _
  rw [Vortex.vortexConn_apply, Vortex.coeff, Fin.sum_univ_two]
  have h0 : Vortex.angleForm (Vortex.twoPoints 0) (Vortex.vec 2 0) (Vortex.e 1) = 1 := by
    rw [Vortex.angleForm_apply]
    simp [Vortex.twoPoints, Vortex.nsq, Vortex.vec, Vortex.e]
    norm_num
  have h1 : Vortex.angleForm (Vortex.twoPoints 1) (Vortex.vec 2 0) (Vortex.e 1) = 2 / 5 := by
    rw [Vortex.angleForm_apply]
    simp [Vortex.twoPoints, Vortex.nsq, Vortex.vec, Vortex.e]
    norm_num
  rw [h0, h1]
  norm_num

section LieAlg
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `lieAlgOf G` is Mathlib's span of the generators `X` with `exp (t X) ∈ G` for all `t`.
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
theorem subset_lieAlgOf (G : Subgroup (GL n ℂ)) :
    {X | ∀ t : ℝ, ∃ g ∈ G, ((g : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • X)} ⊆
      (lieAlgOf G : Set (Matrix n n ℂ)) :=
  Submodule.subset_span

/-- The Lie algebra of `GL n ℂ` is all of `M_n(ℂ)`.
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
theorem lieAlgOf_top : lieAlgOf (⊤ : Subgroup (GL n ℂ)) = ⊤ := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : @CompleteSpace (Matrix n n ℂ)
      (Matrix.linftyOpNormedRing (n := n) (α := ℂ)).toUniformSpace :=
    (inferInstance : CompleteSpace (n → n → ℂ))
  refine eq_top_iff.2 fun X _ ↦ Submodule.subset_span fun t ↦ ?_
  exact ⟨(NormedSpace.isUnit_exp (t • X)).unit, Subgroup.mem_top _, rfl⟩

/-- The Lie algebra of the trivial group is `0`.
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
theorem lieAlgOf_bot : lieAlgOf (⊥ : Subgroup (GL n ℂ)) = ⊥ := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have _ : @CompleteSpace (Matrix n n ℂ)
      (Matrix.linftyOpNormedRing (n := n) (α := ℂ)).toUniformSpace :=
    (inferInstance : CompleteSpace (n → n → ℂ))
  refine (Submodule.span_eq_bot).2 fun X hX ↦ ?_
  have h1 : ∀ t : ℝ, NormedSpace.exp (t • X) = 1 := fun t ↦ by
    obtain ⟨g, hg, he⟩ := hX t
    rw [Subgroup.mem_bot] at hg
    subst hg
    simpa using he.symm
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have hd' : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix n n ℂ)) (NormedSpace.exp ((0 : ℝ) • X) * X) 0 :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (h1 u).symm)
  have := hd'.unique (hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ))
  simpa using this

end LieAlg

section Tied
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (σ : HQFT.ManifoldOrientation (𝓡 2) S)
  (k : ℕ+) {m : ℕ} (z : Fin m ↪ S) (P : Fin m → Matrix n n ℂ)

/-- A point of `ℑ` for `G = GL n ℂ` with `L = ⊤` is a point of the tied `MarkedConnectionOf`. -/
def markedConnectionOfTop (hP : ∀ i, P i ∈ lieAlgOf (⊤ : Subgroup (GL n ℂ)))
    (a : MarkedConnection σ ⊤ ⊤ k z P) : MarkedConnectionOf σ ⊤ k z P hP :=
  { a with mem := fun _ _ ↦ (lieAlgOf_top (n := n)).ge Submodule.mem_top }

/-- For the trivial group every connection of `MarkedConnectionOf` vanishes.
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
theorem MarkedConnectionOf.conn_eq_zero_of_bot
    (hP : ∀ i, P i ∈ lieAlgOf (⊥ : Subgroup (GL n ℂ))) (a : MarkedConnectionOf σ ⊥ k z P hP)
    (x : S) (v : TangentSpace (𝓡 2) x) : a.conn x v = 0 := by
  exact (Submodule.mem_bot ℝ).1 ((lieAlgOf_bot (n := n)).le (a.mem x v))

end Tied

/-- Model: `twoVortex_prepWitness` as a point of the tied `MarkedConnectionOf` (`G = GL₂(ℂ)`, whose
Lie algebra is all of `M₂(ℂ)`).
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
def twoVortexOf : MarkedConnectionOf planeOrientation (⊤ : Subgroup (GL (Fin 2) ℂ)) 2
    Vortex.twoPoints Vortex.twoWeights (fun _ ↦ (lieAlgOf_top (n := Fin 2)).ge Submodule.mem_top) :=
  markedConnectionOfTop planeOrientation 2 Vortex.twoPoints Vortex.twoWeights _
    twoVortex_prepWitness

/-- Test (the tie is not the zero algebra): there is a point of `MarkedConnectionOf` on the
plane, for `G = GL₂(ℂ)` at level `2`, whose connection takes a nonzero value.
Catalogue: qt-def-moduli-space-of-flat-connections-with-marked-points. -/
theorem MarkedConnectionOf.exists_conn_ne_zero :
    ∃ (σ : HQFT.ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
      (z : Fin 2 ↪ EuclideanSpace ℝ (Fin 2)) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (hP : ∀ i, P i ∈ lieAlgOf (⊤ : Subgroup (GL (Fin 2) ℂ)))
      (a : MarkedConnectionOf σ ⊤ 2 z P hP) (x : EuclideanSpace ℝ (Fin 2))
      (v : TangentSpace (𝓡 2) x), a.conn x v ≠ 0 := by
  refine ⟨planeOrientation, Vortex.twoPoints, Vortex.twoWeights,
    fun _ ↦ (lieAlgOf_top (n := Fin 2)).ge Submodule.mem_top,
    { twoVortex_prepWitness with
      mem := fun _ _ ↦ (lieAlgOf_top (n := Fin 2)).ge Submodule.mem_top },
    Vortex.vec 2 0, Vortex.e 1, ?_⟩
  show twoVortex_prepWitness.conn (Vortex.vec 2 0) (Vortex.e 1) ≠ 0
  rw [twoVortex_prepWitness_conn_apply]
  intro h
  have h0 := congrFun (congrFun h 0) 0
  norm_num [sigma3] at h0

end ChernSimons.Sanity
