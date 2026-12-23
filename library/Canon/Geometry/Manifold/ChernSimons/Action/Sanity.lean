import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Lemmas.ChernSimons.PathOrdered
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.AddCircle.Real
import Canon.Geometry.Manifold.ChernSimons.Volume.Sanity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Canon.Lemmas.ChernSimons.VolumeIndependence
import Mathlib.LinearAlgebra.CrossProduct

namespace ChernSimons.Sanity

open Complex

section Sigma

/-- For a purely imaginary `s` the parameter `σ = i s` is real. -/
theorem sigma_im_of_re_eq_zero (s : ℂ) (hs : s.re = 0) : (sigma s).im = 0 := by
  simp [sigma, hs]

/-- The parameter `σ` is real only for purely imaginary `s`. -/
theorem sigma_im_eq_zero_iff (s : ℂ) : (sigma s).im = 0 ↔ s.re = 0 := by
  simp [sigma]

/-- For `s = x i` with `x` real, `σ = -x`. -/
theorem sigma_ofReal_mul_I (x : ℝ) : sigma (x * I) = -x := by
  rw [sigma, mul_left_comm, I_mul_I, mul_neg_one]

/-- The value at `s = i` is `-1`. -/
theorem sigma_I : sigma I = -1 := I_mul_I

/-- The value at `s = -2 i` is `2`. -/
theorem sigma_neg_two_mul_I : sigma (-2 * I) = 2 := by
  rw [sigma, mul_left_comm, I_mul_I]
  norm_num

/-- For `s = 1`, which is not purely imaginary, `σ = i` is not real. -/
theorem sigma_one_im : (sigma 1).im = 1 := by
  simp [sigma]

/-- `s` is recovered from `σ` as `s = -i σ`. -/
theorem neg_I_mul_sigma (s : ℂ) : -I * sigma s = s := by
  rw [sigma, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

/-- The couplings `t = k + i s` and `t̄ = k - i s` are `k + σ` and `k - σ`. -/
theorem add_I_mul_eq_add_sigma (k : ℤ) (s : ℂ) :
    (k : ℂ) + I * s = k + sigma s ∧ (k : ℂ) - I * s = k - sigma s :=
  ⟨rfl, rfl⟩

/-- With `σ` real and `s = -i σ`, the couplings `k + i s` and `k - i s` are the real numbers
`k + σ` and `k - σ`. -/
theorem coupling_of_real (k : ℤ) (x : ℝ) :
    sigma (-I * x) = x ∧ (k : ℂ) + I * (-I * x) = ((k + x : ℝ) : ℂ) ∧
      (k : ℂ) - I * (-I * x) = ((k - x : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sigma, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  · rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    push_cast
    rfl
  · rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    push_cast
    rfl

/-- `s ↦ σ` is injective, and applying it twice is `s ↦ -s`. -/
theorem sigma_injective : Function.Injective sigma := fun _ _ h =>
  mul_left_cancel₀ I_ne_zero h

theorem sigma_sigma (s : ℂ) : sigma (sigma s) = -s := by
  rw [sigma, sigma, ← mul_assoc, I_mul_I, neg_one_mul]

end Sigma

/-! ### The complex field `A = w + i e` -/

section Coeff

open scoped Manifold ContDiff

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The real part of `A = w + i e` is the spin connection `w`. -/
theorem coeff_re (A : GaugeField ι M) (x : M) (u : TangentSpace (𝓡 3) x) (a : ι) :
    (A.coeff x u a).re = A.re x u a := by
  simp [GaugeField.coeff]

/-- The imaginary part of `A = w + i e` is the vielbein `e`. -/
theorem coeff_im (A : GaugeField ι M) (x : M) (u : TangentSpace (𝓡 3) x) (a : ι) :
    (A.coeff x u a).im = A.im x u a := by
  simp [GaugeField.coeff]

/-- The complex field `A` determines the pair `(w, e)`. -/
theorem coeff_injective :
    Function.Injective
      (GaugeField.coeff : GaugeField ι M → ∀ x : M, TangentSpace (𝓡 3) x → ι → ℂ) := by
  intro A B h
  have hre : A.re = B.re := by
    funext x
    ext u a
    rw [← coeff_re, ← coeff_re, h]
  have him : A.im = B.im := by
    funext x
    ext u a
    rw [← coeff_im, ← coeff_im, h]
  cases A
  cases B
  simp_all

/-- The conjugate field `Ā = w − i e` has the complex conjugate coefficients. -/
theorem coeff_conj (A : GaugeField ι M) (x : M) (u : TangentSpace (𝓡 3) x) (a : ι) :
    GaugeField.coeff ⟨A.re, -A.im⟩ x u a = starRingEnd ℂ (A.coeff x u a) := by
  apply Complex.ext <;> simp [GaugeField.coeff]

/-- The sum `A + Ā` is twice the spin connection and the difference `A − Ā` is `2i` times the
vielbein. -/
theorem coeff_add_sub_conj (A : GaugeField ι M) (x : M) (u : TangentSpace (𝓡 3) x) (a : ι) :
    A.coeff x u a + GaugeField.coeff ⟨A.re, -A.im⟩ x u a = 2 * A.re x u a ∧
      A.coeff x u a - GaugeField.coeff ⟨A.re, -A.im⟩ x u a = 2 * I * A.im x u a := by
  constructor <;> apply Complex.ext <;> simp [GaugeField.coeff] <;> ring

/-- Multiplying `A = w + i e` by `i` gives the field `−e + i w`. -/
theorem coeff_I_mul (A : GaugeField ι M) (x : M) (u : TangentSpace (𝓡 3) x) (a : ι) :
    GaugeField.coeff ⟨-A.im, A.re⟩ x u a = I * A.coeff x u a := by
  apply Complex.ext <;> simp [GaugeField.coeff]

/-- The coefficients are real-linear in the tangent vector: each `A^a` is a complex-valued
1-form. -/
theorem coeff_add_smul (A : GaugeField ι M) (x : M) (u v : TangentSpace (𝓡 3) x) (c : ℝ) (a : ι) :
    A.coeff x (u + c • v) a = A.coeff x u a + c * A.coeff x v a := by
  apply Complex.ext <;> simp [GaugeField.coeff]

/-- A field with vanishing vielbein has real coefficients, and conversely. -/
theorem coeff_im_eq_zero_iff (A : GaugeField ι M) :
    (∀ x u a, (A.coeff x u a).im = 0) ↔ A.im = 0 := by
  constructor
  · intro h
    funext x
    ext u a
    rw [← coeff_im, h]
    rfl
  · intro h x u a
    rw [coeff_im, h]
    rfl

end Coeff

/-- Example: the field `A = dx⁰ + i dx¹` on `ℝ³` with one generator. -/
noncomputable def planeField : GaugeField Unit (EuclideanSpace ℝ (Fin 3)) where
  re _ := ContinuousLinearMap.pi fun _ => EuclideanSpace.proj 0
  im _ := ContinuousLinearMap.pi fun _ => EuclideanSpace.proj 1

/-- Example: on a tangent vector `u` of `ℝ³` the field `dx⁰ + i dx¹` takes the value
`u⁰ + i u¹`. -/
theorem planeField_coeff (x u : EuclideanSpace ℝ (Fin 3)) :
    planeField.coeff x u () = u 0 + I * u 1 :=
  rfl

/-- Example: on the tangent vector `(1, 2, 3)` the field `dx⁰ + i dx¹` takes the value `1 + 2i`,
which is not real: the field is not its own conjugate. -/
theorem planeField_coeff_one_two_three (x : EuclideanSpace ℝ (Fin 3)) :
    planeField.coeff x !₂[1, 2, 3] () = 1 + 2 * I ∧
      GaugeField.coeff ⟨planeField.re, -planeField.im⟩ x !₂[1, 2, 3] () = 1 - 2 * I := by
  have h : planeField.coeff x !₂[1, 2, 3] () = 1 + 2 * I := by
    rw [planeField_coeff]
    simp [mul_comm]
  refine ⟨h, (coeff_conj planeField x _ ()).trans ?_⟩
  rw [h]
  apply Complex.ext <;> simp

/-- Example: connections with complex gauge group need not lie in the real form: some field on `ℝ³`
has a coefficient with value `i` on the tangent vector `e₁`. -/
theorem exists_coeff_eq_I :
    ∃ A : GaugeField Unit (EuclideanSpace ℝ (Fin 3)),
      A.coeff 0 (EuclideanSpace.single 1 1) () = I := by
  refine ⟨planeField, ?_⟩
  rw [planeField_coeff]
  simp

/-! ### Smooth loops and links

The tests of `ChernSimons.SmoothLoop` and `ChernSimons.Link` are made in `ℝ³`: the unit circle as a
loop and as the unknot, two circles at different heights as an unlink, and curves that are not
loops (a line, a path that closes up once, a curve with a corner) or not links (a circle run
twice, a point, one circle taken twice). -/

section Loops

open Set
open scoped Real
open scoped Manifold ContDiff

/-- The circle of radius one at height `c`, run once as the parameter runs over a unit interval,
is a smooth curve of `ℝ³`. -/
theorem contMDiff_circle (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ =>
      (!₂[Real.cos (2 * π * t), Real.sin (2 * π * t), c] : EuclideanSpace ℝ (Fin 3))) := by
  rw [contMDiff_iff_contDiff, contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_const

theorem periodic_circle (c : ℝ) :
    Function.Periodic (fun t : ℝ =>
      (!₂[Real.cos (2 * π * t), Real.sin (2 * π * t), c] : EuclideanSpace ℝ (Fin 3))) 1 := by
  intro t
  have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  simp only [h, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem injOn_circle (c : ℝ) :
    InjOn (fun t : ℝ =>
      (!₂[Real.cos (2 * π * t), Real.sin (2 * π * t), c] : EuclideanSpace ℝ (Fin 3)))
      (Ico 0 1) := by
  intro s hs t ht h
  have hc : Real.cos (2 * π * s) = Real.cos (2 * π * t) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have hsn : Real.sin (2 * π * s) = Real.sin (2 * π * t) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hsn)
  have hst : s - t = k := by
    have hpi : (2 * π) ≠ 0 := by positivity
    have : 2 * π * (s - t) = 2 * π * k := by linarith
    exact mul_left_cancel₀ hpi this
  have h1 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero] at hst
  linarith

theorem mfderiv_circle_ne_zero (c t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ =>
      (!₂[Real.cos (2 * π * t), Real.sin (2 * π * t), c] : EuclideanSpace ℝ (Fin 3)))
      t (1 : ℝ) ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h
  have hd : DifferentiableAt ℝ (fun t : ℝ =>
      (!₂[Real.cos (2 * π * t), Real.sin (2 * π * t), c] : EuclideanSpace ℝ (Fin 3))) t :=
    ((contMDiff_iff_contDiff.1 (contMDiff_circle c)).differentiable (by simp)).differentiableAt
  have hf := hasFDerivWithinAt_euclidean.1 (hd.hasFDerivAt.hasFDerivWithinAt (s := univ))
  have h0 : HasDerivAt (fun s : ℝ => Real.cos (2 * π * s)) (-Real.sin (2 * π * t) * (2 * π)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * π)).cos
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (2 * π * s)) (Real.cos (2 * π * t) * (2 * π)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * π)).sin
  have e0 := (hasFDerivWithinAt_univ.1 (hf 0)).hasDerivAt.unique h0
  have e1 := (hasFDerivWithinAt_univ.1 (hf 1)).hasDerivAt.unique h1
  rw [ContinuousLinearMap.comp_apply] at e0 e1
  erw [h] at e0 e1
  have hpi : (2 * π) ≠ 0 := by positivity
  have e0' : (0 : ℝ) = -Real.sin (2 * π * t) * (2 * π) := e0
  have e1' : (0 : ℝ) = Real.cos (2 * π * t) * (2 * π) := e1
  have hs : Real.sin (2 * π * t) = 0 := by
    have : Real.sin (2 * π * t) * (2 * π) = 0 := by linarith
    simpa [hpi] using this
  have hc : Real.cos (2 * π * t) = 0 := by
    have : Real.cos (2 * π * t) * (2 * π) = 0 := e1'.symm
    simpa [hpi] using this
  have := Real.sin_sq_add_cos_sq (2 * π * t)
  rw [hs, hc] at this
  norm_num at this

/-- Example (the source's closed curve): the unit circle of the horizontal plane of `ℝ³`, run once
as the parameter runs over a unit interval, is a smooth loop. -/
theorem exists_smoothLoop_circle :
    ∃ γ : SmoothLoop (EuclideanSpace ℝ (Fin 3)),
      ∀ t, γ.toFun t = !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0] :=
  ⟨⟨_, periodic_circle 0, contMDiff_circle 0⟩, fun _ => rfl⟩

/-- Example: a loop need not be immersed or embedded: every constant map is a smooth loop. -/
theorem exists_smoothLoop_const (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ : SmoothLoop (EuclideanSpace ℝ (Fin 3)), ∀ t, γ.toFun t = p :=
  ⟨⟨fun _ => p, fun _ => rfl, contMDiff_const⟩, fun _ => rfl⟩

/-- Non-example: a straight line is a smooth curve and not a loop. -/
theorem not_exists_smoothLoop_line :
    ¬ ∃ γ : SmoothLoop (EuclideanSpace ℝ (Fin 3)), ∀ t, γ.toFun t = !₂[t, 0, 0] := by
  rintro ⟨γ, h⟩
  have h1 := γ.periodic 0
  rw [h, h] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
  norm_num at h2

/-- Non-example: the smooth curve `t ↦ (t (t - 1), 0, 0)` is at time `1` at the point where it is
at time `0`, and it is not a loop: a loop has period `1`, it does not only close up once. -/
theorem not_exists_smoothLoop_closedPath :
    ¬ ∃ γ : SmoothLoop (EuclideanSpace ℝ (Fin 3)), ∀ t, γ.toFun t = !₂[t * (t - 1), 0, 0] := by
  rintro ⟨γ, h⟩
  have h1 := γ.periodic 1
  rw [h, h] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
  norm_num at h2

/-- Non-example: the curve `t ↦ (|sin (π t)|, 0, 0)` is continuous of period `1` and not a smooth
loop: it has a corner at `t = 0`. -/
theorem not_exists_smoothLoop_abs_sin :
    ¬ ∃ γ : SmoothLoop (EuclideanSpace ℝ (Fin 3)),
      ∀ t, γ.toFun t = !₂[|Real.sin (π * t)|, 0, 0] := by
  rintro ⟨γ, h⟩
  have hγ : γ.toFun = fun t : ℝ => (!₂[|Real.sin (π * t)|, 0, 0] : EuclideanSpace ℝ (Fin 3)) :=
    funext h
  have hd : DifferentiableAt ℝ (fun t : ℝ => |Real.sin (π * t)|) 0 := by
    have h1 := ((contMDiff_iff_contDiff.1 γ.contMDiff).differentiable (by simp)).differentiableAt
      (x := (0 : ℝ))
    rw [hγ] at h1
    exact differentiableAt_euclidean.1 h1 0
  have hmin : IsLocalMin (fun t : ℝ => |Real.sin (π * t)|) 0 :=
    Filter.Eventually.of_forall fun t => by simp
  have h0 : HasDerivAt (fun t : ℝ => |Real.sin (π * t)|) 0 0 := by
    have := hd.hasDerivAt
    rwa [hmin.deriv_eq_zero] at this
  have hev : (fun t : ℝ => Real.sin (π * t)) =ᶠ[nhdsWithin 0 (Ici 0)]
      fun t : ℝ => |Real.sin (π * t)| := by
    have hmem : Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ici 0) :=
      Icc_mem_nhdsGE_of_mem ⟨le_rfl, zero_lt_one⟩
    filter_upwards [hmem] with t ht
    exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
      (by nlinarith [ht.2, Real.pi_pos]))).symm
  have h1 : HasDerivWithinAt (fun t : ℝ => Real.sin (π * t)) 0 (Ici 0) 0 :=
    h0.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp)
  have h2 : HasDerivWithinAt (fun t : ℝ => Real.sin (π * t)) π (Ici 0) 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).const_mul π).sin
    simpa using this.hasDerivWithinAt
  exact Real.pi_ne_zero ((uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h2 h1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Property: a loop takes the same value at `t` and at `t + n` for every integer `n`. -/
theorem SmoothLoop.toFun_add_intCast (γ : SmoothLoop M) (t : ℝ) (n : ℤ) :
    γ.toFun (t + n) = γ.toFun t := by
  simpa using γ.periodic.int_mul n t

/-- Property: the image of a loop is compact: it is the image of one period. -/
theorem SmoothLoop.isCompact_range_toFun (γ : SmoothLoop M) : IsCompact (range γ.toFun) := by
  rw [← γ.periodic.image_Icc zero_lt_one 0]
  exact isCompact_Icc.image γ.contMDiff.continuous

/-- Example (the unknot): the unit circle of the horizontal plane of `ℝ³` is a link with one
component. -/
theorem exists_link_circle :
    ∃ L : Link (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, (L.component 0).toFun t = !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0] :=
  ⟨⟨fun _ => ⟨_, periodic_circle 0, contMDiff_circle 0⟩, fun _ => injOn_circle 0,
    fun _ => mfderiv_circle_ne_zero 0, fun i j hij => absurd (Subsingleton.elim i j) hij⟩,
    fun _ => rfl⟩

/-- Example (the unlink of two components): the unit circles at the heights `0` and `1`. -/
theorem exists_link_two_circles :
    ∃ L : Link (EuclideanSpace ℝ (Fin 3)) 2, ∀ (i : Fin 2) (t : ℝ),
      (L.component i).toFun t = !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), ((i : ℕ) : ℝ)] := by
  refine ⟨⟨fun i => ⟨_, periodic_circle ((i : ℕ) : ℝ), contMDiff_circle ((i : ℕ) : ℝ)⟩,
    fun i => injOn_circle _, fun i => mfderiv_circle_ne_zero _, fun i j hij => ?_⟩,
    fun _ _ => rfl⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) ht
  have h3 : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by simpa using h2
  exact hij (Fin.ext (by exact_mod_cast h3.symm))

/-- Non-example: the circle run twice over a period is a smooth loop and not a link: a component
of a link is injective on a period. -/
theorem not_exists_link_double_circle :
    ¬ ∃ L : Link (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, (L.component 0).toFun t = !₂[Real.cos (4 * π * t), Real.sin (4 * π * t), 0] := by
  rintro ⟨L, h⟩
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have h2 : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h4 : 4 * π * (1 / 2) = 2 * π := by ring
  have h3 := L.injOn 0 h0 h2 (by rw [h, h, h4]; simp)
  norm_num at h3

/-- Non-example: a constant loop is not a link: a point is not a knot. -/
theorem not_exists_link_const (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ L : Link (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, (L.component 0).toFun t = p := by
  rintro ⟨L, h⟩
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have h2 : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h3 := L.injOn 0 h0 h2 (by rw [h, h])
  norm_num at h3

/-- Non-example: two copies of one circle are not a link with two components: the components of
a link are disjoint. -/
theorem not_exists_link_same_circle :
    ¬ ∃ L : Link (EuclideanSpace ℝ (Fin 3)) 2, ∀ (i : Fin 2) (t : ℝ),
      (L.component i).toFun t = !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0] := by
  rintro ⟨L, h⟩
  have hd := L.disjoint (show (0 : Fin 2) ≠ 1 by decide)
  exact Set.disjoint_left.1 hd ⟨0, rfl⟩ ⟨0, by rw [h, h]⟩

/-- The angle `2πt - sin (2πt)` of the stalling circle is strictly increasing in `t`. -/
theorem strictMono_stallAngle : StrictMono fun t : ℝ => 2 * π * t - Real.sin (2 * π * t) := by
  intro s t hst
  have hab : 2 * π * s < 2 * π * t := by nlinarith [Real.pi_pos]
  have h1 := Real.sin_sub_sin (2 * π * t) (2 * π * s)
  have h2 : |Real.sin ((2 * π * t - 2 * π * s) / 2)| < (2 * π * t - 2 * π * s) / 2 := by
    have := Real.abs_sin_lt_abs (x := (2 * π * t - 2 * π * s) / 2) (by linarith)
    rwa [abs_of_pos (by linarith : 0 < (2 * π * t - 2 * π * s) / 2)] at this
  have h3 := Real.abs_cos_le_one ((2 * π * t + 2 * π * s) / 2)
  have h4 : |2 * Real.sin ((2 * π * t - 2 * π * s) / 2) * Real.cos ((2 * π * t + 2 * π * s) / 2)|
      < 2 * π * t - 2 * π * s := by
    rw [abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg (Real.sin ((2 * π * t - 2 * π * s) / 2)),
      abs_nonneg (Real.cos ((2 * π * t + 2 * π * s) / 2))]
  have h5 := (abs_lt.1 h4).2
  show 2 * π * s - Real.sin (2 * π * s) < 2 * π * t - Real.sin (2 * π * t)
  linarith

theorem contMDiff_stall : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ =>
    (!₂[Real.cos (2 * π * t - Real.sin (2 * π * t)), Real.sin (2 * π * t - Real.sin (2 * π * t)),
      0] : EuclideanSpace ℝ (Fin 3))) := by
  have hψ : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t - Real.sin (2 * π * t) :=
    (contDiff_const.mul contDiff_id).sub (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  rw [contMDiff_iff_contDiff, contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.comp hψ
  · exact Real.contDiff_sin.comp hψ
  · exact contDiff_const

theorem periodic_stall : Function.Periodic (fun t : ℝ =>
    (!₂[Real.cos (2 * π * t - Real.sin (2 * π * t)), Real.sin (2 * π * t - Real.sin (2 * π * t)),
      0] : EuclideanSpace ℝ (Fin 3))) 1 := by
  intro t
  have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  have h' : 2 * π * t + 2 * π - Real.sin (2 * π * t) =
      2 * π * t - Real.sin (2 * π * t) + 2 * π := by ring
  simp only [h, Real.sin_add_two_pi, h', Real.cos_add_two_pi]

theorem injOn_stall : InjOn (fun t : ℝ =>
    (!₂[Real.cos (2 * π * t - Real.sin (2 * π * t)), Real.sin (2 * π * t - Real.sin (2 * π * t)),
      0] : EuclideanSpace ℝ (Fin 3))) (Ico 0 1) := by
  intro s hs t ht h
  have hc : Real.cos (2 * π * s - Real.sin (2 * π * s)) =
      Real.cos (2 * π * t - Real.sin (2 * π * t)) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have hsn : Real.sin (2 * π * s - Real.sin (2 * π * s)) =
      Real.sin (2 * π * t - Real.sin (2 * π * t)) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hsn)
  -- the angle lies in `[0, 2π)` on the period `[0, 1)`
  have hs0 : 0 ≤ 2 * π * s - Real.sin (2 * π * s) := by
    simpa using strictMono_stallAngle.monotone hs.1
  have ht0 : 0 ≤ 2 * π * t - Real.sin (2 * π * t) := by
    simpa using strictMono_stallAngle.monotone ht.1
  have hs1 : 2 * π * s - Real.sin (2 * π * s) < 2 * π := by
    simpa using strictMono_stallAngle hs.2
  have ht1 : 2 * π * t - Real.sin (2 * π * t) < 2 * π := by
    simpa using strictMono_stallAngle ht.2
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hk1 : (k : ℝ) < 1 := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have hk2 : (-1 : ℝ) < k := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have h1' : k < 1 := by exact_mod_cast hk1
  have h2' : -1 < k := by exact_mod_cast hk2
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact strictMono_stallAngle.injective hk

/-- Example: the circle run with the angle `2πt - sin (2πt)`, which stalls at `t = 0`, is a
smooth loop, injective on a period. -/
theorem exists_smoothLoop_stalling_circle :
    ∃ γ : SmoothLoop (EuclideanSpace ℝ (Fin 3)), InjOn γ.toFun (Ico 0 1) ∧ ∀ t, γ.toFun t =
      !₂[Real.cos (2 * π * t - Real.sin (2 * π * t)),
        Real.sin (2 * π * t - Real.sin (2 * π * t)), 0] :=
  ⟨⟨_, periodic_stall, contMDiff_stall⟩, injOn_stall, fun _ => rfl⟩

/-- Non-example: the stalling circle is not a link: its velocity vanishes at `t = 0`, and a
component of a link has nowhere vanishing velocity. -/
theorem not_exists_link_stalling_circle :
    ¬ ∃ L : Link (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, (L.component 0).toFun t =
      !₂[Real.cos (2 * π * t - Real.sin (2 * π * t)),
        Real.sin (2 * π * t - Real.sin (2 * π * t)), 0] := by
  rintro ⟨L, h⟩
  have hγ : (L.component 0).toFun = fun t : ℝ =>
      (!₂[Real.cos (2 * π * t - Real.sin (2 * π * t)),
        Real.sin (2 * π * t - Real.sin (2 * π * t)), 0] : EuclideanSpace ℝ (Fin 3)) := funext h
  refine L.mfderiv_ne_zero 0 0 ?_
  rw [hγ, mfderiv_eq_fderiv]
  have hψ : HasDerivAt (fun t : ℝ => 2 * π * t - Real.sin (2 * π * t)) 0 0 := by
    have h1 := (hasDerivAt_id' (0 : ℝ)).const_mul (2 * π)
    have h2 := h1.fun_sub h1.sin
    rw [mul_zero, Real.cos_zero, sub_eq_zero.2 (one_mul _).symm] at h2
    exact h2
  have hF : HasFDerivAt (fun t : ℝ =>
      (!₂[Real.cos (2 * π * t - Real.sin (2 * π * t)),
        Real.sin (2 * π * t - Real.sin (2 * π * t)), 0] : EuclideanSpace ℝ (Fin 3)))
      (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · simpa using (hψ.cos).hasFDerivAt
    · simpa using (hψ.sin).hasFDerivAt
    · simpa using hasFDerivAt_const (0 : ℝ) (0 : ℝ)
  rw [hF.fderiv]
  rfl

/-- Property (the source's closed curve `γ ⊂ M` back): in a Hausdorff manifold each component of a
link is an embedded circle: it factors through a homeomorphism of the circle `ℝ / ℤ` onto its
image. -/
theorem Link.exists_homeomorph_addCircle [T2Space M] {r : ℕ} (L : Link M r) (i : Fin r) :
    ∃ e : AddCircle (1 : ℝ) ≃ₜ range (L.component i).toFun,
      ∀ t : ℝ, (e (t : AddCircle (1 : ℝ)) : M) = (L.component i).toFun t := by
  have hper := (L.component i).periodic
  have hcoe : ∀ t : ℝ, hper.lift (t : AddCircle (1 : ℝ)) = (L.component i).toFun t :=
    fun t => hper.lift_coe t
  have hrep : ∀ x : AddCircle (1 : ℝ), ∃ s ∈ Ico (0 : ℝ) 1, (s : AddCircle (1 : ℝ)) = x := by
    intro x
    have hx : x ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico (0 : ℝ) (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      exact mem_univ x
    simpa using hx
  have hcont : Continuous hper.lift :=
    (L.component i).contMDiff.continuous.quotient_liftOn' _
  have hinj : Function.Injective hper.lift := by
    intro x y hxy
    obtain ⟨s, hs, rfl⟩ := hrep x
    obtain ⟨t, ht, rfl⟩ := hrep y
    rw [hcoe, hcoe] at hxy
    rw [L.injOn i hs ht hxy]
  have hrange : range hper.lift = range (L.component i).toFun := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨s, -, rfl⟩ := hrep x
      exact ⟨s, (hcoe s).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, hcoe t⟩
  exact ⟨(hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange),
    hcoe⟩

/-- Value: in every manifold there is exactly one link with no component, the empty link. -/
theorem nonempty_unique_link_zero : Nonempty (Unique (Link M 0)) :=
  ⟨{ default := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
     uniq := fun L => by
      obtain ⟨c, _, _, _⟩ := L
      congr
      funext i
      exact i.elim0 }⟩

end Loops

end ChernSimons.Sanity

/-!
## The 3-form and its integral
-/

noncomputable section

namespace ChernSimons.Sanity.Form

open MeasureTheory Set Complex Sanity
open scoped Manifold ContDiff

attribute [local instance] LieRing.ofAssociativeRing

/-- The real `2 × 2` matrices. -/
abbrev Gl2 : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- The generators `E₀₀`, `E₁₁`, `(E₀₁ + E₁₀)/√2`, `(E₀₁ - E₁₀)/√2` of `gl(2, ℝ)`, indexed by
`(0,0)`, `(1,1)`, `(0,1)`, `(1,0)`. -/
def glTwoGenerators : Module.Basis (Fin 2 × Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun X a ↦ if a = (0, 0) then X 0 0 else if a = (1, 1) then X 1 1
        else if a = (0, 1) then (X 0 1 + X 1 0) / Real.sqrt 2 else (X 0 1 - X 1 0) / Real.sqrt 2
      invFun := fun c ↦ !![c (0, 0), (c (0, 1) + c (1, 0)) / Real.sqrt 2;
        (c (0, 1) - c (1, 0)) / Real.sqrt 2, c (1, 1)]
      map_add' := fun X Y ↦ by ext a; simp only [Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r X ↦ by
        ext a
        simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      left_inv := fun X ↦ by
        have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring
      right_inv := fun c ↦ by
        have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        funext a
        obtain ⟨i, j⟩ := a
        fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring }

/-- The `a`-th generator of `gl(2, ℝ)` as a matrix. -/
theorem glTwoGenerators_apply (a : Fin 2 × Fin 2) :
    glTwoGenerators a = !![if a = (0, 0) then 1 else 0,
        ((if a = (0, 1) then 1 else 0) + (if a = (1, 0) then 1 else 0)) / Real.sqrt 2;
      ((if a = (0, 1) then 1 else 0) - (if a = (1, 0) then 1 else 0)) / Real.sqrt 2,
        if a = (1, 1) then 1 else 0] := by
  simp [glTwoGenerators, Module.Basis.coe_ofEquivFun, Pi.single_apply, eq_comm]

/-- The inclusion `gl(2, ℝ) → gl(2, ℂ)`. -/
def glTwoRep : Matrix (Fin 2) (Fin 2) ℝ →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  ((Algebra.ofId ℝ ℂ).mapMatrix (m := Fin 2)).toLieHom

/-- The entries of `glTwoRep X`. -/
theorem glTwoRep_apply (X : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    glTwoRep X i j = (X i j : ℂ) := rfl

/-- The trace form `(X, Y) ↦ Tr (X Y)` of `2 × 2` matrices, with the generators
`glTwoGenerators`, orthonormal up to sign. -/
def traceData : GaugeTrace Gl2 (Fin 2 × Fin 2) where
  form := LinearMap.mk₂ ℝ (fun X Y => (X * Y).trace)
    (fun _ _ _ => by rw [add_mul, Matrix.trace_add])
    (fun _ _ _ => by rw [Matrix.smul_mul, Matrix.trace_smul])
    (fun _ _ _ => by rw [mul_add, Matrix.trace_add])
    (fun _ _ _ => by rw [Matrix.mul_smul, Matrix.trace_smul])
  basis := glTwoGenerators
  exists_realisation := by
    refine ⟨2, glTwoRep, ?_, fun X Y ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have h00 := congrFun (congrFun hg 0) 0
      have h01 := congrFun (congrFun hg 0) 1
      have h10 := congrFun (congrFun hg 1) 0
      have h11 := congrFun (congrFun hg 1) 1
      simp [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, glTwoRep_apply,
        glTwoGenerators_apply] at h00 h01 h10 h11
      have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
      field_simp at h01 h10
      intro a
      obtain ⟨i, j⟩ := a
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_one, Fin.zero_eta]
      · exact h00
      · linear_combination h01 / 2 + h10 / 2
      · linear_combination h01 / 2 - h10 / 2
      · exact h11
    · simp [LinearMap.mk₂_apply, Matrix.trace_fin_two, Matrix.mul_apply, glTwoRep_apply]
  isOrthonormal := by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨i, j⟩ := a
      have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.mk₂_apply, glTwoGenerators_apply, Matrix.trace_fin_two, Matrix.mul_apply] <;>
        field_simp <;> norm_num
    · obtain ⟨i, j⟩ := a
      obtain ⟨k, l⟩ := b
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [LinearMap.mk₂_apply, glTwoGenerators_apply, Matrix.trace_fin_two, Matrix.mul_apply] at hab ⊢ <;>
        ring

/-- The constant field `A = T₀₁ dx⁰ + T₁₀ dx¹ + T₀₀ dx²` on `ℝ³`. -/
def constField : GaugeField (Fin 2 × Fin 2) (EuclideanSpace ℝ (Fin 3)) where
  re _ := ContinuousLinearMap.pi fun a => if a = (0, 1) then EuclideanSpace.proj 0
    else if a = (1, 0) then EuclideanSpace.proj 1 else if a = (0, 0) then EuclideanSpace.proj 2
    else 0
  im _ := 0

/-- The exterior derivative of a constant form on `ℝ³` vanishes. -/
theorem dForm_const {ι : Type} [Fintype ι] (β : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ι → ℝ))
    (x v z : EuclideanSpace ℝ (Fin 3)) :
    dForm (M := EuclideanSpace ℝ (Fin 3)) (fun _ => β) x v z = 0 := by
  have hd : ∀ y : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = ContinuousLinearMap.id ℝ _ := by
    intro y
    rw [extChartAt_model_space_eq_id]
    exact mfderiv_id
  have key : (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ)
      (0 : Fin 1) (β ∘L (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))) =
      fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ)
        (0 : Fin 1) β := funext fun y =>
      (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ) (0 : Fin 1)
          (β ∘L T)) (hd y)).trans (congrArg _ (ContinuousLinearMap.comp_id β))
  have h0 : extDeriv (fun _ : EuclideanSpace ℝ (Fin 3) => ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 3)) (ι → ℝ) (0 : Fin 1) β) = 0 := funext fun y => ContinuousAlternatingMap.ext fun w => by
    rw [extDeriv_apply (differentiableAt_const _)]; simp
  exact (congrArg (fun F => extDeriv F (extChartAt (𝓡 3) x x) ![v, z]) key).trans
    (congrArg (fun F => F (extChartAt (𝓡 3) x x) ![v, z]) h0)

/-- For the constant field `T₀₁ dx⁰ + T₁₀ dx¹ + T₀₀ dx²` the form is `2 Tr ([T₀₁, T₁₀] T₀₀) = -2`
on the standard frame: the cubic term `⅔ A ∧ A ∧ A` carries the factor `⅔ · 3`. -/
theorem csForm_constField :
    csForm traceData constField 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) = -2 := by
  have h1 : ∀ v z : EuclideanSpace ℝ (Fin 3), dForm constField.re 0 v z = 0 := fun v z => dForm_const (constField.re 0) 0 v z
  have h2 : ∀ v z : EuclideanSpace ℝ (Fin 3), dForm constField.im 0 v z = 0 := fun v z => dForm_const 0 0 v z
  have hc : ∀ (u : EuclideanSpace ℝ (Fin 3)) (a : Fin 2 × Fin 2), constField.coeff 0 u a =
      (((if a = (0, 1) then u 0 else if a = (1, 0) then u 1 else if a = (0, 0) then u 2 else 0) :
        ℝ) : ℂ) := fun u a => by
    have e : (constField.re 0 u a, constField.im 0 u a) =
        ((if a = (0, 1) then u 0 else if a = (1, 0) then u 1 else if a = (0, 0) then u 2 else 0),
          (0 : ℝ)) := by
      refine Prod.ext ?_ rfl
      show (if a = (0, 1) then EuclideanSpace.proj 0 else if a = (1, 0) then EuclideanSpace.proj 1
        else if a = (0, 0) then EuclideanSpace.proj 2 else 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u = _
      split_ifs <;> rfl
    simp only [Prod.mk.injEq] at e
    simp [GaugeField.coeff, e.1, e.2]
  have c0 : ∀ a, constField.coeff 0 (EuclideanSpace.single 0 1) a = if a = (0, 1) then 1 else 0 :=
    fun a => by rw [hc]; split_ifs <;> simp_all
  have c1 : ∀ a, constField.coeff 0 (EuclideanSpace.single 1 1) a = if a = (1, 0) then 1 else 0 :=
    fun a => by rw [hc]; split_ifs <;> simp_all
  have c2 : ∀ a, constField.coeff 0 (EuclideanSpace.single 2 1) a = if a = (0, 0) then 1 else 0 :=
    fun a => by rw [hc]; split_ifs <;> simp_all
  simp only [csForm, h1, h2, c0, c1, c2, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero,
    sub_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hv : traceData.form ⁅traceData.basis (0, 1), traceData.basis (1, 0)⁆
      (traceData.basis (0, 0)) = -1 := by
    simp [traceData, glTwoGenerators_apply, LieRing.of_associative_ring_bracket,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    norm_num
  simp [hv]

/-- The constant field is smooth. -/
theorem isSmooth_constField : constField.IsSmooth := by
  have h : ∀ β : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 × Fin 2 → ℝ),
      ContMDiff (𝓡 3).tangent 𝓘(ℝ, Fin 2 × Fin 2 → ℝ) ∞
        fun v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => β v.2 := fun β =>
    β.contMDiff.comp (contMDiff_snd_tangentBundle_modelSpace _ _)
  exact ⟨h (constField.re 0), h 0⟩

/-- The field with coefficient `|x⁰| dx⁰` is not smooth. -/
theorem not_isSmooth_abs :
    ¬ GaugeField.IsSmooth (ι := Unit) (M := EuclideanSpace ℝ (Fin 3))
      ⟨fun x => ContinuousLinearMap.pi fun _ => |x 0| • EuclideanSpace.proj 0, 0⟩ := by
  intro h
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ fun t : ℝ =>
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm
        ((t • EuclideanSpace.single 0 1, EuclideanSpace.single 0 1) :
          ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp
      (by
        refine contMDiff_iff.2 ⟨Continuous.prodMk (by fun_prop) continuous_const, fun x y => ?_⟩
        simp only [mfld_simps]
        exact ((contDiff_id.smul contDiff_const).prodMk contDiff_const).contDiffOn)
  have h1 := ((contMDiff_iff_contDiff.1 (h.contMDiff_re.comp hs)).differentiable (by simp)) 0
  have h2 := differentiableAt_pi.1 h1 ()
  refine not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq (.of_eq (funext fun t => ?_)))
  show |t| = |(t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0| •
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0
  simp

/-- The curve `t ↦ (t e₀, e₀)` in the tangent bundle of `ℝ³` is smooth. -/
theorem contMDiff_axisVelocity : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ fun t : ℝ =>
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm
      ((t • EuclideanSpace.single 0 1, EuclideanSpace.single 0 1) :
        ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp
    (by
      refine contMDiff_iff.2 ⟨Continuous.prodMk (by fun_prop) continuous_const, fun x y => ?_⟩
      simp only [mfld_simps]
      exact ((contDiff_id.smul contDiff_const).prodMk contDiff_const).contDiffOn)

/-- The imaginary part counts as well: the field `i |x⁰| dx⁰` is not smooth, though its real part
is zero. -/
theorem not_isSmooth_im_abs :
    ¬ GaugeField.IsSmooth (ι := Unit) (M := EuclideanSpace ℝ (Fin 3))
      ⟨0, fun x => ContinuousLinearMap.pi fun _ => |x 0| • EuclideanSpace.proj 0⟩ := by
  intro h
  have h1 := ((contMDiff_iff_contDiff.1 (h.contMDiff_im.comp contMDiff_axisVelocity)).differentiable
    (by simp)) 0
  have h2 := differentiableAt_pi.1 h1 ()
  refine not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq (.of_eq (funext fun t => ?_)))
  show |t| = |(t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0| •
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0
  simp

/-- The conjugate `w - i e` of a smooth field `w + i e` is smooth, and so is `e + i w`. -/
theorem isSmooth_conj_swap {ι M : Type} [Fintype ι] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {A : GaugeField ι M}
    (h : A.IsSmooth) :
    GaugeField.IsSmooth ⟨A.re, -A.im⟩ ∧ GaugeField.IsSmooth ⟨A.im, A.re⟩ :=
  ⟨⟨h.contMDiff_re, (-ContinuousLinearMap.id ℝ (ι → ℝ)).contMDiff.comp h.contMDiff_im⟩,
    h.contMDiff_im, h.contMDiff_re⟩

/-- Every oriented volume of standard oriented `ℝ³` gives one integral, the Lebesgue integral of
the value on the standard frame: the choice of the volume does not matter. -/
theorem integral_eq_of_standard
    (o : HQFT.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (ho : ∀ x, o.sign x = 1)
    (V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) o)
    (f : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x →
      TangentSpace (𝓡 3) x → ℂ) :
    V.integral f = ∫ x, f x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) := by
  have hpos : ∀ x : EuclideanSpace ℝ (Fin 3),
      0 < V.ν x fun i => EuclideanSpace.single i 1 := fun x => by
    have h := V.pos x
    rw [ho x] at h
    simpa using h
  rw [OrientedVolume.integral, OrientedVolumeN.integral, VolumeSanity.μ_eq_withDensity 3 V]
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal |V.ν y fun i => EuclideanSpace.single i 1| :=
    (ENNReal.continuous_ofReal.comp (continuous_abs.comp
      (VolumeSanity.continuous_density 3 V))).measurable
  refine (integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  show (ENNReal.ofReal |V.ν x fun i => EuclideanSpace.single i 1|).toReal •
    ((V.ν x fun i => EuclideanSpace.single i 1)⁻¹ • _) = _
  rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (hpos x), smul_smul,
    mul_inv_cancel₀ (hpos x).ne', one_smul]

/-- Twice the Euclidean volume form with twice Lebesgue measure is an oriented volume of `ℝ³`. -/
theorem exists_volume_two :
    ∃ V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) (VolumeSanity.euclideanOrientation 3),
      (∀ x, V.ν x (fun i => EuclideanSpace.single i 1) = 2) ∧
        V.μ = (2 : ENNReal) • (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hc : ∀ x y : EuclideanSpace ℝ (Fin 3), ((2 : ℝ) • VolumeSanity.volForm 3) (fun i ↦
      tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y)
        (EuclideanSpace.single i 1)) = 2 := fun x y => by
    rw [ContinuousAlternatingMap.smul_apply, VolumeSanity.coeff_eq_one, smul_eq_mul, mul_one]
  refine ⟨⟨(2 : ENNReal) • volume, fun _ => (2 : ℝ) • VolumeSanity.volForm 3, fun x => ?_,
    fun x => ?_, fun x => continuousOn_const.congr fun y _ => hc x y⟩,
    fun _ => VolumeSanity.smul_volForm_std 2, rfl⟩
  · have h : (0 : ℝ) < (((1 : ℤˣ) : ℤ) : ℝ) *
        ((2 : ℝ) • VolumeSanity.volForm 3) (fun i ↦ EuclideanSpace.single i (1 : ℝ)) := by
      rw [VolumeSanity.smul_volForm_std]; norm_num
    exact h
  · refine (VolumeSanity.map_extChartAt_euclidean 3 _ x).trans ?_
    refine Eq.trans ?_ (congrArg (Measure.withDensity
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (extChartAt (𝓡 3) x).target))
      (funext fun y => congrArg (fun r : ℝ => ENNReal.ofReal |r|) (hc x y))).symm
    rw [withDensity_const, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
      Measure.restrict_univ]
    norm_num

/-- The reversed orientation of `ℝ³`: every chart has sign `-1`. -/
def reversedOrientation : HQFT.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  sign _ := -1
  eventually_coherent x := Filter.Eventually.of_forall fun y ↦ by
    rw [VolumeSanity.tangentCoordChange_euclidean]
    simp

/-- Minus the Euclidean volume form with Lebesgue measure is an oriented volume of `ℝ³` with the
reversed orientation. -/
theorem exists_volume_reversed :
    ∃ V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) reversedOrientation,
      (∀ x, V.ν x (fun i => EuclideanSpace.single i 1) = -1) ∧
        V.μ = (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hc : ∀ x y : EuclideanSpace ℝ (Fin 3), ((-1 : ℝ) • VolumeSanity.volForm 3) (fun i ↦
      tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm y) ((extChartAt (𝓡 3) x).symm y)
        (EuclideanSpace.single i 1)) = -1 := fun x y => by
    rw [ContinuousAlternatingMap.smul_apply, VolumeSanity.coeff_eq_one, smul_eq_mul, mul_one]
  refine ⟨⟨volume, fun _ => (-1 : ℝ) • VolumeSanity.volForm 3, fun x => ?_, fun x => ?_,
    fun x => continuousOn_const.congr fun y _ => hc x y⟩, fun _ => VolumeSanity.smul_volForm_std (-1), rfl⟩
  · have h : (0 : ℝ) < (((-1 : ℤˣ) : ℤ) : ℝ) *
        ((-1 : ℝ) • VolumeSanity.volForm 3) (fun i ↦ EuclideanSpace.single i (1 : ℝ)) := by
      rw [VolumeSanity.smul_volForm_std]; norm_num
    exact h
  · refine (VolumeSanity.map_extChartAt_euclidean 3 _ x).trans ?_
    refine Eq.trans ?_ (congrArg (Measure.withDensity
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (extChartAt (𝓡 3) x).target))
      (funext fun y => congrArg (fun r : ℝ => ENNReal.ofReal |r|) (hc x y))).symm
    rw [withDensity_const, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
      Measure.restrict_univ]
    norm_num

/-- Every oriented volume of `ℝ³` with the reversed orientation gives the opposite integral. -/
theorem integral_eq_neg_of_reversed
    (o : HQFT.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (ho : ∀ x, o.sign x = -1)
    (V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) o)
    (f : ∀ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x →
      TangentSpace (𝓡 3) x → ℂ) :
    V.integral f = -∫ x, f x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) := by
  have hneg : ∀ x : EuclideanSpace ℝ (Fin 3),
      (V.ν x fun i => EuclideanSpace.single i 1) < 0 := fun x => by
    have h := V.pos x
    rw [ho x] at h
    simpa using h
  rw [OrientedVolume.integral, OrientedVolumeN.integral, VolumeSanity.μ_eq_withDensity 3 V,
    ← integral_neg]
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal |V.ν y fun i => EuclideanSpace.single i 1| :=
    (ENNReal.continuous_ofReal.comp (continuous_abs.comp
      (VolumeSanity.continuous_density 3 V))).measurable
  refine (integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  show (ENNReal.ofReal |V.ν x fun i => EuclideanSpace.single i 1|).toReal •
    ((V.ν x fun i => EuclideanSpace.single i 1)⁻¹ • _) = _
  rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_neg (hneg x), smul_smul,
    neg_mul, mul_inv_cancel₀ (hneg x).ne, neg_one_smul]

/-- The exterior derivative of `x⁰ dx¹` is `dx⁰ ∧ dx¹`: its value on `(∂₀, ∂₁)` is `1`. -/
theorem dForm_xdy :
    dForm (ι := Unit) (M := EuclideanSpace ℝ (Fin 3))
      (fun y => ContinuousLinearMap.pi fun _ => y 0 • EuclideanSpace.proj 1) 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) () = 1 := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Unit → ℝ) :=
    ContinuousLinearMap.pi fun _ => EuclideanSpace.proj 1
  let b : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (Unit → ℝ) :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (Unit → ℝ) (0 : Fin 1) L
  have hd : ∀ y : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) (𝓡 3)
      (extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))).symm y :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = ContinuousLinearMap.id ℝ _ := by
    intro y
    rw [extChartAt_model_space_eq_id]
    exact mfderiv_id
  let β : ∀ y : EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3) →L[ℝ] (Unit → ℝ) :=
    fun y => ContinuousLinearMap.pi fun _ => y 0 • EuclideanSpace.proj 1
  have key : (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3))
      (Unit → ℝ) (0 : Fin 1) (β ((extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))).symm y) ∘L
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))).symm y :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))) = fun y => y 0 • b := by
    funext y
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (Unit → ℝ) (0 : Fin 1)
        (β ((extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))).symm y) ∘L T)) (hd y)).trans ?_
    refine (congrArg (fun p => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3))
      (Unit → ℝ) (0 : Fin 1) (β p)) (VolumeSanity.symm_extChartAt_euclidean 3 0 y)).trans ?_
    ext v u
    simp [β, b, L]
  have hD : ∀ p : EuclideanSpace ℝ (Fin 3), HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y 0 • b)
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight b) p := fun p =>
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.smul_const b
  refine (congrArg (fun F : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (Unit → ℝ) =>
    extDeriv F (extChartAt (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3)) 0)
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] ()) key).trans ?_
  rw [extDeriv_apply (hD _).differentiableAt]
  have hw : ∀ (c : Unit → ℝ) (p : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 0 • c) p =
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight c :=
    fun c p =>
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.smul_const
        c).fderiv
  simp only [ContinuousAlternatingMap.smul_apply, hw]
  simp [b, L, Fin.removeNth]

/-- The oriented volume of `ℝ³` given by Lebesgue measure. -/
def euclideanVolume3 : OrientedVolume (EuclideanSpace ℝ (Fin 3)) (VolumeSanity.euclideanOrientation 3) :=
  VolumeSanity.euclideanVolume 3

/-- The volume of `ℝ³` is positive on the standard frame, and its measure is Lebesgue measure. -/
theorem euclideanVolume3_spec : euclideanVolume3.μ = volume ∧
    ∀ x, euclideanVolume3.ν x (fun i => EuclideanSpace.single i 1) = 1 :=
  ⟨rfl, VolumeSanity.euclideanVolume_ν_std 3⟩

/-- The integral reads a form on the standard frame in its order: the third component of the
third frame vector, cut off by the unit ball, integrates to the volume of the ball. -/
theorem integral_indicator_ball :
    OrientedVolume.integral (VolumeSanity.euclideanVolume 3)
      (fun x _ _ z => (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
        (fun _ => ((EuclideanSpace.proj (2 : Fin 3) (show EuclideanSpace ℝ (Fin 3) from z) : ℝ) : ℂ)) x) =
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.closedBall 0 1) : ℂ) := by
  rw [OrientedVolume.integral, VolumeSanity.integral_euclideanVolume]
  simp [integral_indicator measurableSet_closedBall]

/-- Some oriented volume of `ℝ³` gives the third component of the third frame vector, cut off by
the unit ball, an integral that is not `0`. -/
theorem exists_integral_ne_zero :
    ∃ (o : HQFT.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (V : OrientedVolume (EuclideanSpace ℝ (Fin 3)) o), OrientedVolume.integral V
        (fun x _ _ z => (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
          (fun _ => ((EuclideanSpace.proj (2 : Fin 3) (show EuclideanSpace ℝ (Fin 3) from z) : ℝ) : ℂ)) x) ≠ 0 := by
  refine ⟨_, VolumeSanity.euclideanVolume 3, ?_⟩
  rw [integral_indicator_ball, Complex.ofReal_ne_zero]
  exact (ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne).ne'

end ChernSimons.Sanity.Form

end

/-!
## The trace data
-/

noncomputable section

namespace ChernSimons.Sanity.Trace

open Complex

attribute [local instance] LieRing.ofAssociativeRing

variable {𝔤 ι : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- A compact example: on the abelian algebra `ℝ = u(1)` the trace of `x ↦ i x` has every sign
`-1`. -/
theorem exists_gaugeTrace_compact :
    ∃ tr : GaugeTrace ℝ Unit, ∀ a, tr.form (tr.basis a) (tr.basis a) = -1 := by
  let ρ : ℝ →ₗ⁅ℝ⁆ Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun x ↦ (I * x) • 1
      map_add' := fun x y ↦ by rw [ofReal_add, mul_add, add_smul]
      map_smul' := fun r x ↦ by ext; simp [real_smul]; ring
      map_lie' := fun {x y} ↦ by ext; simp [Ring.lie_def]; ring }
  refine ⟨⟨-LinearMap.mul ℝ ℝ, Module.Basis.singleton Unit ℝ, ⟨1, ρ, ?_, fun x y ↦ ?_⟩,
    ⟨fun _ ↦ Or.inr (by simp), fun a b h ↦ absurd (Subsingleton.elim a b) h⟩⟩,
    fun _ ↦ by simp⟩
  · refine linearIndependent_unique_iff.2 fun h ↦ ?_
    have := congrFun (congrFun h 0) 0
    simp [ρ] at this
  · simp [ρ]
    linear_combination (-(x : ℂ) * y) * I_mul_I

/-- A split example: the trace of `gl(2, ℝ)` has both signs. -/
theorem exists_gaugeTrace_both_signs :
    ∃ (a b : Fin 2 × Fin 2) (tr : GaugeTrace Form.Gl2 (Fin 2 × Fin 2)),
      tr.form (tr.basis a) (tr.basis a) = 1 ∧ tr.form (tr.basis b) (tr.basis b) = -1 := by
  refine ⟨(0, 0), (1, 0), Form.traceData, ?_, ?_⟩ <;>
    simp [Form.traceData, Form.glTwoGenerators_apply, Matrix.trace_fin_two]
  field_simp
  norm_num

/-- The trace is non-degenerate: only `0` pairs to zero with everything. -/
theorem eq_zero_of_forall_form_eq_zero (tr : GaugeTrace 𝔤 ι) (X : 𝔤)
    (h : ∀ Y, tr.form X Y = 0) : X = 0 :=
  tr.nondegenerate.1 X h

/-- The zero form is the trace of no non-zero algebra. -/
theorem form_ne_zero [Nonempty ι] (tr : GaugeTrace 𝔤 ι) : tr.form ≠ 0 := fun h ↦ by
  obtain ⟨a⟩ := ‹Nonempty ι›
  rcases tr.isOrthonormal.1 a with h' | h' <;> simp [h] at h'

/-- The trace is symmetric and invariant. -/
theorem form_comm_and_lie (tr : GaugeTrace 𝔤 ι) (X Y Z : 𝔤) :
    tr.form X Y = tr.form Y X ∧ tr.form ⁅X, Y⁆ Z = -tr.form Y ⁅X, Z⁆ :=
  ⟨tr.isSymm.eq X Y, tr.lieInvariant X Y Z⟩

/-- A non-example: an algebra spanned by `x`, `y` with `⁅x, y⁆ = y ≠ 0` has no trace data, as
every invariant symmetric form vanishes on `y`. -/
theorem isEmpty_gaugeTrace_of_affine (x y : 𝔤) (hxy : ⁅x, y⁆ = y) (hy : y ≠ 0)
    (hspan : ∀ z : 𝔤, ∃ r t : ℝ, z = r • x + t • y) : IsEmpty (GaugeTrace 𝔤 ι) := by
  refine ⟨fun tr ↦ hy (eq_zero_of_forall_form_eq_zero tr y fun z ↦ ?_)⟩
  obtain ⟨r, t, rfl⟩ := hspan z
  have h1 : tr.form y x = 0 := by
    have := tr.lieInvariant x y x
    rw [hxy, lie_self, map_zero, neg_zero] at this
    exact this
  have h2 : tr.form y y = 0 := by
    have := tr.lieInvariant x y y
    rw [hxy] at this
    linarith
  simp [h1, h2]

/-- Twice the product on `ℝ` has no generator orthonormal up to sign at `1`. -/
theorem not_isOrthonormal_two_mul :
    ¬ GaugeTrace.IsOrthonormal ((2 : ℝ) • LinearMap.mul ℝ ℝ) (Module.Basis.singleton Unit ℝ) := by
  intro h
  rcases h.1 () with h' | h' <;> simp at h' <;> norm_num at h'

/-- Orthonormality needs distinct generators orthogonal: the form `(u, v) ↦ (Σ u)(Σ v)` on `ℝ²`
takes the value `1` on each standard vector with itself, and also on the two of them. -/
theorem not_isOrthonormal_sum_mul :
    ¬ GaugeTrace.IsOrthonormal
      ((LinearMap.mul ℝ ℝ).compl₁₂ (∑ i : Fin 2, LinearMap.proj i)
        (∑ i : Fin 2, LinearMap.proj i)) (Pi.basisFun ℝ (Fin 2)) := by
  intro h
  have h01 := h.2 (show (0 : Fin 2) ≠ 1 by decide)
  simp [Fin.sum_univ_two] at h01

/-- The standard basis of `ℝ²` is orthonormal up to sign for `u₀v₀ - u₁v₁`. -/
theorem isOrthonormal_lorentz :
    GaugeTrace.IsOrthonormal
      ((LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj (0 : Fin 2)) (LinearMap.proj 0) -
        (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj (1 : Fin 2)) (LinearMap.proj 1))
      (Pi.basisFun ℝ (Fin 2)) := by
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · fin_cases a <;> simp
  · fin_cases a <;> fin_cases b <;> simp at hab ⊢

end ChernSimons.Sanity.Trace

end

/-!
## The path-ordered exponential
-/

noncomputable section

namespace ChernSimons.Sanity.Transport

open Set Complex
open scoped Manifold ContDiff NNReal

attribute [local instance] LieRing.ofAssociativeRing

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R] [FiniteDimensional ℂ R]

/-- For a smooth connection the transport equation of the Wilson loop has exactly one solution, so
the path-ordered exponential is no arbitrary choice. -/
theorem existsUnique_transport (tr : GaugeTrace 𝔤 ι) (A : GaugeField ι M) (hA : A.IsSmooth)
    (γ : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) :
    ∃! U : ℝ → R →L[ℂ] R, U 0 = 1 ∧ ∀ t, HasDerivAt U (U t * ∑ a,
      A.coeff (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) a • ρ (tr.basis a)) t :=
  PathOrdered.existsUnique_transport tr.basis γ ρ hA

/-- Hence any solution of the transport equation computes the Wilson loop. -/
theorem wilsonLine_eq_trace (tr : GaugeTrace 𝔤 ι) (A : GaugeField ι M) (hA : A.IsSmooth)
    (γ : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) (U : ℝ → R →L[ℂ] R) (h0 : U 0 = 1)
    (hU : ∀ t, HasDerivAt U (U t * ∑ a,
      A.coeff (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) a • ρ (tr.basis a)) t) :
    wilsonLine tr.basis A γ ρ = LinearMap.trace ℂ R (U 1) :=
  PathOrdered.wilsonLine_eq_trace tr.basis γ ρ hA h0 hU

/-- The field `x⁰ dx¹` along the unit circle, in the representation `x ↦ x` of `ℝ` on `ℂ`, has
Wilson loop `exp π`: the exponent is `∮ x⁰ dx¹`, the area of the disc, with a plus sign. -/
theorem wilsonLine_xdy (tr : GaugeTrace ℝ Unit) (htr : tr.basis () = 1)
    (γ : SmoothLoop (EuclideanSpace ℝ (Fin 3)))
    (hγ : ∀ t, γ.toFun t = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0])
    (ρ : ℝ →ₗ⁅ℝ⁆ (ℂ →L[ℂ] ℂ)) (hρ : ρ 1 = 1) :
    wilsonLine tr.basis ⟨fun y => ContinuousLinearMap.pi fun _ => y 0 • EuclideanSpace.proj 1, 0⟩ γ ρ =
      Complex.exp Real.pi := by
  let F : ℝ → ℂ := fun t => ((Real.pi * t + Real.sin (4 * Real.pi * t) / 4 : ℝ) : ℂ)
  let c : ℝ → ℝ := fun t =>
    Real.cos (2 * Real.pi * t) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))
  have hF : ∀ t, HasDerivAt F (c t : ℂ) t := fun t => by
    have h := ((hasDerivAt_id' t).const_mul Real.pi).add
      ((((hasDerivAt_id' t).const_mul (4 * Real.pi)).sin).div_const 4)
    refine (h.congr_deriv ?_).ofReal_comp
    have h2 := Real.cos_two_mul (2 * Real.pi * t)
    rw [show 2 * (2 * Real.pi * t) = 4 * Real.pi * t by ring] at h2
    simp only [c]
    linear_combination Real.pi * h2
  have hv : ∀ t, (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) 1 =
      Real.cos (2 * Real.pi * t) * (2 * Real.pi) := fun t => by
    rw [mfderiv_eq_fderiv]
    have hd : DifferentiableAt ℝ γ.toFun t :=
      ((contMDiff_iff_contDiff.1 γ.contMDiff).differentiable (by simp)).differentiableAt
    have h := ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
      t hd.hasFDerivAt).hasDerivAt
    refine h.unique ?_
    have h' : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin
    exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [hγ])
  let U : ℝ → ℂ →L[ℂ] ℂ := fun t => Complex.exp (F t) • (1 : ℂ →L[ℂ] ℂ)
  have hA : GaugeField.IsSmooth (ι := Unit) (M := EuclideanSpace ℝ (Fin 3))
      ⟨fun y => ContinuousLinearMap.pi fun _ => y 0 • EuclideanSpace.proj 1, 0⟩ := by
    have hs := contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 3)) (𝓡 3) (n := ∞)
    have hπ : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
        fun v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => v.1 :=
      Bundle.contMDiff_proj (TangentSpace (𝓡 3))
    refine ⟨?_, contMDiff_const⟩
    exact (((EuclideanSpace.proj 0).contMDiff.comp hπ).smul
      ((ContinuousLinearMap.pi fun _ : Unit => EuclideanSpace.proj (1 : Fin 3)).contMDiff.comp hs))
  rw [wilsonLine_eq_trace tr _ hA γ ρ U (by simp [U, F]) fun t => ?_]
  · have h1 : F 1 = (Real.pi : ℂ) := by
      simp only [F, mul_one, show Real.sin (4 * Real.pi) = 0 by simpa using Real.sin_nat_mul_pi 4,
        zero_div, add_zero]
    simp [U, h1]
  · refine (((hF t).cexp).smul_const (1 : ℂ →L[ℂ] ℂ)).congr_deriv ?_
    simp only [Fintype.sum_unique, htr, hρ, U]
    have hc : (GaugeField.coeff (M := EuclideanSpace ℝ (Fin 3))
        ⟨fun y => ContinuousLinearMap.pi fun _ : Unit => y 0 • EuclideanSpace.proj 1, 0⟩ (γ.toFun t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) ()) = (c t : ℂ) := by
      show ((γ.toFun t 0 * (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) 1 : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ) = _
      rw [hv, hγ]
      simp [c]
    rw [hc]
    ext
    simp [mul_comm]

/-- The Wilson loop does not depend on the parameter of the loop, nor on its base point: `φ` is any
differentiable change of the parameter that runs once around. -/
theorem wilsonLine_comp (T : Module.Basis ι ℝ 𝔤) (A : GaugeField ι M) (hA : A.IsSmooth)
    (γ γ' : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (h1 : φ 1 = φ 0 + 1) (h : ∀ t, γ'.toFun t = γ.toFun (φ t)) :
    wilsonLine T A γ' ρ = wilsonLine T A γ ρ :=
  PathOrdered.wilsonLine_comp T γ ρ hA hφ h1 h

/-- The Wilson loop does not change under a gauge transformation `A' = g⁻¹ A g + g⁻¹ dg`, written in
the representation `ρ`. -/
theorem wilsonLine_gauge (T : Module.Basis ι ℝ 𝔤) (A A' : GaugeField ι M) (hA : A.IsSmooth)
    (hA' : A'.IsSmooth) (γ : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (R →L[ℂ] R)) (g : M → (R →L[ℂ] R)ˣ)
    (hg : MDifferentiable (𝓡 3) 𝓘(ℝ, R →L[ℂ] R) fun x => (g x : R →L[ℂ] R))
    (h : ∀ x (u : TangentSpace (𝓡 3) x), ∑ a, A'.coeff x u a • ρ (T a) =
      ↑(g x)⁻¹ * ((∑ a, A.coeff x u a • ρ (T a)) * g x + NormedSpace.fromTangentSpace _
        (mfderiv (𝓡 3) 𝓘(ℝ, R →L[ℂ] R) (fun x => (g x : R →L[ℂ] R)) x u))) :
    wilsonLine T A' γ ρ = wilsonLine T A γ ρ :=
  PathOrdered.wilsonLine_gauge T γ ρ hA hA' g hg h

/-- In a one-dimensional representation the Wilson loop is `exp ∮ A`. -/
theorem wilsonLine_abelian (T : Module.Basis ι ℝ 𝔤) (A : GaugeField ι M) (hA : A.IsSmooth)
    (γ : SmoothLoop M) (ρ : 𝔤 →ₗ⁅ℝ⁆ (ℂ →L[ℂ] ℂ)) :
    wilsonLine T A γ ρ = Complex.exp (∫ t in (0 : ℝ)..1, ∑ a,
      A.coeff (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) a * ρ (T a) 1) :=
  (PathOrdered.wilsonLine_abelian T γ hA ρ).trans
    (by simp [PathOrdered.formIn, PathOrdered.velocity])

/-- The representation of `gl(2, ℝ)` on `ℂ²` by multiplication with matrices. -/
def standardRep : Matrix (Fin 2) (Fin 2) ℝ →ₗ⁅ℝ⁆ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) where
  toFun X := LinearMap.toContinuousLinearMap (X.map ofRealHom).mulVecLin
  map_add' X Y := by
    ext v i
    simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' r X := by
    ext v i
    simp [Matrix.mulVec, dotProduct, mul_assoc]
  map_lie' {X Y} := by
    ext v i
    simp [Ring.lie_def, Matrix.map_sub, Matrix.map_mul]

theorem standardRep_mul (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    standardRep (X * Y) = standardRep X * standardRep Y := by
  ext v i
  simp [standardRep, Matrix.map_mul]

/-- The trace of a matrix in the standard representation. -/
theorem trace_standardRep (X : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (standardRep X) = X.trace := by
  show LinearMap.trace ℂ (Fin 2 → ℂ) (X.map ofRealHom).mulVecLin = _
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]
  simp [Matrix.trace]

/-- A path of matrices in the standard representation has the derivative of its entries. -/
theorem hasDerivAt_standardRep {U : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {U' : Matrix (Fin 2) (Fin 2) ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivAt (fun t => U t i j) (U' i j) t) :
    HasDerivAt (fun t => standardRep (U t)) (standardRep U') t := by
  have e : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
      standardRep X = ∑ i, ∑ j, (X i j : ℂ) • standardRep (Matrix.single i j 1) := fun X => by
    ext v k
    fin_cases k <;> simp [standardRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single]
  rw [show (fun t => standardRep (U t)) = fun t => ∑ i, ∑ j,
    (U t i j : ℂ) • standardRep (Matrix.single i j 1) from funext fun t => e _, e U']
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (h i j).ofReal_comp.smul_const (standardRep (Matrix.single i j 1))

/-- The matrix `B + 2 R⁻¹ diag (1, -1) R` at the point `y = (cos θ, sin θ, 0)` of the unit circle,
where `R` is the rotation by `θ` and `B` its generator. -/
def turningMatrix (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * (y 0 ^ 2 - y 1 ^ 2), -1 - 4 * y 0 * y 1; 1 - 4 * y 0 * y 1, -2 * (y 0 ^ 2 - y 1 ^ 2)]

/-- The connection `(x⁰ dx¹ - x¹ dx⁰) turningMatrix` on `ℝ³`, in generators `T` of `gl(2, ℝ)`. -/
def turningField {ι : Type*} [Fintype ι] (T : Module.Basis ι ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
    GaugeField ι (EuclideanSpace ℝ (Fin 3)) where
  re y := (y 0 • EuclideanSpace.proj 1 - y 1 • EuclideanSpace.proj 0 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (T.equivFun (turningMatrix y))
  im _ := 0

theorem isSmooth_turningField {ι : Type*} [Fintype ι]
    (T : Module.Basis ι ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : (turningField T).IsSmooth := by
  refine ⟨?_, contMDiff_const⟩
  have hs := contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 3)) (𝓡 3) (n := ∞)
  have hπ : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      fun v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => v.1 :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 3))
  have e : ∀ y : EuclideanSpace ℝ (Fin 3), T.equivFun (turningMatrix y) =
      (2 * (y 0 ^ 2 - y 1 ^ 2)) • T.equivFun !![1, 0; 0, -1] +
        (-4 * y 0 * y 1) • T.equivFun !![0, 1; 1, 0] + T.equivFun !![0, -1; 1, 0] := fun y => by
    have h : turningMatrix y = (2 * (y 0 ^ 2 - y 1 ^ 2)) • (!![1, 0; 0, -1] : Matrix _ _ ℝ) +
        (-4 * y 0 * y 1) • !![0, 1; 1, 0] + !![0, -1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [turningMatrix] <;> ring
    rw [h, map_add, map_add, map_smul, map_smul]
  have hF : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (q.1 0 * q.2 1 - q.1 1 * q.2 0) • T.equivFun (turningMatrix q.1) := by
    simp only [e]
    fun_prop
  exact hF.contMDiff.comp (hπ.prodMk_space hs)

/-- The velocity of the unit circle. -/
theorem velocity_circle {γ : SmoothLoop (EuclideanSpace ℝ (Fin 3))}
    (hγ : ∀ t, γ.toFun t = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) (t : ℝ) :
    PathOrdered.velocity γ t = !₂[-(2 * Real.pi * Real.sin (2 * Real.pi * t)),
      2 * Real.pi * Real.cos (2 * Real.pi * t), 0] := by
  have hd : DifferentiableAt ℝ γ.toFun t :=
    ((contMDiff_iff_contDiff.1 γ.contMDiff).differentiable (by simp)).differentiableAt
  have h := (hasDerivAt_id' t).const_mul (2 * Real.pi)
  refine PiLp.ext fun i => ?_
  show (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ.toFun t (1 : ℝ)) i = _
  rw [mfderiv_eq_fderiv]
  refine (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
    t hd.hasFDerivAt).hasDerivAt).unique ?_
  have e : (fun t => EuclideanSpace.proj (𝕜 := ℝ) i (γ.toFun t)) = fun t =>
      ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0] i := funext fun s => by simp [hγ]
  show HasDerivAt (fun t => EuclideanSpace.proj (𝕜 := ℝ) i (γ.toFun t)) _ t
  rw [e]
  fin_cases i
  · exact h.cos.congr_deriv (by simp; ring)
  · exact h.sin.congr_deriv (by simp; ring)
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)

/-- **The order of the path-ordered exponential**: the connection `turningField` has the transport
`diag (e^{4πt}, e^{-4πt}) R(2πt)` along the unit circle, and so the Wilson loop `2 cosh 4π`. With the
factors in the opposite order it would be `2`. -/
theorem wilsonLine_turningField {ι : Type*} [Fintype ι]
    (T : Module.Basis ι ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (γ : SmoothLoop (EuclideanSpace ℝ (Fin 3)))
    (hγ : ∀ t, γ.toFun t = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0]) :
    wilsonLine T (turningField T) γ standardRep = 2 * Real.cosh (4 * Real.pi) := by
  let U : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    !![Real.exp (4 * Real.pi * t) * Real.cos (2 * Real.pi * t),
        -(Real.exp (4 * Real.pi * t) * Real.sin (2 * Real.pi * t));
      Real.exp (-(4 * Real.pi * t)) * Real.sin (2 * Real.pi * t),
        Real.exp (-(4 * Real.pi * t)) * Real.cos (2 * Real.pi * t)]
  have hform : ∀ t, PathOrdered.formIn T standardRep (turningField T) (γ.toFun t)
      (PathOrdered.velocity γ t) =
      standardRep ((2 * Real.pi) • turningMatrix (γ.toFun t)) := fun t => by
    have h : (turningField T).re (γ.toFun t) (PathOrdered.velocity γ t) =
        T.equivFun ((2 * Real.pi) • turningMatrix (γ.toFun t)) := by
      rw [velocity_circle hγ, map_smul]
      refine congrArg (fun c : ℝ => c • T.equivFun (turningMatrix (γ.toFun t))) ?_
      simp [hγ]
      linear_combination 2 * Real.pi * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    refine (PathOrdered.formIn_of_real T standardRep (turningField T).re _ _).trans
      (congrArg standardRep ?_)
    rw [h, T.sum_equivFun]
  rw [PathOrdered.wilsonLine_eq_trace T γ standardRep (isSmooth_turningField T)
    (U := fun t => standardRep (U t)) ?_ fun t => ?_, trace_standardRep]
  · simp [U, Matrix.trace_fin_two, Complex.cosh, mul_div_cancel₀]
  · have h : U 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U]
    show standardRep (U 0) = 1
    rw [h]
    ext v i
    simp [standardRep]
  · rw [hform, ← standardRep_mul]
    have h1 := (hasDerivAt_id' t).const_mul (2 * Real.pi)
    have h2 := (hasDerivAt_id' t).const_mul (4 * Real.pi)
    have hc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    refine hasDerivAt_standardRep fun i j => ?_
    fin_cases i <;> fin_cases j
    · refine (h2.exp.mul h1.cos).congr_deriv ?_
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, turningMatrix, hγ]
      linear_combination -(4 * Real.pi * Real.exp (4 * Real.pi * t) * Real.cos (2 * Real.pi * t)) * hc
    · refine (h2.exp.mul h1.sin).neg.congr_deriv ?_
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, turningMatrix, hγ]
      linear_combination 4 * Real.pi * Real.exp (4 * Real.pi * t) * Real.sin (2 * Real.pi * t) * hc
    · refine (h2.neg.exp.mul h1.sin).congr_deriv ?_
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, turningMatrix, hγ]
      linear_combination 4 * Real.pi * Real.exp (-(4 * Real.pi * t)) * Real.sin (2 * Real.pi * t) * hc
    · refine (h2.neg.exp.mul h1.cos).congr_deriv ?_
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, turningMatrix, hγ]
      linear_combination 4 * Real.pi * Real.exp (-(4 * Real.pi * t)) * Real.cos (2 * Real.pi * t) * hc

end ChernSimons.Sanity.Transport

end

noncomputable section

namespace ChernSimons.Sanity.Action

open Complex
open scoped Manifold ContDiff Real

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}
  (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)

/-- For a connection of the real form the two couplings add up: the action is `k/4π` times the
integral of the three-form, whatever `s`. -/
theorem chernSimonsAction_of_im_eq_zero (k s : ℂ)
    (w : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) :
    chernSimonsAction tr V k s ⟨w, 0⟩ = k / (4 * π) * V.integral (csForm tr ⟨w, 0⟩) := by
  rw [chernSimonsAction, show (⟨w, -0⟩ : GaugeField ι M) = ⟨w, 0⟩ by rw [neg_zero]]
  ring

/-- Reversing `s` exchanges the connection with its conjugate. -/
theorem chernSimonsAction_neg (k s : ℂ) (A : GaugeField ι M) :
    chernSimonsAction tr V k (-s) A = chernSimonsAction tr V k s ⟨A.re, -A.im⟩ := by
  rw [chernSimonsAction, chernSimonsAction,
    show (⟨A.re, - -A.im⟩ : GaugeField ι M) = A by rw [neg_neg]]
  ring

end ChernSimons.Sanity.Action

end

/-!
## Independence of the volume, the term `A ∧ dA`, and `su(2)`
-/

noncomputable section

namespace ChernSimons.Sanity.Value

open Complex MeasureTheory
open scoped Manifold ContDiff Real

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}

/-- On every oriented three-manifold that is Lindelöf (compact, or second countable), with its
Borel sets, two oriented volumes give every three-form the same integral. -/
theorem integral_eq_of_volumes [BorelSpace M] [LindelofSpace M] (V V' : OrientedVolume M o)
    (f : ∀ x : M, TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → ℂ) :
    V.integral f = V'.integral f :=
  VolumeIndep.integral_eq V' V fun x v => f x (v 0) (v 1) (v 2)

/-- So the action does not depend on the oriented volume with which `∫_M` is computed. -/
theorem chernSimonsAction_eq_of_volumes [BorelSpace M] [LindelofSpace M] (tr : GaugeTrace 𝔤 ι)
    (V V' : OrientedVolume M o) (k s : ℂ) (A : GaugeField ι M) :
    chernSimonsAction tr V k s A = chernSimonsAction tr V' k s A := by
  rw [chernSimonsAction, chernSimonsAction, integral_eq_of_volumes V V',
    integral_eq_of_volumes V V' (csForm tr ⟨A.re, -A.im⟩)]

omit [MeasurableSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The exterior derivative is linear in a constant factor: `d(-β) = -dβ`. -/
theorem dForm_neg (β : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : M)
    (v z : TangentSpace (𝓡 3) x) : dForm (-β) x v z = -dForm β x v z := by
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (ι → ℝ) :=
    fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ)
      (0 : Fin 1) (β ((extChartAt (𝓡 3) x).symm y) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)
  have h : extDeriv (-φ) (extChartAt (𝓡 3) x x) = -extDeriv φ (extChartAt (𝓡 3) x x) := by
    rw [extDeriv, extDeriv, fderiv_neg]
    exact ContinuousAlternatingMap.ext fun w => by
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact congrArg (fun F => F ![v, z]) h

omit [MeasurableSpace M] in
/-- The three-form of the conjugate field is the complex conjugate: the trace of the real form is
real. -/
theorem csForm_conj (tr : GaugeTrace 𝔤 ι) (A : GaugeField ι M) (x : M)
    (u v z : TangentSpace (𝓡 3) x) :
    csForm tr ⟨A.re, -A.im⟩ x u v z = starRingEnd ℂ (csForm tr A x u v z) := by
  simp only [csForm, map_add, map_mul, map_sum, map_sub, map_ofNat, conj_I, conj_ofReal,
    coeff_conj, dForm_neg, Pi.neg_apply, ofReal_neg, neg_mul, mul_neg]

/-- The action in terms of `A = w + i e`: for real `k` and `σ`, that is imaginary `s = -iσ`, it is
`k/4π ∫ Re + iσ/4π ∫ Im` of the Chern–Simons form, the level part and the gravity part of
Gukov's Eq. (1.5). -/
theorem chernSimonsAction_re_im (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o) (k σ : ℝ)
    (A : GaugeField ι M) :
    chernSimonsAction tr V k (-I * σ) A =
      k / (4 * π) * (V.integral (csForm tr A)).re +
        I * σ / (4 * π) * (V.integral (csForm tr A)).im := by
  have hc : csForm tr ⟨A.re, -A.im⟩ = fun x u v z => starRingEnd ℂ (csForm tr A x u v z) :=
    funext fun x => funext fun u => funext fun v => funext fun z => csForm_conj tr A x u v z
  have h : V.integral (csForm tr ⟨A.re, -A.im⟩) = starRingEnd ℂ (V.integral (csForm tr A)) := by
    simp only [hc, OrientedVolume.integral, OrientedVolumeN.integral, ← integral_conj,
      Complex.real_smul, map_mul, conj_ofReal]
  rw [chernSimonsAction, h]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  conv_lhs => rw [← re_add_im (V.integral (csForm tr A))]
  simp only [map_add, map_mul, conj_I, conj_ofReal]
  field_simp
  linear_combination (-8 * ((V.integral (csForm tr A)).im : ℂ) * I * σ) * I_mul_I

section Derivative

attribute [local instance] LieRing.ofAssociativeRing

variable {κ : Type} [Fintype κ]

/-- On `ℝ³` the form `y ↦ c + L y` that depends affinely on the point has the exterior derivative
`dβ(v, z) = L v z - L z v`. -/
theorem dForm_affine (c : EuclideanSpace ℝ (Fin 3) →L[ℝ] (κ → ℝ))
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] (κ → ℝ))
    (x v z : EuclideanSpace ℝ (Fin 3)) :
    dForm (M := EuclideanSpace ℝ (Fin 3)) (fun y => c + L y) x v z = L v z - L z v := by
  let J : (EuclideanSpace ℝ (Fin 3) →L[ℝ] (κ → ℝ)) ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (κ → ℝ)) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  let D := J.toContinuousLinearEquiv.toContinuousLinearMap.comp L
  have hd : ∀ y : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = ContinuousLinearMap.id ℝ _ := by
    intro y
    rw [extChartAt_model_space_eq_id]
    exact mfderiv_id
  have key : (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3))
      (κ → ℝ) (0 : Fin 1) ((c + L ((extChartAt (𝓡 3) x).symm y)) ∘L
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))) = fun y => J c + D y := by
    funext y
    refine (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (κ → ℝ) (0 : Fin 1)
        ((c + L ((extChartAt (𝓡 3) x).symm y)) ∘L T)) (hd y)).trans ?_
    refine (congrArg (fun p => ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 3)) (κ → ℝ) (0 : Fin 1) ((c + L p) ∘L ContinuousLinearMap.id ℝ _))
        (VolumeSanity.symm_extChartAt_euclidean 3 x y)).trans ?_
    ext w
    simp [J, D, ContinuousAlternatingMap.ofSubsingletonLIE]
  have hD : ∀ p, HasFDerivAt (fun y => J c + D y) D p := fun p => D.hasFDerivAt.const_add _
  refine (congrArg (fun F : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] (κ → ℝ) =>
    extDeriv F (extChartAt (𝓡 3) x x) ![v, z]) key).trans ?_
  rw [extDeriv_apply (hD _).differentiableAt]
  have hw : ∀ (a : Fin 1 → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun y => (J c + D y) a) p = L.flip (a 0) := fun a p => by
    have e : (fun y => (J c + D y) a) = fun y => c (a 0) + L.flip (a 0) y := by
      funext y
      simp [J, D, ContinuousAlternatingMap.ofSubsingletonLIE]
    rw [e]
    exact ((L.flip (a 0)).hasFDerivAt.const_add _).fderiv
  simp only [hw]
  simp [Fin.sum_univ_two, Fin.removeNth, sub_eq_add_neg]

/-- The case `c = 0` of `dForm_affine`. -/
theorem dForm_linear
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] (κ → ℝ))
    (x v z : EuclideanSpace ℝ (Fin 3)) :
    dForm (M := EuclideanSpace ℝ (Fin 3)) (fun y => L y) x v z = L v z - L z v := by
  simpa using dForm_affine 0 L x v z

/-- The form `x⁰ dx¹` as a linear function of the point. -/
def xdy : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] (Unit → ℝ) :=
  (EuclideanSpace.proj 0).smulRight (ContinuousLinearMap.pi fun _ => EuclideanSpace.proj 1)

/-- The derivative is alternated, not the directional derivative `D_v β(z)` alone:
`d(x⁰ dx¹)(∂₁, ∂₀) = -1` and `d(x¹ dx⁰)(∂₀, ∂₁) = -1`. -/
theorem dForm_xdy_swap :
    dForm (M := EuclideanSpace ℝ (Fin 3)) (fun y => xdy y) 0
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) () = -1 ∧
      dForm (ι := Unit) (M := EuclideanSpace ℝ (Fin 3))
        (fun y => ((EuclideanSpace.proj 1).smulRight
          (ContinuousLinearMap.pi fun _ : Unit => EuclideanSpace.proj 0) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] (Unit → ℝ)) y) 0
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) () = -1 := by
  rw [dForm_linear, dForm_linear]
  simp [xdy]

/-- A trace on the abelian `u(1)` with the sign `-1`. -/
theorem exists_trace_neg : ∃ tr : GaugeTrace ℝ Unit, tr.form (tr.basis ()) (tr.basis ()) = -1 := by
  obtain ⟨tr, h⟩ := Trace.exists_gaugeTrace_compact
  exact ⟨tr, h ()⟩

/-- The term `A ∧ dA`, middle summand included: the abelian field `A = dx¹ + x⁰ dx²` has
`A ∧ dA = dx¹ ∧ dx⁰ ∧ dx² = -1` on the standard frame, so its form is `+1` for a trace of sign
`-1`, and that of the imaginary field `i A` is `-1`. -/
theorem csForm_A_dA (tr : GaugeTrace ℝ Unit) (htr : tr.form (tr.basis ()) (tr.basis ()) = -1) :
    let β : ∀ y : EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3) →L[ℝ] (Unit → ℝ) := fun y =>
      ContinuousLinearMap.pi (fun _ : Unit => EuclideanSpace.proj 1) +
        ((EuclideanSpace.proj 0).smulRight
          (ContinuousLinearMap.pi fun _ : Unit => EuclideanSpace.proj 2) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] (Unit → ℝ)) y
    csForm (M := EuclideanSpace ℝ (Fin 3)) tr ⟨β, 0⟩ 0 (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = 1 ∧
      csForm (M := EuclideanSpace ℝ (Fin 3)) tr ⟨0, β⟩ 0 (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = -1 := by
  intro β
  let c : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Unit → ℝ) :=
    ContinuousLinearMap.pi fun _ => EuclideanSpace.proj 1
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] (Unit → ℝ) :=
    (EuclideanSpace.proj 0).smulRight (ContinuousLinearMap.pi fun _ => EuclideanSpace.proj 2)
  have hd : ∀ v z : EuclideanSpace ℝ (Fin 3),
      dForm β (0 : EuclideanSpace ℝ (Fin 3)) v z = L v z - L z v :=
    fun v z => dForm_affine c L 0 v z
  let A : GaugeField Unit (EuclideanSpace ℝ (Fin 3)) := ⟨β, 0⟩
  let A' : GaugeField Unit (EuclideanSpace ℝ (Fin 3)) := ⟨0, β⟩
  have hA : ∀ v z : EuclideanSpace ℝ (Fin 3), dForm A.re 0 v z = L v z - L z v ∧
      dForm A.im 0 v z = 0 ∧ dForm A'.re 0 v z = 0 ∧ dForm A'.im 0 v z = L v z - L z v :=
    fun v z => ⟨hd v z, Form.dForm_const 0 0 v z, Form.dForm_const 0 0 v z, hd v z⟩
  have hc : ∀ u : EuclideanSpace ℝ (Fin 3),
      A.coeff 0 u () = (u 1 : ℂ) ∧ A'.coeff 0 u () = I * (u 1 : ℂ) := by
    intro u
    have e : β 0 u () = u 1 := by simp [β]
    constructor
    · show ((β 0 u () : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ) = _
      rw [e, ofReal_zero, mul_zero, add_zero]
    · show ((0 : ℝ) : ℂ) + I * ((β 0 u () : ℝ) : ℂ) = _
      rw [e, ofReal_zero, zero_add]
  show csForm tr A 0 _ _ _ = 1 ∧ csForm tr A' 0 _ _ _ = -1
  constructor <;>
    simp only [csForm, Fintype.sum_unique, PUnit.default_eq_unit, hA, hc, htr, lie_self, map_zero,
      LinearMap.zero_apply] <;>
    simp [L]

end Derivative

section SUTwo

attribute [local instance] LieRing.ofAssociativeRing

/-- The real Lie algebra `su(2)` as `ℝ³` with the cross product. -/
def Su2 : Type := Fin 3 → ℝ

instance : AddCommGroup Su2 := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))
instance : Module ℝ Su2 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))
instance : LieRing Su2 := Cross.lieRing
instance : LieAlgebra ℝ Su2 :=
  { (inferInstance : Module ℝ Su2) with
    lie_smul := fun t x y => (crossProduct (R := ℝ) x).map_smul t y }

/-- The skew-Hermitian traceless matrix `-(i/2) Σ u_a σ_a`. -/
def su2Matrix (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨0, -u 2 / 2⟩, ⟨-u 1 / 2, -u 0 / 2⟩; ⟨u 1 / 2, -u 0 / 2⟩, ⟨0, u 2 / 2⟩]

/-- `su2Matrix` is additive. -/
theorem su2Matrix_add (u v : Fin 3 → ℝ) : su2Matrix (u + v) = su2Matrix u + su2Matrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [su2Matrix] <;> ring

/-- `su2Matrix` is real-homogeneous. -/
theorem su2Matrix_smul (r : ℝ) (u : Fin 3 → ℝ) : su2Matrix (r • u) = r • su2Matrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [su2Matrix] <;> ring

/-- `su2Matrix` carries the cross product to the commutator. -/
theorem su2Matrix_cross (u v : Fin 3 → ℝ) :
    su2Matrix (crossProduct u v) = ⁅su2Matrix u, su2Matrix v⁆ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2Matrix, cross_apply, Ring.lie_def] <;> ring

/-- The source's example `G_ℂ = SL(2, ℂ)`, `G = SU(2)`: a trace on `su(2)` in its defining
representation, the generators `-(i/√2) σ_a`, with every sign `-1`; the bracket of two of them is
`√2` times the third. -/
theorem exists_gaugeTrace_su2 :
    ∃ tr : GaugeTrace Su2 (Fin 3), (∀ a, tr.form (tr.basis a) (tr.basis a) = -1) ∧
      tr.form ⁅tr.basis 0, tr.basis 1⁆ (tr.basis 2) = -Real.sqrt 2 := by
  let B₀ : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
    (Pi.basisFun ℝ (Fin 3)).unitsSMul fun _ => Units.mk0 (Real.sqrt 2) (by positivity)
  let B : Module.Basis (Fin 3) ℝ Su2 := B₀
  let ρ : Su2 →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := su2Matrix
      map_add' := su2Matrix_add
      map_smul' := su2Matrix_smul
      map_lie' := fun {u v} => su2Matrix_cross u v }
  let F₀ : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
    LinearMap.mk₂ ℝ (fun u v => -(u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / 2)
      (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
      (by intros; simp; ring)
  let F : LinearMap.BilinForm ℝ Su2 := F₀
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hB : ∀ a, B₀ a = Real.sqrt 2 • Pi.single a 1 := fun a => by
    rw [show B₀ a = _ from Module.Basis.unitsSMul_apply a, Pi.basisFun_apply]
    rfl
  have hF : ∀ u v : Fin 3 → ℝ, F₀ u v = -(u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / 2 :=
    fun _ _ => rfl
  have hε : ∀ a, F₀ (B₀ a) (B₀ a) = -1 := fun a => by
    fin_cases a <;> simp [hF, hB] <;> linear_combination (-1 / 2 : ℝ) * h2
  have htrace : ∀ u v : Fin 3 → ℝ,
      ((F₀ u v : ℝ) : ℂ) = Matrix.trace (su2Matrix u * su2Matrix v) := fun u v => by
    rw [hF]
    apply Complex.ext <;> simp [su2Matrix, Matrix.trace_fin_two] <;> ring
  refine ⟨⟨F, B, ⟨2, ρ, ?_, fun u v => htrace u v⟩, ⟨fun a => Or.inr (hε a), fun a b hab => ?_⟩⟩,
    hε, ?_⟩
  · show LinearIndependent ℂ fun a => su2Matrix (B₀ a)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h00 := congrFun (congrFun hg 0) 0
    have h01 := congrFun (congrFun hg 0) 1
    have h10 := congrFun (congrFun hg 1) 0
    simp [Fin.sum_univ_three, hB, su2Matrix, Matrix.add_apply, Complex.ext_iff] at h00 h01 h10
    have key : ∀ r : ℝ, r * Real.sqrt 2 = 0 → r = 0 := fun r h =>
      (mul_eq_zero.1 h).resolve_right (by positivity)
    intro a
    fin_cases a <;> apply Complex.ext <;> simp <;>
      first
      | linarith [h00.1, h00.2]
      | (apply key; linarith [h01.1, h01.2, h10.1, h10.2])
  · show F₀ (B₀ a) (B₀ b) = 0
    fin_cases a <;> fin_cases b <;> simp [hF, hB] at hab ⊢
  · show F₀ (crossProduct (B₀ 0) (B₀ 1)) (B₀ 2) = _
    rw [hF, hB, hB, hB]
    simp [cross_apply]
    ring

/-- The cubic term for `SL(2, ℂ)` over `SU(2)`: the constant field `A = T₀ dx⁰ + T₁ dx¹ + T₂ dx²`
has form `-2√2` on the standard frame, and `i A` has `i³` times this, `2√2 i`. -/
theorem csForm_su2 (tr : GaugeTrace Su2 (Fin 3))
    (htr : tr.form ⁅tr.basis 0, tr.basis 1⁆ (tr.basis 2) = -Real.sqrt 2) :
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi fun a => EuclideanSpace.proj a
    csForm (M := EuclideanSpace ℝ (Fin 3)) tr ⟨fun _ => L, 0⟩ 0 (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = -2 * Real.sqrt 2 ∧
      csForm (M := EuclideanSpace ℝ (Fin 3)) tr ⟨0, fun _ => L⟩ 0 (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = 2 * Real.sqrt 2 * I := by
  intro L
  let A : GaugeField (Fin 3) (EuclideanSpace ℝ (Fin 3)) := ⟨fun _ => L, 0⟩
  let A' : GaugeField (Fin 3) (EuclideanSpace ℝ (Fin 3)) := ⟨0, fun _ => L⟩
  have hA : ∀ v z : EuclideanSpace ℝ (Fin 3), dForm A.re 0 v z = 0 ∧ dForm A.im 0 v z = 0 ∧
      dForm A'.re 0 v z = 0 ∧ dForm A'.im 0 v z = 0 :=
    fun v z => ⟨Form.dForm_const L 0 v z, Form.dForm_const 0 0 v z, Form.dForm_const 0 0 v z,
      Form.dForm_const L 0 v z⟩
  have hc : ∀ (i a : Fin 3), A.coeff 0 (EuclideanSpace.single i 1) a = (if a = i then 1 else 0) ∧
      A'.coeff 0 (EuclideanSpace.single i 1) a = (if a = i then I else 0) := fun i a => by
    constructor
    · show ((EuclideanSpace.single i (1 : ℝ) a : ℝ) : ℂ) + I * ((0 : ℝ) : ℂ) = _
      simp [PiLp.single_apply]
      split_ifs <;> simp
    · show ((0 : ℝ) : ℂ) + I * ((EuclideanSpace.single i (1 : ℝ) a : ℝ) : ℂ) = _
      simp [PiLp.single_apply]
      split_ifs <;> simp
  show csForm tr A 0 _ _ _ = _ ∧ csForm tr A' 0 _ _ _ = _
  constructor <;>
    simp only [csForm, hA, hc, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, sub_zero,
      Finset.sum_const_zero, zero_add, mul_ite, ite_mul, mul_one, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, htr, Complex.ofReal_neg]
  · ring
  · linear_combination (-2 * (Real.sqrt 2 : ℂ) * I) * I_mul_I

end SUTwo

end ChernSimons.Sanity.Value

end

/-!
## Coloured links
-/

noncomputable section

namespace ChernSimons

open Complex TensorProduct
open scoped Manifold ContDiff

attribute [local instance] LieRing.ofAssociativeRing

/-- A representation of `ℂ ⊗ 𝔤`, taken as a real Lie algebra, is given by exactly one colour. -/
theorem BiColour.existsUnique_of_realRep {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {n : ℕ}
    (φ : ℂ ⊗[ℝ] 𝔤 →ₗ[ℝ] (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (hφ : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆) :
    ∃! c : BiColour 𝔤 n, ∀ (z : ℂ) (X : 𝔤),
      φ (z ⊗ₜ X) = z • c.hol X + starRingEnd ℂ z • c.antihol X := by
  let P : ℂ → 𝔤 →ₗ[ℝ] (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := fun w => φ ∘ₗ TensorProduct.mk ℝ ℂ 𝔤 w
  have hP : ∀ w w' X Y, ⁅P w X, P w' Y⁆ = P (w * w') ⁅X, Y⁆ := fun w w' X Y => by
    simp only [P, LinearMap.comp_apply, TensorProduct.mk_apply, ← hφ,
      LieAlgebra.ExtendScalars.bracket_tmul]
  have hl : ∀ (c : ℂ) (A B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), ⁅c • A, B⁆ = c • ⁅A, B⁆ :=
    fun c A B => ContinuousLinearMap.ext fun v => by simp [Ring.lie_def, smul_sub]
  have hr : ∀ (c : ℂ) (A B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), ⁅A, c • B⁆ = c • ⁅A, B⁆ :=
    fun c A B => ContinuousLinearMap.ext fun v => by simp [Ring.lie_def, smul_sub]
  have hneg : ∀ X, P (-1) X = -P 1 X := fun X =>
    (congrArg φ (TensorProduct.neg_tmul _ _)).trans (map_neg _ _)
  have hc : ∀ (a b : ℂ) (X Y : 𝔤), ⁅(1 / 2 : ℂ) • (P 1 X + a • P I X),
      (1 / 2 : ℂ) • (P 1 Y + b • P I Y)⁆ =
        ((1 - a * b) / 4) • P 1 ⁅X, Y⁆ + ((a + b) / 4) • P I ⁅X, Y⁆ := fun a b X Y => by
    simp only [lie_add, add_lie, hl, hr, hP, one_mul, mul_one, I_mul_I, hneg]
    module
  let F (a : ℂ) (ha : a * a = -1) : 𝔤 →ₗ⁅ℝ⁆ (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    { (1 / 2 : ℂ) • (P 1 + a • P I) with
      map_lie' := fun {X Y} => by
        refine Eq.trans ?_ (hc a a X Y).symm
        rw [ha]
        show (1 / 2 : ℂ) • (P 1 ⁅X, Y⁆ + a • P I ⁅X, Y⁆) = _
        module }
  have hF : ∀ a ha X, F a ha X = (1 / 2 : ℂ) • (P 1 X + a • P I X) := fun _ _ _ => rfl
  have hI : -I * -I = -1 := by simp
  refine ⟨⟨F (-I) hI, F I I_mul_I, fun X Y => ?_⟩, fun z X => ?_, fun c h => ?_⟩
  · rw [commute_iff_lie_eq, hF (-I) hI, hF I I_mul_I, hc, neg_mul, I_mul_I]
    module
  · have h : φ (z ⊗ₜ X) = (z.re : ℂ) • P 1 X + (z.im : ℂ) • P I X := by
      have e : z ⊗ₜ[ℝ] X = z.re • ((1 : ℂ) ⊗ₜ[ℝ] X) + z.im • (I ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
        simp
      rw [e, map_add, map_smul, map_smul]
      rfl
    show _ = z • F (-I) hI X + starRingEnd ℂ z • F I I_mul_I X
    rw [h, hF (-I) hI, hF I I_mul_I]
    have hr : z + starRingEnd ℂ z = 2 * z.re := by simpa using Complex.add_conj z
    have hi : z - starRingEnd ℂ z = 2 * z.im * I := by simpa using Complex.sub_conj z
    match_scalars
    · linear_combination -(1 / 2) * hr
    · linear_combination I / 2 * hi + z.im * I_mul_I
  · obtain ⟨H, A, hHA⟩ := c
    have h1 : ∀ X, P 1 X = H X + A X := fun X => (h 1 X).trans (by simp)
    have hi : ∀ X, P I X = I • H X - I • A X := fun X =>
      (h I X).trans (by rw [conj_I]; module)
    rw [BiColour.mk.injEq]
    refine ⟨LieHom.ext fun X => ?_, LieHom.ext fun X => ?_⟩
    · rw [hF (-I) hI, h1, hi]
      match_scalars
      · linear_combination (1 / 2) * I_mul_I
      · linear_combination -(1 / 2) * I_mul_I
    · rw [hF I I_mul_I, h1, hi]
      match_scalars
      · linear_combination (1 / 2) * I_mul_I
      · linear_combination -(1 / 2) * I_mul_I

namespace Sanity

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] {o : HQFT.ManifoldOrientation (𝓡 3) M}
  (tr : GaugeTrace 𝔤 ι) (V : OrientedVolume M o)

omit [MeasurableSpace M] in
/-- The Wilson loop of a colour with `antihol = 0` is `wilsonLine`. -/
theorem wilsonLine₂_antihol_zero {n : ℕ} (A : GaugeField ι M) (γ : SmoothLoop M)
    (ρ : 𝔤 →ₗ⁅ℝ⁆ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) :
    wilsonLine₂ tr A γ ⟨ρ, 0, fun _ _ => Commute.zero_right _⟩ = wilsonLine tr.basis A γ ρ := by
  simp only [wilsonLine₂, wilsonLine, LieHom.zero_apply, smul_zero, add_zero]

/-- For colours with `antihol = 0` the two integrals of a coloured link agree. -/
theorem linkExpectation₂_antihol_zero [MeasurableSpace (GaugeField ι M)]
    (DA : MeasureTheory.Measure (GaugeField ι M)) (k : ℤ) (s : ℂ) {r : ℕ} (L : Link M r)
    (n : Fin r → ℕ) (ρ : ∀ i, 𝔤 →ₗ⁅ℝ⁆ ((Fin (n i) → ℂ) →L[ℂ] (Fin (n i) → ℂ))) :
    linkExpectation₂ tr V DA k s L n (fun i => ⟨ρ i, 0, fun _ _ => Commute.zero_right _⟩) =
      linkExpectation tr V DA k s L n ρ := by
  simp only [linkExpectation₂, linkExpectation, wilsonLine₂_antihol_zero]

/-- For the point mass at a connection `A` the partition function is `exp (i I(A))`. -/
theorem partitionFunction_dirac [MeasurableSpace (GaugeField ι M)]
    [MeasurableSingletonClass (GaugeField ι M)] (A : GaugeField ι M) (k : ℤ) (s : ℂ) :
    partitionFunction tr V (MeasureTheory.Measure.dirac A) k s =
      exp (I * chernSimonsAction tr V k s A) :=
  MeasureTheory.integral_dirac _ A

/-- For the point mass at a connection `A` a coloured link has the value `exp (i I(A))` times the
product of its Wilson loops. -/
theorem linkExpectation_dirac [MeasurableSpace (GaugeField ι M)]
    [MeasurableSingletonClass (GaugeField ι M)] (A : GaugeField ι M) (k : ℤ) (s : ℂ) {r : ℕ}
    (L : Link M r) (n : Fin r → ℕ) (ρ : ∀ i, 𝔤 →ₗ⁅ℝ⁆ ((Fin (n i) → ℂ) →L[ℂ] (Fin (n i) → ℂ))) :
    linkExpectation tr V (MeasureTheory.Measure.dirac A) k s L n ρ =
      exp (I * chernSimonsAction tr V k s A) *
        ∏ i, wilsonLine tr.basis A (L.component i) (ρ i) :=
  MeasureTheory.integral_dirac _ A

end Sanity

end ChernSimons

end
