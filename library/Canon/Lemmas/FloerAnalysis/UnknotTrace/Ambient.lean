/-
The product of the 2-sphere and the plane with its two stereographic charts, and the domain of
the trace of the zero-framed unknot in it.
-/
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Manifold.ModelChangeEuclidean
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The domain of the trace of the zero-framed unknot

The trace of the zero-framed unknot, read as a cobordism from `S³` to `S² × S¹`, is `S² × D²`
without an open ball.  Here `S² × ℂ` is charted over `ℝ⁴`; the two stereographic charts of the
sphere, times the plane, are the maps `chart 1` and `chart (-1)` from `ℝ⁴ = ℂ²`, and the domain
is cut out by one function.

## Main definitions

* `FloerAnalysis.UnknotTrace.Ambient`: `S² × ℂ`.
* `FloerAnalysis.UnknotTrace.chart`, `FloerAnalysis.UnknotTrace.chartInv`: the charts.
* `FloerAnalysis.UnknotTrace.domain`: `S² × D²` without the open ball of radius `1/2` of
  `chart 1`.
-/

open scoped Manifold ContDiff
open Metric Module Set
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

/-- The 2-sphere. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A linear identification of `ℝ² × ℂ` with `ℝ⁴`. -/
def coord : (EuclideanSpace ℝ (Fin 2) × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])

/-- The change of model from `ℝ² × ℂ` to `ℝ⁴`. -/
def modelChange :
    OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 2)) ℂ) (EuclideanSpace ℝ (Fin 4)) :=
  coord.toHomeomorph.toOpenPartialHomeomorph

/-- The change of model is smooth. -/
theorem contMDiffOn_modelChange :
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ modelChange modelChange.source :=
  Manifold.contMDiffOn_of_model_eq (Φ := coord) (U := univ) coord.continuous.continuousOn
    coord.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl

/-- The inverse change of model is smooth. -/
theorem contMDiffOn_modelChange_symm :
    ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ modelChange.symm modelChange.target :=
  Manifold.contMDiffOn_of_model_eq (Φ := coord.symm) (U := univ)
    coord.symm.continuous.continuousOn coord.symm.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

/-- Every chart value lies in the source of the change of model. -/
theorem chartAt_mem_source (x : S2 × ℂ) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) ℂ) x x ∈ modelChange.source :=
  mem_univ _

/-- The product `S² × ℂ`, charted over `ℝ⁴`. -/
abbrev Ambient : Type := Manifold.ModelChange modelChange (S2 × ℂ) chartAt_mem_source

instance : IsManifold (𝓡 4) ∞ Ambient :=
  Manifold.ModelChange.isManifold ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓡 4) contMDiffOn_modelChange
    contMDiffOn_modelChange_symm (S2 × ℂ) chartAt_mem_source

/-- The identification of `S² × ℂ` with the ambient manifold. -/
def ambientDiffeo : (S2 × ℂ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℂ), 𝓡 4⟯ Ambient :=
  Manifold.ModelChange.diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓡 4) contMDiffOn_modelChange
    contMDiffOn_modelChange_symm (S2 × ℂ) chartAt_mem_source

/-- The vertical coordinate of the point of the sphere. -/
def height (p : Ambient) : ℝ := (ambientDiffeo.symm p).1.1 2

/-- The horizontal coordinate of the point of the sphere. -/
def plane (p : Ambient) : ℂ := ⟨(ambientDiffeo.symm p).1.1 0, (ambientDiffeo.symm p).1.1 1⟩

/-- The coordinate of the plane factor. -/
def fib (p : Ambient) : ℂ := (ambientDiffeo.symm p).2

/-- The coordinates of the sphere depend smoothly on the point. -/
theorem contMDiff_sph_apply (i : Fin 3) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun p : Ambient => (ambientDiffeo.symm p).1.1 i := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp
      (contMDiff_fst.comp ambientDiffeo.symm.contMDiff))

/-- The vertical coordinate is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height := contMDiff_sph_apply 2

/-- The horizontal coordinate is smooth. -/
theorem contMDiff_plane : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ plane :=
  (Complex.equivRealProdCLM.symm.contDiff.contMDiff).comp
    ((contMDiff_sph_apply 0).prodMk_space (contMDiff_sph_apply 1))

/-- The coordinate of the plane factor is smooth. -/
theorem contMDiff_fib : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fib :=
  contMDiff_snd.comp ambientDiffeo.symm.contMDiff

/-- The coordinates determine the point. -/
theorem ambient_ext {p q : Ambient} (hz : height p = height q) (hp : plane p = plane q)
    (hb : fib p = fib q) : p = q := by
  refine ambientDiffeo.symm.injective (Prod.ext (Subtype.ext ?_) hb)
  ext i
  fin_cases i
  · exact congrArg Complex.re hp
  · exact congrArg Complex.im hp
  · exact hz

/-- The point is on the unit sphere. -/
theorem sq_norm_plane_add (p : Ambient) : ‖plane p‖ ^ 2 + height p ^ 2 = 1 := by
  have h : ‖((ambientDiffeo.symm p).1 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [plane, height]
  linarith

/-- The height is at most one. -/
theorem abs_height_le (p : Ambient) : |height p| ≤ 1 := by
  have h := sq_norm_plane_add p
  exact abs_le.2 (by constructor <;> nlinarith [sq_nonneg ‖plane p‖])

/-- The point of `ℝ⁴` with the two complex coordinates `a` and `b`. -/
def pair (a b : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[a.re, a.im, b.re, b.im]

@[simp] theorem zCoord_pair (a b : ℂ) : zCoord (pair a b) = a := by
  apply Complex.ext <;> simp [pair, zCoord]

@[simp] theorem wCoord_pair (a b : ℂ) : wCoord (pair a b) = b := by
  apply Complex.ext <;> simp [pair, wCoord]

@[simp] theorem pair_zCoord_wCoord (y : EuclideanSpace ℝ (Fin 4)) :
    pair (zCoord y) (wCoord y) = y := by
  ext i
  fin_cases i <;> simp [pair, zCoord, wCoord]

/-- The square of the norm in the two complex coordinates. -/
theorem norm_sq_eq (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = ‖zCoord y‖ ^ 2 + ‖wCoord y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs, zCoord, wCoord]
  ring

/-- The first complex coordinate is smooth. -/
theorem contDiff_zCoord : ContDiff ℝ ∞ zCoord :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)

/-- The second complex coordinate is smooth. -/
theorem contDiff_wCoord : ContDiff ℝ ∞ wCoord :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)

/-- The pairing of the coordinates is smooth. -/
theorem contDiff_pair : ContDiff ℝ ∞ fun q : ℂ × ℂ => pair q.1 q.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp only [pair] <;>
    first
    | exact Complex.reCLM.contDiff.comp contDiff_fst
    | exact Complex.imCLM.contDiff.comp contDiff_fst
    | exact Complex.reCLM.contDiff.comp contDiff_snd
    | exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The stereographic parametrisation of the sphere that sends `0` to `(0, 0, σ)`. -/
def sphereVec (σ : ℝ) (a : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + ‖a‖ ^ 2)⁻¹ • !₂[2 * a.re, 2 * a.im, σ * (1 - ‖a‖ ^ 2)]

/-- The parametrisation takes its values in the sphere. -/
theorem sphereVec_mem {σ : ℝ} (hσ : σ ^ 2 = 1) (a : ℂ) :
    sphereVec σ a ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h : ‖sphereVec σ a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphereVec, PiLp.smul_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hσ, Complex.sq_norm,
      Complex.normSq_apply]
    have hne : (1 + (a.re * a.re + a.im * a.im)) ≠ 0 := by
      nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
    field_simp
    ring
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (sphereVec σ a)]

/-- The parametrisation depends smoothly on its argument. -/
theorem contDiff_sphereVec (σ : ℝ) : ContDiff ℝ ∞ (sphereVec σ) := by
  have hn : ContDiff ℝ ∞ fun a : ℂ => ‖a‖ ^ 2 := contDiff_norm_sq ℝ
  refine ContDiff.smul ((contDiff_const.add hn).inv fun a => by positivity) ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff
  · exact contDiff_const.mul (contDiff_const.sub hn)

/-- The chart `(a, b) ↦ (stereographic a, b)` of `S² × ℂ` about `(0, 0, σ)`, for `σ = ±1`. -/
def chart (σ : {σ : ℝ // σ ^ 2 = 1}) (y : EuclideanSpace ℝ (Fin 4)) : Ambient :=
  ambientDiffeo (⟨sphereVec σ (zCoord y), sphereVec_mem σ.2 _⟩, wCoord y)

/-- The sign `1`. -/
def pos : {σ : ℝ // σ ^ 2 = 1} := ⟨1, by norm_num⟩

/-- The sign `-1`. -/
def neg : {σ : ℝ // σ ^ 2 = 1} := ⟨-1, by norm_num⟩

@[simp] theorem fib_chart (σ) (y : EuclideanSpace ℝ (Fin 4)) : fib (chart σ y) = wCoord y := by
  simp [fib, chart]

/-- The height of a point of a chart. -/
theorem height_chart (σ) (y : EuclideanSpace ℝ (Fin 4)) :
    height (chart σ y) = σ.1 * (1 - ‖zCoord y‖ ^ 2) / (1 + ‖zCoord y‖ ^ 2) := by
  simp [height, chart, sphereVec, div_eq_inv_mul]

/-- The horizontal coordinate of a point of a chart. -/
theorem plane_chart (σ) (y : EuclideanSpace ℝ (Fin 4)) :
    plane (chart σ y) = ((2 / (1 + ‖zCoord y‖ ^ 2) : ℝ) : ℂ) * zCoord y := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simp [plane, chart, sphereVec]
    ring
  · rw [Complex.im_ofReal_mul]
    simp [plane, chart, sphereVec]
    ring

/-- The charts are smooth. -/
theorem contMDiff_chart (σ) : ContMDiff (𝓡 4) (𝓡 4) ∞ (chart σ) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  refine ambientDiffeo.contMDiff.comp (ContMDiff.prodMk ?_ contDiff_wCoord.contMDiff)
  exact ContMDiff.codRestrict_sphere (n := 2)
    ((contDiff_sphereVec σ.1).comp contDiff_zCoord).contMDiff fun y => sphereVec_mem σ.2 _

/-- The inverse of a chart. -/
def chartInv (σ : {σ : ℝ // σ ^ 2 = 1}) (p : Ambient) : EuclideanSpace ℝ (Fin 4) :=
  pair ((1 + σ.1 * height p)⁻¹ • plane p) (fib p)

/-- A sign is not zero and its square is one. -/
theorem one_add_mul_height (σ) (y : EuclideanSpace ℝ (Fin 4)) :
    1 + σ.1 * height (chart σ y) = 2 / (1 + ‖zCoord y‖ ^ 2) := by
  have h : (σ.1 : ℝ) ^ 2 = 1 := σ.2
  rw [height_chart]
  field_simp
  linear_combination (1 - ‖zCoord y‖ ^ 2) * h

/-- The inverse of a chart undoes it. -/
theorem chartInv_chart (σ) (y : EuclideanSpace ℝ (Fin 4)) : chartInv σ (chart σ y) = y := by
  have hne : (2 / (1 + ‖zCoord y‖ ^ 2) : ℝ) ≠ 0 := by positivity
  rw [chartInv, one_add_mul_height, plane_chart, fib_chart, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul, pair_zCoord_wCoord]

/-- Every point other than the pole lies in the chart. -/
theorem chart_chartInv (σ : {σ : ℝ // σ ^ 2 = 1}) {p : Ambient} (hp : 1 + σ.1 * height p ≠ 0) :
    chart σ (chartInv σ p) = p := by
  have hs := sq_norm_plane_add p
  have h2 : (σ.1 : ℝ) ^ 2 = 1 := σ.2
  have hA : 1 + ‖zCoord (chartInv σ p)‖ ^ 2 = 2 / (1 + σ.1 * height p) := by
    rw [chartInv, zCoord_pair, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
    field_simp
    linear_combination hs + height p ^ 2 * h2
  refine ambient_ext ?_ ?_ (by simp [chartInv])
  · rw [height_chart, hA, show 1 - ‖zCoord (chartInv σ p)‖ ^ 2 =
      2 - 2 / (1 + σ.1 * height p) by linarith]
    field_simp
    linear_combination height p * h2
  · rw [plane_chart, hA, chartInv, zCoord_pair, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]
    have : 2 / (2 / (1 + σ.1 * height p)) * (1 + σ.1 * height p)⁻¹ = 1 := by field_simp
    rw [this, Complex.ofReal_one, one_mul]

/-- The inverse of a chart is smooth off the pole. -/
theorem contMDiffAt_chartInv (σ : {σ : ℝ // σ ^ 2 = 1}) {p : Ambient}
    (hp : 1 + σ.1 * height p ≠ 0) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartInv σ) p := by
  have hinv : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (1 + σ.1 * height q)⁻¹) p :=
    (((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt (x := height p)).inv
      hp).contMDiffAt.comp p (contMDiff_height p)
  exact (contDiff_pair.contMDiff _).comp p ((hinv.smul (contMDiff_plane p)).prodMk_space
    (contMDiff_fib p))

/-- The charts have bijective differentials. -/
theorem bijective_mfderiv_chart (σ) (y : EuclideanSpace ℝ (Fin 4)) :
    Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (chart σ) y) := by
  have hp : 1 + (σ.1 : ℝ) * height (chart σ y) ≠ 0 := by
    rw [one_add_mul_height]
    positivity
  have h := mfderiv_comp y ((contMDiffAt_chartInv σ hp).mdifferentiableAt (by simp))
    ((contMDiff_chart σ y).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  rw [show chartInv σ ∘ chart σ = id from funext (chartInv_chart σ), mfderiv_id] at h
  let D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 4) (𝓡 4) (chart σ) y).toLinearMap
  have hinj : Function.Injective D := fun v w hvw => by
    have h1 := congrArg (fun L => L v) h
    have h2 := congrArg (fun L => L w) h
    exact (h1.trans (congrArg (mfderiv (𝓡 4) (𝓡 4) (chartInv σ) (chart σ y)) hvw)).trans h2.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D)).1 hinj⟩

/-- The two charts differ by the inversion in the unit circle. -/
theorem chart_neg_pair {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    chart neg (pair ((‖a‖ ^ 2)⁻¹ • a) b) = chart pos (pair a b) := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hA : ‖(‖a‖ ^ 2)⁻¹ • a‖ ^ 2 = (‖a‖ ^ 2)⁻¹ := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  refine ambient_ext ?_ ?_ (by simp)
  · simp only [height_chart, zCoord_pair, hA, neg, pos]
    field_simp
    ring
  · rw [plane_chart, plane_chart, zCoord_pair, zCoord_pair, hA, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
    ring

/-- The function that is positive outside the open ball and zero on its boundary sphere. -/
def outerFun (p : Ambient) : ℝ := (1 - height p) + (1 + height p) * (‖fib p‖ ^ 2 - 1 / 4)

/-- In the chart about the north pole the function is the squared distance less `1/4`, up to a
positive factor. -/
theorem outerFun_chart_pos (y : EuclideanSpace ℝ (Fin 4)) :
    outerFun (chart pos y) = 2 / (1 + ‖zCoord y‖ ^ 2) * (‖y‖ ^ 2 - 1 / 4) := by
  rw [outerFun, height_chart, fib_chart, norm_sq_eq]
  simp only [pos]
  field_simp
  ring

/-- A negative value forces a short second coordinate. -/
theorem norm_fib_lt_of_outerFun_nonpos {p : Ambient} (h : outerFun p ≤ 0) : ‖fib p‖ < 1 := by
  have h1 := abs_le.1 (abs_height_le p)
  unfold outerFun at h
  by_contra hc
  push Not at hc
  have : 1 ≤ ‖fib p‖ ^ 2 := by nlinarith
  nlinarith

/-- The function that cuts out the domain. -/
def cut (p : Ambient) : ℝ := outerFun p * (1 - ‖fib p‖ ^ 2)

/-- The domain of the trace: `S² × D²` without the open ball. -/
def domain : Set Ambient := {p | 0 ≤ outerFun p ∧ ‖fib p‖ ≤ 1}

/-- The domain is where the cutting function is nonnegative. -/
theorem mem_domain_iff (p : Ambient) : p ∈ domain ↔ 0 ≤ cut p := by
  have hf := norm_nonneg (fib p)
  refine ⟨fun h => mul_nonneg h.1 (by nlinarith [h.2]), fun h => ?_⟩
  by_cases hg : 0 ≤ outerFun p
  · refine ⟨hg, not_lt.1 fun hb => ?_⟩
    have hpos : 0 < outerFun p := by
      rcases hg.lt_or_eq with h0 | h0
      · exact h0
      · exact absurd (norm_fib_lt_of_outerFun_nonpos h0.symm.le) (not_lt.2 hb.le)
    unfold cut at h
    nlinarith [mul_neg_of_pos_of_neg hpos (show 1 - ‖fib p‖ ^ 2 < 0 by nlinarith)]
  · push Not at hg
    have hb := norm_fib_lt_of_outerFun_nonpos hg.le
    unfold cut at h
    nlinarith [mul_neg_of_neg_of_pos hg (show 0 < 1 - ‖fib p‖ ^ 2 by nlinarith)]

/-- The squared norm of the coordinate of the plane factor is smooth. -/
theorem contMDiff_normSq_fib : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun p => ‖fib p‖ ^ 2 :=
  (contDiff_norm_sq ℝ).contMDiff.comp contMDiff_fib

/-- The function is smooth. -/
theorem contMDiff_outerFun : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ outerFun :=
  (contMDiff_const.sub contMDiff_height).add
    ((contMDiff_const.add contMDiff_height).mul (contMDiff_normSq_fib.sub contMDiff_const))

/-- The cutting function is smooth. -/
theorem contMDiff_cut : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cut :=
  contMDiff_outerFun.mul (contMDiff_const.sub contMDiff_normSq_fib)

/-- A function with nonzero derivative along some curve of a chart has surjective differential. -/
theorem surjective_mfderiv_of_curve {f : Ambient → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (σ)
    {c : ℝ → EuclideanSpace ℝ (Fin 4)} (hc : DifferentiableAt ℝ c 1) {d : ℝ}
    (hd : HasDerivAt (fun s => f (chart σ (c s))) d 1) (hd0 : d ≠ 0) :
    Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (chart σ (c 1))) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => chart σ (c s)) 1 :=
    ((contMDiff_chart σ (c 1)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).comp
      (1 : ℝ) hc.mdifferentiableAt
  have h2 := mfderiv_comp (1 : ℝ)
    ((hf (chart σ (c 1))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)) h1
  let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s => chart σ (c s)) 1 (show ℝ from 1)
  have hw : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (chart σ (c 1)) w = d := by
    refine (congrArg (fun L => L (show ℝ from 1)) h2).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ (fun s => f (chart σ (c s))) 1 1 = d
    rw [hd.hasFDerivAt.fderiv]
    simp
  intro r
  refine ⟨((show ℝ from r) / d) • w, (map_smul _ _ _).trans ?_⟩
  rw [hw]
  show (show ℝ from r) / d * d = r
  exact div_mul_cancel₀ _ hd0

/-- The cutting function has surjective differential at its zeros. -/
theorem surjective_mfderiv_cut {p : Ambient} (hp : cut p = 0) :
    Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut p) := by
  rcases mul_eq_zero.1 hp with hg | hb
  · have hb := norm_fib_lt_of_outerFun_nonpos hg.le
    have hne : 1 + (pos.1 : ℝ) * height p ≠ 0 := fun h0 => by
      simp only [pos, one_mul] at h0
      unfold outerFun at hg
      rw [h0, zero_mul] at hg
      linarith
    set y := chartInv pos p with hy
    have hcy : chart pos y = p := chart_chartInv pos hne
    have hy2 : ‖y‖ ^ 2 = 1 / 4 := by
      have := outerFun_chart_pos y
      rw [hcy, hg] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h (by positivity)
      · linarith
    have key : (fun s : ℝ => cut (chart pos (s • y))) = fun s =>
        2 / (1 + s ^ 2 * ‖zCoord y‖ ^ 2) * (s ^ 2 * (1 / 4) - 1 / 4) *
          (1 - s ^ 2 * ‖wCoord y‖ ^ 2) := by
      funext s
      have hz : zCoord (s • y) = s • zCoord y := by apply Complex.ext <;> simp [zCoord]
      have hw : wCoord (s • y) = s • wCoord y := by apply Complex.ext <;> simp [wCoord]
      rw [cut, outerFun_chart_pos, fib_chart, hz, hw, norm_smul, norm_smul, norm_smul, mul_pow,
        mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, hy2]
    have hw1 : ‖wCoord y‖ = ‖fib p‖ := by rw [← hcy, fib_chart]
    have hd : HasDerivAt (fun s : ℝ => cut (chart pos (s • y)))
        (2 / (1 + ‖zCoord y‖ ^ 2) * (1 / 2) * (1 - ‖wCoord y‖ ^ 2)) 1 := by
      rw [key]
      have hq : HasDerivAt (fun s : ℝ => s ^ 2) 2 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
      have hA := ((hasDerivAt_const (1 : ℝ) (2 : ℝ)).div ((hq.mul_const (‖zCoord y‖ ^ 2)).const_add 1)
        (by positivity))
      have hB := (hq.mul_const (1 / 4 : ℝ)).sub_const (1 / 4 : ℝ)
      have hC := (hq.mul_const (‖wCoord y‖ ^ 2)).const_sub 1
      refine ((hA.mul hB).mul hC).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.div_apply, one_pow, one_mul]
      ring
    have := surjective_mfderiv_of_curve contMDiff_cut pos
      (c := fun s => s • y) (differentiableAt_id.smul_const y) hd (by
        rw [hw1]
        have : ‖fib p‖ ^ 2 < 1 := by nlinarith [norm_nonneg (fib p)]
        have : (0 : ℝ) < 1 - ‖fib p‖ ^ 2 := by linarith
        positivity)
    rw [one_smul, hcy] at this
    exact this
  · have hb1 : ‖fib p‖ ^ 2 = 1 := by linarith
    have hh := abs_le.1 (abs_height_le p)
    have hpos : 0 < outerFun p := by
      unfold outerFun
      rw [hb1]
      nlinarith
    obtain ⟨σ, hσ⟩ : ∃ σ : {σ : ℝ // σ ^ 2 = 1}, 1 + σ.1 * height p ≠ 0 := by
      by_cases h : 1 + height p = 0
      · exact ⟨neg, by simp only [neg]; intro h0; linarith⟩
      · exact ⟨pos, by simpa [pos] using h⟩
    set y := chartInv σ p with hy
    have hcy : chart σ y = p := chart_chartInv σ hσ
    let c : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => pair (zCoord y) (s • fib p)
    have hc1 : chart σ (c 1) = p := by
      simp only [c, one_smul]
      rw [show fib p = wCoord y by simp [hy, chartInv], pair_zCoord_wCoord, hcy]
    have key : (fun s : ℝ => cut (chart σ (c s))) = fun s =>
        ((1 - height p) + (1 + height p) * (s ^ 2 - 1 / 4)) * (1 - s ^ 2) := by
      funext s
      have hh' : height (chart σ (c s)) = height p := by
        conv_rhs => rw [← hcy]
        simp only [height_chart, c, zCoord_pair]
      simp only [cut, outerFun, fib_chart, hh', c, wCoord_pair, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, hb1, mul_one]
    have hd : HasDerivAt (fun s : ℝ => cut (chart σ (c s))) (-2 * outerFun p) 1 := by
      rw [key]
      have hq : HasDerivAt (fun s : ℝ => s ^ 2) 2 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
      have hA := ((hq.sub_const (1 / 4 : ℝ)).const_mul (1 + height p)).const_add (1 - height p)
      refine (hA.mul (hq.const_sub 1)).congr_deriv ?_
      rw [outerFun, hb1]
      simp
      ring
    have := surjective_mfderiv_of_curve contMDiff_cut σ (c := c)
      ((contDiff_pair.differentiable (by simp)).differentiableAt.comp (1 : ℝ)
        ((differentiableAt_const _).prodMk (differentiableAt_id.smul_const _))) hd
      (by intro h0; linarith)
    rwa [hc1] at this

end FloerAnalysis.UnknotTrace
