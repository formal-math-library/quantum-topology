/-
The cylinder over the 3-sphere in the trace of the zero-framed unknot.
-/
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Domain
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# The cylinder of the trace

The part of the trace in `chart 1` is the bidisc without the open ball of radius `1/2`.  The point
`(x, s)` of `S³ × [0, 1]` is the multiple of `x` of squared length `1 / radiusInv x (1 - s)`, where
`radiusInv x δ = (1 + √((1 - δ) q² + 49 δ)) / 2` and `q` is the difference of the squared lengths
of the two complex coordinates of `x`.  At `s = 0` this is the sphere of radius `1/2`, at `s = 1`
the boundary of the bidisc.  The parameter `δ` is a rational function of the point, so the
inverse is explicit and the cylinder is an immersion wherever it is smooth, that is off the
corner torus at the top.

## Main definitions

* `FloerAnalysis.UnknotTrace.cyl`: the cylinder.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

/-- The 3-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The difference of the squared lengths of the two complex coordinates. -/
def balance (y : EuclideanSpace ℝ (Fin 4)) : ℝ := ‖zCoord y‖ ^ 2 - ‖wCoord y‖ ^ 2

/-- The expression under the root. -/
def radicand (y : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) : ℝ := (1 - δ) * balance y ^ 2 + 49 * δ

/-- The inverse square of the radius of the point `(y, 1 - δ)` of the cylinder. -/
def radiusInv (y : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) : ℝ := (1 + √(radicand y δ)) / 2

/-- The balance of a point of the sphere is at most one. -/
theorem abs_balance_le (x : S3) : |balance x.1| ≤ 1 := by
  have h : ‖(x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
  rw [norm_sq_eq] at h
  exact abs_le.2 (by constructor <;> unfold balance <;>
    nlinarith [sq_nonneg ‖zCoord x.1‖, sq_nonneg ‖wCoord x.1‖])

/-- The inverse square of the radius is positive. -/
theorem radiusInv_pos (y : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) : 0 < radiusInv y δ := by
  unfold radiusInv
  positivity

/-- The point of `ℝ⁴` under the point `(x, s)` of the cylinder. -/
def cylVec (z : S3 × unitInterval) : EuclideanSpace ℝ (Fin 4) :=
  (√(radiusInv z.1.1 (1 - (z.2 : ℝ))))⁻¹ • z.1.1

/-- The squared length of a point of the cylinder. -/
theorem norm_sq_cylVec (z : S3 × unitInterval) :
    ‖cylVec z‖ ^ 2 = (radiusInv z.1.1 (1 - (z.2 : ℝ)))⁻¹ := by
  rw [cylVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (radiusInv_pos _ _).le, norm_eq_of_mem_sphere, one_pow, mul_one]

/-- A point of the cylinder is not zero. -/
theorem cylVec_ne_zero (z : S3 × unitInterval) : cylVec z ≠ 0 := fun h => by
  have := norm_sq_cylVec z
  rw [h, norm_zero] at this
  exact (inv_ne_zero (radiusInv_pos _ _).ne') (by simpa using this.symm)

/-- The first coordinate of a multiple. -/
theorem zCoord_smul (r : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : zCoord (r • y) = r • zCoord y := by
  apply Complex.ext <;> simp [zCoord]

/-- The second coordinate of a multiple. -/
theorem wCoord_smul (r : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : wCoord (r • y) = r • wCoord y := by
  apply Complex.ext <;> simp [wCoord]

/-- The parameter `δ` as a function of the point. -/
def depth (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ((2 - ‖y‖ ^ 2) ^ 2 - balance y ^ 2) / (49 * (‖y‖ ^ 2) ^ 2 - balance y ^ 2)

/-- The denominator of `depth` is positive away from zero. -/
theorem depth_den_pos {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) :
    0 < 49 * (‖y‖ ^ 2) ^ 2 - balance y ^ 2 := by
  have h1 : 0 < (‖y‖ ^ 2) ^ 2 := by positivity
  have h2 : balance y ^ 2 ≤ (‖y‖ ^ 2) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (sq_nonneg ‖y‖), norm_sq_eq]
    exact abs_le.2 (by constructor <;> unfold balance <;>
      nlinarith [sq_nonneg ‖zCoord y‖, sq_nonneg ‖wCoord y‖])
  linarith

/-- The parameter of a point of the cylinder is the one it was built from. -/
theorem depth_cylVec (z : S3 × unitInterval) : depth (cylVec z) = 1 - (z.2 : ℝ) := by
  set δ := 1 - (z.2 : ℝ) with hδ
  have h0 : 0 ≤ δ := by have := z.2.2.2; linarith
  have h1 : δ ≤ 1 := by have := z.2.2.1; linarith
  set M := radiusInv z.1.1 δ with hM
  have hMp : 0 < M := radiusInv_pos _ _
  have hs : √(radicand z.1.1 δ) = 2 * M - 1 := by rw [hM, radiusInv]; ring
  have hrad : 0 ≤ radicand z.1.1 δ :=
    add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have hsq : (2 * M - 1) ^ 2 = (1 - δ) * balance z.1.1 ^ 2 + 49 * δ := by
    rw [← hs, Real.sq_sqrt hrad]
    rfl
  have hb : balance (cylVec z) = M⁻¹ * balance z.1.1 := by
    rw [balance, balance, cylVec, zCoord_smul, wCoord_smul, norm_smul, norm_smul, mul_pow,
      mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hMp.le]
    ring
  have hq : balance z.1.1 ^ 2 ≤ 1 := by
    have := abs_le.1 (abs_balance_le z.1)
    nlinarith
  rw [depth, norm_sq_cylVec, hb, ← hM]
  have hden : (49 : ℝ) * (M⁻¹) ^ 2 - (M⁻¹ * balance z.1.1) ^ 2 ≠ 0 := by
    have : 0 < (M⁻¹) ^ 2 := by positivity
    rw [mul_pow]
    nlinarith
  rw [div_eq_iff hden]
  field_simp
  linear_combination hsq

/-- Dividing a point of the cylinder by its length gives the point of the sphere. -/
theorem normalize_cylVec (z : S3 × unitInterval) : ‖cylVec z‖⁻¹ • cylVec z = z.1.1 := by
  have hM : 0 < √(radiusInv z.1.1 (1 - (z.2 : ℝ))) := Real.sqrt_pos.2 (radiusInv_pos _ _)
  rw [cylVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le), norm_eq_of_mem_sphere, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]

/-- The cylinder is injective in `ℝ⁴`. -/
theorem injective_cylVec : Function.Injective cylVec := fun z z' h => by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [← normalize_cylVec z, h, normalize_cylVec z']
  · have := depth_cylVec z
    rw [h, depth_cylVec z'] at this
    linarith

/-- The points of the cylinder lie in the bidisc and outside the open ball. -/
theorem bounds_cylVec (z : S3 × unitInterval) :
    1 / 4 ≤ ‖cylVec z‖ ^ 2 ∧ ‖zCoord (cylVec z)‖ ≤ 1 ∧ ‖wCoord (cylVec z)‖ ≤ 1 := by
  have h0 : 0 ≤ 1 - (z.2 : ℝ) := by have := z.2.2.2; linarith
  have h1 : 1 - (z.2 : ℝ) ≤ 1 := by have := z.2.2.1; linarith
  set δ := 1 - (z.2 : ℝ)
  set M := radiusInv z.1.1 δ with hM
  have hMp : 0 < M := radiusInv_pos _ _
  have hq := abs_balance_le z.1
  have hq2 : balance z.1.1 ^ 2 ≤ 1 := by nlinarith [abs_le.1 hq]
  have hup : √(radicand z.1.1 δ) ≤ 7 := by
    rw [Real.sqrt_le_left (by norm_num), radicand]
    nlinarith
  have hlow : |balance z.1.1| ≤ √(radicand z.1.1 δ) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [radicand]
    nlinarith
  have hn : ‖zCoord z.1.1‖ ^ 2 + ‖wCoord z.1.1‖ ^ 2 = 1 := by
    rw [← norm_sq_eq, norm_eq_of_mem_sphere, one_pow]
  have hlow' := abs_le.1 hlow
  unfold balance at hlow'
  have hcoord : ∀ w : ℂ, ‖w‖ ^ 2 ≤ M → ‖(√M)⁻¹ • w‖ ≤ 1 := fun w hw => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      inv_mul_le_one₀ (Real.sqrt_pos.2 hMp)]
    exact Real.le_sqrt_of_sq_le hw
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_sq_cylVec, ← hM, one_div]
    refine inv_anti₀ hMp ?_
    rw [hM, radiusInv]
    linarith
  · rw [cylVec, zCoord_smul]
    exact hcoord _ (by rw [hM, radiusInv]; linarith)
  · rw [cylVec, wCoord_smul]
    exact hcoord _ (by rw [hM, radiusInv]; linarith)

/-- The points of the cylinder lie in the domain. -/
theorem chart_cylVec_mem (z : S3 × unitInterval) : chart pos (cylVec z) ∈ domain := by
  obtain ⟨h1, -, h3⟩ := bounds_cylVec z
  refine ⟨?_, by rw [fib_chart]; exact h3⟩
  rw [outerFun_chart_pos]
  exact mul_nonneg (by positivity) (by linarith)

/-- The cylinder of the trace. -/
def cyl (z : S3 × unitInterval) : Trace := toTrace (chart pos (cylVec z))

/-- The cylinder in `S² × ℂ`. -/
theorem val_cyl (z : S3 × unitInterval) : (cyl z : Ambient) = chart pos (cylVec z) :=
  val_toTrace (chart_cylVec_mem z)

/-- The chart is injective. -/
theorem injective_chart (σ) : Function.Injective (chart σ) := fun y y' h => by
  rw [← chartInv_chart σ y, h, chartInv_chart]

/-- The cylinder is injective. -/
theorem injective_cyl : Function.Injective cyl := fun z z' h =>
  injective_cylVec (injective_chart pos (by rw [← val_cyl, h, val_cyl]))

/-- The cylinder is continuous in `ℝ⁴`. -/
theorem continuous_cylVec : Continuous cylVec := by
  have hval : Continuous fun z : S3 × unitInterval => z.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hδ : Continuous fun z : S3 × unitInterval => 1 - (z.2 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  have hb : Continuous balance :=
    ((contDiff_zCoord.continuous.norm).pow 2).sub ((contDiff_wCoord.continuous.norm).pow 2)
  have hM : Continuous fun z : S3 × unitInterval => radiusInv z.1.1 (1 - (z.2 : ℝ)) := by
    have h : Continuous fun q : EuclideanSpace ℝ (Fin 4) × ℝ => radiusInv q.1 q.2 := by
      unfold radiusInv radicand
      fun_prop
    exact h.comp (hval.prodMk hδ)
  exact ((Real.continuous_sqrt.comp hM).inv₀ fun z =>
    (Real.sqrt_pos.2 (radiusInv_pos _ _)).ne').smul hval

/-- The cylinder is a closed embedding. -/
theorem isClosedEmbedding_cyl : Topology.IsClosedEmbedding cyl := by
  refine Continuous.isClosedEmbedding ?_ injective_cyl
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  exact ((contMDiff_chart pos).continuous.comp continuous_cylVec).congr fun z => (val_cyl z).symm

/-- Off the corner torus at the top the cylinder is smooth in `ℝ⁴`. -/
theorem contMDiffAt_cylVec {z : S3 × unitInterval} (hz : ¬ ((z.2 : ℝ) = 1 ∧ balance z.1.1 = 0)) :
    ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡 4) ∞ cylVec z := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hrad : radicand z.1.1 (1 - (z.2 : ℝ)) ≠ 0 := by
    have h0 := z.2.2.1
    have h1 := z.2.2.2
    rw [radicand]
    rcases h1.lt_or_eq with h | h
    · nlinarith [mul_nonneg h0 (sq_nonneg (balance z.1.1))]
    · have hb : balance z.1.1 ≠ 0 := fun hb => hz ⟨h, hb⟩
      have : 0 < balance z.1.1 ^ 2 := by positivity
      rw [h]
      linarith
  have hval : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡 4) ∞ (fun w : S3 × unitInterval => w.1.1) z :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) z.1).comp z contMDiffAt_fst
  have hs : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : S3 × unitInterval => 1 - (w.2 : ℝ)) z :=
    contMDiffAt_const.sub ((contMDiff_subtypeVal_Icc z.2).comp z contMDiffAt_snd)
  have hb : ContDiff ℝ ∞ balance :=
    ((contDiff_norm_sq ℝ).comp contDiff_zCoord).sub ((contDiff_norm_sq ℝ).comp contDiff_wCoord)
  have hR : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) × ℝ => radicand q.1 q.2 :=
    ((contDiff_const.sub contDiff_snd).mul ((hb.comp contDiff_fst).pow 2)).add
      (contDiff_const.mul contDiff_snd)
  have hM : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 4) × ℝ =>
      (√(radiusInv q.1 q.2))⁻¹) (z.1.1, 1 - (z.2 : ℝ)) := by
    refine ContDiffAt.inv (ContDiffAt.sqrt ?_ (radiusInv_pos _ _).ne')
      (Real.sqrt_pos.2 (radiusInv_pos _ _)).ne'
    exact (contDiffAt_const.add (hR.contDiffAt.sqrt hrad)).div_const 2
  exact (hM.contMDiffAt.comp z (hval.prodMk_space hs)).smul hval

/-- Off the corner torus at the top the cylinder is smooth. -/
theorem contMDiffAt_cyl {z : S3 × unitInterval} (hz : ¬ ((z.2 : ℝ) = 1 ∧ balance z.1.1 = 0)) :
    ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ cyl z :=
  contMDiffAt_toTrace chart_cylVec_mem ((contMDiff_chart pos _).comp z (contMDiffAt_cylVec hz))

/-- Off the corner torus at the top the cylinder is an immersion. -/
theorem injective_mfderiv_cyl {z : S3 × unitInterval}
    (hz : ¬ ((z.2 : ℝ) = 1 ∧ balance z.1.1 = 0)) :
    Function.Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) cyl z) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hne := cylVec_ne_zero z
  have hc : MDifferentiableAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡 4) cylVec z :=
    (contMDiffAt_cylVec hz).mdifferentiableAt (by simp)
  have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖) (cylVec z) :=
    (contDiffAt_norm ℝ hne (n := 1)).differentiableAt one_ne_zero
  have hb : Differentiable ℝ balance :=
    ((contDiff_zCoord.differentiable (by simp)).norm_sq ℝ).sub
      ((contDiff_wCoord.differentiable (by simp)).norm_sq ℝ)
  have hP₁ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) (cylVec z) :=
    (hnorm.inv (norm_ne_zero_iff.2 hne)).smul differentiableAt_id
  have hP₂ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => 1 - depth y) (cylVec z) :=
    (differentiableAt_const _).sub (by
      have hn2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖ ^ 2) (cylVec z) :=
        hnorm.pow 2
      have hnum : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) =>
          (2 - ‖y‖ ^ 2) ^ 2 - balance y ^ 2) (cylVec z) :=
        (((differentiableAt_const (2 : ℝ)).sub hn2).pow 2).sub ((hb _).pow 2)
      have hden : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) =>
          49 * (‖y‖ ^ 2) ^ 2 - balance y ^ 2) (cylVec z) :=
        ((hn2.pow 2).const_mul 49).sub ((hb _).pow 2)
      unfold depth
      simp only [div_eq_mul_inv]
      exact hnum.mul (hden.inv (depth_den_pos hne).ne'))
  have h1 : (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) ∘ cylVec =
      (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) ∘ Prod.fst := funext normalize_cylVec
  have h2 : (fun y : EuclideanSpace ℝ (Fin 4) => 1 - depth y) ∘ cylVec =
      (Subtype.val : unitInterval → ℝ) ∘ Prod.snd := by
    funext w
    simp [depth_cylVec w]
  have c1 := mfderiv_comp z hP₁.mdifferentiableAt hc
  rw [h1, mfderiv_comp z (Manifold.mdifferentiableAt_coe_sphere (n := 3) z.1) mdifferentiableAt_fst,
    mfderiv_fst] at c1
  have c2 := mfderiv_comp z hP₂.mdifferentiableAt hc
  rw [h2, mfderiv_comp z ((contMDiff_subtypeVal_Icc (n := 1) z.2).mdifferentiableAt one_ne_zero)
    mdifferentiableAt_snd, mfderiv_snd] at c2
  have hinj : Function.Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡 4) cylVec z) := by
    intro v v' hvv'
    have e1 := (congrArg (fun L => L v) c1).trans
      ((congrArg (mfderiv (𝓡 4) (𝓡 4)
        (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) (cylVec z)) hvv').trans
          (congrArg (fun L => L v') c1).symm)
    have e2 := (congrArg (fun L => L v) c2).trans
      ((congrArg (mfderiv (𝓡 4) 𝓘(ℝ)
        (fun y : EuclideanSpace ℝ (Fin 4) => 1 - depth y) (cylVec z)) hvv').trans
          (congrArg (fun L => L v') c2).symm)
    exact Prod.ext (Manifold.injective_mfderiv_coe_sphere (m := 3) z.1 e1)
      (Manifold.injective_mfderiv_subtypeVal_Icc z.2 e2)
  have hcy : MDifferentiableAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) cyl z :=
    (contMDiffAt_cyl hz).mdifferentiableAt (by simp)
  intro v v' hvv'
  apply hinj
  apply (bijective_mfderiv_chart pos (cylVec z)).1
  have h3 := mfderiv_val_comp hcy
  rw [show (fun y => (cyl y : Ambient)) = chart pos ∘ cylVec from funext val_cyl,
    mfderiv_comp z ((contMDiff_chart pos _).mdifferentiableAt (by simp)) hc] at h3
  exact ((congrArg (fun L => L v) h3).trans (congrArg
    (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) (cyl z)) hvv')).trans
      (congrArg (fun L => L v') h3).symm

end FloerAnalysis.UnknotTrace
