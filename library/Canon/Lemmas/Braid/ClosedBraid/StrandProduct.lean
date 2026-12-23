/-
A smooth complex function on Euclidean 3-space whose zero set is a closed braid.
-/
import Canon.Lemmas.BranchedCover.SphereStrands
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.Braid.ConfLoop
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The strand product of a closed braid

The half-planes that start at the vertical axis of `ℝ³` carry the complex coordinate
`V = |X|² - 1 - 2 i X₃` (`Braid.ClosedBraid.pageCoord`): in the radius `ρ` and the height `h` it
is `ρ² + h² - 1 - 2 i h` (`Braid.ClosedBraid.pageMap`), injective on every half-plane, and it
extends smoothly over the axis.

Let `P k`, for `k` in `Fin n`, be smooth strands, given by their radius and height at the angle
`θ`, pairwise distinct at every angle, at distance at least `1` from the axis, and permuted by a
full turn: `P k (θ + 2π) = P (σ k) θ`.  The function
`Φ X = ∏ (V X - c (ρ²) V (P k θ))` (`Braid.ClosedBraid.strandProduct`), with `θ` the angle of `X`
and `c` a cut-off function that is `0` near the axis and `1` from the radius `1 / 2` on, is
smooth on `ℝ³`, because the product does not change when the strands are permuted; it vanishes
exactly at the points of the strands; and far away it has positive real part
(`Braid.ClosedBraid.exists_contDiff_strandProduct`).

For the strands of a closed braid `L`, any smooth function that is given by this product off
the axis and has no zero near the axis vanishes exactly on `L`, and along `L` its differential
`dΦ` is onto `ℂ` and compatible with the direction of `L`:
`det (a, b, L') = κ Im (conj (dΦ a) dΦ b)` with `κ > 0`
(`Braid.ClosedBraid.eq_zero_iff_and_det_eq`).
-/

open scoped ContDiff Topology Manifold ComplexConjugate
open Set Filter

noncomputable section

namespace Braid

namespace ClosedBraid

variable {n : ℕ} {P : Fin n → ℝ → ℝ × ℝ} {σ : Equiv.Perm (Fin n)}

/-! ### The complex coordinate of the half-planes -/

/-- The complex coordinate of the half-plane of radius and height: the point at distance `ρ`
from the axis and height `h` goes to `ρ² + h² - 1 - 2 h i`. -/
def pageMap (p : ℝ × ℝ) : ℂ :=
  ⟨p.1 ^ 2 + p.2 ^ 2 - 1, -2 * p.2⟩

/-- The complex function `V X = |X|² - 1 - 2 i X₃` on `ℝ³`, which restricts to the complex
coordinate `pageMap` on every half-plane that starts at the vertical axis. -/
def pageCoord (X : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1, -2 * X 2⟩

/-- In cylindrical coordinates the function `V` is the complex coordinate of the half-plane. -/
theorem pageCoord_cyl (p : ℝ × ℝ) (θ : ℝ) : pageCoord (cyl p θ) = pageMap p := by
  apply Complex.ext
  · simp only [pageCoord, pageMap, cyl_apply_zero, cyl_apply_one, cyl_apply_two]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · simp only [pageCoord, pageMap, cyl_apply_two]

/-- The complex coordinate of a half-plane is injective on the open half-plane. -/
theorem pageMap_injOn : InjOn pageMap {p : ℝ × ℝ | 0 < p.1} := by
  intro p hp q hq h
  have him : p.2 = q.2 := by
    have := congrArg Complex.im h
    simp only [pageMap] at this
    linarith
  have hre : p.1 ^ 2 = q.1 ^ 2 := by
    have := congrArg Complex.re h
    simp only [pageMap] at this
    rw [him] at this
    linarith
  have h1 : p.1 = q.1 := by
    have hp' : (0 : ℝ) < p.1 := hp
    have hq' : (0 : ℝ) < q.1 := hq
    nlinarith
  exact Prod.ext h1 him

/-- The complex coordinate of a half-plane is a smooth function of the radius and the height. -/
theorem contDiff_pageMap : ContDiff ℝ ∞ pageMap := by
  have h : pageMap = fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm
      (p.1 ^ 2 + p.2 ^ 2 - 1, -2 * p.2) := by
    funext p
    apply Complex.ext <;> simp [pageMap]
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const).prodMk
      (contDiff_const.mul contDiff_snd))

/-- The function `V` is smooth on `ℝ³`. -/
theorem contDiff_pageCoord : ContDiff ℝ ∞ pageCoord := by
  have h : pageCoord = fun X : EuclideanSpace ℝ (Fin 3) => Complex.equivRealProdCLM.symm
      (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1, -2 * X 2) := by
    funext X
    apply Complex.ext <;> simp [pageCoord]
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun X : EuclideanSpace ℝ (Fin 3) => X i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).sub contDiff_const).prodMk
      (contDiff_const.mul (hc 2)))

/-- The differential of the complex coordinate of a half-plane at the point of radius `p.1` and
height `p.2`: the vector `(a, b)` goes to `2 (p.1 a + p.2 b) - 2 b i`. -/
def pageMapDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    (((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The values of the differential of the complex coordinate of a half-plane. -/
theorem pageMapDeriv_apply (p q : ℝ × ℝ) :
    pageMapDeriv p q = ⟨2 * p.1 * q.1 + 2 * p.2 * q.2, -2 * q.2⟩ := by
  apply Complex.ext <;> simp [pageMapDeriv]

/-- The complex coordinate of a half-plane is differentiable, with the differential
`pageMapDeriv`. -/
theorem hasFDerivAt_pageMap (p : ℝ × ℝ) : HasFDerivAt pageMap (pageMapDeriv p) p := by
  have h : pageMap = fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm
      (p.1 ^ 2 + p.2 ^ 2 - 1, -2 * p.2) := by
    funext p
    apply Complex.ext <;> simp [pageMap]
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 - 1)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
    have := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)).sub_const 1
    refine this.congr_fderiv ?_
    ext <;> simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => -2 * q.2)
      ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (-2)
  rw [h]
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (h1.prodMk h2)

/-! ### The cut-off near the axis -/

/-- A smooth cut-off function of the squared distance to the axis: `0` up to `1 / 8` and `1`
from `1 / 4` on. -/
def axisCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (8 * x - 1)

/-- The cut-off function is smooth. -/
theorem contDiff_axisCutoff : ContDiff ℝ ∞ axisCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The cut-off function vanishes up to `1 / 8`. -/
theorem axisCutoff_of_le {x : ℝ} (h : x ≤ 1 / 8) : axisCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off function is `1` from `1 / 4` on. -/
theorem axisCutoff_of_ge {x : ℝ} (h : 1 / 4 ≤ x) : axisCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off function is nonnegative. -/
theorem axisCutoff_nonneg (x : ℝ) : 0 ≤ axisCutoff x :=
  Real.smoothTransition.nonneg _

/-- The cut-off function is at most `1`. -/
theorem axisCutoff_le_one (x : ℝ) : axisCutoff x ≤ 1 :=
  Real.smoothTransition.le_one _

/-! ### The strand product -/

/-- The strand product of the strands `P k`: the product over the strands of the differences
`V X - c V (P k θ)`, where `V` is the complex coordinate of the half-planes, `θ` the angle of `X`
around the vertical axis and `c` the cut-off function at the squared distance of `X` to the
axis. -/
def strandProduct (P : Fin n → ℝ → ℝ × ℝ) (X : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∏ k, (pageCoord X - axisCutoff (X 0 ^ 2 + X 1 ^ 2) • pageMap (P k (Complex.arg ⟨X 0, X 1⟩)))

/-- The strand product may be computed with any angle of the point: if `X` lies at the distance
`r > 0` from the axis at the angle `θ`, its strand product is the product of the differences
`V X - c (r²) V (P k θ)`. -/
theorem strandProduct_eq (hσ : ∀ k θ, P k (θ + 2 * Real.pi) = P (σ k) θ)
    {X : EuclideanSpace ℝ (Fin 3)} {r θ : ℝ} (hr : 0 < r) (h0 : X 0 = r * Real.cos θ)
    (h1 : X 1 = r * Real.sin θ) :
    strandProduct P X = ∏ k, (pageCoord X - axisCutoff (r ^ 2) • pageMap (P k θ)) := by
  have hz : (⟨X 0, X 1⟩ : ℂ) = (r : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp [h0, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    · simp [h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm : ‖(⟨X 0, X 1⟩ : ℂ)‖ = r := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hexp : Complex.exp (Complex.arg ⟨X 0, X 1⟩ * Complex.I) =
      Complex.exp (θ * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (⟨X 0, X 1⟩ : ℂ)
    rw [hnorm] at h
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    apply mul_left_cancel₀ hr'
    rw [h, hz]
  have hsq : X 0 ^ 2 + X 1 ^ 2 = r ^ 2 := by
    rw [h0, h1]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  unfold strandProduct
  rw [hsq]
  exact BranchedCover.prod_sub_smul_eq_of_exp_eq (β := fun k θ => pageMap (P k θ)) (σ := σ)
    (fun k θ => by rw [hσ]) hexp (pageCoord X) (axisCutoff (r ^ 2))

/-- The strand product at the point of radius and height `p` of the half-plane at the angle
`θ`. -/
theorem strandProduct_cyl (hσ : ∀ k θ, P k (θ + 2 * Real.pi) = P (σ k) θ) {p : ℝ × ℝ}
    (hp : 0 < p.1) (θ : ℝ) :
    strandProduct P (cyl p θ) = ∏ k, (pageMap p - axisCutoff (p.1 ^ 2) • pageMap (P k θ)) := by
  rw [strandProduct_eq hσ hp (cyl_apply_zero p θ) (cyl_apply_one p θ), pageCoord_cyl]

/-- Near the axis the strand product is the power `V ^ n` of the complex coordinate. -/
theorem strandProduct_of_sq_add_sq_le (P : Fin n → ℝ → ℝ × ℝ) {X : EuclideanSpace ℝ (Fin 3)}
    (h : X 0 ^ 2 + X 1 ^ 2 ≤ 1 / 8) : strandProduct P X = pageCoord X ^ n := by
  simp [strandProduct, axisCutoff_of_le h]

/-- Every point of `ℝ³` is given in cylindrical coordinates by its distance to the axis, its
height and the argument of its horizontal part. -/
theorem eq_cyl_arg (X : EuclideanSpace ℝ (Fin 3)) :
    X = cyl (Real.sqrt (X 0 ^ 2 + X 1 ^ 2), X 2) (Complex.arg ⟨X 0, X 1⟩) := by
  have hn : ‖(⟨X 0, X 1⟩ : ℂ)‖ = Real.sqrt (X 0 ^ 2 + X 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    ring
  ext i
  fin_cases i
  · show X 0 = Real.sqrt (X 0 ^ 2 + X 1 ^ 2) * Real.cos (Complex.arg ⟨X 0, X 1⟩)
    rw [← hn, Complex.norm_mul_cos_arg]
  · show X 1 = Real.sqrt (X 0 ^ 2 + X 1 ^ 2) * Real.sin (Complex.arg ⟨X 0, X 1⟩)
    rw [← hn, Complex.norm_mul_sin_arg]
  · rfl

/-- **The zero set of the strand product** consists of the points of the strands, when these
stay at distance at least `1` from the axis. -/
theorem strandProduct_eq_zero_iff (hσ : ∀ k θ, P k (θ + 2 * Real.pi) = P (σ k) θ)
    (h1 : ∀ k θ, 1 ≤ (P k θ).1) {X : EuclideanSpace ℝ (Fin 3)} :
    strandProduct P X = 0 ↔ ∃ (k : Fin n) (θ : ℝ), X = cyl (P k θ) θ := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h
    set θ₀ : ℝ := Complex.arg ⟨X 0, X 1⟩ with hθ₀
    set c : ℝ := axisCutoff (X 0 ^ 2 + X 1 ^ 2) with hc
    have hq1 : 1 ≤ (P k θ₀).1 := h1 k θ₀
    have hc0 : 0 ≤ c := axisCutoff_nonneg _
    have hc1 : c ≤ 1 := axisCutoff_le_one _
    rw [sub_eq_zero] at hk
    have hre : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1 = c * ((P k θ₀).1 ^ 2 + (P k θ₀).2 ^ 2 - 1) := by
      have := congrArg Complex.re hk
      simpa [pageCoord, pageMap] using this
    have him : X 2 = c * (P k θ₀).2 := by
      have := congrArg Complex.im hk
      simp only [pageCoord, pageMap, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at this
      linarith
    have hs : 1 ≤ X 0 ^ 2 + X 1 ^ 2 := by
      have h2 : X 0 ^ 2 + X 1 ^ 2 = 1 + c * ((P k θ₀).1 ^ 2 - 1) +
          c * (1 - c) * (P k θ₀).2 ^ 2 := by
        rw [him] at hre
        linarith
      have h3 : 0 ≤ c * ((P k θ₀).1 ^ 2 - 1) := mul_nonneg hc0 (by nlinarith)
      have h4 : 0 ≤ c * (1 - c) * (P k θ₀).2 ^ 2 :=
        mul_nonneg (mul_nonneg hc0 (by linarith)) (sq_nonneg _)
      linarith
    have hc' : c = 1 := axisCutoff_of_ge (by linarith)
    rw [hc', one_mul] at hre him
    have hsq : X 0 ^ 2 + X 1 ^ 2 = (P k θ₀).1 ^ 2 := by
      rw [him] at hre
      linarith
    refine ⟨k, θ₀, ?_⟩
    have hX := eq_cyl_arg X
    rw [hsq, Real.sqrt_sq (by linarith), him] at hX
    exact hX
  · rintro ⟨k, θ, rfl⟩
    have hpos : 0 < (P k θ).1 := lt_of_lt_of_le one_pos (h1 k θ)
    rw [strandProduct_cyl hσ hpos θ]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [axisCutoff_of_ge (by nlinarith [h1 k θ]), one_smul, sub_self]

/-- **The strand product is smooth** on all of `ℝ³`.  Near the axis it is a power of the
complex coordinate; off the axis the angle has smooth local branches, and the product is the
same for all of them. -/
theorem contDiff_strandProduct (hP : ∀ k, ContDiff ℝ ∞ (P k))
    (hσ : ∀ k θ, P k (θ + 2 * Real.pi) = P (σ k) θ) : ContDiff ℝ ∞ (strandProduct P) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun X : EuclideanSpace ℝ (Fin 3) => X i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have hsq : ContDiff ℝ ∞ fun X : EuclideanSpace ℝ (Fin 3) => X 0 ^ 2 + X 1 ^ 2 :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  rw [contDiff_iff_contDiffAt]
  intro X₀
  by_cases h : X₀ 0 ^ 2 + X₀ 1 ^ 2 < 1 / 8
  · have hU : {X : EuclideanSpace ℝ (Fin 3) | X 0 ^ 2 + X 1 ^ 2 < 1 / 8} ∈ 𝓝 X₀ :=
      (isOpen_lt hsq.continuous continuous_const).mem_nhds h
    refine ((contDiff_pageCoord.pow n).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hU] with X hX
    exact strandProduct_of_sq_add_sq_le P (le_of_lt hX)
  · push Not at h
    set φ : ℝ := Complex.arg ⟨X₀ 0, X₀ 1⟩ with hφ
    set e : ℂ := Complex.exp (-(φ * Complex.I)) with he
    set g : EuclideanSpace ℝ (Fin 3) → ℂ := fun X => (⟨X 0, X 1⟩ : ℂ) * e with hg
    have hgc : ContDiff ℝ ∞ g := by
      have h' : g = fun X : EuclideanSpace ℝ (Fin 3) =>
          Complex.equivRealProdCLM.symm (X 0, X 1) * e := by
        funext X
        simp only [hg]
        congr 1
      rw [h']
      exact (Complex.equivRealProdCLM.symm.contDiff.comp ((hc 0).prodMk (hc 1))).mul
        contDiff_const
    have hz₀ : (⟨X₀ 0, X₀ 1⟩ : ℂ) ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.re h0
      have h2 := congrArg Complex.im h0
      simp only [Complex.zero_re, Complex.zero_im] at h1 h2
      rw [h1, h2] at h
      norm_num at h
    have hg₀ : g X₀ = (‖(⟨X₀ 0, X₀ 1⟩ : ℂ)‖ : ℂ) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (⟨X₀ 0, X₀ 1⟩ : ℂ)
      simp only [hg, he]
      nth_rewrite 1 [← h1]
      rw [mul_assoc, ← Complex.exp_add, ← hφ, add_neg_cancel, Complex.exp_zero, mul_one]
    have hmem₀ : g X₀ ∈ Complex.slitPlane := by
      rw [hg₀]
      exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hz₀)
    have hV : g ⁻¹' Complex.slitPlane ∈ 𝓝 X₀ :=
      (Complex.isOpen_slitPlane.preimage hgc.continuous).mem_nhds hmem₀
    set ang : EuclideanSpace ℝ (Fin 3) → ℝ := fun X => φ + (Complex.log (g X)).im with hang
    have hangc : ContDiffAt ℝ ∞ ang X₀ := by
      have hlog : ContDiffAt ℝ ∞ (fun X => Complex.log (g X)) X₀ :=
        ((Complex.contDiffAt_log hmem₀).restrict_scalars ℝ).comp X₀ hgc.contDiffAt
      exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp X₀ hlog)
    have hloc : ∀ X ∈ g ⁻¹' Complex.slitPlane, strandProduct P X =
        ∏ k, (pageCoord X - axisCutoff (X 0 ^ 2 + X 1 ^ 2) • pageMap (P k (ang X))) := by
      intro X hX
      have hgX : g X ≠ 0 := Complex.slitPlane_ne_zero hX
      have hz : (⟨X 0, X 1⟩ : ℂ) ≠ 0 := fun h0 => hgX (by simp [hg, h0])
      have hr : 0 < ‖(⟨X 0, X 1⟩ : ℂ)‖ := norm_pos_iff.2 hz
      have hnorm : ‖g X‖ = ‖(⟨X 0, X 1⟩ : ℂ)‖ := by
        simp only [hg, he, norm_mul]
        rw [show -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpol : (⟨X 0, X 1⟩ : ℂ) =
          (‖(⟨X 0, X 1⟩ : ℂ)‖ : ℂ) * Complex.exp ((ang X : ℝ) * Complex.I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (g X)
        rw [hnorm] at h1
        have h2 : (⟨X 0, X 1⟩ : ℂ) = g X * Complex.exp (φ * Complex.I) := by
          simp only [hg, he]
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
        have h3 : Complex.exp ((ang X : ℝ) * Complex.I) =
            Complex.exp (Complex.arg (g X) * Complex.I) * Complex.exp (φ * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          simp only [hang, Complex.log_im]
          push_cast
          ring
        rw [h3, ← mul_assoc, h1]
        exact h2
      have h0 : X 0 = ‖(⟨X 0, X 1⟩ : ℂ)‖ * Real.cos (ang X) := by
        have := congrArg Complex.re hpol
        rw [Complex.exp_mul_I] at this
        simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using this
      have h1 : X 1 = ‖(⟨X 0, X 1⟩ : ℂ)‖ * Real.sin (ang X) := by
        have := congrArg Complex.im hpol
        rw [Complex.exp_mul_I] at this
        simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using this
      rw [strandProduct_eq hσ hr h0 h1, Complex.sq_norm, Complex.normSq_apply]
      simp only [pow_two]
    have hprod : ContDiffAt ℝ ∞ (fun X : EuclideanSpace ℝ (Fin 3) =>
        ∏ k, (pageCoord X - axisCutoff (X 0 ^ 2 + X 1 ^ 2) • pageMap (P k (ang X)))) X₀ := by
      refine contDiffAt_prod fun k _ => ?_
      refine contDiff_pageCoord.contDiffAt.sub (ContDiffAt.fun_smul ?_ ?_)
      · exact (contDiff_axisCutoff.comp hsq).contDiffAt
      · exact (contDiff_pageMap.comp (hP k)).contDiffAt.comp X₀ hangc
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [hV] with X hX
    exact hloc X hX

/-! ### The strand product far away -/

/-- Continuous strands that are permuted by a full turn have bounded complex coordinates. -/
theorem exists_norm_pageMap_le (hP : ∀ k, Continuous (P k))
    (hσ : ∀ k θ, P k (θ + 2 * Real.pi) = P (σ k) θ) :
    ∃ B : ℝ, ∀ k θ, ‖pageMap (P k θ)‖ ≤ B := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  let h : ℝ → ℝ := fun θ => ∑ k, ‖pageMap (P k θ)‖
  have hcont : Continuous h := continuous_finsetSum _ fun k _ =>
    (contDiff_pageMap.continuous.comp (hP k)).norm
  have hper : Function.Periodic h (2 * Real.pi) := fun θ => by
    show ∑ k, ‖pageMap (P k (θ + 2 * Real.pi))‖ = ∑ k, ‖pageMap (P k θ)‖
    simp_rw [hσ]
    exact Equiv.sum_comp σ fun k => ‖pageMap (P k θ)‖
  obtain ⟨θ₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMaxOn
    ⟨0, left_mem_Icc.2 hpi.le⟩ hcont.continuousOn
  refine ⟨h θ₀, fun k θ => ?_⟩
  obtain ⟨θ₁, hθ₁, hθθ₁⟩ := hper.exists_mem_Ico₀ hpi θ
  have h1 : h θ ≤ h θ₀ := by
    rw [hθθ₁]
    exact hmax (Ico_subset_Icc_self hθ₁)
  have h2 : ‖pageMap (P k θ)‖ ≤ h θ :=
    Finset.single_le_sum (f := fun k => ‖pageMap (P k θ)‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ k)
  linarith

/-- **Far away the strand product has positive real part**: it is close to the positive real
number `|X| ^ (2 n)`, relatively to its size. -/
theorem exists_forall_re_strandProduct_pos (hP : ∀ k, Continuous (P k))
    (hσ : ∀ k θ, P k (θ + 2 * Real.pi) = P (σ k) θ) :
    ∃ R : ℝ, ∀ X : EuclideanSpace ℝ (Fin 3), R ≤ ‖X‖ → 0 < (strandProduct P X).re := by
  obtain ⟨B, hB⟩ := exists_norm_pageMap_le hP hσ
  have hne : ∀ᶠ X in cocompact (EuclideanSpace ℝ (Fin 3)), 0 < ‖X‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 0)
  have hfac : ∀ k : Fin n, Tendsto (fun X : EuclideanSpace ℝ (Fin 3) =>
      (pageCoord X - axisCutoff (X 0 ^ 2 + X 1 ^ 2) • pageMap (P k (Complex.arg ⟨X 0, X 1⟩))) /
        ((‖X‖ ^ 2 : ℝ) : ℂ)) (cocompact _) (𝓝 1) := by
    intro k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : Tendsto (fun X : EuclideanSpace ℝ (Fin 3) =>
        (1 + B) * (‖X‖⁻¹) ^ 2 + 2 * ‖X‖⁻¹) (cocompact _) (𝓝 0) := by
      have hinv : Tendsto (fun X : EuclideanSpace ℝ (Fin 3) => ‖X‖⁻¹) (cocompact _) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
      have := ((hinv.pow 2).const_mul (1 + B)).add (hinv.const_mul 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun X => norm_nonneg _) ?_ hbound
    filter_upwards [hne] with X hX
    have hr2 : (0 : ℝ) < ‖X‖ ^ 2 := by positivity
    have hsum : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hW : pageCoord X - ((‖X‖ ^ 2 : ℝ) : ℂ) = ⟨-1, -2 * X 2⟩ := by
      apply Complex.ext
      · rw [Complex.sub_re, Complex.ofReal_re, hsum]
        simp only [pageCoord]
        ring
      · rw [Complex.sub_im, Complex.ofReal_im]
        simp only [pageCoord]
        ring
    have hX2 : |X 2| ≤ ‖X‖ := by
      refine abs_le_of_sq_le_sq ?_ (norm_nonneg X)
      rw [hsum]
      nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
    set c : ℝ := axisCutoff (X 0 ^ 2 + X 1 ^ 2) with hc
    set β : ℂ := pageMap (P k (Complex.arg ⟨X 0, X 1⟩)) with hβ
    have hcβ : ‖c • β‖ ≤ B := by
      rw [norm_smul, Real.norm_of_nonneg (axisCutoff_nonneg _)]
      calc c * ‖β‖ ≤ 1 * ‖β‖ :=
            mul_le_mul_of_nonneg_right (axisCutoff_le_one _) (norm_nonneg _)
        _ ≤ B := by rw [one_mul]; exact hB k _
    have hW2 : ‖(⟨-1, -2 * X 2⟩ : ℂ)‖ ≤ 1 + 2 * ‖X‖ := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [abs_neg, abs_one, abs_mul, abs_two]
      linarith
    have hrc : ((‖X‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr2.ne'
    have hsub : (pageCoord X - c • β) / ((‖X‖ ^ 2 : ℝ) : ℂ) - 1 =
        ((⟨-1, -2 * X 2⟩ : ℂ) - c • β) / ((‖X‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hW]
      field_simp
      ring
    rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg hr2.le, div_le_iff₀ hr2]
    calc ‖(⟨-1, -2 * X 2⟩ : ℂ) - c • β‖ ≤ ‖(⟨-1, -2 * X 2⟩ : ℂ)‖ + ‖c • β‖ := norm_sub_le _ _
      _ ≤ 1 + 2 * ‖X‖ + B := add_le_add hW2 hcβ
      _ = ((1 + B) * ‖X‖⁻¹ ^ 2 + 2 * ‖X‖⁻¹) * ‖X‖ ^ 2 := by
        field_simp
        ring
  have hprod : Tendsto (fun X : EuclideanSpace ℝ (Fin 3) =>
      ∏ k, ((pageCoord X - axisCutoff (X 0 ^ 2 + X 1 ^ 2) •
        pageMap (P k (Complex.arg ⟨X 0, X 1⟩))) / ((‖X‖ ^ 2 : ℝ) : ℂ))) (cocompact _) (𝓝 1) := by
    have := tendsto_finsetProd Finset.univ fun k _ => hfac k
    simpa using this
  have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hev : ∀ᶠ X in cocompact (EuclideanSpace ℝ (Fin 3)), 0 < (strandProduct P X).re := by
    filter_upwards [hne, hprod.eventually hopen] with X hX hre
    have hr2 : (0 : ℝ) < (‖X‖ ^ 2) ^ n := by positivity
    have hrc : (((‖X‖ ^ 2) ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr2.ne'
    have h1 : strandProduct P X = (((‖X‖ ^ 2) ^ n : ℝ) : ℂ) *
        ∏ k, ((pageCoord X - axisCutoff (X 0 ^ 2 + X 1 ^ 2) •
          pageMap (P k (Complex.arg ⟨X 0, X 1⟩))) / ((‖X‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Complex.ofReal_pow, mul_div_cancel₀ _ hrc]
      rfl
    rw [h1, Complex.re_ofReal_mul]
    exact mul_pos hr2 hre
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, Filter.eventually_comap,
    Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  exact ⟨R, fun X hX => hR ‖X‖ hX X rfl⟩

/-- **The strand product of a loop of configurations.**  Let `r k`, `z k` be the radii and the
heights of smooth strands around the vertical axis, pairwise distinct at every angle, at
distance at least `1` from the axis, and permuted by a full turn.  There is a smooth complex
function `Φ` on `ℝ³` that is the product of the differences of the complex coordinate of the
half-planes at the point and at the strands, at all points at distance at least `1 / 2` from the
axis; that has no zero at distance at most `1 / 2` from the axis; and that has positive real
part far away. -/
theorem exists_contDiff_strandProduct {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (h : IsConfLoop π r z) (hr : ∀ k θ, 1 ≤ r k θ) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ Φ ∧
      (∀ (p : ℝ × ℝ) (θ : ℝ), 1 / 2 ≤ p.1 →
        Φ (cyl p θ) = ∏ k, (pageMap p - pageMap (r k θ, z k θ))) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 4 → Φ x ≠ 0) ∧
      ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → 0 < (Φ x).re := by
  have hσ : ∀ k θ, (fun k θ => (r k θ, z k θ)) k (θ + 2 * Real.pi) =
      (fun k θ => (r k θ, z k θ)) (π k) θ := fun k θ =>
    Prod.ext (h.shift_r k θ) (h.shift_z k θ)
  have hP : ∀ k, ContDiff ℝ ∞ ((fun k θ => (r k θ, z k θ)) k) := fun k =>
    (h.contDiff_r k).prodMk (h.contDiff_z k)
  refine ⟨strandProduct fun k θ => (r k θ, z k θ), contDiff_strandProduct hP hσ, ?_, ?_,
    exists_forall_re_strandProduct_pos (fun k => (hP k).continuous) hσ⟩
  · intro p θ hp
    rw [strandProduct_cyl hσ (by linarith) θ, axisCutoff_of_ge (by nlinarith)]
    simp only [one_smul]
  · intro x hx h0
    obtain ⟨k, θ, rfl⟩ := (strandProduct_eq_zero_iff hσ hr).1 h0
    rw [cyl_apply_zero, cyl_apply_one] at hx
    have h1 : 1 ≤ r k θ := hr k θ
    have h2 : (r k θ * Real.cos θ) ^ 2 + (r k θ * Real.sin θ) ^ 2 = r k θ ^ 2 := by
      have h3 : (r k θ * Real.cos θ) ^ 2 + (r k θ * Real.sin θ) ^ 2 =
          r k θ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      rw [h3, Real.sin_sq_add_cos_sq, mul_one]
    have hx' : (r k θ * Real.cos θ) ^ 2 + (r k θ * Real.sin θ) ^ 2 ≤ 1 / 4 := hx
    rw [h2] at hx'
    nlinarith

/-! ### The differential along a closed braid -/

/-- **Two alternating forms that vanish on a line are proportional.**  Let `A` be a real linear
map from `ℝ³` to `ℂ` that vanishes on the vector `T`, and `u`, `v` vectors with
`det (u, v, T) ≠ 0`.  Then
`det (u, v, T) Im (conj (A a) A b) = det (a, b, T) Im (conj (A u) A v)` for all `a`, `b`. -/
theorem det_mul_im_conj_mul (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
    {u v T : EuclideanSpace ℝ (Fin 3)} (hT : A T = 0)
    (hD : (Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det ≠ 0) (a b : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det * (conj (A a) * A b).im =
      (Matrix.of ![a.ofLp, b.ofLp, T.ofLp]).det * (conj (A u) * A v).im := by
  have cram : ∀ x : EuclideanSpace ℝ (Fin 3), (Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det • x =
      (Matrix.of ![x.ofLp, v.ofLp, T.ofLp]).det • u +
        (Matrix.of ![u.ofLp, x.ofLp, T.ofLp]).det • v +
        (Matrix.of ![u.ofLp, v.ofLp, x.ofLp]).det • T := by
    intro x
    ext i
    fin_cases i <;> simp [Matrix.det_fin_three] <;> ring
  have hA : ∀ x : EuclideanSpace ℝ (Fin 3), (Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det • A x =
      (Matrix.of ![x.ofLp, v.ofLp, T.ofLp]).det • A u +
        (Matrix.of ![u.ofLp, x.ofLp, T.ofLp]).det • A v := by
    intro x
    have h := congrArg A (cram x)
    rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul, hT, smul_zero, add_zero] at h
    exact h
  have hre : ∀ x : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det * (A x).re =
        (Matrix.of ![x.ofLp, v.ofLp, T.ofLp]).det * (A u).re +
          (Matrix.of ![u.ofLp, x.ofLp, T.ofLp]).det * (A v).re := by
    intro x
    have h := congrArg Complex.re (hA x)
    simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using h
  have him : ∀ x : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det * (A x).im =
        (Matrix.of ![x.ofLp, v.ofLp, T.ofLp]).det * (A u).im +
          (Matrix.of ![u.ofLp, x.ofLp, T.ofLp]).det * (A v).im := by
    intro x
    have h := congrArg Complex.im (hA x)
    simpa only [Complex.add_im, Complex.smul_im, smul_eq_mul] using h
  refine mul_left_cancel₀ hD ?_
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  have h1 : (Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det * ((Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det *
      ((A a).re * (A b).im + -(A a).im * (A b).re)) =
      ((Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det * (A a).re) *
        ((Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det * (A b).im) -
      ((Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det * (A a).im) *
        ((Matrix.of ![u.ofLp, v.ofLp, T.ofLp]).det * (A b).re) := by ring
  rw [h1, hre a, him a, hre b, him b]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The point at the angle `θ` depends linearly on its radius and height. -/
theorem exists_clm_cyl (θ : ℝ) :
    ∃ C : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), ∀ q, C q = cyl q θ := by
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cyl (1, 0) θ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cyl (0, 1) θ), fun q => ?_⟩
  ext i
  fin_cases i <;> simp [cyl]

/-- A function that on the half-plane at the angle `θ` is the product of the differences of the
complex coordinate at the point and at the points `Q k` has, at the point `Q j`, the
differential `R • D` on the half-plane, where `D` is the differential of the complex coordinate
and `R` the product of the differences of the complex coordinates of `Q j` and the other
points. -/
theorem hasFDerivAt_comp_cyl_of_prod {Φ : EuclideanSpace ℝ (Fin 3) → ℂ} {Q : Fin n → ℝ × ℝ}
    {θ : ℝ} (hprod : ∀ p : ℝ × ℝ, 1 / 2 ≤ p.1 → Φ (cyl p θ) = ∏ k, (pageMap p - pageMap (Q k)))
    (j : Fin n) (hj : 1 / 2 < (Q j).1) :
    HasFDerivAt (fun q : ℝ × ℝ => Φ (cyl q θ))
      ((∏ k ∈ Finset.univ.erase j, (pageMap (Q j) - pageMap (Q k))) • pageMapDeriv (Q j))
      (Q j) := by
  have hU : {q : ℝ × ℝ | 1 / 2 < q.1} ∈ 𝓝 (Q j) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hj
  have ha : HasFDerivAt (fun q : ℝ × ℝ => pageMap q - pageMap (Q j))
      (pageMapDeriv (Q j)) (Q j) := (hasFDerivAt_pageMap _).sub_const _
  have hbc : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ∏ k ∈ Finset.univ.erase j, (pageMap q - pageMap (Q k)) :=
    contDiff_prod fun k _ => contDiff_pageMap.sub contDiff_const
  have hb := (hbc.differentiable (by simp) (Q j)).hasFDerivAt
  have hmul := (ha.mul hb).congr_fderiv (g' := (∏ k ∈ Finset.univ.erase j,
      (pageMap (Q j) - pageMap (Q k))) • pageMapDeriv (Q j))
    (ContinuousLinearMap.ext fun v => by simp)
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [hU] with q hq
  have hq' : (1 : ℝ) / 2 < q.1 := hq
  rw [hprod q hq'.le, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Pi.mul_apply]

/-- The radial direction, the vertical direction and the velocity of a point that winds around
the axis at angular speed `d`, at the distance `ρ` from the axis, have the determinant
`-ρ d`. -/
theorem det_cyl_deriv {Q : ℝ → ℝ × ℝ} (hQ : ContDiff ℝ ∞ Q) (d t : ℝ) :
    (Matrix.of ![(cyl (1, 0) (d * t)).ofLp, (cyl (0, 1) (d * t)).ofLp,
      (deriv (fun t : ℝ => cyl (Q (d * t)) (d * t)) t).ofLp]).det = -((Q (d * t)).1 * d) := by
  have h0 := (deriv_cyl_apply hQ d t).1
  have h1 := (deriv_cyl_apply hQ d t).2
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [h0, h1]
  simp only [cyl]
  have hcs := Real.cos_sq_add_sin_sq (d * t)
  simp
  linear_combination (-(Q (d * t)).1 * d) * hcs

/-- **Zeros and orientation of the strand product of a closed braid.**  Let `L` be the closed
braid of the word `w` and `Φ` a smooth complex function on `ℝ³` that is the product of the
differences of the complex coordinate of the half-planes at the point and at the strands, at all
points at distance at least `1 / 2` from the axis, and has no zero at distance at most `1 / 2`
from the axis.  Then `Φ` vanishes exactly on `L`, and along `L` its differential is compatible
with the direction of `L`: at the point `L c t`, with `κ > 0`,
`det (a, b, L_c'(t)) = κ Im (conj (dΦ a) dΦ b)` for all vectors `a`, `b`. -/
theorem eq_zero_iff_and_det_eq {w : List (Fin (n - 1) × Bool)} {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : IsClosedBraidFrom w f L)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hprod : ∀ (p : ℝ × ℝ) (θ : ℝ), 1 / 2 ≤ p.1 →
      Φ (cyl p θ) = ∏ k, (pageMap p - pageMap (strandPos w k θ)))
    (haxis : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 4 → Φ x ≠ 0) :
    (∀ x, Φ x = 0 ↔ x ∈ L.carrier) ∧
      ∀ c t, ∃ κ : ℝ, 0 < κ ∧ ∀ a b : EuclideanSpace ℝ (Fin 3),
        (Matrix.of ![a.ofLp, b.ofLp, (deriv (L c) t).ofLp]).det =
          κ * (conj (fderiv ℝ Φ (L c t) a) * fderiv ℝ Φ (L c t) b).im := by
  have hpos : ∀ k θ, 0 < (strandPos w k θ).1 := fun k θ =>
    lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ)
  have hzero : ∀ x, Φ x = 0 ↔ x ∈ L.carrier := by
    intro x
    rw [carrier_eq_of_strands (strandPerm w) (strandPos w) (strandPos_add_two_pi w) h.1 L h.2]
    constructor
    · intro h0
      have hx : 1 / 4 < x 0 ^ 2 + x 1 ^ 2 := by
        by_contra hle
        exact haxis x (not_lt.1 hle) h0
      have hρ : 1 / 2 ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
        rw [Real.le_sqrt' (by norm_num)]
        linarith
      have hX := eq_cyl_arg x
      rw [hX, hprod _ _ hρ] at h0
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h0
      rw [sub_eq_zero] at hk
      have hinj := pageMap_injOn (show (0 : ℝ) < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) by linarith)
        (hpos k _) hk
      exact ⟨k, Complex.arg ⟨x 0, x 1⟩, by rw [← hinj]; exact hX⟩
    · rintro ⟨k, θ, rfl⟩
      rw [hprod _ θ (by linarith [one_le_strandPos_fst w k θ])]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  refine ⟨hzero, fun c t => ?_⟩
  set d : ℝ := (Function.minimalPeriod (strandPerm w) (f c) : ℝ) with hd
  have hdpos : 0 < d := Nat.cast_pos.2 (minimalPeriod_pos (strandPerm w) (f c))
  set θ₀ : ℝ := d * t with hθ₀
  set q₀ : ℝ × ℝ := strandPos w (f c) θ₀ with hq₀
  have hx₀ : L c t = cyl q₀ θ₀ := h.2 c t
  have hLc : (L c : ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun s => cyl (strandPos w (f c) (d * s)) (d * s) := funext (h.2 c)
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := fderiv ℝ Φ (L c t) with hA
  have hΦd : HasFDerivAt Φ A (L c t) := (hΦ.differentiable (by simp) _).hasFDerivAt
  -- the differential on the half-plane through the point
  obtain ⟨C, hC⟩ := exists_clm_cyl θ₀
  have hCd : HasFDerivAt (fun q : ℝ × ℝ => cyl q θ₀) C q₀ := by
    have hfun : (fun q : ℝ × ℝ => cyl q θ₀) = C := funext fun q => (hC q).symm
    rw [hfun]
    exact C.hasFDerivAt
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ => Φ (cyl q θ₀)) (A.comp C) q₀ := by
    have hΦd' := hΦd
    rw [hx₀] at hΦd'
    exact hΦd'.comp q₀ hCd
  set R : ℂ := ∏ k ∈ Finset.univ.erase (f c), (pageMap q₀ - pageMap (strandPos w k θ₀))
    with hR
  have hpage := hasFDerivAt_comp_cyl_of_prod (Q := fun k => strandPos w k θ₀)
    (fun p hp => hprod p θ₀ hp) (f c)
    (by show 1 / 2 < (strandPos w (f c) θ₀).1; linarith [one_le_strandPos_fst w (f c) θ₀])
  have heq : A.comp C = R • pageMapDeriv q₀ := hcomp.unique hpage
  have hR0 : R ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
    rw [sub_ne_zero]
    intro hh
    exact (Finset.ne_of_mem_erase hk)
      (strandPos_injective w θ₀ (pageMap_injOn (hpos k θ₀) (hpos (f c) θ₀) hh.symm))
  have hAC : ∀ q : ℝ × ℝ, A (cyl q θ₀) = R * pageMapDeriv q₀ q := by
    intro q
    have h1 := congrArg (fun B : ℝ × ℝ →L[ℝ] ℂ => B q) heq
    simpa only [ContinuousLinearMap.comp_apply, smul_apply, hC, smul_eq_mul] using h1
  -- the velocity of the closed braid is in the kernel
  have hT : A (deriv (L c) t) = 0 := by
    have hL : HasDerivAt (L c) (deriv (L c) t) t :=
      ((L.contDiff c).differentiable (by simp) t).hasDerivAt
    have h1 : HasDerivAt (fun s => Φ (L c s)) (A (deriv (L c) t)) t :=
      hΦd.comp_hasDerivAt t hL
    have h2 : (fun s => Φ (L c s)) = fun _ => (0 : ℂ) := funext fun s =>
      (hzero _).2 (Set.mem_iUnion.2 ⟨c, Set.mem_range_self s⟩)
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const t (0 : ℂ))
  have hdet : (Matrix.of ![(cyl (1, 0) θ₀).ofLp, (cyl (0, 1) θ₀).ofLp,
      (deriv (L c) t).ofLp]).det = -(q₀.1 * d) := by
    rw [hLc]
    exact det_cyl_deriv (contDiff_strandPos w (f c)) d t
  have hη : (conj (A (cyl (1, 0) θ₀)) * A (cyl (0, 1) θ₀)).im =
      -(4 * q₀.1 * Complex.normSq R) := by
    rw [hAC, hAC, pageMapDeriv_apply, pageMapDeriv_apply]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, map_mul]
    ring
  have hq₀pos : 0 < q₀.1 := hpos (f c) θ₀
  have hN : 0 < Complex.normSq R := Complex.normSq_pos.2 hR0
  refine ⟨d / (4 * Complex.normSq R), div_pos hdpos (mul_pos (by norm_num) hN), fun a b => ?_⟩
  have hmain := det_mul_im_conj_mul A hT
    (by rw [hdet]; exact neg_ne_zero.2 (mul_pos hq₀pos hdpos).ne') a b
  rw [hdet, hη] at hmain
  rw [div_mul_eq_mul_div, eq_div_iff (mul_pos (by norm_num) hN).ne']
  apply mul_left_cancel₀ hq₀pos.ne'
  linear_combination hmain

end ClosedBraid

end Braid
