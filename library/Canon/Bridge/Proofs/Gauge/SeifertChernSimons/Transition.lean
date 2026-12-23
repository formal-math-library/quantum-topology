import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.BlockCoords
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic

/-!
# The change of coordinates between the solid tori and the pants of Seifert blocks

In the coordinates of the models the pants of Seifert blocks have their holes at `∓2` and the
outer end centred at `-2`.  A point of polar coordinates `(r, μ, λ)`, `0 < r < 2`, of the `i`-th
solid torus lies near the `i`-th end, at the angle `±(β μ + b λ)` about its centre and the height
`α μ + a λ`, all in turns.

## Main definitions and results

* `Gauge.pantsChart`, `Gauge.coreChart`, `Gauge.shellChart`, `Gauge.shellTransition`.
* `Gauge.shellTransition_mem_end`, `Gauge.angle_fderiv_shellTransition`.
-/

noncomputable section

open Set Filter Manifold3 Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology

namespace Gauge

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) 1 N] {o : Manifold.Orientation (𝓡 3) N} {α β a b : Fin 3 → ℤ}

/-- The pants in the coordinates of the model. -/
def pantsChart (B : SeifertBlocks o α β a b) (t : Fin 3 → ℝ) : N :=
  B.pants (blockChart (3 / 16) (3 / 8) t)

/-- A solid torus in the coordinates of the model. -/
def coreChart (B : SeifertBlocks o α β a b) (i : Fin 3) (t : Fin 3 → ℝ) : N :=
  B.torus i (blockChart (1 / 4) 0 t)

/-- A solid torus in polar coordinates. -/
def shellChart (B : SeifertBlocks o α β a b) (i : Fin 3) (p : Fin 3 → ℝ) : N :=
  coreChart B i (polarChart p)

/-- The centres of the three ends. -/
def endCentre : Fin 3 → ℂ := ![-2, -2, 2]

/-- The senses in which the boundary circles run about the centres. -/
def endSign : Fin 3 → ℝ := ![1, -1, -1]

/-- The distance from the centre at the radius `r` in a solid torus. -/
def endRadius (i : Fin 3) (r : ℝ) : ℝ :=
  16 / 3 * ![outerRadius (Real.log (r / 4)), innerRadius (Real.log (r / 4)),
    innerRadius (Real.log (r / 4))] i

/-- The point of the pants coordinates with the polar coordinates `p` in the `i`-th torus. -/
def shellPoint (α β a b : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℝ) : ℂ × ℝ :=
  (endCentre i + endRadius i (p 0) • Complex.exp
      ((2 * Real.pi * endSign i * ((β i : ℝ) * p 1 + (b i : ℝ) * p 2) : ℝ) * Complex.I),
    (α i : ℝ) * p 1 + (a i : ℝ) * p 2)

/-- The point as a triple. -/
def shellTransition (α β a b : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(shellPoint α β a b i p).1.re, (shellPoint α β a b i p).1.im, (shellPoint α β a b i p).2]

theorem planeProj_shellTransition (i : Fin 3) (p : Fin 3 → ℝ) :
    planeProj (shellTransition α β a b i p) = (shellPoint α β a b i p).1 :=
  Complex.ext (by simp [planeProj, shellTransition]) (by simp [planeProj, shellTransition])

theorem shellTransition_two (i : Fin 3) (p : Fin 3 → ℝ) :
    shellTransition α β a b i p 2 = (α i : ℝ) * p 1 + (a i : ℝ) * p 2 := by
  simp [shellTransition, shellPoint]

theorem blockChart_shellTransition (i : Fin 3) (p : Fin 3 → ℝ) :
    blockChart (3 / 16) (3 / 8) (shellTransition α β a b i p) =
      ((α i : ℝ) * (2 * Real.pi * p 1) + (a i : ℝ) * (2 * Real.pi * p 2),
        ring i (Real.log (p 0 / 4))
          ((β i : ℝ) * (2 * Real.pi * p 1) + (b i : ℝ) * (2 * Real.pi * p 2))) := by
  refine Prod.ext ?_ ?_
  · simp [blockChart, shellTransition_two]
    ring
  · simp only [blockChart, planeProj_shellTransition, shellPoint]
    fin_cases i <;>
    · simp [endCentre, endSign, endRadius, ring]
      ring_nf

/-- **The solid tori meet the pants through the transition.** -/
theorem shellChart_eq (B : SeifertBlocks o α β a b) (i : Fin 3) {p : Fin 3 → ℝ} (hp : 0 < p 0) :
    shellChart B i p = pantsChart B (shellTransition α β a b i p) := by
  rw [pantsChart, blockChart_shellTransition, ← B.torus_exp, shellChart, coreChart, blockChart,
    polarChart_two, planeProj_polarChart, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (by positivity), smul_smul, add_zero, Complex.real_smul]
  congr 3
  push_cast
  ring

theorem shellTransition_mem_domain (i : Fin 3) (p : Fin 3 → ℝ) :
    (blockChart (3 / 16) (3 / 8) (shellTransition α β a b i p)).2 ∈ domain := by
  rw [blockChart_shellTransition]
  exact ring_mem_domain _ _ _

theorem endRadius_pos (i : Fin 3) (r : ℝ) : 0 < endRadius i r := by
  have h1 := (innerRadius_mem (Real.log (r / 4))).1
  have h2 := (outerRadius_mem (Real.log (r / 4))).1
  fin_cases i <;> simp [endRadius] <;> linarith

/-- Small radii lie near the ends. -/
theorem endRadius_bounds {r : ℝ} (h0 : 0 < r) (h2 : r < 2) :
    12 < endRadius 0 r ∧ endRadius 1 r < 19 / 20 ∧ endRadius 2 r < 19 / 20 := by
  set u := Real.log (r / 4)
  have he : Real.exp u = r / 4 := Real.exp_log (by positivity)
  have hs : (2 : ℝ) < √(8 + 8 * (r / 4) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hin : innerRadius u < 57 / 320 := by
    rw [innerRadius, he, div_lt_iff₀ (by positivity)]
    have h1 : √(8 + 8 * (r / 4) ^ 2) = 2 * √(2 * (1 + (r / 4) ^ 2)) := by
      rw [show 8 + 8 * (r / 4) ^ 2 = 2 ^ 2 * (2 * (1 + (r / 4) ^ 2)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [← h1]
    have h3 : 2.82 < √(8 + 8 * (r / 4) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith
    nlinarith
  have hout : 9 / 4 < outerRadius u := by
    rw [outerRadius, he]
    have : (9 / 16 : ℝ) < √((1 + (r / 4) ^ 2) / (1 + 7 * (r / 4) ^ 2)) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp [endRadius, ← show u = Real.log (r / 4) from rfl] <;> linarith

theorem norm_shellPoint_sub (i : Fin 3) (p : Fin 3 → ℝ) :
    ‖(shellPoint α β a b i p).1 - endCentre i‖ = endRadius i (p 0) := by
  rw [shellPoint, add_sub_cancel_left, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_pos (endRadius_pos _ _)]

/-- The region of the ends: where the pants model is abelian and the three ends are apart. -/
def endRegion : Fin 3 → Set ℂ :=
  ![{z | 12 < ‖z + 2‖}, {z | ‖z + 2‖ < 19 / 20}, {z | ‖z - 2‖ < 19 / 20}]

theorem shellTransition_mem_end (i : Fin 3) {p : Fin 3 → ℝ} (h0 : 0 < p 0) (h2 : p 0 < 2) :
    planeProj (shellTransition α β a b i p) ∈ endRegion i := by
  have h := norm_shellPoint_sub (α := α) (β := β) (a := a) (b := b) i p
  obtain ⟨b0, b1, b2⟩ := endRadius_bounds h0 h2
  rw [planeProj_shellTransition]
  fin_cases i <;> simp [endRegion, endCentre] at h ⊢ <;> linarith

theorem contDiffAt_shellPoint (i : Fin 3) {p : Fin 3 → ℝ} (h0 : 0 < p 0) :
    ContDiffAt ℝ ∞ (fun q => shellPoint α β a b i q) p := by
  have hu : ContDiffAt ℝ ∞ (fun q : Fin 3 → ℝ => Real.log (q 0 / 4)) p :=
    ((contDiff_apply ℝ ℝ 0).div_const 4).contDiffAt.log (by positivity)
  have he : ContDiffAt ℝ ∞ (fun q : Fin 3 → ℝ => Real.exp (Real.log (q 0 / 4))) p := hu.exp
  have hR : ContDiffAt ℝ ∞ (fun q : Fin 3 → ℝ => endRadius i (q 0)) p := by
    have hin : ContDiffAt ℝ ∞ (fun q : Fin 3 → ℝ => innerRadius (Real.log (q 0 / 4))) p :=
      he.div (contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_const.add (he.pow 2))).sqrt
        (by positivity))) (by positivity)
    have hout : ContDiffAt ℝ ∞ (fun q : Fin 3 → ℝ => outerRadius (Real.log (q 0 / 4))) p :=
      (contDiffAt_const (c := (4 : ℝ))).mul ((((contDiffAt_const (c := (1 : ℝ))).add
        (he.pow 2)).div ((contDiffAt_const (c := (1 : ℝ))).add
          ((contDiffAt_const (c := (7 : ℝ))).mul (he.pow 2))) (by positivity)).sqrt
        (by simp only [Pi.div_apply]; positivity))
    unfold endRadius
    fin_cases i
    exacts [contDiffAt_const.mul hout, contDiffAt_const.mul hin, contDiffAt_const.mul hin]
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun q : Fin 3 → ℝ => q i) p := fun i =>
    (contDiff_apply ℝ ℝ i).contDiffAt
  refine ContDiffAt.prodMk (contDiffAt_const.add (hR.smul (ContDiffAt.cexp
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p ?_).mul contDiffAt_const)))) ?_
  · exact contDiffAt_const.mul ((contDiffAt_const.mul (hc 1)).add (contDiffAt_const.mul (hc 2)))
  · exact (contDiffAt_const.mul (hc 1)).add (contDiffAt_const.mul (hc 2))

theorem contDiffAt_shellTransition (i : Fin 3) {p : Fin 3 → ℝ} (h0 : 0 < p 0) :
    ContDiffAt ℝ ∞ (shellTransition α β a b i) p := by
  have h := contDiffAt_shellPoint (α := α) (β := β) (a := a) (b := b) i h0
  refine contDiffAt_pi.2 fun j => ?_
  fin_cases j
  exacts [Complex.reCLM.contDiff.contDiffAt.comp p h.fst,
    Complex.imCLM.contDiff.contDiffAt.comp p h.fst, h.snd]

/-- The derivative of the height and of the angle about the centre along the transition. -/
theorem angle_fderiv_shellTransition (i : Fin 3) {p : Fin 3 → ℝ} (h0 : 0 < p 0)
    (v : Fin 3 → ℝ) :
    (planeProj (fderiv ℝ (shellTransition α β a b i) p v) /
        (planeProj (shellTransition α β a b i p) - endCentre i)).im =
      2 * Real.pi * endSign i * ((β i : ℝ) * v 1 + (b i : ℝ) * v 2) ∧
    fderiv ℝ (shellTransition α β a b i) p v 2 = (α i : ℝ) * v 1 + (a i : ℝ) * v 2 := by
  have hT := (contDiffAt_shellTransition (α := α) (β := β) (a := a) (b := b) i h0).differentiableAt
    (by simp)
  have hproj : ∀ j, HasFDerivAt (fun q : Fin 3 → ℝ => q j)
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) p := fun j => hasFDerivAt_apply j p
  constructor
  · set θ := fun q : Fin 3 → ℝ =>
      2 * Real.pi * endSign i * ((β i : ℝ) * q 1 + (b i : ℝ) * q 2)
    have hθ : HasFDerivAt θ ((2 * Real.pi * endSign i) •
        ((β i : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          (b i : ℝ) • ContinuousLinearMap.proj 2)) p :=
      (((hproj 1).const_mul _).add ((hproj 2).const_mul _)).const_mul _
    have hR : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => endRadius i (q 0)) p := by
      have h : DifferentiableAt ℝ (fun q => ‖(shellPoint α β a b i q).1 - endCentre i‖) p :=
        (((contDiffAt_shellPoint i h0).fst.differentiableAt (by simp)).sub_const _).norm ℝ
          (norm_pos_iff.1 (by rw [norm_shellPoint_sub]; exact endRadius_pos _ _))
      simpa only [norm_shellPoint_sub] using h
    have hE : HasFDerivAt (fun q => Complex.exp ((θ q : ℂ) * Complex.I)) _ p :=
      ((Complex.ofRealCLM.hasFDerivAt.comp p hθ).mul_const Complex.I).cexp
    have hz : HasFDerivAt (fun q => (shellPoint α β a b i q).1) _ p :=
      (hR.hasFDerivAt.smul hE).const_add (endCentre i)
    have hP : HasFDerivAt (fun q => (shellPoint α β a b i q).1)
        (planeProj.comp (fderiv ℝ (shellTransition α β a b i) p)) p :=
      (planeProj.hasFDerivAt.comp p hT.hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun q => (planeProj_shellTransition i q).symm)
    rw [← ContinuousLinearMap.comp_apply, ← hz.unique hP, planeProj_shellTransition]
    have hne : (endRadius i (p 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (endRadius_pos _ _).ne'
    have hexp := Complex.exp_ne_zero ((θ p : ℂ) * Complex.I)
    simp only [shellPoint, add_sub_cancel_left, ← show θ p = 2 * Real.pi * endSign i *
      ((β i : ℝ) * p 1 + (b i : ℝ) * p 2) from rfl, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Complex.real_smul,
      Complex.ofRealCLM_apply]
    rw [show ∀ (R e x y : ℂ), R ≠ 0 → e ≠ 0 → (R * x + y * e) / (R * e) = x / e + y / R from
      fun R e x y hR he => by field_simp, Complex.add_im]
    · simp [hexp]
    · exact hne
    · exact hexp
  · have h2 : HasFDerivAt (fun q => shellTransition α β a b i q 2)
        ((α i : ℝ) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          (a i : ℝ) • ContinuousLinearMap.proj 2) p :=
      (((hproj 1).const_mul _).add ((hproj 2).const_mul _)).congr_of_eventuallyEq
        (.of_forall fun q => shellTransition_two i q)
    have e := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v)
      (h2.unique (hasFDerivAt_pi'.1 hT.hasFDerivAt 2))
    simpa using e.symm

end Gauge

end
