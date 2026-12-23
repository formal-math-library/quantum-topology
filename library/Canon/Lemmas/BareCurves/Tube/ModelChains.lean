/-
Lemmas only: four-chains for the three Lagrangians of the model around the standard tube.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.SheetChains
import Canon.Lemmas.BareCurves.Tube.Forms
import Canon.Lemmas.BareCurves.Tube.ModelSheets
import Canon.Lemmas.BareCurves.Tube.Room

/-!
# Four-chains for the three Lagrangians of the model

The two sheets over each of the three Lagrangians are a four-chain with the direction `modelField`.

## Main results

* `BareCurves.exists_modelChains`: the system of chains.
* `BareCurves.norm_notMem_of_modelSheet_eq`: the chains do not meet the part of the standard tube
  between the first two Lagrangians.
-/

open Manifold OpenPartialHomeomorph Set SkeinCount SkeinsOnBranes.Flat TopologicalSpace Topology
open Homfly hiding thickening
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vectors in which the sheets leave the Lagrangians. -/
private def modelNormal (t : ℝ) (j : Fin 3) (x : ℂ × ℝ × ℝ) : Fin 3 → ℂ :=
  ![![conj x.1 * modelTurn t 0 x.2.1 x.2.2, modelSlope t 2 * Complex.I, 0],
    ![-(2 * x.1 * (modelTurn t 1 x.2.1 x.2.2 * modelSlope t 2)), 1, 0],
    ![Real.exp x.2.2 * Complex.I, 0, 0]] j

private theorem hasDerivAt_univUnitBall_zero : HasDerivAt (univUnitBall : ℝ → ℝ) 1 0 := by
  have h1 : DifferentiableAt ℝ (fun x : ℝ => (√(1 + ‖x‖ ^ 2))⁻¹) 0 :=
    ((contDiff_const (c := (1 : ℝ))).add (contDiff_norm_sq ℝ) |>.sqrt
      (fun z : ℝ => by positivity) |>.inv fun z => by positivity).differentiable
        (n := ∞) (by simp) 0
  refine ((h1.hasDerivAt.mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)).congr_of_eventuallyEq
    (.of_forall fun x => univUnitBall_apply x)

private theorem hasDerivAt_modelSheet (ε t : ℝ) (j : Fin 3) (x : ℂ × ℝ × ℝ) :
    HasDerivAt (fun k => modelSheet ε j (t, k, x)) (ε • modelNormal t j x) 0 := by
  have h0 : (univUnitBall (0 : ℝ) : ℝ) = 0 := univUnitBall_apply_zero
  have hu : HasDerivAt (fun k : ℝ => ε * univUnitBall k) ε 0 := by
    simpa using hasDerivAt_univUnitBall_zero.const_mul ε
  have hk : HasDerivAt (fun k : ℝ => k ^ 2) 0 0 := by simpa using hasDerivAt_pow (𝕜 := ℝ) 2 0
  have h1 := hu.ofReal_comp
  have he {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) :
      HasDerivAt (fun k => (Real.exp (f k) : ℂ)) f' 0 := by
    simpa [hf0, -Complex.ofReal_exp] using hf.exp.ofReal_comp
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases j <;> fin_cases i
  · have h2 := (he ((hu.const_mul (modelTurn t 0 x.2.1 x.2.2)).sub hk) (by simp [h0])).const_mul
      (conj x.1)
    refine h2.congr_deriv ?_
    simp [modelNormal]
    ring
  · refine ((h1.const_mul (modelSlope t 2 : ℂ)).mul_const Complex.I |>.const_add
      (x.2.2 : ℂ)).congr_deriv ?_
    simp [modelNormal]
    ring
  · exact (hasDerivAt_const (0 : ℝ) (x.2.1 : ℂ)).congr_deriv (smul_zero (A := ℂ) ε).symm
  · have h2 := (he (hk.sub (hu.const_mul (modelTurn t 1 x.2.1 x.2.2 * modelSlope t 2)))
      (by simp [h0])).const_mul (2 * x.1)
    refine h2.congr_deriv ?_
    simp [modelNormal]
    ring
  · refine (h1.sub_const (Complex.I * x.2.2)).congr_deriv ?_
    simp [modelNormal]
  · exact (hasDerivAt_const (0 : ℝ) (-Complex.I * x.2.1)).congr_deriv (smul_zero (A := ℂ) ε).symm
  · refine ((h1.mul_const Complex.I).const_add (x.2.2 : ℂ)).cexp.congr_deriv ?_
    simp [modelNormal, h0]
    ring
  · refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      (((hk.const_add 2).mul_const x.1.re).prodMk
        (hasDerivAt_const 0 (-(x.2.1 * x.1.re + x.1.im))))).congr_deriv ?_
    simp [modelNormal]
  · refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      (((hk.const_add 2).mul_const x.1.im).prodMk
        (hasDerivAt_const 0 (x.1.re - x.2.1 * x.1.im)))).congr_deriv ?_
    simp [modelNormal]

/-- The derivative of the three Lagrangians in the direction of a rotation. -/
private theorem mfderiv_modelBrane_turn (m : thickening modelRegion) (a : ℝ) {D : Fin 3 → ℂ}
    (h : let x := ringCoord (modelRadius (modelIndex m)) m
      HasDerivAt (fun s : ℝ => modelSheet 0 (modelIndex m)
        (0, 0, Complex.exp (a * s * Complex.I) * x.1, x.2.1, x.2.2 + s)) D 0) :
    (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m
      !₂[-a * m.1 1, a * m.1 0, 1]) = D := by
  set j := modelIndex m with hj
  set l := modelRadius j
  have hl : 0 < l := modelRadius_pos j
  have hm : m.1 ∈ thickRing l := (mem_thickRing_iff m.2 j).2 rfl
  let G (p : R3) : Fin 3 → ℂ := modelSheet 0 j (0, 0, ringCoord l p)
  have hG : DifferentiableAt ℝ G m := ((contDiff_modelSheet 0 j).contDiffAt.comp m.1
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk
      (contDiffAt_ringCoord hl hm)))).differentiableAt (by simp)
  have h1 (v : R3) : (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m v) =
      fderiv ℝ G m v := by
    have h2 := (hasMFDerivAt_comp_val (A := id) (u := modelBrane) (p := m) differentiableAt_id
      (contMDiff_modelBrane.mdifferentiableAt (by simp))).mfderiv
    have h3 := (hasMFDerivAt_comp_val (u := id) (p := m) hG mdifferentiableAt_id).mfderiv
    rw [fderiv_id] at h2
    rw [mfderiv_id] at h3
    have h4 : (fun m' : thickening modelRegion => id (modelBrane m').1) =ᶠ[𝓝 m]
        fun m' => G (id m').1 := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((thickRing l).isOpen.mem_nhds hm)] with m' hm'
      have h4 : modelIndex m' = j := (mem_thickRing_iff m'.2 j).1 hm'
      exact (modelBrane_eq_modelSheet m' 0 0).trans (by rw [h4]; rfl)
    exact (DFunLike.congr_fun h2 v).symm.trans ((DFunLike.congr_fun h4.mfderiv_eq v).trans
      (DFunLike.congr_fun h3 v))
  let γ (s : ℝ) : R3 := !₂[(Complex.exp (a * s * Complex.I) * shadow m.1).re,
    (Complex.exp (a * s * Complex.I) * shadow m.1).im, m.1 2 + s]
  have hγ : HasDerivAt γ !₂[-a * m.1 1, a * m.1 0, 1] 0 := by
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (a * s * Complex.I) * shadow m.1)
        (a * Complex.I * shadow m.1) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (a : ℂ)).mul_const
        Complex.I).cexp.mul_const (shadow m.1)
      exact h3.congr_deriv (by simp)
    refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
    fin_cases i
    · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv (by simp [shadow])
    · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv (by simp [shadow])
    · exact (hasDerivAt_id 0).const_add _
  have hγs (s : ℝ) : shadow (γ s) = Complex.exp (a * s * Complex.I) * shadow m.1 := rfl
  have hγn (s : ℝ) : ‖shadow (γ s)‖ = ‖shadow m.1‖ := by
    rw [hγs, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hGγ (s : ℝ) : G (γ s) = modelSheet 0 j (0, 0, Complex.exp (a * s * Complex.I) *
      (ringCoord l m).1, (ringCoord l m).2.1, (ringCoord l m).2.2 + s) := by
    have h2 : ringCoord l (γ s) = (shadow (γ s) / ‖shadow (γ s)‖,
      univUnitBall.symm (2 * ‖shadow (γ s)‖ / l - 3), γ s 2) := rfl
    simp only [G]
    rw [h2, hγn, hγs, mul_div_assoc]
    rfl
  have hγ0 : γ 0 = m := by
    ext i
    fin_cases i <;> simp [γ, shadow]
  have h2 : HasFDerivAt G (fderiv ℝ G m) (γ 0) := by
    rw [hγ0]
    exact hG.hasFDerivAt
  exact (h1 _).trans ((h2.comp_hasDerivAt 0 hγ).unique
    (h.congr_of_eventuallyEq (.of_forall fun s => hGγ s)))

private theorem modelSheet_zero (ε t : ℝ) (j : Fin 3) (x : ℂ × ℝ × ℝ) : modelSheet ε j (t, 0, x) =
    ![![conj x.1, x.2.2, x.2.1], ![2 * x.1, -Complex.I * x.2.2, -Complex.I * x.2.1],
      ![Complex.exp x.2.2, ⟨2 * x.1.re, -(x.2.1 * x.1.re + x.1.im)⟩,
        ⟨2 * x.1.im, x.1.re - x.2.1 * x.1.im⟩]] j := by
  have h0 : (univUnitBall (0 : ℝ) : ℝ) = 0 := univUnitBall_apply_zero
  funext i
  fin_cases j <;> fin_cases i <;> simp [modelSheet, h0]

/-- The field `modelField` turns around the solid tori. -/
private theorem modelField_eq (t : ℝ) (m : thickening modelRegion) :
    let x := ringCoord (modelRadius (modelIndex m)) m
    let a := modelTurn t (modelIndex m) x.2.1 x.2.2
    (show R3 from modelField t m) = !₂[-a * m.1 1, a * m.1 0, 1] := by
  have hm := (mem_thickRing_iff m.2 _).2 rfl
  generalize modelIndex m = j at hm
  intro x a
  have h0 := norm_shadow_pos (modelRadius_pos j) hm
  have h1 : ringRadius (modelRadius j) x.2.1 = ‖shadow m.1‖ :=
    ringRadius_ringCoord (modelRadius_pos j) hm
  have h2 (y : ℝ) (hy : 2 * ‖shadow m.1‖ / modelRadius j - 3 = y) :
      y ^ 2 / (1 - y ^ 2) = x.2.1 ^ 2 := by
    have h3 := abs_lt.1 (mem_ball_zero_iff.1 (two_mul_norm_shadow_mem (modelRadius_pos j) hm))
    have h4 : x.2.1 = y / √(1 - y ^ 2) := by
      rw [div_sqrt_sub_eq, ← hy]
      rfl
    rw [h4, div_pow, Real.sq_sqrt]
    rw [hy] at h3
    nlinarith
  have h3 (b c : ℝ) (hbc : b / ‖shadow m.1‖ = c) :
      vertical + b • !₂[-(shadow m.1).im / ‖shadow m.1‖, (shadow m.1).re / ‖shadow m.1‖, 0] =
        !₂[-c * m.1 1, c * m.1 0, 1] := by
    rw [← hbc]
    ext i
    fin_cases i <;> simp [vertical, shadow] <;> ring
  replace hm : ‖shadow m.1‖ ∈ Ioo (modelRadius j) (2 * modelRadius j) := hm
  fin_cases j
  · have h4 : ‖shadow m.1‖ < 3 / 4 := hm.2.trans (by norm_num [modelRadius])
    refine (if_pos (h4.trans (by norm_num))).trans ?_
    rw [if_pos h4, if_pos h4, one_pow, div_one]
    refine h3 _ _ ?_
    rw [h2 _ (by rw [show modelRadius _ = 1 / 4 from rfl]; ring)]
    exact congrArg _ h1.symm
  · have h4 : 1 < ‖shadow m.1‖ := hm.1
    have h5 : ¬‖shadow m.1‖ < 3 / 4 := by linarith
    refine (if_pos (hm.2.trans (by norm_num [modelRadius]))).trans ?_
    rw [if_neg h5, if_neg h5]
    refine h3 _ _ ?_
    rw [h2 _ (by rw [show modelRadius _ = 1 from rfl]; ring)]
    exact congrArg _ h1.symm
  · have h4 : 4 < ‖shadow m.1‖ := hm.1
    refine (if_neg (by linarith)).trans ?_
    have h5 : a = 0 := rfl
    rw [h5]
    ext i
    fin_cases i <;> simp [vertical]

private theorem hasDerivAt_turn (t : ℝ) (j : Fin 3) (x : ℂ × ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => modelSheet 0 j (0, 0,
      Complex.exp (modelTurn t j x.2.1 x.2.2 * s * Complex.I) * x.1, x.2.1, x.2.2 + s))
      (![![-(modelTurn t 0 x.2.1 x.2.2 * Complex.I * conj x.1), 1, 0],
        ![2 * (modelTurn t 1 x.2.1 x.2.2 * Complex.I * x.1), -Complex.I, 0],
        ![(Real.exp x.2.2 : ℂ), 0, 0]] j) 0 := by
  simp only [modelSheet_zero]
  generalize ha : modelTurn t j x.2.1 x.2.2 = a
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (a * s * Complex.I) * x.1)
      (a * Complex.I * x.1) 0 := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (a : ℂ)).mul_const
      Complex.I).cexp.mul_const x.1
    exact h2.congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ => ((x.2.2 + s : ℝ) : ℂ)) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add x.2.2).ofReal_comp.congr_deriv Complex.ofReal_one
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases j
  · fin_cases i
    · refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv ?_
      rw [← ha]
      simp
    · exact h2
    · exact hasDerivAt_const (0 : ℝ) (x.2.1 : ℂ)
  · fin_cases i
    · exact (h1.const_mul 2).congr_deriv (by rw [← ha]; rfl)
    · exact (h2.const_mul (-Complex.I)).congr_deriv (mul_one _)
    · exact hasDerivAt_const (0 : ℝ) (-Complex.I * x.2.1)
  · obtain rfl : 0 = a := ha
    fin_cases i
    · refine h2.cexp.congr_deriv ?_
      simp
    · refine HasDerivAt.congr_of_eventuallyEq
        (hasDerivAt_const (0 : ℝ) (⟨2 * x.1.re, -(x.2.1 * x.1.re + x.1.im)⟩ : ℂ)) ?_
      simp
    · refine HasDerivAt.congr_of_eventuallyEq
        (hasDerivAt_const (0 : ℝ) (⟨2 * x.1.im, x.1.re - x.2.1 * x.1.im⟩ : ℂ)) ?_
      simp

/-- The derivative of the three Lagrangians along the field `modelField`. -/
private theorem mfderiv_modelBrane_modelField (t : ℝ) (m : thickening modelRegion) :
    let j := modelIndex m
    let x := ringCoord (modelRadius j) m
    (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m (modelField t m)) =
      ![![-(modelTurn t 0 x.2.1 x.2.2 * Complex.I * conj x.1), 1, 0],
        ![2 * (modelTurn t 1 x.2.1 x.2.2 * Complex.I * x.1), -Complex.I, 0],
        ![(Real.exp x.2.2 : ℂ), 0, 0]] j := by
  intro j x
  rw [show (modelField t m) = _ from modelField_eq t m]
  exact mfderiv_modelBrane_turn m _ (hasDerivAt_turn t j x)

private theorem exists_smul_modelNormal {t : ℝ} {j : Fin 3} {x : ℂ × ℝ × ℝ} (hx : ‖x.1‖ = 1)
    {z : modelSpace} (hz : z.1 = modelSheet 0 j (0, 0, x)) {v : Fin 3 → ℂ}
    (hv : v = ![![-(modelTurn t 0 x.2.1 x.2.2 * Complex.I * conj x.1), 1, 0],
        ![2 * (modelTurn t 1 x.2.1 x.2.2 * Complex.I * x.1), -Complex.I, 0],
        ![(Real.exp x.2.2 : ℂ), 0, 0]] j) :
    ∃ c : ℝ, 0 < c ∧ (show Fin 3 → ℂ from modelStructure t z v) = c • modelNormal t j x := by
  have hx0 : x.1 ≠ 0 := fun h => by simp [h] at hx
  have h1 : (show Fin 3 → ℂ from modelStructure t z v) = ![z.1 0 * stretch 1 ((z.1 0)⁻¹ * v 0),
      stretch (modelSlope t ‖z.1 0‖) (v 1), stretch (modelSlope t ‖z.1 0‖) (v 2)] :=
    productStructure_apply 1 (modelSlope t) z v
  rw [modelSheet_zero] at hz
  have h2 (a : ℝ) {z : ℂ} (hz : z ≠ 0) : z * stretch 1 (z⁻¹ * (a * Complex.I * z)) = -a * z := by
    rw [mul_comm _ z, inv_mul_cancel_left₀ hz, mul_comm]
    congr 1
    apply Complex.ext <;> simp [stretch_apply]
  have h3 (ρ : ℝ) : stretch ρ 1 = ρ * Complex.I ∧ stretch ρ (-Complex.I) = ρ⁻¹ := by
    constructor <;> apply Complex.ext <;> simp [stretch_apply]
  have h4 : modelSlope t 1 = modelSlope t 2 := by
    rw [modelSlope_eq_sub (by norm_num), modelSlope_eq_sub (by norm_num)]
  have h5 : 0 < modelSlope t 2 := (modelSlope_mem t 2).1.trans_lt' (by norm_num)
  rw [h1, hz, hv]
  fin_cases j
  · refine ⟨1, one_pos, funext fun i => ?_⟩
    fin_cases i
    · have h6 := h2 (-modelTurn t 0 x.2.1 x.2.2) ((map_ne_zero (starRingEnd ℂ)).2 hx0)
      simp [modelNormal] at h6 ⊢
      rw [h6, mul_comm]
    · simp [modelNormal, h3, hx, h4]
    · simp [modelNormal]
  · refine ⟨(modelSlope t 2)⁻¹, inv_pos.2 h5, funext fun i => ?_⟩
    fin_cases i
    · have h6 := h2 (modelTurn t 1 x.2.1 x.2.2) (mul_ne_zero two_ne_zero hx0)
      have h7 : (modelSlope t 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h5.ne'
      simp [modelNormal] at h6 ⊢
      rw [mul_left_comm 2 _ x.1, h6]
      field_simp
    · simp [modelNormal, h3, hx]
    · simp [modelNormal]
  · refine ⟨1, one_pos, funext fun i => ?_⟩
    fin_cases i
    · simp [modelNormal, h3]
    · simp [modelNormal]
    · simp [modelNormal]

private theorem modelStructure_modelField (t : ℝ) (m : thickening modelRegion) :
    let j := modelIndex m
    ∃ c : ℝ, 0 < c ∧ (show Fin 3 → ℂ from modelStructure t (modelBrane m)
      (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m (modelField t m))) =
        c • modelNormal t j (ringCoord (modelRadius j) m) :=
  exists_smul_modelNormal (norm_ringCoord_fst (modelRadius_pos _) ((mem_thickRing_iff m.2 _).2 rfl))
    (modelBrane_eq_modelSheet m 0 0) (mfderiv_modelBrane_modelField t m)

private theorem modelTurn_zero {t r h : ℝ} (hr : h ^ 2 + r ^ 2 ≤ 2) : modelTurn t 0 r h = 0 :=
  (congrArg (· / _) (Real.smoothTransition.zero_of_nonpos (by linarith))).trans (zero_div _)

private theorem modelTurn_one {t r h : ℝ} (hr : (h ^ 2 + r ^ 2) / modelSlope t 2 ^ 2 ≤ 2) :
    modelTurn t 1 r h = 0 :=
  (congrArg (· / _) (Real.smoothTransition.zero_of_nonpos (by linarith))).trans (zero_div _)

private theorem eq_of_modelSheet_eq {ε t k : ℝ} (hε : |ε| = 1) {j j' : Fin 3} {x x' : ℂ × ℝ × ℝ}
    (hx : ‖x.1‖ = 1) (hx' : ‖x'.1‖ = 1)
    (h : modelSheet ε j (t, k, x) = modelSheet ε j' (t, 0, x')) : j' = j ∧ k = 0 := by
  have hk (h : ε * univUnitBall k = 0) : k = 0 := by
    have h1 := (mul_eq_zero.1 h).resolve_left fun h => by simp [h] at hε
    rw [← univUnitBall_apply_zero] at h1
    exact univUnitBall.injOn (mem_univ _) (mem_univ _) h1
  have hu : |ε * univUnitBall k| < 1 := by
    rw [abs_mul, hε, one_mul]
    exact abs_univUnitBall_lt k
  have hρ := modelSlope_mem t 2
  have h3 {y : ℂ} (hy : ‖y‖ = 1) : y.re ^ 2 + y.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hy, one_pow]
  have h4 := h3 hx
  have h4' := h3 hx'
  rw [modelSheet_zero] at h
  have h0 := congrArg norm (congrFun h 0)
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [Complex.ext_iff] at h1 h2
  clear h
  generalize hu' : ε * univUnitBall k = u at hk hu
  fin_cases j <;> fin_cases j' <;> simp [modelSheet, hu', hx, hx', -Complex.ofReal_exp] at h0 h1 h2
  · exact ⟨rfl, hk (h1.2.resolve_left (by linarith [hρ.1]))⟩
  · rw [h1.1, h2.1, modelTurn_zero (by norm_num), zero_mul] at h0
    linarith [Real.exp_le_one_iff.2 (show 0 - k ^ 2 ≤ 0 by linarith [sq_nonneg k])]
  · have h5 : x.2.1 * (modelSlope t 2 * u) = -2 := by
      rw [h2.1, h1.2]
      linear_combination -2 * h4' - 2 * x'.1.re * h2.2
    have h6 : |x.2.1| ≤ 2 := by
      rw [h2.1, abs_mul, abs_two]
      linarith [(sq_le_one_iff_abs_le_one x'.1.im).1 (by linarith [sq_nonneg x'.1.re])]
    have h7 : |modelSlope t 2 * u| < 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hρ.1])]
      exact mul_lt_one_of_nonneg_of_lt_one_right hρ.2 (abs_nonneg u) hu
    have h8 := congrArg abs h5
    rw [abs_mul, abs_neg, abs_two] at h8
    linarith [mul_le_mul_of_nonneg_right h6 (abs_nonneg (modelSlope t 2 * u))]
  · rw [h1.2, h2.2, modelTurn_one (by norm_num), zero_mul, zero_mul, sub_zero] at h0
    linarith [Real.one_le_exp (sq_nonneg k)]
  · exact ⟨rfl, hk h1.1⟩
  · rw [h2.1] at h4'
    rw [h1.1, abs_mul, abs_two] at hu
    linarith [(sq_lt_one_iff_abs_lt_one x'.1.re).2 (by linarith [abs_nonneg x'.1.re])]
  · have h5 : x.1.re * (1 + x.2.1 ^ 2) = 0 := by linear_combination h2.2 - x.2.1 * h1.2
    have h6 := (mul_eq_zero.1 h5).resolve_right (by positivity)
    rw [h6, show x.1.im = 0 by linarith [h1.2, h6 ▸ mul_zero x.2.1]] at h4
    norm_num at h4
  · have h5 : 2 + k ^ 2 ≠ 0 := by positivity
    rw [h1.1.resolve_left h5, h2.1.resolve_left h5] at h4
    norm_num at h4
  · have h5 : (2 + k ^ 2) ^ 2 = 4 := by
      linear_combination -(2 + k ^ 2) ^ 2 * h4 + 4 * h4' +
        ((2 + k ^ 2) * x.1.re + 2 * x'.1.re) * h1.1 + ((2 + k ^ 2) * x.1.im + 2 * x'.1.im) * h2.1
    have h6 : k ^ 2 * (4 + k ^ 2) = 0 := by linear_combination h5
    exact ⟨rfl, pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_right (by positivity))⟩

/-- The sheets do not meet the part of the tube between the first two Lagrangians. -/
theorem norm_notMem_of_modelSheet_eq {ε t k : ℝ} {j : Fin 3} {x : ℂ × ℝ × ℝ} (hx : ‖x.1‖ = 1)
    {z : modelSpace} (hz : z ∈ range (modelTube (modelSlope t 2)))
    (h : modelSheet ε j (t, k, x) = z.1) : ‖z.1 0‖ ∉ Ioo 1 2 := by
  obtain ⟨y, rfl⟩ := hz
  have hρ : 0 < modelSlope t 2 := (modelSlope_mem t 2).1.trans_lt' (by norm_num)
  have h3 {w : ℂ} (hw : ‖w‖ < 1) : w.re ^ 2 + w.im ^ 2 < 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have hy1 := h3 y.2.2.1
  have hy2 := h3 y.2.2.2
  have h0 := congrArg norm (congrFun h 0)
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [Complex.ext_iff] at h1 h2
  rw [← h0]
  clear h h0
  generalize hu' : ε * univUnitBall k = u at h1 h2
  fin_cases j <;> simp [modelSheet, modelTube, hu', hx, -Complex.ofReal_exp] at h1 h2 ⊢
  · rw [modelTurn_zero (by rw [h1.1, h2.1]; linarith [sq_nonneg (y.1 1).im, sq_nonneg (y.1 2).im]),
      zero_mul]
    exact fun h => absurd h (sq_nonneg k).not_gt
  · have h4 : (x.2.2 ^ 2 + x.2.1 ^ 2) / modelSlope t 2 ^ 2 = (y.1 1).im ^ 2 + (y.1 2).im ^ 2 := by
      rw [div_eq_iff (by positivity), ← neg_sq x.2.2, h1.2, ← neg_sq x.2.1, h2.2]
      ring
    rw [modelTurn_one (by rw [h4]; linarith [sq_nonneg (y.1 1).re, sq_nonneg (y.1 2).re]), zero_mul,
      zero_mul]
    exact fun _ => sq_nonneg k
  · have h4 : (2 + k ^ 2) ^ 2 = (y.1 1).re ^ 2 + (y.1 2).re ^ 2 := by
      rw [← h1.1, ← h2.1]
      have h5 := Complex.sq_norm x.1
      rw [hx, Complex.normSq_apply] at h5
      linear_combination (2 + k ^ 2) ^ 2 * h5
    linarith [sq_nonneg k, sq_nonneg (k ^ 2), sq_nonneg (y.1 1).im, sq_nonneg (y.1 2).im]

private theorem mfderiv_modelSheetMap (ε t : ℝ) (j : Fin 3) (m : thickRing (modelRadius j)) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun p => modelSheetMap ε j (t, p))
      (wallEdge _ m) (EuclideanSpace.single 0 1)) =
        ε • modelNormal t j (ringCoord (modelRadius j) m) := by
  have h1 := mfderiv_ringWall (modelRadius_pos j) (contDiff_modelSheet ε j) t m
    (hasDerivAt_modelSheet ε t j _)
  refine Eq.trans ?_ h1
  have h2 := (hasMFDerivAt_comp_val (A := id) (u := fun p => modelSheetMap ε j (t, p))
    (p := wallEdge _ m) differentiableAt_id
    (((contMDiff_modelSheetMap ε j).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp))).mfderiv
  rw [fderiv_id] at h2
  exact (DFunLike.congr_fun h2 _).symm

private theorem modelNormal_ne_zero (t : ℝ) (j : Fin 3) (x : ℂ × ℝ × ℝ) :
    modelNormal t j x ≠ 0 := by
  have h1 := modelSlope_mem t 2
  fin_cases j
  · exact fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [h1.1])) Complex.I_ne_zero
      (congrFun h 1)
  · exact fun h => one_ne_zero (congrFun h 1)
  · exact fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos x.2.2).ne') Complex.I_ne_zero
      (congrFun h 0)

private theorem modelSheetMap_wallEdge (ε t : ℝ) (j : Fin 3) (m : thickRing (modelRadius j)) :
    modelSheetMap ε j (t, wallEdge _ m) = modelBrane ⟨m, thickRing_le j m.2⟩ := by
  refine Subtype.ext ?_
  have h1 := modelBrane_eq_modelSheet ⟨m, thickRing_le j m.2⟩ ε t
  rw [(mem_thickRing_iff (thickRing_le j m.2) j).1 m.2] at h1
  refine Eq.trans ?_ h1.symm
  have h2 : (wallEdge _ m).1.1 0 = 0 := congrFun (edgeLinear_apply _) 0
  have h3 : edgeInv (wallEdge _ m).1 = m := edgeInv_edge m.1
  show modelSheet ε j (t, (wallEdge _ m).1.1 0, ringCoord _ (edgeInv (wallEdge _ m).1)) = _
  rw [h2, h3]

/-- The sheets meet the Lagrangians in their edges only. -/
private theorem eq_of_modelSheetMap_eq {ε : ℝ} (hε : |ε| = 1) {j : Fin 3} {t : ℝ}
    {p : wall (thickRing (modelRadius j))} {m : thickening modelRegion}
    (h : modelSheetMap ε j (t, p) = modelBrane m) : modelIndex m = j ∧ p.1.1 0 = 0 :=
  eq_of_modelSheet_eq hε (norm_ringCoord_fst (modelRadius_pos j) p.2)
    (norm_ringCoord_fst (modelRadius_pos _) ((mem_thickRing_iff m.2 _).2 rfl))
    ((congrArg Subtype.val h).trans (modelBrane_eq_modelSheet m ε t))

/-- **Four-chains for the three Lagrangians.** -/
theorem exists_modelChains : ∃ S : ChainSystem modelIndex modelStructure modelBrane,
    (∀ t (u : BareMap (range modelBrane)) j, S.hits j (t, 0) u univ =
      hitNumber ((halfOrientation.restrictOpens (wall (thickRing (modelRadius j)))).sum
        (halfOrientation.restrictOpens (wall (thickRing (modelRadius j))))) univ
          (fun p => coordinateRoom (u.toFun p)) ((fun z => coordinateRoom z.1) ∘
            Sum.elim (fun p => modelSheetMap 1 j (t, p)) fun p => modelSheetMap (-1) j (t, p))) ∧
    ∀ t (m : thickening modelRegion), ∃ c : ℝ, 0 < c ∧
      S.direction (t, 0) m = c • (show R3 from modelField t m) := by
  obtain ⟨σ, hσ⟩ := exists_isProductForm (U := modelSpace) (fun z hz => hz) one_pos one_pos
  obtain ⟨hc, hL⟩ := isLagrangianEmbedding_modelBrane hσ
  have hρ (t v : ℝ) : 0 < modelSlope t v := (modelSlope_mem t v).1.trans_lt' (by norm_num)
  have hJ (t : ℝ) : IsSmoothFamily modelStructure t :=
    isSmoothFamily_productStructure (fun z hz => hz) contDiff_const (fun _ => one_pos)
      contDiff_slope hρ t
  have hT (t : ℝ) : σ.IsTamed (modelStructure t) :=
    isTamed_productStructure (fun z hz => hz) one_pos (hρ t) hσ (hJ t).isAlmostComplexStructure
  have hr (t : ℝ) (m : thickening modelRegion) (x y : R3)
      (h : (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m x) =
        (show Fin 3 → ℂ from modelStructure t (modelBrane m)
          (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m y))) : x = 0 :=
    eq_zero_of_threefoldDeriv_eq hL (hT t) h
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hd (t : ℝ) (j : Fin 3) (m : thickRing (modelRadius j)) : ∃ c : ℝ, 0 < c ∧
      (show Fin 3 → ℂ from modelStructure t (modelBrane ⟨m, thickRing_le j m.2⟩)
        (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane ⟨m, thickRing_le j m.2⟩
          (modelField t ⟨m, thickRing_le j m.2⟩))) =
      c • (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun p => modelSheetMap 1 j (t, p))
        (wallEdge _ m) (EuclideanSpace.single 0 1)) := by
    obtain ⟨c, hc, h⟩ := modelStructure_modelField t ⟨m, thickRing_le j m.2⟩
    refine ⟨c, hc, h.trans ?_⟩
    rw [mfderiv_modelSheetMap, one_smul, (mem_thickRing_iff (thickRing_le j m.2) j).1 m.2]
  obtain ⟨S, hS, hS'⟩ := exists_chainSystem_of_sheets (part := modelIndex)
    (piece := fun j => thickRing (modelRadius j)) (J := modelStructure)
    hL hc hJ hT
    isOpenEmbedding_coordinateRoom contMDiff_coordinateRoom
    (fun t h => preserves_coordinateRoom one_pos (hρ t) (fun z hz => hz) h)
    thickRing_le (fun m hm j => mem_thickRing_iff hm j)
    (f := fun j t p => modelSheetMap 1 j (t, p)) (g := fun j t p => modelSheetMap (-1) j (t, p))
    (contMDiff_modelSheetMap 1) (contMDiff_modelSheetMap (-1)) (isProperMap_modelSheetMap 1)
    (isProperMap_modelSheetMap (-1)) (fun j t m => modelSheetMap_wallEdge 1 t j m)
    (fun j t m => modelSheetMap_wallEdge (-1) t j m) (fun j t p m h => eq_of_modelSheetMap_eq h1 h)
    (fun j t p m h => eq_of_modelSheetMap_eq h1' h) (fun j t m => by
      rw [mfderiv_modelSheetMap, mfderiv_modelSheetMap, neg_smul]) (fun j t m w h => by
      obtain ⟨c, hc, h2⟩ := hd t j m
      let D : R3 →L[ℝ] Fin 3 → ℂ :=
        mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane ⟨m, thickRing_le j m.2⟩
      have h3 : c • w = 0 := hr t ⟨m, thickRing_le j m.2⟩ (c • w) _
        ((map_smul D c w).trans ((congrArg (c • ·) h).symm.trans h2.symm))
      refine modelNormal_ne_zero t j (ringCoord (modelRadius j) m) ?_
      rw [← one_smul ℝ (modelNormal _ _ _), ← mfderiv_modelSheetMap, h,
        (smul_eq_zero.1 h3).resolve_left hc.ne']
      exact map_zero D)
  refine ⟨S, hS, fun t m => ?_⟩
  have hm := (mem_thickRing_iff m.2 _).2 rfl
  obtain ⟨c, hc, h2⟩ := hd t _ ⟨m, hm⟩
  refine hS' _ t ⟨m, hm⟩ (modelField t m) 0 c hc (h2.trans ?_)
  exact (add_eq_left.2 (map_zero (show R3 →L[ℝ] Fin 3 → ℂ from
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m))).symm

end BareCurves
