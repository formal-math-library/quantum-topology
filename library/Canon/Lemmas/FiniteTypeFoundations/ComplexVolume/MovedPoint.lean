/-
The point of hyperbolic 3-space seen from a moving frame.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CubicDensity

/-!
# The point seen from a moving frame

A map `g` of hyperbolic 3-space to `SL(2, ℂ)` carries to each point `p` the point `g(p)⁻¹ p`. It
is smooth when `g` is, and it is unchanged when `g` is equivariant and `p` moves in the group. For
`n = 2` the form `g⁻¹ dg` has the entries `a`, `b`, `c`, `-a`.

## Main definitions and results

* `FiniteTypeFoundations.movedPoint`, `movedZ`, `movedHeight`.
* `FiniteTypeFoundations.mcForm_one_one`, `curl_mcForm_two`: the case `n = 2`.
* `FiniteTypeFoundations.cubicDensity_two`: the density is minus a triple product.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace ComplexConjugate
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

/-- The point seen from the frame. -/
def movedPoint (g : UpperHalfSpace → SL(2, ℂ)) (p : UpperHalfSpace) : UpperHalfSpace := (g p)⁻¹ • p

/-- The horizontal coordinate of the point seen from the frame. -/
def movedZ (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : ℂ :=
  if h : 0 < x.2 then (movedPoint g (UpperHalfSpace.mk x.1 x.2 h)).z else 0

/-- The height of the point seen from the frame. -/
def movedHeight (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : ℝ :=
  if h : 0 < x.2 then (movedPoint g (UpperHalfSpace.mk x.1 x.2 h)).t else 1

/-- The height as a complex number. -/
def movedHeightC (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : ℂ := (movedHeight g x : ℂ)

/-- The logarithm of the height as a complex number. -/
def movedLogHeight (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : ℂ :=
  (Real.log (movedHeight g x) : ℂ)

variable {g : UpperHalfSpace → SL(2, ℂ)} {x : ℂ × ℝ}

/-- The height is positive. -/
theorem movedHeight_pos (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : 0 < movedHeight g x := by
  unfold movedHeight
  split_ifs
  exacts [(movedPoint g _).t_pos, one_pos]

/-- The height is not zero. -/
theorem movedHeightC_ne_zero (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) :
    movedHeightC g x ≠ 0 :=
  Complex.ofReal_ne_zero.2 (movedHeight_pos g x).ne'

/-- The coordinates at a point. -/
theorem movedZ_coords (p : UpperHalfSpace) : movedZ g (coords p) = (movedPoint g p).z :=
  dif_pos p.t_pos

/-- The height at a point. -/
theorem movedHeight_coords (p : UpperHalfSpace) :
    movedHeight g (coords p) = (movedPoint g p).t :=
  dif_pos p.t_pos

/-- The denominator of the moved point. -/
theorem denom_inv_eq (p : UpperHalfSpace) :
    denom (g p)⁻¹ p = Complex.normSq (matrixEntries (fun q => (g q)⁻¹) (coords p) 1 0 * p.z +
      matrixEntries (fun q => (g q)⁻¹) (coords p) 1 1) +
        Complex.normSq (matrixEntries (fun q => (g q)⁻¹) (coords p) 1 0) * p.t ^ 2 := by
  rw [matrixEntries_coords]
  rfl

section Smooth

variable {m : WithTop ℕ∞} (hg : ContDiffOn ℝ m (matrixEntries g) {x | 0 < x.2})
include hg

/-- The denominator is smooth. -/
theorem contDiffAt_denom_inv (hx : 0 < x.2) : ContDiffAt ℝ m (fun y : ℂ × ℝ =>
    Complex.normSq (matrixEntries (fun q => (g q)⁻¹) y 1 0 * y.1 +
      matrixEntries (fun q => (g q)⁻¹) y 1 1) +
        Complex.normSq (matrixEntries (fun q => (g q)⁻¹) y 1 0) * y.2 ^ 2) x := by
  have hH : ∀ i j, ContDiffAt ℝ m (fun y => matrixEntries (fun q => (g q)⁻¹) y i j) x :=
    fun i j => contDiffAt_pi.1 (contDiffAt_pi.1
      ((contDiffOn_matrixEntries_inv hg).contDiffAt (isOpen_halfSpace.mem_nhds hx)) i) j
  have hn : ∀ {u : ℂ × ℝ → ℂ}, ContDiffAt ℝ m u x →
      ContDiffAt ℝ m (fun y => Complex.normSq (u y)) x := by
    intro u hu
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp x hu).mul
      (Complex.reCLM.contDiff.contDiffAt.comp x hu)).add
        ((Complex.imCLM.contDiff.contDiffAt.comp x hu).mul
          (Complex.imCLM.contDiff.contDiffAt.comp x hu))
  exact (hn (((hH 1 0).mul contDiffAt_fst).add (hH 1 1))).add
    ((hn (hH 1 0)).mul (contDiffAt_snd.pow 2))

/-- The height is smooth. -/
theorem contDiffAt_movedHeight (hx : 0 < x.2) : ContDiffAt ℝ m (movedHeight g) x := by
  obtain ⟨p, rfl⟩ := exists_coords_eq hx
  refine (contDiffAt_snd.div (contDiffAt_denom_inv hg hx) ?_).congr_of_eventuallyEq ?_
  · simp only [coords_fst, coords_snd]
    rw [← denom_inv_eq]
    exact (denom_pos _ _).ne'
  · filter_upwards [isOpen_halfSpace.mem_nhds hx] with y hy
    obtain ⟨q, rfl⟩ := exists_coords_eq hy
    rw [movedHeight_coords, movedPoint, smul_t, denom_inv_eq]
    rfl

/-- The horizontal coordinate is smooth. -/
theorem contDiffAt_movedZ (hx : 0 < x.2) : ContDiffAt ℝ m (movedZ g) x := by
  obtain ⟨p, rfl⟩ := exists_coords_eq hx
  have hH : ∀ i j, ContDiffAt ℝ m (fun y => matrixEntries (fun q => (g q)⁻¹) y i j) (coords p) :=
    fun i j => contDiffAt_pi.1 (contDiffAt_pi.1
      ((contDiffOn_matrixEntries_inv hg).contDiffAt (isOpen_halfSpace.mem_nhds hx)) i) j
  have hc : ∀ {u : ℂ × ℝ → ℂ}, ContDiffAt ℝ m u (coords p) →
      ContDiffAt ℝ m (fun y => conj (u y)) (coords p) :=
    fun hu => Complex.conjCLE.contDiff.contDiffAt.comp _ hu
  have hnum := ((((hH 0 0).mul contDiffAt_fst).add (hH 0 1)).mul
    (hc (((hH 1 0).mul contDiffAt_fst).add (hH 1 1)))).add
      (((hH 0 0).mul (hc (hH 1 0))).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).pow 2))
  refine (hnum.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (contDiffAt_denom_inv hg hx)).inv ?_)).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply, coords_fst, coords_snd, Complex.ofRealCLM_apply, ne_eq,
      Complex.ofReal_eq_zero]
    rw [← denom_inv_eq]
    exact (denom_pos _ _).ne'
  · filter_upwards [isOpen_halfSpace.mem_nhds hx] with y hy
    obtain ⟨q, rfl⟩ := exists_coords_eq hy
    rw [movedZ_coords, movedPoint, smul_z, denom_inv_eq, div_eq_mul_inv]
    simp [matrixEntries_coords]

/-- The complex height is smooth. -/
theorem contDiffAt_movedHeightC (hx : 0 < x.2) : ContDiffAt ℝ m (movedHeightC g) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_movedHeight hg hx)

/-- The logarithm of the height is smooth. -/
theorem contDiffAt_movedLogHeight (hx : 0 < x.2) : ContDiffAt ℝ m (movedLogHeight g) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((contDiffAt_movedHeight hg hx).log (movedHeight_pos g x).ne')

end Smooth

/-- The differential of the logarithm of the height. -/
theorem gradient_movedLogHeight (hd : DifferentiableAt ℝ (movedHeight g) x) :
    gradient (movedLogHeight g) x = (movedHeightC g x)⁻¹ • gradient (movedHeightC g) x := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x
    (hd.hasFDerivAt.log (movedHeight_pos g x).ne')).fderiv
  funext i
  have e1 : gradient (movedHeightC g) x i = (fderiv ℝ (movedHeight g) x (coordAxis i) : ℂ) :=
    congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (coordAxis i)) h1
  have e2 : gradient (movedLogHeight g) x i =
      (((movedHeight g x)⁻¹ * fderiv ℝ (movedHeight g) x (coordAxis i) : ℝ) : ℂ) :=
    congrArg (fun L : (ℂ × ℝ) →L[ℝ] ℂ => L (coordAxis i)) h2
  rw [Pi.smul_apply, e1, e2, smul_eq_mul, movedHeightC]
  push_cast
  ring

/-- The differential of the height is real. -/
theorem conj_gradient_movedHeightC (hd : DifferentiableAt ℝ (movedHeight g) x) (i : Fin 3) :
    conj (gradient (movedHeightC g) x i) = gradient (movedHeightC g) x i := by
  have hC : DifferentiableAt ℝ (movedHeightC g) x := Complex.ofRealCLM.differentiableAt.comp x hd
  rw [← congrFun (gradient_conj hC) i]
  simp [movedHeightC]
  rfl

/-- The trace of `g⁻¹ dg` vanishes. -/
theorem mcForm_one_one (hx : 0 < x.2) (hg : DifferentiableAt ℝ (matrixEntries g) x) :
    mcForm g 1 1 x = -mcForm g 0 0 x := by
  have hd : ∀ a b, DifferentiableAt ℝ (fun y => matrixEntries g y a b) x := fun a b =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hg a) b
  have h0 : gradient (fun y => matrixEntries g y 0 0 * matrixEntries g y 1 1 -
      matrixEntries g y 0 1 * matrixEntries g y 1 0) x = 0 := by
    rw [← gradient_const (x := x) 1]
    refine gradient_congr (eventually_of_mem (isOpen_halfSpace.mem_nhds hx) fun y hy => ?_)
    obtain ⟨q, rfl⟩ := exists_coords_eq hy
    simp only [matrixEntries_coords]
    exact (det_fin_two (g q).1).symm.trans (g q).2
  rw [gradient_sub ((hd 0 0).fun_mul (hd 1 1)) ((hd 0 1).fun_mul (hd 1 0)),
    gradient_mul (hd 0 0) (hd 1 1), gradient_mul (hd 0 1) (hd 1 0)] at h0
  obtain ⟨p, rfl⟩ := exists_coords_eq hx
  funext i
  have h := congrFun h0 i
  simp only [mcForm, Fin.sum_univ_two, matrixEntries_coords, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at h ⊢
  rw [show ((g p)⁻¹ : SL(2, ℂ)).1 = _ from (Matrix.SpecialLinearGroup.coe_inv (g p)),
    adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination h

/-- The structure equation for `n = 2`. -/
theorem curl_mcForm_two (hx : 0 < x.2)
    (hg : ContDiffOn ℝ 2 (matrixEntries g) {x | 0 < x.2}) :
    curl (mcForm g 0 0) x = -(mcForm g 0 1 x ⨯₃ mcForm g 1 0 x) ∧
      curl (mcForm g 0 1) x = -(2 : ℂ) • (mcForm g 0 0 x ⨯₃ mcForm g 0 1 x) ∧
        curl (mcForm g 1 0) x = -(2 : ℂ) • (mcForm g 1 0 x ⨯₃ mcForm g 0 0 x) := by
  have h11 := mcForm_one_one hx
    ((hg.contDiffAt (isOpen_halfSpace.mem_nhds hx)).differentiableAt two_ne_zero)
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [curl_mcForm hx hg, Fin.sum_univ_two]
      funext i
      fin_cases i <;> simp [h11, cross_apply] <;> ring

/-- The density for `n = 2`. -/
theorem cubicDensity_two (hx : 0 < x.2) (hg : DifferentiableAt ℝ (matrixEntries g) x) :
    cubicDensity g x = -(mcForm g 0 0 x ⬝ᵥ (mcForm g 0 1 x ⨯₃ mcForm g 1 0 x)) := by
  rw [cubicDensity_eq_sum_triple hx hg]
  simp only [Fin.sum_univ_two, mcForm_one_one hx hg, cross_apply, dotProduct, Fin.sum_univ_three,
    Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end FiniteTypeFoundations

end
