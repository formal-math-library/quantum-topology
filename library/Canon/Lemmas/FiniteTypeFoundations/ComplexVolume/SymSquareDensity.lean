/-
The cubic density on quadratic forms.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ProductDensity
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PrimitiveGeometry
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.SymCoset

/-!
# The cubic density of a map followed by the action on quadratic forms

If `f⁻¹ df` has the entries `a`, `b`, `c`, `-a`, then that of `f` acting on quadratic forms has
the rows `(2a, b, 0)`, `(2c, 0, 2b)`, `(0, c, -2a)`, and the cubic density is four times that of
`f`.

## Main results

* `FiniteTypeFoundations.mcForm_symPowerRep`: the form.
* `FiniteTypeFoundations.cubicDensity_symPowerRep`: the density.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

variable {f : UpperHalfSpace → SL(2, ℂ)} {x : ℂ × ℝ}

/-- The entries on quadratic forms in terms of those of the matrix. -/
theorem matrixEntries_symPowerRep (hx : 0 < x.2) :
    matrixEntries (fun p => Ptolemy.symPowerRep 3 (f p)) x = fun i j =>
      !![matrixEntries f x 0 0 ^ 2, matrixEntries f x 0 0 * matrixEntries f x 0 1,
          matrixEntries f x 0 1 ^ 2;
        2 * matrixEntries f x 0 0 * matrixEntries f x 1 0,
          matrixEntries f x 0 0 * matrixEntries f x 1 1 +
            matrixEntries f x 0 1 * matrixEntries f x 1 0,
          2 * matrixEntries f x 0 1 * matrixEntries f x 1 1;
        matrixEntries f x 1 0 ^ 2, matrixEntries f x 1 0 * matrixEntries f x 1 1,
          matrixEntries f x 1 1 ^ 2] i j := by
  obtain ⟨q, rfl⟩ := exists_coords_eq hx
  rw [matrixEntries_coords, matrixEntries_coords, coe_symPowerRep_three]

/-- Acting on quadratic forms keeps smoothness. -/
theorem contDiffOn_matrixEntries_symPowerRep {e : WithTop ℕ∞}
    (hf : ContDiffOn ℝ e (matrixEntries f) {x | 0 < x.2}) :
    ContDiffOn ℝ e (matrixEntries fun p => Ptolemy.symPowerRep 3 (f p)) {x | 0 < x.2} := by
  refine (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_).congr
    fun x hx => matrixEntries_symPowerRep hx
  have h := fun a b => contDiffOn_pi.1 (contDiffOn_pi.1 hf a) b
  fin_cases i <;> fin_cases j <;> simp
  exacts [(h 0 0).pow 2, (h 0 0).mul (h 0 1), (h 0 1).pow 2,
    (contDiffOn_const.mul (h 0 0)).mul (h 1 0),
    ((h 0 0).mul (h 1 1)).add ((h 0 1).mul (h 1 0)), (contDiffOn_const.mul (h 0 1)).mul (h 1 1),
    (h 1 0).pow 2, (h 1 0).mul (h 1 1), (h 1 1).pow 2]

/-- **The form on quadratic forms.** -/
theorem mcForm_symPowerRep (hx : 0 < x.2) (hf : DifferentiableAt ℝ (matrixEntries f) x)
    (a : Fin 3) :
    mcMatrix (fun p => Ptolemy.symPowerRep 3 (f p)) x a =
      !![2 * mcForm f 0 0 x a, mcForm f 0 1 x a, 0;
        2 * mcForm f 1 0 x a, 0, 2 * mcForm f 0 1 x a;
        0, mcForm f 1 0 x a, -(2 * mcForm f 0 0 x a)] := by
  set M : Matrix (Fin 3) (Fin 3) ℂ := !![2 * mcForm f 0 0 x a, mcForm f 0 1 x a, 0;
    2 * mcForm f 1 0 x a, 0, 2 * mcForm f 0 1 x a;
    0, mcForm f 1 0 x a, -(2 * mcForm f 0 0 x a)]
  set P := fun p => Ptolemy.symPowerRep 3 (f p)
  have hd : ∀ i j, DifferentiableAt ℝ (fun y => matrixEntries f y i j) x := fun i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hf i) j
  have hev := eventually_of_mem (isOpen_halfSpace.mem_nhds (show 0 < x.2 from hx))
    fun y hy => matrixEntries_symPowerRep (f := f) (x := y) hy
  have h : ∀ k j, gradient (fun y => matrixEntries P y k j) x a =
      (Matrix.of (matrixEntries P x) * M) k j := fun k j => by
    rw [gradient_congr (hev.mono fun y hy => congrFun (congrFun hy k) j),
      show matrixEntries P x = _ from matrixEntries_symPowerRep hx]
    fin_cases k <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, pow_two,
        gradient_mul, gradient_add, gradient_const, hd, DifferentiableAt.fun_mul,
        gradient_matrixEntries hx, mcForm_one_one hx hf] <;>
      ring
  ext i j
  show mcForm P i j x a = M i j
  rw [mcForm, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, h, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, sum_matrixEntries_inv_mul hx, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The density on quadratic forms is four times that of the matrix.** -/
theorem cubicDensity_symPowerRep (hx : 0 < x.2) (hf : DifferentiableAt ℝ (matrixEntries f) x)
    (hS : DifferentiableAt ℝ (matrixEntries fun p => Ptolemy.symPowerRep 3 (f p)) x) :
    cubicDensity (fun p => Ptolemy.symPowerRep 3 (f p)) x = 4 * cubicDensity f x := by
  rw [cubicDensity_eq_trace hx hS, mcForm_symPowerRep hx hf, mcForm_symPowerRep hx hf,
    mcForm_symPowerRep hx hf, cubicDensity_two hx hf]
  simp [Matrix.trace, Fin.sum_univ_three, cross_apply, dotProduct]
  ring

end FiniteTypeFoundations

end
