import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Centralisers in `GL_n(ℂ)` are connected

The centraliser of an element `κ` of `GL_n(ℂ)` consists of the invertible elements of the algebra of
matrices that commute with `κ`. On the complex line through `1` and such an element `g`, the
determinant vanishes at finitely many points only, so `g` and `1` are joined by a path.
-/

open Matrix Polynomial

namespace ComplementaryLemmas.LinearCentralizer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `1 + z (g - 1)` is singular for finitely many complex numbers `z` only. -/
theorem finite_det_eq_zero (g : Matrix n n ℂ) : {z : ℂ | (1 + z • (g - 1)).det = 0}.Finite := by
  let A : Matrix n n ℂ[X] := (1 : Matrix n n ℂ).map C + (X : ℂ[X]) • (g - 1).map C
  have h (z : ℂ) : A.det.eval z = (1 + z • (g - 1)).det := by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [A, RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
  have h0 : A.det ≠ 0 := fun h0 => by simpa [h0] using h 0
  convert finite_setOfPred_isRoot h0 using 3 with z
  rw [IsRoot.def, h]

/-- The centraliser of an element of `GL_n(ℂ)` is connected. -/
theorem isPreconnected_centralizer (κ : GL n ℂ) :
    IsPreconnected (Subgroup.centralizer {κ} : Set (GL n ℂ)) := by
  refine isPreconnected_of_forall 1 fun g hg => ?_
  let U : Set ℂ := {z | (1 + z • (g.1 - 1)).det = 0}ᶜ
  have hU : IsPathConnected U :=
    (finite_det_eq_zero g.1).countable.isPathConnected_compl_of_one_lt_rank (by simp)
  let f (z : U) : GL n ℂ := GeneralLinearGroup.mkOfDetNeZero (1 + z.1 • (g.1 - 1)) z.2
  have hf : Continuous f := by
    have hc : Continuous fun z : U => 1 + z.1 • (g.1 - 1) :=
      continuous_const.add (continuous_subtype_val.smul continuous_const)
    refine Units.continuous_iff.2 ⟨hc, ?_⟩
    have : Continuous fun z : U => (1 + z.1 • (g.1 - 1)).det⁻¹ • (1 + z.1 • (g.1 - 1)).adjugate :=
      (hc.matrix_det.inv₀ fun z => z.2).smul hc.matrix_adjugate
    refine this.congr fun z => ?_
    rw [coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
    rfl
  have hU' := isPreconnected_iff_preconnectedSpace.1 hU.isConnected.isPreconnected
  refine ⟨Set.range f, ?_, ⟨⟨0, by simp [U]⟩, ?_⟩, ⟨⟨1, ?_⟩, ?_⟩, isPreconnected_range hf⟩
  · rintro _ ⟨z, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    have hg' : g.1 * κ.1 = κ.1 * g.1 := congrArg Units.val hg
    refine Units.ext ?_
    show (1 + z.1 • (g.1 - 1)) * κ.1 = κ.1 * (1 + z.1 • (g.1 - 1))
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hg', one_mul, mul_one]
  · exact Units.ext (by simp [f, GeneralLinearGroup.mkOfDetNeZero])
  · have := (isUnit_iff_isUnit_det _).1 g.isUnit
    simpa [U] using this.ne_zero
  · exact Units.ext (by simp [f, GeneralLinearGroup.mkOfDetNeZero])

end ComplementaryLemmas.LinearCentralizer
