/-
The grading of a free Lie algebra over a commutative ring.
-/
import Canon.Lemmas.Algebra.Lie.FreeGraded
import Mathlib.Algebra.Lie.BaseChange

/-!
# The free Lie algebra is graded, over any commutative ring

Over a commutative ring `R` the free Lie algebra is the direct sum of its homogeneous parts. The
homomorphism that multiplies each generator by the variable `t` multiplies the part of degree `n` by
`t ^ n`, so that the coefficients of the powers of `t` are the projections to the parts.

## Main results

* `FreeLieAlgebra.isInternal_gradedPart_of_commRing`.
-/

open Polynomial TensorProduct

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- The homomorphism to the polynomials with coefficients in the free Lie algebra that multiplies
each generator by the variable. -/
noncomputable def scale : FreeLieAlgebra R X →ₗ⁅R⁆ R[X] ⊗[R] FreeLieAlgebra R X :=
  lift R fun x => Polynomial.X ⊗ₜ of R x

variable {R X}

/-- The homomorphism `scale` multiplies a Lie monomial by the power of the variable that its degree
gives. -/
theorem scale_monomial (m : FreeMagma X) :
    scale R X (monomial R X m) = (Polynomial.X ^ m.length : R[X]) ⊗ₜ[R] monomial R X m := by
  induction m with
  | ih1 x =>
    change scale R X (of R x) = (Polynomial.X ^ 1 : R[X]) ⊗ₜ[R] of R x
    rw [scale, lift_of_apply, pow_one]
  | ih2 a b ha hb =>
    change scale R X ⁅monomial R X a, monomial R X b⁆ =
      (Polynomial.X ^ (a.length + b.length) : R[X]) ⊗ₜ[R] ⁅monomial R X a, monomial R X b⁆
    rw [LieHom.map_lie, ha, hb, LieAlgebra.ExtendScalars.bracket_tmul, pow_add]

/-- The homomorphism `scale` multiplies the part of degree `n` by the `n`-th power of the
variable. -/
theorem scale_of_mem {n : ℕ} {u : FreeLieAlgebra R X} (hu : u ∈ gradedPart R X n) :
    scale R X u = (Polynomial.X ^ n : R[X]) ⊗ₜ[R] u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨m, rfl, rfl⟩ := hu
    exact scale_monomial m
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, tmul_add]
  | smul c u _ hu => rw [map_smul, hu, tmul_smul]

/-- The projection to the part of degree `n`: the coefficient of the `n`-th power of the
variable. -/
noncomputable def proj (n : ℕ) : FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X :=
  (TensorProduct.lid R (FreeLieAlgebra R X)).toLinearMap ∘ₗ
    (lcoeff R n).rTensor (FreeLieAlgebra R X) ∘ₗ (scale R X : FreeLieAlgebra R X →ₗ[R] _)

/-- The projection to the part of degree `n` on a homogeneous element. -/
theorem proj_of_mem {n e : ℕ} {u : FreeLieAlgebra R X} (hu : u ∈ gradedPart R X e) :
    proj n u = if n = e then u else 0 := by
  change TensorProduct.lid R _ ((lcoeff R n).rTensor _ (scale R X u)) = _
  rw [scale_of_mem hu, LinearMap.rTensor_tmul, lcoeff_apply, coeff_X_pow, TensorProduct.lid_tmul,
    ite_smul, one_smul, zero_smul]

/-- **The free Lie algebra over a commutative ring is the direct sum of its homogeneous parts.** -/
theorem isInternal_gradedPart_of_commRing : DirectSum.IsInternal (gradedPart R X) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) iSup_gradedPart
  refine Submodule.disjoint_def.2 fun u hu hu' => ?_
  have h : ⨆ e, ⨆ (_ : e ≠ n), gradedPart R X e ≤ LinearMap.ker (proj n) :=
    iSup₂_le fun e he v hv => by rw [LinearMap.mem_ker, proj_of_mem hv, if_neg he.symm]
  have hn := proj_of_mem (n := n) hu
  rwa [if_pos rfl, h hu', eq_comm] at hn

end FreeLieAlgebra
