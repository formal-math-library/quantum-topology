import Canon.AlgebraicTopology.TQFT.LandauGinzburg

noncomputable section

namespace LandauGinzburgWidening.ResidueAtInfinity

open Polynomial

/-- The superpotential `W = X³/3 + X` over `ℚ`, whose derivative `X² + 1` has no rational root.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
def cubicQ : ℚ[X] := C 3⁻¹ * X ^ 3 + X

/-- `X² + 1` over `ℚ` is monic.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem monic_X_sq_add_one : (X ^ 2 + 1 : ℚ[X]).Monic := by
  have := monic_X_pow_add_C (1 : ℚ) (n := 2) two_ne_zero
  rwa [C_1] at this

/-- `X² + 1` over `ℚ` has degree `2`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem natDegree_X_sq_add_one : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
  rw [← C_1, natDegree_X_pow_add_C]

/-- The derivative of `X³/3 + X` is `X² + 1`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem derivative_cubicQ : derivative cubicQ = X ^ 2 + 1 := by
  rw [cubicQ, derivative_add, derivative_C_mul_X_pow, derivative_X]
  norm_num

/-- `X² + 1` has no rational root.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem eval_X_sq_add_one_ne_zero (x : ℚ) : eval x (X ^ 2 + 1 : ℚ[X]) ≠ 0 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]
  positivity

/-- Over `ℚ`, `Res_{X=∞} X/(X² + 1) = 1`: the coefficient of `X⁻¹` of `X/(X² + 1)` at `∞`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem residueAtInfinity_X_sq_add_one_X : residueAtInfinity (X ^ 2 + 1 : ℚ[X]) X = 1 := by
  have hdeg : (X : ℚ[X]).degree < (X ^ 2 + 1 : ℚ[X]).degree :=
    degree_lt_degree (by rw [natDegree_X, natDegree_X_sq_add_one]; norm_num)
  rw [residueAtInfinity, LinearMap.smul_apply, LinearMap.comp_apply, modByMonicHom_apply,
    monic_X_sq_add_one.leadingCoeff, inv_one, C_1, mul_one, natDegree_X_sq_add_one,
    (modByMonic_eq_self_iff monic_X_sq_add_one).mpr hdeg, lcoeff_apply, one_smul]
  exact coeff_X_one

/-- Over `ℚ`, the residue trace of `X` in the Jacobian ring of `W = X³/3 + X` is `1`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem residueTrace_cubicQ_X : residueTrace cubicQ (Ideal.Quotient.mk _ X) = 1 := by
  show residueAtInfinity (derivative cubicQ) X = 1
  rw [derivative_cubicQ]
  exact residueAtInfinity_X_sq_add_one_X

/-- Over `ℚ`, `X² + 1` has no root, so the sum `Σ_{q(r)=0} φ(r)/q'(r)` at `φ = X`, which equals
the residue over `ℂ`, is `0` here, while the residue is nonzero.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem residue_ne_sum_over_roots :
    ∑ r ∈ (X ^ 2 + 1 : ℚ[X]).roots.toFinset, r / eval r (derivative (X ^ 2 + 1 : ℚ[X])) = 0 ∧
      residueAtInfinity (X ^ 2 + 1 : ℚ[X]) X ≠ 0 := by
  refine ⟨Finset.sum_eq_zero fun r hr => ?_, by rw [residueAtInfinity_X_sq_add_one_X]; norm_num⟩
  rw [Multiset.mem_toFinset, mem_roots monic_X_sq_add_one.ne_zero, IsRoot.def] at hr
  exact absurd hr (eval_X_sq_add_one_ne_zero r)

/-- The dropped assumption, negated: `ℚ` is not algebraically closed (`X² + 1` has no root in it).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun h => by
  have hd : (X ^ 2 + 1 : ℚ[X]).degree ≠ 0 := by
    rw [degree_eq_natDegree monic_X_sq_add_one.ne_zero, natDegree_X_sq_add_one]
    decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : ℚ[X]) hd
  exact eval_X_sq_add_one_ne_zero x hx

/-- The two facts at one instance: the residue trace of `X` for `W = X³/3 + X` over `ℚ`
is `1`, while `ℚ` is not algebraically closed.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.2).
Catalogue: qt-def-grothendieck-residue-pairing. -/
theorem widening :
    residueTrace cubicQ (Ideal.Quotient.mk _ X) = 1 ∧ ¬ IsAlgClosed ℚ :=
  ⟨residueTrace_cubicQ_X, not_isAlgClosed_rat⟩

end LandauGinzburgWidening.ResidueAtInfinity

end
