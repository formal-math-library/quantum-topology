/-
The principal homomorphism from `GL₂` to `GL_m`, by binary forms.
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The principal homomorphism

`GL₂(R)` acts linearly on the binary forms of degree `m - 1`, a free module of rank `m` with the
monomials `X₀^(m - 1 - i) X₁^i` as basis.  This gives the principal, or irreducible, homomorphism
from `GL₂(R)` to `GL_m(R)`, which sends scalars to scalars and so descends to `PGL`.

## Main definitions

* `FockGoncharov.principalHom m`: the homomorphism `GL₂(R) →* GL_m(R)`.
* `FockGoncharov.principalPGL m`: the homomorphism `PGL₂(R) →* PGL_m(R)` induced by it.
-/

open scoped MatrixGroups
open MvPolynomial

namespace FockGoncharov

variable {R : Type*} [CommRing R]

/-- The linear substitution of a `2 × 2` matrix in binary forms: the variable of index `j` goes to
the form with the `j`-th column as coefficients. -/
noncomputable def linearSubst (g : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval fun j => ∑ i, C (g i j) * X i

/-- The exponents of the `i`-th monomial `X₀^(m - 1 - i) X₁^i` of degree `m - 1`. -/
noncomputable def formExponent {m : ℕ} (i : Fin m) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m - 1 - i) + Finsupp.single 1 (i : ℕ)

theorem formExponent_injective {m : ℕ} : Function.Injective (formExponent (m := m)) := by
  intro i j h
  simpa [formExponent, Fin.ext_iff] using DFunLike.congr_fun h (1 : Fin 2)

theorem degree_formExponent {m : ℕ} (i : Fin m) : (formExponent i).degree = m - 1 := by
  simp [formExponent, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  omega

/-- A form of degree `m - 1` is the sum of its coefficients times the monomials of that degree. -/
theorem eq_sum_formExponent {m : ℕ} (hm : 0 < m) {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous (m - 1)) :
    p = ∑ k : Fin m, monomial (formExponent k) (coeff (formExponent k) p) := by
  ext d
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hd : d.degree = m - 1
  · have hsum : d 0 + d 1 = m - 1 := by simpa [Finsupp.degree_eq_sum] using hd
    have hd1 : d 1 < m := by omega
    have he : formExponent ⟨d 1, hd1⟩ = d := by
      ext a
      fin_cases a <;> simp [formExponent]
      omega
    rw [Finset.sum_eq_single ⟨d 1, hd1⟩, if_pos he, he]
    · intro k _ hk
      exact if_neg fun h => hk (formExponent_injective (h.trans he.symm))
    · simp
  · rw [hp.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun k _ => if_neg fun h : formExponent k = d =>
      hd (by rw [← h, degree_formExponent k])).symm

theorem isHomogeneous_linearSubst (g : Matrix (Fin 2) (Fin 2) R) {p : MvPolynomial (Fin 2) R}
    {d : ℕ} (hp : p.IsHomogeneous d) : (linearSubst g p).IsHomogeneous d := by
  have := hp.aeval (fun j => ∑ i, C (g i j) * X i) fun j =>
    IsHomogeneous.sum Finset.univ _ 1 fun i _ => (isHomogeneous_X R i).C_mul _
  simpa [linearSubst] using this

theorem linearSubst_mul (g h : Matrix (Fin 2) (Fin 2) R) :
    linearSubst (g * h) = (linearSubst g).comp (linearSubst h) := by
  refine algHom_ext fun j => ?_
  simp only [linearSubst, AlgHom.comp_apply, aeval_X, map_mul, aeval_C,
    Fin.sum_univ_two, Matrix.mul_apply, map_add, MvPolynomial.algebraMap_eq]
  ring

/-- The matrix of the substitution of `g` on the forms of degree `m - 1`, in the monomial basis:
the `j`-th column holds the coefficients of the image of `X₀^(m - 1 - j) X₁^j`. -/
noncomputable def formMatrix (m : ℕ) : Matrix (Fin 2) (Fin 2) R →* Matrix (Fin m) (Fin m) R where
  toFun g := Matrix.of fun i j =>
    coeff (formExponent i) (linearSubst g (monomial (formExponent j) 1))
  map_one' := by
    have h : linearSubst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
      refine algHom_ext fun j => ?_
      fin_cases j <;> simp [linearSubst, Fin.sum_univ_two]
    ext i j
    simp only [Matrix.of_apply, h, AlgHom.id_apply, coeff_monomial, Matrix.one_apply,
      formExponent_injective.eq_iff, eq_comm (a := j)]
  map_mul' g h := by
    ext i j
    have hm : 0 < m := i.pos
    have hh : (linearSubst h (monomial (formExponent j) (1 : R))).IsHomogeneous (m - 1) :=
      isHomogeneous_linearSubst h (isHomogeneous_monomial _ (degree_formExponent j))
    rw [Matrix.mul_apply, Matrix.of_apply, linearSubst_mul, AlgHom.comp_apply,
      eq_sum_formExponent hm hh, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show monomial (formExponent k) (coeff (formExponent k)
        (linearSubst h (monomial (formExponent j) (1 : R)))) =
      coeff (formExponent k) (linearSubst h (monomial (formExponent j) (1 : R))) •
        monomial (formExponent k) (1 : R) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, coeff_smul, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, mul_comm]

/-- The **principal homomorphism** `GL₂(R) → GL_m(R)`: the linear action of `GL₂(R)` on the
homogeneous polynomials of degree `m - 1` in two variables, `g` sending the variable of index `j`
to the linear form whose coefficients are the `j`-th column of `g`, written in the basis
`X₀^(m - 1 - i) X₁^i`, `0 ≤ i < m`.  For `m = 2` it is the identity.

See more: fock-goncharov-moduli-local-systems p.23
Convention: the principal embedding of PGL₂ is taken as the action on binary forms in the monomial basis, X₀^(m-1) first; m = 0 gives the trivial group. -/
noncomputable def principalHom (m : ℕ) : GL (Fin 2) R →* GL (Fin m) R :=
  Units.map (formMatrix m)

theorem formMatrix_scalar (m : ℕ) (u : R) :
    formMatrix m (Matrix.scalar (Fin 2) u) = Matrix.scalar (Fin m) (u ^ (m - 1)) := by
  have hX : ∀ j, linearSubst (Matrix.scalar (Fin 2) u) (X j) = C u * X j := by
    intro j
    fin_cases j <;> simp [linearSubst, Fin.sum_univ_two]
  ext i j
  have h : linearSubst (Matrix.scalar (Fin 2) u) (monomial (formExponent j) (1 : R)) =
      monomial (formExponent j) (u ^ (m - 1)) := by
    rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul,
      map_prod, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [map_pow, hX, map_one, one_mul, mul_pow]
    have := degree_formExponent j
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
    rw [← this, pow_add]
    ring
  show coeff (formExponent i) (linearSubst _ (monomial (formExponent j) (1 : R))) = _
  rw [h, coeff_monomial]
  simp [Matrix.diagonal_apply, formExponent_injective.eq_iff, eq_comm]

/-- The homomorphism `PGL₂(R) → PGL_m(R)` induced by the principal homomorphism, which sends
scalar matrices to scalar matrices.

See more: fock-goncharov-moduli-local-systems p.23
Convention: PGL is Mathlib's quotient of GL by its centre. -/
noncomputable def principalPGL (m : ℕ) : PGL(2, R) →* PGL(m, R) :=
  QuotientGroup.lift _ (Matrix.ProjGenLinGroup.mk.comp (principalHom m)) <| by
    intro z hz
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨u, rfl⟩ := hz
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show principalHom m (Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
        Matrix.GeneralLinearGroup.scalar (Fin m) (u ^ (m - 1)) from
        Units.ext (by simpa [principalHom, Matrix.diagonal_pow, Pi.pow_def] using
          formMatrix_scalar m (u : R)),
      Matrix.ProjGenLinGroup.mk_scalar]

end FockGoncharov
