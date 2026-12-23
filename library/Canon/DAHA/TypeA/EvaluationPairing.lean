/-
Cherednik's evaluation pairing on symmetric Laurent polynomials and its quotient.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The evaluation pairing in type A

For `q = r²` and `t = v²` the pairing of two Laurent polynomials is the value at `t^(-ρ)` of
`f(Y⁻¹) g`.  The double affine Hecke algebra acts on the quotient of the symmetric Laurent
polynomials by the kernel of the pairing through the elements that keep symmetric
polynomials symmetric, among them the spherical algebra.

## Main definitions

* `DAHA.TypeA.symmetricLaurent`: the symmetric Laurent polynomials.
* `DAHA.TypeA.evalSpectrum`: evaluation at `X_j = q^(μ_j) t^(N - j)`.
* `DAHA.TypeA.evaluationPairing`: the pairing `{f, g}`.
* `DAHA.TypeA.TorusSpace`: the symmetric Laurent polynomials modulo the kernel of the pairing.
* `DAHA.TypeA.sphericalAlgebra`: the spherical algebra `e H e`, written without `e`.
* `DAHA.TypeA.ActsOnTorusSpace`: an element of the algebra induces an endomorphism of the quotient.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K]

variable (K) in
/-- The algebra of symmetric Laurent polynomials in `N = n + 1` variables: those fixed by every
exchange of two neighbouring variables.

See more: cherednik-jones-polynomials-torus p.8
See more: cherednik-jones-polynomials-torus p.7
See more: gorsky-negut-refined-knot-invariants p.5
Convention: the W-invariant part of the polynomial representation, W = S_N, on the weights of GL_N, so exponents in ℤ^N, over any field; Gorsky–Neguț's symmetric polynomials are those with exponents ≥ 0. -/
def symmetricLaurent (n : ℕ) : Subalgebra K (Laurent K n) :=
  ⨅ i : Fin n, AlgHom.equalizer (simpleSwap i).toAlgHom (AlgHom.id K (Laurent K n))

/-- The value of a term at `t^(-ρ)`. -/
@[simp]
theorem evalRho_single (v : Kˣ) {n : ℕ} (a : Exponent n) (c : K) :
    evalRho v (AddMonoidAlgebra.single a c) = c * (rhoScalar v a : K) := by
  simp [evalRho]

/-- Evaluation at the spectral point `t^(ρ_N) q^μ` of a partition, where `ρ_N = (N - 1, …, 1, 0)`:
the `j`-th variable, counted from `1`, goes to `q^(μ_j) t^(N - j)`.  A symmetric function `f` of
Gorsky–Neguț's `Y_1, …, Y_N` multiplies the Macdonald polynomial of `μ` by this value of `f`.

See more: gorsky-negut-refined-knot-invariants p.7
See more: aganagic-shakirov-knot-homology-refined p.26
See more: aganagic-shakirov-knot-homology-refined p.46
Convention: sources differ: GN p.7's point, as printed; AS pp.26, 46 have q^λ t^ρ with ρ centred, which S and T take: t^(-(N-1)/2) times this one (`evalSpectrum_centred_var`), for the SU(N) weight λ = μ - |μ|/N a further q^(-|μ|/N) times. For more than N rows only the first N are read. -/
def evalSpectrum (n : ℕ) (q t : Kˣ) (μ : YoungDiagram) : Laurent K n →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Exponent n)
    { toFun := fun a =>
        ((∏ j : Fin (n + 1), (q ^ μ.rowLen j * t ^ (n - j : ℕ)) ^ a.toAdd j : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }

/-- Cherednik's evaluation pairing `{f, g} = (f(Y⁻¹) g)(t^(-ρ))` of two Laurent polynomials, for
`q = r²` and `t = v²`.  The element `f(Y⁻¹)` is the image of `f(X)` under `σ = τ₊ τ₋⁻¹ τ₊`, which
carries `X_j` to `Y_j⁻¹`.

See more: cherednik-jones-polynomials-torus p.8 -/
def evaluationPairing (n : ℕ) (r v : Kˣ) : Laurent K n →ₗ[K] Laurent K n →ₗ[K] K :=
  LinearMap.compr₂
    ((polynomialRep n (r ^ 2) v).toLinearMap ∘ₗ
      (tauWord n r v (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0)).toLinearMap ∘ₗ
        ofLaurent.toLinearMap)
    (evalRho v).toLinearMap

/-- The pairing of two symmetric Laurent polynomials. -/
def symmetricPairing (n : ℕ) (r v : Kˣ) :
    symmetricLaurent K n →ₗ[K] symmetricLaurent K n →ₗ[K] K :=
  (evaluationPairing n r v).compl₁₂ (symmetricLaurent K n).val.toLinearMap
    (symmetricLaurent K n).val.toLinearMap

/-- The kernel of the evaluation pairing on symmetric Laurent polynomials, on either side.

See more: gorsky-negut-refined-knot-invariants p.9
See more: cherednik-jones-polynomials-torus p.8
Convention: both sides are taken; they agree where the pairing is symmetric, as it is for t ≠ 1. -/
def evaluationKernel (n : ℕ) (r v : Kˣ) : Submodule K (symmetricLaurent K n) :=
  LinearMap.ker (symmetricPairing n r v) ⊓ LinearMap.ker (symmetricPairing n r v).flip

/-- The space of the torus: symmetric Laurent polynomials modulo the kernel of the evaluation
pairing, on which the pairing is non-degenerate.  For `q` a primitive root of unity of order
`k + β N` and `t = q^β` it is finite-dimensional.

See more: gorsky-negut-refined-knot-invariants p.9
See more: cherednik-jones-polynomials-torus p.8
Convention: GL_N, as GN's sh_N acts on symmetric functions of N variables, e_N not set to 1; for β = 1 the k × N rectangle of GN is a basis (`isTorusBasis_rectangle`). The form is Cherednik's evaluation pairing {f,g}; for one with orthogonal degrees the kernel leaves an infinite quotient. -/
abbrev TorusSpace (n : ℕ) (r v : Kˣ) : Type _ :=
  symmetricLaurent K n ⧸ evaluationKernel n r v

/-- The spherical double affine Hecke algebra `e H e` for `q = r²`: the elements that every `T_i`
multiplies by `t^(1/2)` from either side, a subalgebra without the unit of the whole algebra.

See more: gorsky-negut-refined-knot-invariants p.7
Convention: written without the idempotent e, which needs division; where e exists these elements are exactly e·H·e, with unit e (`sphericalAlgebra_corner`, `exists_symmetrizer_two`). -/
def sphericalAlgebra (n : ℕ) (r v : Kˣ) : NonUnitalSubalgebra K (Algebra n (r ^ 2) v) where
  carrier := {H | ∀ i : Fin n,
    ((tUnit (i : ℕ) : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) * H = (v : K) • H ∧
      H * ((tUnit (i : ℕ) : (Algebra n (r ^ 2) v)ˣ) : Algebra n (r ^ 2) v) = (v : K) • H}
  zero_mem' i := by simp
  add_mem' {H H'} hH hH' i := by simp [mul_add, add_mul, (hH i).1, (hH i).2, (hH' i).1, (hH' i).2]
  mul_mem' {H H'} hH hH' i :=
    ⟨by rw [← mul_assoc, (hH i).1, smul_mul_assoc], by rw [mul_assoc, (hH' i).2, mul_smul_comm]⟩
  smul_mem' c H hH i :=
    ⟨by rw [mul_smul_comm, (hH i).1, smul_comm], by rw [smul_mul_assoc, (hH i).2, smul_comm]⟩

/-- The element `H` of the double affine Hecke algebra induces the endomorphism `A` of the space
of the torus: it carries each symmetric Laurent polynomial to a symmetric one, and the class to
the image under `A`.  There is at most one such `A`.

See more: gorsky-negut-refined-knot-invariants p.9
Convention: defined for every element of the algebra that keeps symmetric polynomials symmetric, as those of the spherical algebra do. -/
def ActsOnTorusSpace {n : ℕ} {r v : Kˣ} (H : Algebra n (r ^ 2) v)
    (A : Module.End K (TorusSpace n r v)) : Prop :=
  ∀ f : symmetricLaurent K n, ∃ g : symmetricLaurent K n,
    (g : Laurent K n) = polynomialRep n (r ^ 2) v H f ∧
      A (Submodule.Quotient.mk f) = Submodule.Quotient.mk g

end DAHA.TypeA

end
