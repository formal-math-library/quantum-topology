/-
The twist automorphisms of the genus two spherical DAHA.
-/
import Canon.DAHA.GenusTwo.Macdonald

/-!
# Twists of the genus two spherical DAHA

The twists of the three `B` loops come from automorphisms of the q-difference operators, which
fix the variables and multiply one shift by a monomial; those of the three `A` loops are
conjugations by operators diagonal on the Macdonald basis, with Gaussian weights.

## Main definitions

* `GenusTwoDAHA.IsBAutomorphism u k β`: the automorphism `b_{ij}` of the q-difference operators,
  where `k + 1` is left out of `{i, j}`.
* `GenusTwoDAHA.IsAAutomorphism u w Ψ k α`: the adjoint action `a_k` on all endomorphisms of
  the symmetric polynomials, for the Macdonald polynomials `Ψ`.
* `GenusTwoDAHA.IsTwistFamily u w τ`: the six automorphisms `a_k` and `b_{ij}` of the algebra.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K]

/-- The automorphism `β` of the algebra of q-difference operators of step `q^{1/2}`, for
`q^{1/4} = u`, is **b_{ij}**, where `k + 1` is left out of `{i, j}`: it fixes the multiplications
by rational functions and the shifts of the two other variables, and sends the shift `δ` of
`x_{ij}` to `q^{1/4} x_{ij} δ`.

See more: arthamonov-shakirov-genus-two-generalization p.7
Convention: the variable `X k` and the index `k` belong to the pair of indices other than `k + 1`; the inverse shifts follow, an automorphism respecting inverses. -/
def IsBAutomorphism (u : Kˣ) (k : Fin 3)
    (β : qDifferenceOperators K (u ^ 2) ≃ₐ[K] qDifferenceOperators K (u ^ 2)) : Prop :=
  (∀ (f : RatFun K) (d : qDifferenceOperators K (u ^ 2)),
    (d : Module.End K (RatFun K)) = Algebra.lmul K (RatFun K) f → β d = d) ∧
  ∀ (i : Fin 3) (d : qDifferenceOperators K (u ^ 2)),
    (d : Module.End K (RatFun K)) = (qShift (u ^ 2) (Pi.single i 1)).toLinearMap →
      (β d : Module.End K (RatFun K)) = if i = k then
          Algebra.lmul K (RatFun K) (algebraMap K (RatFun K) (u : K) * X k) *
            (qShift (u ^ 2) (Pi.single k 1)).toLinearMap
        else (d : Module.End K (RatFun K))

/-- The automorphism `α` of the algebra of all endomorphisms of the symmetric polynomials is the
**adjoint action `a_k`** of the operator `A_k` on the Macdonald polynomials `Ψ`: `Ψ` is a
spanning family of genus two Macdonald polynomials, `A_k` multiplies the polynomial of `j` by
`q^{j_k² / 4} t^{j_k / 2}`, and `α` sends every endomorphism `h`, in the spherical DAHA or not, to
`A_k⁻¹ h A_k`.

See more: arthamonov-shakirov-genus-two-generalization p.8
Convention: any two units stand for the fourth roots; the Macdonald polynomials are required to span, so that `A_k` is determined; where they do not exist or do not span, outside the source's domain of formal parameters, no automorphism is `a_k`. -/
def IsAAutomorphism (u w : Kˣ) (Ψ : (Fin 3 → ℤ) → symmetricPolynomials K) (k : Fin 3)
    (α : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)) :
    Prop :=
  IsMacdonaldFamily u w (fun j => (Ψ j : RatFun K)) ∧ Submodule.span K (Set.range Ψ) = ⊤ ∧
    ∃ G : symmetricPolynomials K ≃ₗ[K] symmetricPolynomials K,
      (∀ j, IsAdmissible j →
        G (Ψ j) = ((u : K) ^ (j k * j k) * (w : K) ^ (2 * j k)) • Ψ j) ∧
      ∀ h, α h = G.symm.toLinearMap ∘ₗ h ∘ₗ G.toLinearMap

/-- A family `τ` of automorphisms of the genus two spherical DAHA consists of the **twist
automorphisms**: for one spanning family of Macdonald polynomials, the same for the three `k`,
`τ (A k)` is the restriction to the algebra of the adjoint action `a_k` on all
endomorphisms of the symmetric polynomials, and `τ (B k)` is induced by the automorphism `b_{ij}`
of the q-difference operators: if `d` restricts to `a`, then `b_{ij} d` restricts to `τ (B k) a`.
That such a family exists says that `a_k` and `b_{ij}` preserve the algebra; this is not assumed.

See more: arthamonov-shakirov-genus-two-generalization p.8
See more: arthamonov-shakirov-genus-two-generalization p.7
Convention: `b_{ij}` is applied to every q-difference operator that restricts to the given element; where `a_k` or `b_{ij}` does not exist or does not preserve the algebra, no family consists of twist automorphisms. -/
def IsTwistFamily (u w : Kˣ) (τ : Loop → (sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w)) : Prop :=
  (∃ Ψ : (Fin 3 → ℤ) → symmetricPolynomials K, ∀ k : Fin 3, ∃ α, IsAAutomorphism u w Ψ k α ∧
    ∀ a, (τ (.A k) a : Module.End K (symmetricPolynomials K)) =
      α (a : Module.End K (symmetricPolynomials K))) ∧
  ∀ k : Fin 3, ∃ β, IsBAutomorphism u k β ∧
    ∀ (a : sphericalDAHA u w) (d : qDifferenceOperators K (u ^ 2)),
      IsRestriction (a : Module.End K (symmetricPolynomials K)) d →
        IsRestriction (τ (.B k) a : Module.End K (symmetricPolynomials K)) (β d)

end GenusTwoDAHA
