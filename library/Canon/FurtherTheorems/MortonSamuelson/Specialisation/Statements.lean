/-
The coloured HOMFLYPT invariants of iterated cables as values of three-variable functions:
statement.
-/
import Canon.FieldTheory.RationalFunctionValue
import Canon.Homfly.TorusSkein
import Canon.FurtherTheorems.MortonSamuelson.HallCable
import Canon.FurtherTheorems.MortonSamuelson.IteratedCable

/-!
# The specialisation of `J^E` at `q = t = s⁻²`, `u = v²`

The invariants `J^E` of sequences of coprime pairs are rational functions of the variables `q`, `t`
and `u`, which are `X₀`, `X₁` and `X₂`.  Their values at `q = t = s⁻²`, `u = v²` are the coloured
HOMFLYPT invariants `J^H` of the iterated cables of the unknot, up to monomials in `v` and `s`.  The
field `K` is `ℚ(s, v)`, given as a field of fractions of `ℚ[X₀, X₁]` with `s = X₀` and `v = X₁`.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open EllipticHall Homfly MvPolynomial

/-- **The specialisation of `J^E` to the coloured HOMFLYPT invariants.**  For every sequence of
coprime pairs `(m₁, n₁), …, (m_k, n_k)` with `mᵢ > 0` and every `d` there are integers `a`, `b` such
that for every diagram `μ` with `d` cells

* there is exactly one invariant `J^E`, a rational function of `q`, `t` and `u`, and exactly one
  invariant `J^H`;
* the function `J^E` is defined at `q = t = s⁻²`, `u = v²`, and `v^a s^b` times its value there is
  `J^H`.

The parameters of Burban and Schiffmann are `σ = q` and `σ̄ = t⁻¹`.  At `q = t = s⁻²` they are `s⁻²`
and `s²`, so `σ σ̄ = 1`, and there the skein algebra of the thickened torus is isomorphic to the
elliptic Hall algebra.

Catalogue: qt-thm-w-part-morton-samuelson-elliptic-hall-2 -/
theorem exists_monomial_mul_value_eq {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
    (q t u : FractionRing (MvPolynomial (Fin 3) ℚ))
    (hq : q = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 0))
    (ht : t = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 1))
    (hu : u = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 2)) :
    (∀ xs : List (ℤ × ℤ), (∀ x ∈ xs, 0 < x.1 ∧ IsCoprime x.1 x.2) → ∀ d : ℕ, ∃ a b : ℤ,
      ∀ μ : YoungDiagram, μ.cells.card = d →
        (∃! J, IsHallInvariant q t u xs μ J) ∧ (∃! J, IsHomflyptInvariant v s xs μ J) ∧
        ∀ J J', IsHallInvariant q t u xs μ J → IsHomflyptInvariant v s xs μ J' →
          ∃ z : K, IsRationalValue ![(s : K)⁻¹ ^ 2, (s : K)⁻¹ ^ 2, (v : K) ^ 2] J z ∧
            (v : K) ^ a * (s : K) ^ b * z = J') ∧
      ∀ σ σ' : K, σ = (s : K)⁻¹ ^ 2 → σ'⁻¹ = (s : K)⁻¹ ^ 2 →
        σ' = (s : K) ^ 2 ∧ σ * σ' = 1 ∧ Nonempty (TorusAlgebra v s ≃ₐ[K] HallAlgebra σ σ'⁻¹) :=
  sorry

end FurtherTheorems.MortonSamuelson

end
