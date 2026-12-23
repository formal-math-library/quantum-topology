/-
The invariants of iterated cables defined by the elliptic Hall algebra.
-/
import Canon.EllipticHall.MacdonaldRepresentation

/-!
# The three-variable invariants of iterated cables

The representation of the elliptic Hall algebra on symmetric functions has its own cabling maps.
Applied to Macdonald functions and followed by Macdonald's evaluation, they define the invariants
`J^E` of Morton and Samuelson in the variables `q`, `t` and `u`.

## Main definitions

* `FurtherTheorems.MortonSamuelson.IsHallInvariant q t u xs μ J`: the scalar `J` is the invariant
  `J^E` of the sequence `xs` and the colour `μ`.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open EllipticHall EllipticHall.HallAlgebra SymmetricFunction

variable {K : Type*} [Field K]

/-- The scalar `J` is the invariant `J^E(m, n, λ; q, t, u)` of the sequence
`(m₁, n₁), …, (m_k, n_k)` of coprime pairs with `mᵢ > 0` and the diagram `λ`: the value of `Γ P_λ`
under Macdonald's evaluation map `p_k ↦ (1 - u^k) / (1 - t^k)`.  Here `P_λ` is the Macdonald
function in `q` and `t`, and `Γ` is the composite of the maps `Γ_(m,n) f = ι_(m,n) f · 1`, that of
the last pair acting first, for the action of the elliptic Hall algebra on symmetric functions and
`ι_(m,n) p_k = (q^k - 1) u_(km,kn)`.

See more: morton-samuelson-homflypt-skein-algebra p.33
Convention: m_i > 0 as on p. 28; the elliptic Hall algebra is that with the parameters q⁻¹, t⁻¹, for which the action printed on p. 32 exists (see `IsMacdonaldRepresentation`); q, t, u are elements of a field K, meant to be independent variables; the empty sequence is allowed; a relation in J. -/
def IsHallInvariant (q t u : K) (xs : List (ℤ × ℤ)) (μ : YoungDiagram) (J : K) : Prop :=
  (∀ x ∈ xs, 0 < x.1 ∧ IsCoprime x.1 x.2) ∧
    ∃ (ρ : nonnegative q⁻¹ t⁻¹ →ₐ[K] Module.End K (MvPolynomial ℕ K)) (ys : List Index)
      (P g : MvPolynomial ℕ K), IsMacdonaldRepresentation q⁻¹ t⁻¹ ρ ∧ ys.map Subtype.val = xs ∧
        IsMacdonaldFunction q t μ P ∧ IsCableValue q⁻¹ t⁻¹ ys P g ∧
        J = principalSpecialization t u g

end FurtherTheorems.MortonSamuelson

end
