import Canon.Homfly.SkeinAlgebra
import Canon.Hecke.Algebra

/-!
# The standard isomorphism between the skein algebra and the Hecke algebra

Let `s` be an invertible scalar.  The skein algebra of braids with parameters `t` and
`x = s - s⁻¹` is identified with the Hecke algebra with quadratic relation
`g ^ 2 = (q - 1) g + q`, where `q = s ^ 2`, by sending the class of `σ_i` to `t⁻¹ s⁻¹ g_i`.
`Homfly.IsStandardIso` says that a given algebra isomorphism is this one.
-/

namespace Homfly

/-- `IsStandardIso t s φ` says that the algebra isomorphism `φ` from the skein algebra of braids
on `k` strands with parameters `t`, `x` onto the Hecke algebra on `k` strands with quadratic
relation `g ^ 2 = (q - 1) g + q` is the standard one for the square root `s` of `q`: the
parameters satisfy `x = s - s⁻¹` and `q = s ^ 2`, and `φ` sends the class of every Artin generator
`σ i` to `t⁻¹ s⁻¹ • g_i`, where `g_i = T i`.

Convention: the source's relation x⁻¹σ - xσ⁻¹ = z is ours with t = x⁻¹ and our x = z, so its σ_i ↦ x s⁻¹ τ_i reads σ_i ↦ t⁻¹ s⁻¹ T_i; for t = 0 or s = 0, outside the source's range of invertible parameters, the inverse is 0 and no isomorphism on two or more strands is standard.

See more: aiston-morton-idempotents-hecke p.5 -/
def IsStandardIso {K : Type*} [Field K] (t s : K) {x q : K} {k : ℕ}
    (φ : SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebraB K (q - 1) q k) : Prop :=
  x = s - s⁻¹ ∧ q = s ^ 2 ∧
    ∀ i : Fin (k - 1), φ (SkeinAlgebra.ofBraid t x (Braid.BraidGroup.σ i)) =
      (t⁻¹ * s⁻¹) • HeckeAlgebraB.T (q - 1) q i

end Homfly
