/-
The twist of a quasi-bialgebra, for the algebraic or a completed tensor product.
-/
import Canon.Hopf.AdicQuasiBialgebra

/-!
# Twists of a quasi-bialgebra

Let `k` be a commutative ring, `I` an ideal of `k` and `H` a `k`-algebra. Write `⊗̂` for the
`I`-adically completed tensor product: `H ⊗̂ H` and `H ⊗̂ H ⊗̂ H` are the `I`-adic completions of
the algebras `H ⊗ H` and `(H ⊗ H) ⊗ H`. For `I = ⊥` these are `H ⊗ H` and `(H ⊗ H) ⊗ H`; for a
power series ring `k = K⟦ℏ⟧` and `I = (ℏ)` they are the `ℏ`-adically completed tensor powers.

Let `Q` be a quasi-bialgebra structure on `H` for `⊗̂`, with comultiplication `Δ`, counit `ε`
and associator `Φ`. A twist `J` for `Q` is an invertible element of `H ⊗̂ H` with
`(ε ⊗̂ id)(J) = 1 = (id ⊗̂ ε)(J)`. It gives the twisted quasi-bialgebra `H^J`, with the same
algebra and counit, the comultiplication `x ↦ J⁻¹ Δ(x) J` and the associator
`(1 ⊗̂ J)⁻¹ ((id ⊗̂ Δ)(J))⁻¹ Φ (Δ ⊗̂ id)(J) (J ⊗̂ 1)`.

## Main definitions

* `Hopf.AdicQuasiBialgebra.IsTwistedBy Q J Δ' Φ'`: `J` is a twist for `Q`, and `Δ'` and `Φ'`
  are the comultiplication and the associator of `H^J`.
-/

namespace Hopf

namespace AdicQuasiBialgebra

open scoped TensorProduct

open AdicAlgebra

variable {k : Type*} [CommRing k] {I : Ideal k} {H : Type*} [Ring H] [Algebra k H]

/-- The twist of a quasi-bialgebra: `J` is a twist for the quasi-bialgebra `Q`, and `Δ'` and
`Φ'` are the comultiplication and the associator of the quasi-bialgebra `H^J`, which is twist
equivalent to `Q` by the twist `J`.

Here `Q` is a quasi-bialgebra structure on the `k`-algebra `H` for the `I`-adically completed
tensor product `⊗̂`, with comultiplication `Δ : H → H ⊗̂ H`, counit `ε : H → k` and associator
`Φ` in `H ⊗̂ H ⊗̂ H`, where `I` is an ideal of the commutative ring `k`. For `I = ⊥` the
completed tensor powers are the algebraic ones and `Q` is a quasi-bialgebra over `k`; for
`k = K⟦ℏ⟧` and `I = (ℏ)` they are the `ℏ`-adically completed ones and `Q` is a topological
quasi-bialgebra.

A twist `J` is an invertible element of the algebra `H ⊗̂ H` with `(ε ⊗̂ id)(J) = 1` and
`(id ⊗̂ ε)(J) = 1`, where `k ⊗ H` and `H ⊗ k` are identified with `H`. The quasi-bialgebra `H^J`
has the algebra and the counit of `Q`, the comultiplication `Δ' x = J⁻¹ Δ(x) J` and the
associator `Φ' = (1 ⊗̂ J)⁻¹ ((id ⊗̂ Δ)(J))⁻¹ Φ (Δ ⊗̂ id)(J) (J ⊗̂ 1)`, the products and inverses
being taken in `H ⊗̂ H ⊗̂ H`.

Convention: `⊗̂` is the completion at an ideal `I` of `k`: the algebraic tensor product for `I = ⊥`, the `ℏ`-adic one for `k = K⟦ℏ⟧`, `I = (ℏ)`; the cube is bracketed to the left; `H^J` is given by its comultiplication and its associator, its algebra and counit being those of `Q`.

See more: egno-tensor-categories p.128 -/
structure IsTwistedBy (Q : AdicQuasiBialgebra I H) (J : (completion I (H ⊗[k] H))ˣ)
    (Δ' : H →ₐ[k] completion I (H ⊗[k] H)) (Φ' : completion I ((H ⊗[k] H) ⊗[k] H)) :
    Prop where
  /-- The twist is normalised on the left: `(ε ⊗̂ id)(J) = 1`. -/
  counit_left : map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map Q.counit (AlgHom.id k H))) J.val = 1
  /-- The twist is normalised on the right: `(id ⊗̂ ε)(J) = 1`. -/
  counit_right : map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit)) J.val = 1
  /-- The twisted comultiplication: `Δ' x = J⁻¹ Δ(x) J`. -/
  comul : ∀ x : H, Δ' x = J⁻¹.val * Q.comul x * J.val
  /-- The twisted associator:
  `Φ' = (1 ⊗̂ J)⁻¹ ((id ⊗̂ Δ)(J))⁻¹ Φ (Δ ⊗̂ id)(J) (J ⊗̂ 1)`. -/
  associator : Φ' = (Units.map (oneTensor I H).toMonoidHom J)⁻¹.val *
    (Units.map (comulRight I H Q.comul).toMonoidHom J)⁻¹.val * Q.associator.val *
    comulLeft I Q.comul J.val * tensorOne I H J.val

end AdicQuasiBialgebra

end Hopf
