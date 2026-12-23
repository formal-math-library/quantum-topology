/-
Quasi-bialgebras for a completed tensor product.
-/
import Canon.Hopf.AdicTensor

/-!
# Quasi-bialgebras for a completed tensor product

Let `k` be a commutative ring, `I` an ideal of `k` and `H` a `k`-algebra. Write `⊗̂` for the
`I`-adically completed tensor product, so that `H ⊗̂ H`, `H ⊗̂ H ⊗̂ H` and `H ⊗̂ H ⊗̂ H ⊗̂ H` are
the `I`-adic completions of the algebras `H ⊗ H`, `(H ⊗ H) ⊗ H` and `((H ⊗ H) ⊗ H) ⊗ H`.

A quasi-bialgebra structure on `H` for `⊗̂` has a comultiplication `Δ : H → H ⊗̂ H`, a counit
`ε : H → k` and an invertible associator `Φ` in `H ⊗̂ H ⊗̂ H`, subject to the laws of a
quasi-bialgebra read in the completed tensor powers. For `I = ⊥` the completed tensor powers are
the algebraic ones and this is a quasi-bialgebra over `k`; for a power series ring `k = K⟦ℏ⟧`
and `I = (ℏ)` it is a topological quasi-bialgebra, with `ℏ`-adically completed tensor powers.

## Main definitions

* `Hopf.AdicQuasiBialgebra I H`: quasi-bialgebra structures on `H` for the `I`-adically
  completed tensor product.
-/

namespace Hopf

open scoped TensorProduct

open AdicAlgebra

universe u v

/-- A quasi-bialgebra structure on a `k`-algebra `H` for the `I`-adically completed tensor
product `⊗̂`: algebra maps `Δ : H → H ⊗̂ H` (the comultiplication) and `ε : H → k` (the counit)
and an invertible element `Φ` of `H ⊗̂ H ⊗̂ H` (the associator) such that
`(id ⊗̂ Δ)(Δ h) = Φ (Δ ⊗̂ id)(Δ h) Φ⁻¹` for all `h`,
`(id ⊗̂ id ⊗̂ Δ)(Φ) (Δ ⊗̂ id ⊗̂ id)(Φ) = (1 ⊗̂ Φ) (id ⊗̂ Δ ⊗̂ id)(Φ) (Φ ⊗̂ 1)`,
`(ε ⊗̂ id)(Δ h) = h = (id ⊗̂ ε)(Δ h)` and `(id ⊗̂ ε ⊗̂ id)(Φ) = 1 ⊗̂ 1`.

The completed tensor powers of `H` are the `I`-adic completions of the algebras `H ⊗ H`,
`(H ⊗ H) ⊗ H` and `((H ⊗ H) ⊗ H) ⊗ H`. The two counit laws are equations in the completion of
`H`, which is `H` when `H` is separated and complete. For `I = ⊥` this is a quasi-bialgebra
over `k`, with the algebraic tensor product; for `k = K⟦ℏ⟧` and `I = (ℏ)` it is a topological
quasi-bialgebra, with the `ℏ`-adically completed tensor product.

Convention: the source takes a field `k` and the tensor product over `k`, which is the case `I = ⊥`; here `k` is a commutative ring and `⊗̂` is the completion of the tensor product at an ideal `I` of `k`; tensor powers are bracketed to the left.

See more: egno-tensor-categories p.128 -/
structure AdicQuasiBialgebra {k : Type u} [CommRing k] (I : Ideal k) (H : Type v) [Ring H]
    [Algebra k H] where
  /-- The comultiplication `Δ`. -/
  comul : H →ₐ[k] completion I (H ⊗[k] H)
  /-- The counit `ε`. -/
  counit : H →ₐ[k] k
  /-- The associator `Φ`, an invertible element of the completion of `(H ⊗ H) ⊗ H`. -/
  associator : (completion I ((H ⊗[k] H) ⊗[k] H))ˣ
  /-- Quasi-coassociativity: `(id ⊗̂ Δ)(Δ h) Φ = Φ (Δ ⊗̂ id)(Δ h)`. -/
  comul_associator : ∀ h : H, comulRight I H comul (comul h) * associator.val =
    associator.val * comulLeft I comul (comul h)
  /-- The pentagon identity
  `(id ⊗̂ id ⊗̂ Δ)(Φ) (Δ ⊗̂ id ⊗̂ id)(Φ) = (1 ⊗̂ Φ) (id ⊗̂ Δ ⊗̂ id)(Φ) (Φ ⊗̂ 1)`. -/
  pentagon : comulRight I (H ⊗[k] H) comul associator.val *
      tensorMap I ((comulLeft I comul).comp (of I (H ⊗[k] H))) (of I H) associator.val =
    map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H)) associator.val *
      tensorMap I ((comulRight I H comul).comp (of I (H ⊗[k] H))) (of I H) associator.val *
      map I (Algebra.TensorProduct.includeLeft :
        (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) associator.val
  /-- Left counit law: `(ε ⊗̂ id)(Δ h) = h`. -/
  counit_comul : ∀ h : H, map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map counit (AlgHom.id k H))) (comul h) = of I H h
  /-- Right counit law: `(id ⊗̂ ε)(Δ h) = h`. -/
  comul_counit : ∀ h : H, map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) counit)) (comul h) = of I H h
  /-- Normalisation of the associator: `(id ⊗̂ ε ⊗̂ id)(Φ) = 1 ⊗̂ 1`. -/
  counit_associator : map I (Algebra.TensorProduct.map
    ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) counit)) (AlgHom.id k H)) associator.val = 1

end Hopf
