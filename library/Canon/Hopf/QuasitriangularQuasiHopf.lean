/-
Quasitriangular quasi-Hopf algebras, for the algebraic and for a completed tensor product.
-/
import Canon.Hopf.AdicQuasiBialgebra
import Canon.Lemmas.Hopf.AdicLinear
import Canon.Lemmas.Hopf.TensorSwap

/-!
# Quasitriangular quasi-Hopf algebras

Let `k` be a commutative ring, `I` an ideal of `k` and `H` a `k`-algebra. Write `⊗̂` for the
`I`-adically completed tensor product: `H ⊗̂ H` and `H ⊗̂ H ⊗̂ H` are the `I`-adic completions
of the algebras `H ⊗ H` and `(H ⊗ H) ⊗ H`. For `I = 0` they are the algebraic tensor powers, and
for a power series ring `k = K⟦ℏ⟧` and `I = (ℏ)` they are the `ℏ`-adically completed ones, the
inverse limits of the quotients by `ℏⁿ`.

A quasi-Hopf algebra is a quasi-bialgebra `(H, Δ, ε, Φ)` that has an antipode `(S, α, β)` with
`S` bijective. It is quasitriangular when it comes with an invertible element `R` of `H ⊗̂ H`
such that the maps `V ⊗ W → W ⊗ V`, the action of `R` followed by the flip, form a braiding of
its modules, the associativity constraint being the action of `Φ`. In terms of `R` this says
that `R Δ(h) = Δᵒᵖ(h) R` for all `h` and that

* `(Δ ⊗̂ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ`,
* `(id ⊗̂ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹`,

where for `Φ = ∑ X ⊗ Y ⊗ Z` the element `Φ₃₁₂` has `X` in the third place, `Y` in the first
and `Z` in the second, and likewise for the other indices.

## Main definitions

* `Hopf.QuasitriangularQuasiHopfAlgebra I H`: quasitriangular quasi-Hopf algebra structures on
  `H` for the `I`-adically completed tensor product.
-/

open scoped TensorProduct

open AdicAlgebra

namespace Hopf

universe u v

/-- A quasitriangular quasi-Hopf algebra structure on a `k`-algebra `H`, for the `I`-adically
completed tensor product `⊗̂` at an ideal `I` of the commutative ring `k`. For `I = 0` the
tensor powers `H ⊗̂ H` and `H ⊗̂ H ⊗̂ H` are the algebraic ones and this is a quasitriangular
quasi-Hopf algebra over `k`; for `k = K⟦ℏ⟧` and `I = (ℏ)` they are the `ℏ`-adically completed
tensor powers `lim (H ⊗ H) ⧸ ℏⁿ (H ⊗ H)` and `lim (H ⊗ H ⊗ H) ⧸ ℏⁿ (H ⊗ H ⊗ H)`, and this is a
quasitriangular quasi-Hopf algebra in the formal sense, as `U(𝔤)⟦ℏ⟧` with a Drinfeld associator
and `R = exp(ℏ t / 2)`.

The structure consists of

* a quasi-bialgebra: algebra maps `Δ : H → H ⊗̂ H` and `ε : H → k` and an invertible associator
  `Φ` in `H ⊗̂ H ⊗̂ H` with `(id ⊗̂ Δ)(Δ h) = Φ (Δ ⊗̂ id)(Δ h) Φ⁻¹`, the pentagon identity, the
  two counit laws and `(id ⊗̂ ε ⊗̂ id)(Φ) = 1`;
* the condition of a quasi-Hopf algebra: there is an antipode `(S, α, β)`, a bijective unital
  antihomomorphism `S : H → H` and elements `α`, `β` of `H` with `∑ S(a₁) α a₂ = ε(a) α`,
  `∑ a₁ β S(a₂) = ε(a) β`, `∑ X β S(Y) α Z = 1` and `∑ S(X̄) α Ȳ β S(Z̄) = 1`, where
  `Δ a = ∑ a₁ ⊗ a₂`, `Φ = ∑ X ⊗ Y ⊗ Z` and `Φ⁻¹ = ∑ X̄ ⊗ Ȳ ⊗ Z̄`, the sums being convergent ones
  in the completion of `H`;
* an invertible element `R` of `H ⊗̂ H` with `R Δ(h) = Δᵒᵖ(h) R` for all `h`,
  `(Δ ⊗̂ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ` and `(id ⊗̂ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹`.

The three laws of `R` say that the maps `V ⊗ W → W ⊗ V`, the action of `R` followed by the
flip of the factors, are morphisms of modules and satisfy the two hexagon identities for the
associativity constraint given by the action of `Φ`: they form a braiding of the modules of `H`.

Convention: the braiding of the modules is asked through the three laws of `R`, Drinfeld's form of it; the antipode is asked to exist and is not part of the structure; `H` is any `k`-algebra, where the formal setting takes `H` topologically free over `K⟦ℏ⟧`, so separated and complete, and the equations of the counit and the antipode are read in the completion of `H`, which is then `H`.

See more: egno-tensor-categories p.285
See more: egno-tensor-categories p.218 -/
structure QuasitriangularQuasiHopfAlgebra {k : Type u} [CommRing k] (I : Ideal k) (H : Type v)
    [Ring H] [Algebra k H] extends AdicQuasiBialgebra I H where
  /-- There is an antipode `(S, α, β)` with `S` bijective. -/
  exists_antipode : ∃ (S : H →ₗ[k] H) (α β : H),
    S 1 = 1 ∧ (∀ a b : H, S (a * b) = S b * S a) ∧
    (∀ a : H, mapLinear I (mulInsertTwo S α LinearMap.id) (comul a) = of I H (counit a • α)) ∧
    (∀ a : H, mapLinear I (mulInsertTwo LinearMap.id β S) (comul a) = of I H (counit a • β)) ∧
    mapLinear I (mulInsertThree LinearMap.id β S α LinearMap.id) associator.val = 1 ∧
    mapLinear I (mulInsertThree S α LinearMap.id β S) associator⁻¹.val = 1 ∧
    Function.Bijective S
  /-- The universal R-matrix `R`, an invertible element of the completion of `H ⊗ H`. -/
  rMatrix : (completion I (H ⊗[k] H))ˣ
  /-- `R Δ(h) = Δᵒᵖ(h) R`, where `Δᵒᵖ` is `Δ` followed by the flip of the two factors. -/
  rMatrix_comul : ∀ h : H, rMatrix.val * comul h =
    map I (Algebra.TensorProduct.comm k H H).toAlgHom (comul h) * rMatrix.val
  /-- `(Δ ⊗̂ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ`. -/
  hexagon_fst : comulLeft I comul rMatrix.val =
    map I ((swapLast k H).comp (swapFirst k H)) associator.val *
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) rMatrix.val *
      map I (swapLast k H) associator⁻¹.val * oneTensor I H rMatrix.val * associator.val
  /-- `(id ⊗̂ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹`. -/
  hexagon_snd : comulRight I H comul rMatrix.val =
    map I ((swapFirst k H).comp (swapLast k H)) associator⁻¹.val *
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) rMatrix.val *
      map I (swapFirst k H) associator.val * tensorOne I H rMatrix.val * associator⁻¹.val

end Hopf
