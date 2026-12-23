import Canon.Hadic.TensorSquare
import Canon.Lemmas.DrinfeldCategory.QuasitriangularTwist
import Canon.Lemmas.Lie.Cabling
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhRMatrix

/-!
# The twist package of `U_h(𝔤)` for the R-matrix `D Θ⁻¹`

The twist package of `QuantumGroup.UhB k C t` for a Lie algebra `g` with a two-tensor `τ`, in the
form of Habiro and Lê: an isomorphism `ψ` of `U_h(𝔤)` onto `U(g)[[ℏ]]` and a series `F` that
twists the cocommutative coproduct and `exp(ℏ τ / 2)` into the images of the coproduct and of the
R-matrix `D Θ⁻¹` (`QuantumGroup.UhB.rMatrixOp`), such that the twist of the trivial associator
back along `F` is an associator of `(g, τ)`.

## Main definitions

* `QuantumGroup.UhB.IsTwistPackageOp`: the twist package for the R-matrix `D Θ⁻¹`.
-/

open scoped TensorProduct

open PowerSeries UniversalEnvelopingAlgebra

namespace QuantumGroup

namespace UhB

universe u v

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type u) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The twist package of `U_h(𝔤)` at the parameter `t` for the R-matrix `D Θ⁻¹`, for a Lie
algebra `g` with a two-tensor `τ` and a word `w`: an isomorphism `ψ : U_h(𝔤) → U(g)[[ℏ]]` of
algebras over `k⟦X⟧` and an invertible series `F` in `(U(g) ⊗ U(g))[[ℏ]]` with constant term `1`
and `(ε ⊗ id) F = (id ⊗ ε) F = 1`, such that the series
`(id ⊗ Δ₀)(F)⁻¹ · F₂₃⁻¹ · F₁₂ · (Δ₀ ⊗ id)(F)`, whose twist by `F⁻¹` is `1`, is an associator
of `(g, τ)`, and `ψ` carries the coproduct of `U_h(𝔤)` to `x ↦ F Δ₀(x) F⁻¹`, its R-matrix
`D Θ⁻¹` along `w` to `F₂₁ exp(ℏ τ / 2) F⁻¹` and its counit to the counit of `U(g)`. -/
structure IsTwistPackageOp (hC : C.IsFiniteType) (τ : g ⊗[k] g) (w : List I)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) : Prop where
  /-- The constant term of `F` is `1`. -/
  coeff_zero :
    PowerSeries.coeff 0 (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1
  /-- `(ε ⊗ id) F = 1` and `(id ⊗ ε) F = 1`. -/
  counit_twist : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
    (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1
  /-- The series whose twist by `F⁻¹` is `1` is an associator of `(g, τ)`. -/
  assoc : LieAlgebra.IsAlgAssociator k g τ (twistAssociator k g F)
  /-- `ψ` carries the coproduct of `U_h(𝔤)` to `x ↦ F Δ₀(x) F⁻¹`. -/
  comul : ∀ x : UhB k C t,
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (UhB.comul k C t x))) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
          (Hadic.FormalSeries.toPowerSeries (ψ x)) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  /-- `ψ` carries the R-matrix `D Θ⁻¹` of `U_h(𝔤)` to `F₂₁ exp(ℏ τ / 2) F⁻¹`. -/
  rMatrix : Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (UhB.rMatrixOp k C t hC w))) =
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      expHalf k g τ *
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  /-- `ψ` carries the counit of `U_h(𝔤)` to the counit of `U(g)`. -/
  counit : ∀ x : UhB k C t,
    PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ x)) = UhB.counit k C t x

end UhB

end QuantumGroup
