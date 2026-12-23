import Canon.Lemmas.DrinfeldCategory.OpForm.Transfer
import Canon.Lemmas.DrinfeldCategory.TwistPackage

/-!
# The coproduct of `U_h(𝔤)` at `t` through a twist of the coproduct at `-t`

Let `ψ` be an isomorphism of the `h`-adic quantum group at the parameter `-t` onto `U(g)[[ℏ]]`
that carries its coproduct to `x ↦ F Δ₀(x) F⁻¹`, for an invertible series `F` over the tensor
square of `U(g)` and the cocommutative coproduct `Δ₀`.  The isomorphism `ψ'` of the algebra at
the parameter `t` onto `U(g)[[ℏ]]` that sends the generators `E_i`, `F_i`, `H_i` where `ψ`
sends them carries the coproduct of the algebra at `t` to `x ↦ (D F₂₁) Δ₀(x) (D F₂₁)⁻¹`, where
`D` is the image under `ψ' ⊗̂ ψ'` of the diagonal part.

## Main results

* `UniversalEnvelopingAlgebra.map_legs_swap_map_comul`: the coproduct of `U(g)`, applied to the
  coefficients of a series, is not changed by the exchange of the two factors.
* `QuantumGroup.UhB.tensorSquare_map_negEquiv_symm_trans_comul`: the image of the coproduct of
  the algebra at `t`.
-/

open scoped TensorProduct

open PowerSeries

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

section Cocommutative

attribute [local instance] LieRing.ofAssociativeRing

/-- The coproduct of `U(g)` is cocommutative: applied to the coefficients of a series, it is not
changed by the exchange of the two factors of the tensor square. -/
theorem map_legs_swap_map_comul (s : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (PowerSeries.map (comul k g).toRingHom s) =
      PowerSeries.map (comul k g).toRingHom s := by
  have h : (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).comp (comul k g) = comul k g := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (comul k g (ι k x)) =
      comul k g (ι k x)
    have hc : comul k g (ι k x) = diag k g 2 x := lift_ι_apply k _ x
    rw [hc, legs_swap_two, tensorPowerMap_swap_two]
    exact pull_diag k g _ (by decide) x
  ext n
  rw [coeff_map, coeff_map]
  exact AlgHom.congr_fun h _

end Cocommutative

end UniversalEnvelopingAlgebra

namespace QuantumGroup

namespace UhB

open UniversalEnvelopingAlgebra

universe u v

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type u) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) (g : Type v) [LieRing g] [LieAlgebra k g]

/-- **The coproduct at `t` through a twist of the coproduct at `-t`.**  Let `ψ` be an
isomorphism of the algebra at the parameter `-t` onto `U(g)[[ℏ]]` that carries its coproduct to
`x ↦ F Δ₀(x) F⁻¹`, and `ψ'` its composite with the isomorphism from the algebra at `t` that
fixes the generators.  Then `ψ'` carries the coproduct of the algebra at `t` to
`x ↦ D F₂₁ Δ₀(x) F₂₁⁻¹ D'`, where `D` and `D'` are the images under `ψ' ⊗̂ ψ'` of the diagonal
part `exp (t h ∑ d_i c_ij d_j H_i ⊗̂ H_j)` and of its inverse. -/
theorem tensorSquare_map_negEquiv_symm_trans_comul (hC : C.IsFiniteType)
    (ψ : UhB k C (-t) ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΔ : ∀ x : UhB k C (-t),
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (comul k C (-t) x))) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
            (Hadic.FormalSeries.toPowerSeries (ψ x)) *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (x : UhB k C t) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
            ((negEquiv k C t).symm.trans ψ).toAlgHom (comul k C t x))) =
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
              ((negEquiv k C t).symm.trans ψ).toAlgHom (rMatrix.cartan k C t t))) *
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
          (Hadic.FormalSeries.toPowerSeries (((negEquiv k C t).symm.trans ψ) x)) *
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
              ((negEquiv k C t).symm.trans ψ).toAlgHom (rMatrix.cartan k C t (-t)))) := by
  -- the coproduct at `t` is the conjugate by the diagonal part of the flipped transported one
  have h1 : rMatrix.cartan k C t t *
      Hadic.exp k ((X * -t : k⟦X⟧) • rMatrix.cartanExponent k C t) = 1 :=
    exp_mul_exp_of_add_eq_zero k C t _ (add_neg_cancel t)
  have e1 : comul k C t x = rMatrix.cartan k C t t *
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t)
        (Hadic.transportComul k (negEquiv k C t) (comul k C (-t)) x) *
      rMatrix.cartan k C t (-t) := by
    have h := congrArg (rMatrix.cartan k C t t * ·) (cartan_mul_comul_eq k C t hC x)
    simp only [← mul_assoc] at h
    rw [h1, one_mul] at h
    exact h
  -- the transported coproduct, carried on by `ψ'`, is the coproduct at `-t` carried by `ψ`
  have e2 : Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
        ((negEquiv k C t).symm.trans ψ).toAlgHom
        (Hadic.transportComul k (negEquiv k C t) (comul k C (-t)) x) =
      Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
        (comul k C (-t) ((negEquiv k C t).symm x)) := by
    have hx : Hadic.transportComul k (negEquiv k C t) (comul k C (-t)) x =
        Hadic.completedTensorMap k (negEquiv k C t).toAlgHom (negEquiv k C t).toAlgHom
          (comul k C (-t) ((negEquiv k C t).symm x)) := by
      have h := Hadic.transportComul_apply k (negEquiv k C t) (comul k C (-t))
        ((negEquiv k C t).symm x)
      rwa [AlgEquiv.apply_symm_apply] at h
    have hc : ((negEquiv k C t).symm.trans ψ).toAlgHom.comp (negEquiv k C t).toAlgHom =
        ψ.toAlgHom := by
      refine AlgHom.ext fun y => ?_
      change ψ ((negEquiv k C t).symm (negEquiv k C t y)) = ψ y
      rw [AlgEquiv.symm_apply_apply]
    rw [hx, ← AlgHom.comp_apply, ← Hadic.completedTensorMap_comp, hc]
  have e3 := congrArg (fun z => Hadic.FormalSeries.toPowerSeries
    (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
      (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
        ((negEquiv k C t).symm.trans ψ).toAlgHom z))) e1
  simp only [map_mul] at e3
  rw [e3, toPowerSeries_tensorSquare_map_completedTensorComm, e2, hΔ, map_mul, map_mul,
    map_legs_swap_map_comul]
  simp only [mul_assoc]
  rfl

end UhB

end QuantumGroup
