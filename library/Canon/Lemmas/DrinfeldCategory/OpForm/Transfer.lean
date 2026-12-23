import Canon.Lemmas.DrinfeldCategory.BaseChange
import Canon.Lemmas.Hadic.TripleTensor
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm

/-!
# From the algebra at `-t` to the R-matrix `D Θ⁻¹` at `t`

Let `ψ` be an isomorphism of `U_h(𝔤)` at the parameter `-t` onto `U(g)[[ℏ]]`, and `ψ'` its
composite with the isomorphism of the algebra at `t` onto the algebra at `-t` that fixes the
generators.  Let `D` be the image under `ψ' ⊗̂ ψ'` of the diagonal part of `U_h(𝔤)` at `t`, as a
series over `U(g) ⊗ U(g)`.  If a series `F` twists `exp(ℏ τ / 2)`, for a symmetric tensor `τ`,
into the image under `ψ` of the product `R̃ R̊` at `-t`, then `F' = D F₂₁` twists it into the
image under `ψ'` of the R-matrix `D Θ⁻¹` at `t`.

## Main results

* `QuantumGroup.UhB.map_swap_tensorSquare_cartan`: the series `D` is symmetric.
* `QuantumGroup.UhB.tensorSquare_rMatrixOp_mul`: `R' · (D F₂₁) = (D F) · exp(ℏ τ / 2)` for the
  image `R'` of `D Θ⁻¹`.
-/

open scoped TensorProduct

open PowerSeries UniversalEnvelopingAlgebra

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The exchange of the two factors of the tensor square fixes the series `exp(ℏ t / 2)` of a
symmetric tensor `t`. -/
theorem map_legs_swap_expHalf [Algebra ℚ k] {t : g ⊗[k] g}
    (ht : TensorProduct.comm k g g t = t) :
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
      (expHalf k g t) = expHalf k g t := by
  rw [legs_eq_pull k g (Equiv.swap (0 : Fin 2) 1).toEmbedding
    (![some 1, some 0] : Fin 2 → Option (Fin 2)) (by decide)]
  exact map_pull_swap_expHalf k g ht

/-- The exchange of the two factors of the tensor square, applied twice to a series, is the
identity. -/
theorem map_legs_swap_map_legs_swap
    (P : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
      (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom P) = P := by
  rw [legs_eq_pull k g (Equiv.swap (0 : Fin 2) 1).toEmbedding
    (![some 1, some 0] : Fin 2 → Option (Fin 2)) (by decide)]
  exact map_pull_map_pull_eq_self k g _ _ (by decide) P

/-- The series over `U(g) ⊗ U(g)` of the image under `ψ ⊗̂ ψ` of a flipped element, for an
algebra map `ψ` into `U(g)[[ℏ]]`, is the series of the image of the element with its two
factors exchanged. -/
theorem toPowerSeries_tensorSquare_map_completedTensorComm {A : Type*} [Ring A]
    [Algebra k⟦X⟧ A] (ψ : A →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (z : Hadic.completedTensor k A A) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ ψ (Hadic.completedTensorComm k A A z))) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ψ ψ z))) := by
  have h1 : Hadic.completedTensorMap k ψ ψ (Hadic.completedTensorComm k A A z) =
      Hadic.completedTensorComm k _ _ (Hadic.completedTensorMap k ψ ψ z) :=
    (AlgHom.congr_fun (Hadic.completedTensorComm_comp_completedTensorMap k ψ ψ) z).symm
  rw [h1, tensorSquare_completedTensorComm, Hadic.FormalSeries.toPowerSeries_map]

end UniversalEnvelopingAlgebra

namespace QuantumGroup

namespace UhB

universe u v

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type u} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The series over `U(g) ⊗ U(g)` of the image of a Cartan factor under `ψ ⊗̂ ψ`, for an algebra
map `ψ : U_h(𝔤) → U(g)[[ℏ]]`, is fixed by the exchange of the two factors. -/
theorem map_swap_tensorSquare_cartan (t s : k⟦X⟧)
    (ψ : UhB k C t →ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ψ ψ (rMatrix.cartan k C t s)))) =
      Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ ψ (rMatrix.cartan k C t s))) := by
  rw [← toPowerSeries_tensorSquare_map_completedTensorComm, completedTensorComm_cartan]

/-- In a ring with an involutive endomorphism `σ`, let `D` and `e` be fixed by `σ` and let
`F' F = 1`.  If `Q D = σ(F) e F'` then `(D σ(Q)) (D σ(F)) = D F e`. -/
theorem _root_.RingHom.mul_map_mul_of_involutive {P : Type*} [Semiring P] (σ : P →+* P)
    (hσ : ∀ x, σ (σ x) = x) {D Q F F' e : P} (hD : σ D = D) (he : σ e = e) (hF : F' * F = 1)
    (h : Q * D = σ F * e * F') : D * σ Q * (D * σ F) = D * F * e := by
  have h' := congrArg σ h
  rw [map_mul, map_mul, map_mul, hD, he, hσ] at h'
  calc D * σ Q * (D * σ F) = D * (σ Q * D) * σ F := by simp only [mul_assoc]
    _ = D * F * e * σ (F' * F) := by rw [h', map_mul]; simp only [mul_assoc]
    _ = D * F * e := by rw [hF, map_one, mul_one]

/-- **The R-matrix `D Θ⁻¹` under the isomorphism from the algebra at `-t`.**  Let `ψ` be an
isomorphism of `U_h(𝔤)` at the parameter `-t` onto `U(g)[[ℏ]]` and `F` an invertible series
over `U(g) ⊗ U(g)` with `(ψ ⊗̂ ψ)(R̃ R̊) = F₂₁ exp(ℏ τ / 2) F⁻¹` for the product `R̃ R̊` at `-t`
along a word `w` and a symmetric tensor `τ`.  Let `ψ'` be `ψ` after the isomorphism of the
algebra at `t` onto the algebra at `-t` that fixes the generators, and `D` the series of the
image under `ψ' ⊗̂ ψ'` of the diagonal part at `t`.  Then the image `R'` under `ψ' ⊗̂ ψ'` of the
R-matrix `D Θ⁻¹` at `t` along `w` satisfies `R' · (D F₂₁) = (D F) · exp(ℏ τ / 2)`. -/
theorem tensorSquare_rMatrixOp_mul (hC : C.IsFiniteType) (t : k⟦X⟧) (w : List I)
    {τ : g ⊗[k] g} (hτ : TensorProduct.comm k g g τ = τ)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (ψ : UhB k C (-t) ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (hR : Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
            (rMatrix.quasi k C (-t) w * rMatrix.cartan k C (-t) (-(-t))))) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g τ *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
            ((negEquiv k C t).symm.trans ψ).toAlgHom (rMatrixOp k C t hC w))) *
      (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
              ((negEquiv k C t).symm.trans ψ).toAlgHom (rMatrix.cartan k C t t))) *
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
              ((negEquiv k C t).symm.trans ψ).toAlgHom (rMatrix.cartan k C t t))) *
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g τ := by
  -- `ψ' ∘ negEquiv = ψ`
  have hcomp : ((negEquiv k C t).symm.trans ψ).toAlgHom.comp (negHomSymm k C t) =
      ψ.toAlgHom := by
    rw [← negEquiv_toAlgHom]
    ext x
    change ψ ((negEquiv k C t).symm (negEquiv k C t x)) = ψ x
    rw [AlgEquiv.symm_apply_apply]
  have hM : ∀ z, Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
      ((negEquiv k C t).symm.trans ψ).toAlgHom
      (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t) z) =
      Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom z := fun z => by
    rw [← AlgHom.comp_apply, ← Hadic.completedTensorMap_comp, hcomp]
  have hQD : Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (rMatrix.quasi k C (-t) w))) *
      Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
            ((negEquiv k C t).symm.trans ψ).toAlgHom (rMatrix.cartan k C t t))) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g τ *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    have hnn : rMatrix.cartan k C (-t) (-(-t)) = rMatrix.cartan k C (-t) t :=
      congrArg (rMatrix.cartan k C (-t)) (neg_neg t)
    rw [← hR, map_mul, map_mul, map_mul, hnn, ← map_negHomSymm_cartan k C t t, hM]
  have hOp : Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
          ((negEquiv k C t).symm.trans ψ).toAlgHom (rMatrixOp k C t hC w))) =
      Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ((negEquiv k C t).symm.trans ψ).toAlgHom
            ((negEquiv k C t).symm.trans ψ).toAlgHom (rMatrix.cartan k C t t))) *
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
              (rMatrix.quasi k C (-t) w)))) := by
    rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi, map_mul, map_mul, map_mul,
      toPowerSeries_tensorSquare_map_completedTensorComm]
    simp only [hM]
  refine (congrArg₂ (· * ·) hOp rfl).trans ?_
  exact RingHom.mul_map_mul_of_involutive
    (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom)
    (map_legs_swap_map_legs_swap k g) (map_swap_tensorSquare_cartan t t _)
    (map_legs_swap_expHalf k g hτ) (Units.inv_mul F) hQD

end UhB

end QuantumGroup
