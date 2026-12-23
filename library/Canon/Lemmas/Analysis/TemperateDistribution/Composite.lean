/-
The categroid of temperate distributions.
-/
import Canon.Lemmas.Analysis.OscillatoryIntegral.BoundedContinuity
import Canon.Lemmas.Analysis.SchwartzFibreIntegral
import Canon.Lemmas.Analysis.TemperateDistribution.WaveFront

/-!
# The categroid of temperate distributions

The objects of the categroid of Andersen and Kashaev are finite sets, and a morphism from `n` to `m`
is a temperate distribution on `ℝ^(n ⊔ m)`.  Two morphisms `A` from `n` to `m` and `B` from `m` to
`l` are composed if the wave front sets of their pull-backs to `ℝ^(n ⊔ m ⊔ l)` are transversal and
the product of the pull-backs extends continuously to functions that do not decay in the variables
of `m`: the composite is the push-forward of the product.

## Main definitions

* `TemperateDistribution.pullback`: the pull-back to more variables.
* `TemperateDistribution.IsComposite`: composites in the categroid.
* `TemperateDistribution.IsAdjoint`: adjoints.
* `TemperateDistribution.identity`: the identity morphisms.
-/

noncomputable section

open MeasureTheory OscillatoryIntegral
open scoped ComplexConjugate SchwartzMap

namespace TemperateDistribution

variable {ι κ μ n m l : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype n] [Fintype m]
  [Fintype l]

/-- A change of the names of the variables. -/
def reindex (e : ι ≃ κ) (A : 𝓢(κ → ℝ, ℂ) →L[ℂ] ℂ) : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ :=
  A ∘L SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv

theorem reindex_apply (e : ι ≃ κ) (A : 𝓢(κ → ℝ, ℂ) →L[ℂ] ℂ) (φ : 𝓢(ι → ℝ, ℂ)) :
    ∃ ψ : 𝓢(κ → ℝ, ℂ), (∀ y, ψ y = φ fun i => y (e i)) ∧ reindex e A φ = A ψ :=
  ⟨_, fun _ => rfl, rfl⟩

theorem reindex_eq (e : ι ≃ κ) (A : 𝓢(κ → ℝ, ℂ) →L[ℂ] ℂ) {φ : 𝓢(ι → ℝ, ℂ)} {ψ : 𝓢(κ → ℝ, ℂ)}
    (h : ∀ y, ψ y = φ fun i => y (e i)) : reindex e A φ = A ψ := by
  obtain ⟨χ, hχ, h1⟩ := reindex_apply e A φ
  rw [h1, show χ = ψ from DFunLike.ext _ _ fun y => (hχ y).trans (h y).symm]

theorem reindex_injective (e : ι ≃ κ) : Function.Injective (reindex e) := fun A B h => by
  ext ψ
  obtain ⟨φ, hφ, -⟩ := reindex_apply e.symm 0 ψ
  have h1 : ∀ y, ψ y = φ fun i => y (e i) := fun y => by
    rw [hφ]
    exact congrArg ψ (funext fun i => by rw [e.apply_symm_apply])
  rw [← reindex_eq e A h1, ← reindex_eq e B h1, h]

/-- Two families of variables as one. -/
def glue (e : κ ⊕ μ ≃ ι) : ((κ → ℝ) × (μ → ℝ)) ≃L[ℝ] (ι → ℝ) :=
  ((LinearEquiv.sumArrowLequivProdArrow κ μ ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm)).toContinuousLinearEquiv

/-- The **pull-back** of a temperate distribution along the projection to the variables in `κ`: the
integral over the other variables is inserted. -/
def pullback (e : κ ⊕ μ ≃ ι) (A : 𝓢(κ → ℝ, ℂ) →L[ℂ] ℂ) : 𝓢(ι → ℝ, ℂ) →L[ℂ] ℂ :=
  A ∘L SchwartzMap.fibreIntegralCLM (volume : Measure (μ → ℝ)) ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (glue e)

theorem pullback_apply (e : κ ⊕ μ ≃ ι) (A : 𝓢(κ → ℝ, ℂ) →L[ℂ] ℂ) (φ : 𝓢(ι → ℝ, ℂ)) :
    ∃ ψ : 𝓢(κ → ℝ, ℂ), (∀ x, ψ x = ∫ z : μ → ℝ, φ fun i => Sum.elim x z (e.symm i)) ∧
      pullback e A φ = A ψ :=
  ⟨_, fun _ => rfl, rfl⟩

/-- The distribution `C` on `ℝ^(n ⊔ l)` is the **composite** of the distributions `A` on
`ℝ^(n ⊔ m)` and `B` on `ℝ^(m ⊔ l)`: the wave front sets of their pull-backs are transversal, the
product of the pull-backs extends to a functional `W` on smooth functions that are bounded with
their derivatives and decay in the variables of `n` and `l`, continuous for pointwise convergence
with common bounds, and `C` is the push-forward of `W`. -/
structure IsComposite (A : 𝓢(n ⊕ m → ℝ, ℂ) →L[ℂ] ℂ) (B : 𝓢(m ⊕ l → ℝ, ℂ) →L[ℂ] ℂ)
    (C : 𝓢(n ⊕ l → ℝ, ℂ) →L[ℂ] ℂ) : Prop where
  transversal (x ξ : n ⊕ m ⊕ l → ℝ) :
    (x, ξ) ∈ waveFrontSet (pullback (Equiv.sumAssoc n m l) A) →
      (x, -ξ) ∉ waveFrontSet (pullback (Equiv.sumComm (m ⊕ l) n) B)
  exists_pushforward : ∃ W : ((n ⊕ m ⊕ l → ℝ) → ℂ) →ₗ[ℂ] ℂ,
    IsProduct (pullback (Equiv.sumAssoc n m l) A) (pullback (Equiv.sumComm (m ⊕ l) n) B) W ∧
    IsBoundedlyContinuous (fun (x : n ⊕ m ⊕ l → ℝ) i => x (Sum.map id Sum.inr i)) W ∧
    ∀ φ : 𝓢(n ⊕ l → ℝ, ℂ), C φ = W fun x => φ fun i => x (Sum.map id Sum.inr i)

/-- The distribution `B` on `ℝ^(m ⊔ n)` is the **adjoint** of the distribution `A` on `ℝ^(n ⊔ m)`:
as maps from test functions to distributions, `B f g` is the complex conjugate of
`A (conj g) (conj f)`. -/
def IsAdjoint (A : 𝓢(n ⊕ m → ℝ, ℂ) →L[ℂ] ℂ) (B : 𝓢(m ⊕ n → ℝ, ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ (φ : 𝓢(m ⊕ n → ℝ, ℂ)) (ψ : 𝓢(n ⊕ m → ℝ, ℂ)), (∀ x, ψ x = conj (φ fun i => x i.swap)) →
    B φ = conj (A ψ)

/-- Two equal values of each variable. -/
def double (m : Type) : (m → ℝ) →L[ℝ] m ⊕ m → ℝ :=
  ContinuousLinearMap.pi (Sum.elim (ContinuousLinearMap.proj (R := ℝ))
    (ContinuousLinearMap.proj (R := ℝ)))

theorem antilipschitzWith_double : AntilipschitzWith 1 (double m) :=
  AddMonoidHomClass.antilipschitz_of_bound _ fun y => by
    rw [NNReal.coe_one, one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      norm_le_pi_norm (double m y) (Sum.inl i)

variable (m) in
/-- The **identity morphism** of `m` in the categroid of temperate distributions: integration over
the diagonal. -/
def identity : 𝓢(m ⊕ m → ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.integralCLM ℂ volume ∘L SchwartzMap.compCLMOfAntilipschitz ℂ
    (double m).hasTemperateGrowth antilipschitzWith_double

theorem identity_apply (φ : 𝓢(m ⊕ m → ℝ, ℂ)) :
    identity m φ = ∫ y : m → ℝ, φ (double m y) :=
  rfl

end TemperateDistribution

end
