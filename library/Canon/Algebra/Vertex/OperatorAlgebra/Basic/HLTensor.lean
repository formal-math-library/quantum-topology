import Canon.Algebra.Vertex.OperatorAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open CategoryTheory VertexOperator MonoidalCategory

noncomputable section

universe u

/-- The linear map `f : P → Q` carries the iterates of two intertwining operators to the products of
two others: `f (𝒴₄(𝒴₃(x, r - s) y, s) z) = 𝒴₁(x, r) 𝒴₂(y, s) z` for all real `r > s > r - s > 0`.

Here `𝒴(x, t) y = ∑ x_(h) y t^{-h-1}`, and the powers of `t > 0` are those of the real logarithm,
`t^h = exp(h log t)`. Both sides may have components in infinitely many weight spaces of `Q`. So
they are compared by the functionals `w` on `Q` that vanish on all but finitely many weight spaces.
On these, both series have to converge absolutely, to the same number. -/
def ComplementaryLemmas.IsAssociativityMap {V : Type u} [AddCommGroup V] [Module ℂ V]
    {A : VertexOperatorAlgebra V} {M₁ M₂ M₃ M₁₂ M₂₃ P Q : A.ModuleCat}
    (𝒴₁ : VertexOperatorAlgebra.IntertwiningOperator M₁ M₂₃ Q)
    (𝒴₂ : VertexOperatorAlgebra.IntertwiningOperator M₂ M₃ M₂₃)
    (𝒴₃ : VertexOperatorAlgebra.IntertwiningOperator M₁ M₂ M₁₂)
    (𝒴₄ : VertexOperatorAlgebra.IntertwiningOperator M₁₂ M₃ P)
    (f : P.carrier →ₗ[ℂ] Q.carrier) : Prop :=
  ∀ (x : M₁.carrier) (y : M₂.carrier) (z : M₃.carrier) (w : Q.carrier →ₗ[ℂ] ℂ),
    {h : ℂ | ∃ v ∈ ((Q.Y A.conformalVector).stressCoeff 0).eigenspace h, w v ≠ 0}.Finite →
    ∀ r s : ℝ, s < r → r - s < s → ∃ c : ℂ,
      HasSum (fun p : ℂ × ℂ => w (𝒴₁.mode p.1 x (𝒴₂.mode p.2 y z)) *
        ((r : ℂ) ^ (-p.1 - 1) * (s : ℂ) ^ (-p.2 - 1))) c ∧
      HasSum (fun p : ℂ × ℂ => w (f (𝒴₄.mode p.2 (𝒴₃.mode p.1 x y) z)) *
        (((r - s : ℝ) : ℂ) ^ (-p.1 - 1) * (s : ℂ) ^ (-p.2 - 1))) c

namespace VertexOperatorAlgebra

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- The tensor structure of Huang and Lepowsky on the modules of a vertex operator algebra `A`: a
rigid braided monoidal structure that is determined by intertwining operators, as follows.

* The tensor product `M ⊗ N` comes with an intertwining operator `𝒴(x, z) y = ∑ x_(h) y z^{-h-1}`
  through which all others on `M` and `N` factor (`fusion`, `isFusion`). The tensor product of
  morphisms `f ⊗ g` maps `x_(h) y` to `f(x)_(h) g(y)`.
* The unit is `A`, and the isomorphism `A ⊗ M ≅ M` is the action of `A` on `M`.
* The braiding maps `𝒴(x, z) y` to `e^{z L_{-1}} 𝒴(y, e^{πi} z) x`.
* The associativity isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` maps `𝒴(𝒴(x, r - s) y, s) z` to
  `𝒴(x, r) 𝒴(y, s) z` for all real `r > s > r - s > 0`.

The twist is not part of the structure. -/
structure HLTensorStructure (A : VertexOperatorAlgebra V) where
  [mon : MonoidalCategory A.ModuleCat]
  fusion : ∀ M N : A.ModuleCat, IntertwiningOperator M N (M ⊗ N)
  isFusion : ∀ M N : A.ModuleCat, IsFusionProduct (fusion M N)
  tensorHom_mode : ∀ {M M' N N' : A.ModuleCat} (f : M ⟶ M') (g : N ⟶ N') (h : ℂ)
    (x : M.carrier) (y : N.carrier),
    (f ⊗ₘ g).1 ((fusion M N).mode h x y) = (fusion M' N').mode h (f.1 x) (g.1 y)
  unitEquiv : V ≃ₗ[ℂ] (𝟙_ A.ModuleCat).carrier
  unit_isHom : IsHom A.Y (𝟙_ A.ModuleCat).Y unitEquiv.toLinearMap
  leftUnitor_mode : ∀ (M : A.ModuleCat) (a : V) (n : ℤ) (x : M.carrier),
    (λ_ M).hom.1 ((fusion (𝟙_ A.ModuleCat) M).mode (n : ℂ) (unitEquiv a) x) =
      ncoeff (M.Y a) n x
  [braided : BraidedCategory A.ModuleCat]
  braiding_mode : ∀ (M N : A.ModuleCat) (h : ℂ) (x : M.carrier) (y : N.carrier),
    (β_ M N).hom.1 ((fusion M N).mode h x y) =
      ∑ᶠ k : ℕ, (((k.factorial : ℂ))⁻¹ * Complex.exp (-(Real.pi * Complex.I * (h + k + 1)))) •
        ((((N ⊗ M).Y A.conformalVector).stressCoeff (-1)) ^ k) ((fusion N M).mode (h + k) y x)
  associator_mode : ∀ X Y Z : A.ModuleCat, ComplementaryLemmas.IsAssociativityMap (fusion X (Y ⊗ Z))
    (fusion Y Z) (fusion X Y) (fusion (X ⊗ Y) Z) (α_ X Y Z).hom.1
  [rigid : RigidCategory A.ModuleCat]

variable (A : VertexOperatorAlgebra V)

structure StandingConditionsHL : Prop where
  conformalDimension : A.ConformalDimensionCondition
  isRational : A.IsRational
  finite_intertwiningOperator : ∀ M₁ M₂ M₃ : A.ModuleCat, ∃ (n : ℕ)
    (I : Fin n → IntertwiningOperator M₁ M₂ M₃), ∀ J : IntertwiningOperator M₁ M₂ M₃,
      ∃ c : Fin n → ℂ, J.mode = ∑ i, c i • (I i).mode
  isIrreducible : IsIrreducible A.Y
  hlTensor : Nonempty (HLTensorStructure A)

end VertexOperatorAlgebra
