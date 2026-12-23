/-
The associativity map of intertwining operators is unique.
-/
import Canon.Algebra.Vertex.OperatorAlgebra.Basic.HLTensor
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Associator

/-!
# The associativity map of intertwining operators is unique

## Main results

* `ComplementaryLemmas.VertexAssociativity.isAssociativityMap_unique`: if the iterates of `𝒴₃` and `𝒴₄`
  span, at most one linear map carries them to the products of `𝒴₁` and `𝒴₂`.
* `ComplementaryLemmas.VertexAssociativity.isAssociativityMap_unique_of_isFusionProduct`: this holds if
  `𝒴₃` and `𝒴₄` are fusion products.
-/

open VertexOperatorAlgebra

namespace ComplementaryLemmas.VertexAssociativity

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V}
  {M₁ M₂ M₃ M₁₂ M₂₃ P Q : A.ModuleCat} {𝒴₁ : IntertwiningOperator M₁ M₂₃ Q}
  {𝒴₂ : IntertwiningOperator M₂ M₃ M₂₃} {𝒴₃ : IntertwiningOperator M₁ M₂ M₁₂}
  {𝒴₄ : IntertwiningOperator M₁₂ M₃ P} {f g : P.carrier →ₗ[ℂ] Q.carrier}

/-- Two associativity maps agree on the iterates. -/
theorem isAssociativityMap_apply_eq (hf : IsAssociativityMap 𝒴₁ 𝒴₂ 𝒴₃ 𝒴₄ f)
    (hg : IsAssociativityMap 𝒴₁ 𝒴₂ 𝒴₃ 𝒴₄ g) (x : M₁.carrier) (y : M₂.carrier) (z : M₃.carrier)
    (p q : ℂ) : f (𝒴₄.mode q (𝒴₃.mode p x y) z) = g (𝒴₄.mode q (𝒴₃.mode p x y) z) := by
  refine map_mode_mode_eq (fun x y z w hw r s h1 h2 => ?_) x y z p q
  obtain ⟨c, h, hf⟩ := hf x y z w hw r s h1 h2
  obtain ⟨c', h', hg⟩ := hg x y z w hw r s h1 h2
  exact ⟨c, hf, h.unique h' ▸ hg⟩

/-- **The associativity map is unique** if the iterates span. -/
theorem isAssociativityMap_unique
    (hP : Submodule.span ℂ {v | ∃ p q x y z, 𝒴₄.mode q (𝒴₃.mode p x y) z = v} = ⊤)
    (hf : IsAssociativityMap 𝒴₁ 𝒴₂ 𝒴₃ 𝒴₄ f) (hg : IsAssociativityMap 𝒴₁ 𝒴₂ 𝒴₃ 𝒴₄ g) : f = g := by
  refine LinearMap.ext_on hP ?_
  rintro _ ⟨p, q, x, y, z, rfl⟩
  exact isAssociativityMap_apply_eq hf hg x y z p q

/-- **The associativity map is unique** on iterated fusion products. -/
theorem isAssociativityMap_unique_of_isFusionProduct (h₃ : IsFusionProduct 𝒴₃)
    (h₄ : IsFusionProduct 𝒴₄) (hf : IsAssociativityMap 𝒴₁ 𝒴₂ 𝒴₃ 𝒴₄ f)
    (hg : IsAssociativityMap 𝒴₁ 𝒴₂ 𝒴₃ 𝒴₄ g) : f = g :=
  isAssociativityMap_unique (span_mode_mode_eq_top h₃ h₄) hf hg

end ComplementaryLemmas.VertexAssociativity
