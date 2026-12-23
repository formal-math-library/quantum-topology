/-
The residual fields of a glued manifold as a reduced space in those of the pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Gluing

/-!
# The reduced space of residual fields

Let `M` be glued from `M₁` and `M₂`.  When the residual fields that are matched on the seam are
integrated out, a reduced space is left in the space `V₁ × V₂` of the residual fields of the pieces.
The maps `h₁` and `h₂` are isomorphisms of this space with the residual fields of `M`.  Their
inverse embeds the residual fields of `M` in `V₁ × V₂`.

## Main definitions

* `BVBFV.SeamSplitting.embedding`: the inverse of `h₁` and `h₂`, with values in `V₁ × V₂`.
* `BVBFV.IsReducedEmbedding G Φ`: `Φ` is such an inverse.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

namespace SeamSplitting

variable {G} (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)

/-- The isomorphism `H(M, ∂₁M) ≃ H(M₁, ∂₁M₁)' ⊕ H(M₂, ∂₁M₂)°` that is inverse to `h₁`. -/
def splitA (p : ℕ) : P.cohomologyA p ≃ₗ[ℝ] G.unpairedA p × C.annihilatorA p :=
  (LinearEquiv.ofBijective ((C.gluing f₁ f₂).1 p) (C.bijective_gluingA f₁ f₂ p)).symm

/-- The isomorphism `H(M, ∂₂M) ≃ H(M₁, ∂₂M₁)° ⊕ H(M₂, ∂₂M₂)'` that is inverse to `h₂`. -/
def splitB (q : ℕ) : P.cohomologyB q ≃ₗ[ℝ] C.annihilatorB q × G.unpairedB q :=
  (LinearEquiv.ofBijective ((C.gluing f₁ f₂).2 q) (C.bijective_gluingB f₁ f₂ q)).symm

/-- The inverse of `h₁` and `h₂` as a map of residual fields, with values in `V₁ × V₂`. -/
def embedding (g : ℤ) : ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g :=
  (residualMap
      (fun p => Submodule.subtype _ ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ (C.splitA f₁ f₂ p).toLinearMap)
      (fun q => Submodule.subtype _ ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ (C.splitB f₁ f₂ q).toLinearMap)
      g).prod
    (residualMap
      (fun p => Submodule.subtype _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ (C.splitA f₁ f₂ p).toLinearMap)
      (fun q => Submodule.subtype _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ (C.splitB f₁ f₂ q).toLinearMap)
      g)

end SeamSplitting

/-- The linear maps `Φ` **embed the residual fields of `M` as a reduced space** in `V₁ × V₂`: for
some sections and complements on the seam and gauge fixings of the pieces, `Φ` is the inverse of the
isomorphisms `h₁` and `h₂`.

See more: cmr-perturbative-quantum-gauge p.47
See more: cmr-perturbative-quantum-gauge p.44
See more: cmr-perturbative-quantum-gauge p.30
Convention: `Φ` is followed by the inclusion of the reduced space in `V₁ × V₂`; of the extensions that p. 44 allows, those without residual part are taken, for any gauge fixings; they preserve the pairing, so that `V₁ × V₂` is a hedgehog fibration over `V_M` (p. 30). -/
def IsReducedEmbedding (Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g) : Prop :=
  ∃ (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂), Φ = C.embedding f₁ f₂

end BVBFV
