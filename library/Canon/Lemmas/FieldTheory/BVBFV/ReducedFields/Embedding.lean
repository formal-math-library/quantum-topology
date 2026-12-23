/-
Embeddings of the residual fields of a glued manifold as a reduced space.
-/
import Canon.FieldTheory.BVBFV.ReducedFields
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FurtherNotions.BVBFV.CompatibleIff

/-!
# The embedding of residual fields as a reduced space

The residual fields of a glued manifold are embedded in those of the pieces by the inverse of the
maps that extend classes.  The embedding preserves the pairing and is a compatible identification.

## Main results

* `BVBFV.exists_isReducedEmbedding`
* `BVBFV.IsReducedEmbedding.isCompatibleIdentification`
-/

open Function FurtherNotions.BVBFV BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

namespace SeamSplitting

variable (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)

/-- A class of `H(M, ∂₁M)` is glued from its components. -/
theorem gluing_splitA (x : P.cohomologyA p) : (C.gluing f₁ f₂).1 p (C.splitA f₁ f₂ p x) = x :=
  (C.splitA f₁ f₂ p).symm_apply_apply x

/-- A class of `H(M, ∂₂M)` is glued from its components. -/
theorem gluing_splitB (y : P.cohomologyB q) : (C.gluing f₁ f₂).2 q (C.splitB f₁ f₂ q y) = y :=
  (C.splitB f₁ f₂ q).symm_apply_apply y

/-- The component `a₁` of a class is its restriction to the first piece. -/
theorem splitA_fst (x : P.cohomologyA p) : (C.splitA f₁ f₂ p x).1 = G.restrictA p x := by
  rw [← C.restrictA_gluing f₁ f₂, C.gluing_splitA]

/-- The component `b₂` of a class is its restriction to the second piece. -/
theorem splitB_snd (y : P.cohomologyB q) : (C.splitB f₁ f₂ q y).2 = G.restrictB q y := by
  rw [← C.restrictB_gluing f₁ f₂, C.gluing_splitB]

end SeamSplitting

/-- **The residual fields of a glued manifold embed as a reduced space.** -/
theorem exists_isReducedEmbedding (G : BoundaryGluing P₁ P₂ P) : ∃ Φ, IsReducedEmbedding G Φ := by
  obtain ⟨C⟩ : Nonempty (SeamSplitting G) := inferInstance
  obtain ⟨f₁⟩ := nonempty_gaugeFixing P₁
  obtain ⟨f₂⟩ := nonempty_gaugeFixing P₂
  exact ⟨C.embedding f₁ f₂, C, f₁, f₂, rfl⟩

/-- **The embedding as a reduced space is a compatible identification.** -/
theorem IsReducedEmbedding.isCompatibleIdentification
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} (hΦ : IsReducedEmbedding G Φ)
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b) :
    IsCompatibleIdentification G b₁ b₂ b Φ := by
  obtain ⟨C, f₁, f₂, rfl⟩ := hΦ
  refine isCompatibleIdentification_of_maps G (fun _ => G.restrictA_class)
    (fun _ => G.restrictB_class) (τ := fun p => Submodule.subtype _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
      (C.splitA f₁ f₂ p).toLinearMap) (σ := fun q => Submodule.subtype _ ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
        (C.splitB f₁ f₂ q).toLinearMap) (fun p q x y => ?_) hb₁ hb₂ hb (fun p x => ?_) fun q y => ?_
  · rw [← C.splitA_fst f₁ f₂, ← C.splitB_snd f₁ f₂]
    exact (C.classPairing_gluing f₁ f₂ (C.splitA f₁ f₂ p x) (C.splitB f₁ f₂ q y)).symm.trans
      (by rw [C.gluing_splitA, C.gluing_splitB])
  · rw [← C.splitA_fst f₁ f₂]
    exact Prod.ext (residualMap_residualA _ _ p x) (residualMap_residualA _ _ p x)
  · rw [← C.splitB_snd f₁ f₂]
    exact Prod.ext (residualMap_residualB _ _ q y) (residualMap_residualB _ _ q y)

end BVBFV
