/-
The layer algebras of one red strand and their modules.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Setting
import Canon.Lemmas.GradedModule.TensorGrading
import Canon.Other.Proofs.DiagramAlgebra.KLR.Grading

/-!
# Layers of one red strand

With the black strands split into those left and those right of the red one, the diagrams of a
layer are those of one red strand with the left colours, beside a quiver Hecke algebra of the
right colours. Its modules are killed where the red strand is not rightmost on the left.

## Main definitions

* `FloerLinks.Webster.OneRed.layerDegree`: the grading of a layer algebra.
* `FloerLinks.Webster.OneRed.IsLayerModule`: the modules of a layer.
* `FloerLinks.Webster.OneRed.HasLayerResolutions`: they have resolutions of the given slope.
-/

noncomputable section

universe u v

open CategoryTheory
open scoped Classical TensorProduct

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ)

/-- Quiver Hecke algebras are graded. -/
instance instGradedRingKLRDegreePiece (μ : I →₀ ℕ) : GradedRing (KLR.degreePiece P μ) :=
  { (KLR.isInternal_degreePiece P μ).chooseDecomposition,
    (inferInstance : SetLike.GradedMonoid (KLR.degreePiece P μ)) with }

/-- The algebra of a layer: one red strand with the left colours beside black strands. -/
abbrev LayerRing (ν₀ ν₁ : I →₀ ℕ) : Type (max u v) :=
  StendhalAlgebra P lam ν₀ ⊗[k] KLR.KLRAlgebra P ν₁

/-- The total degree of a layer algebra. -/
abbrev layerDegree (ν₀ ν₁ : I →₀ ℕ) : ℤ → Submodule k (LayerRing P lam ν₀ ν₁) :=
  Submodule.tensorGrading (StendhalAlgebra.degreePiece P lam ν₀) (KLR.degreePiece P ν₁)

/-- The modules killed by the triples on the left whose rightmost strand is black. -/
def IsLayerModule (ν₀ ν₁ : I →₀ ℕ) :
    ObjectProperty (GradedModuleCatB (layerDegree P lam ν₀ ν₁)) :=
  fun W => ∀ w : Triple ν₀ 1, w.1.getLast? ≠ some none → ∀ x : W,
    ((StendhalAlgebra.e P lam w ⊗ₜ[k] (1 : KLR.KLRAlgebra P ν₁)) : LayerRing P lam ν₀ ν₁) • x = 0

/-- The finite-dimensional modules of a layer that vanish up to `m` have resolutions by finitely
generated projectives whose `p`-th term vanishes up to `m - c + p s`, with one `c`. -/
def HasLayerResolutions (ν₀ ν₁ : I →₀ ℕ) (s : ℤ) : Prop :=
  ∃ c : ℤ, ∀ (m : ℤ) (W : GradedModuleCatB (layerDegree P lam ν₀ ν₁)),
    GradedModuleCatB.isFiniteDimensional k (layerDegree P lam ν₀ ν₁) W →
      IsLayerModule P lam ν₀ ν₁ W → (∀ j ≤ m, W.deg j = ⊥) →
        FloerLinks.IsResolvable (IsLowFinite (layerDegree P lam ν₀ ν₁)) s (m - c) W

end FloerLinks.Webster.OneRed

end
