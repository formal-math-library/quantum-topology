/-
Gluings of bordisms without collars.
-/
import Canon.Lemmas.Checks.UncollaredBordism
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing

/-!
# Gluings of bordisms without collars

A bordism is glued from two others when they are closed pieces of it that cover it and meet
exactly in their common end.

## Main definitions

* `ComplementaryLemmas.LineBordism.IsGlued V₁ V₂ V`: the bordism `V` is glued from `V₁` and `V₂`.

## Main results

* `ComplementaryLemmas.LineBordism.isGlued_ofBordism_glue`: the gluing of two collared bordisms.
-/

open Set Function Topology Manifold Module Checks
open scoped ContDiff

namespace ComplementaryLemmas.LineBordism

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m}

/-- `V` is obtained by gluing `V₁` to `V₂` along `N`: they sit in `V` as closed pieces which cover
it and meet exactly in `N`. -/
def IsGlued (V₁ : UncollaredBordism M N) (V₂ : UncollaredBordism N P)
    (V : UncollaredBordism M P) : Prop :=
  ∃ (j₁ : V₁.carrier → V.carrier) (j₂ : V₂.carrier → V.carrier),
    (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ ∧ V₁.orientation.Preserves V.orientation j₁) ∧
    (ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ ∧ V₂.orientation.Preserves V.orientation j₂) ∧
    IsClosedEmbedding j₁ ∧ IsClosedEmbedding j₂ ∧ range j₁ ∪ range j₂ = univ ∧
    (∀ x₁ x₂, j₁ x₁ = j₂ x₂ ↔ ∃ y, V₁.outEnd y = x₁ ∧ V₂.inEnd y = x₂) ∧
    (∀ x, j₁ (V₁.inEnd x) = V.inEnd x) ∧ ∀ z, j₂ (V₂.outEnd z) = V.outEnd z

/-- The glued bordism of the library is obtained by gluing. -/
theorem isGlued_ofBordism_glue (W₁ : BordismB M N) (W₂ : BordismB N P) :
    IsGlued (.ofBordism W₁) (.ofBordism W₂) (.ofBordism (W₁.glue W₂)) := by
  have h := BordismB.isGluing_glue W₁ W₂
  exact ⟨BordismB.glueInl W₁ W₂, BordismB.glueInr W₁ W₂, ⟨h.contMDiff_left, h.preserves_left⟩,
    ⟨h.contMDiff_right, h.preserves_right⟩, h.continuous_left.isClosedEmbedding h.injective_left,
    h.continuous_right.isClosedEmbedding h.injective_right, h.range_union,
    fun x₁ x₂ => (h.eq_iff x₁ x₂).trans
      ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, h₁.symm, h₂.symm⟩, fun ⟨y, h₁, h₂⟩ => ⟨y, h₁.symm, h₂.symm⟩⟩,
    fun _ => rfl, fun _ => rfl⟩

end ComplementaryLemmas.LineBordism
