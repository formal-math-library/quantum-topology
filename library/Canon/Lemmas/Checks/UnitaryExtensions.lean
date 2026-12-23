/-
Equivalence of modular extensions with and without unitarity.
-/
import Canon.Lemmas.TensorCat.Unitarise.MonoidalEquivalence
import Canon.ModularExtension.Basic
import Canon.ModularExtension.EquivalentExtension

/-!
# Unitarity in the equivalence of modular extensions

Lan, Kong and Wen call two modular extensions `(M, ι)` and `(N, ι')` of a braided category
equivalent when a *unitary* braided monoidal equivalence `F : M ⥤ N` satisfies `ι ⋙ F ≅ ι'`
(Definition 4.9).  `TensorCat.IsEquivalentExtension` does not ask `F` to be unitary.  For unitary
modular categories, which are C*-categories, the two relations agree: by Reutter's theorem every
linear braided equivalence between them is monoidally isomorphic to a unitary one.

## Main statement

* `Checks.ModularExtension.equivalent_iff_isEquivalentExtension`
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Checks.ModularExtension

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Two modular extensions of `B` by unitary modular categories are equivalent by a unitary
braided equivalence if and only if they are equivalent by a linear braided equivalence. -/
theorem equivalent_iff_isEquivalentExtension (E₁ E₂ : ModularExtension B)
    [IsCStarFusion E₁.carrier] [IsCStarFusion E₂.carrier] :
    E₁.Equivalent E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι := by
  constructor
  · rintro ⟨F, hF, h₁, h₂, h₃, -, -, -, e, he⟩
    exact ⟨F, hF, h₁, h₂, h₃, e, he⟩
  · rintro ⟨F, hF, h₁, h₂, h₃, e, he⟩
    obtain ⟨G, hG, g₁, g₂, g₃, i, hi, hu⟩ :=
      exists_braided_iso_isUnitaryMonoidalFunctor_of_isEquivalence F
    refine ⟨G, hG, g₁, g₂, g₃, fun f => hu.1 f, hu.2.2, hu.2.1,
      (Functor.isoWhiskerLeft E₁.ι i).symm ≪≫ e, ?_⟩
    change NatTrans.IsMonoidal (Functor.whiskerLeft E₁.ι i.inv ≫ e.hom)
    infer_instance

end Checks.ModularExtension
