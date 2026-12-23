import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.BraidedDualizability.Duals.PairedPseudofunctor

/-!
# Products of biequivalences

The product of two biequivalences is a biequivalence.

## Main results

* `CategoryTheory.Pseudofunctor.IsBiequivalence.prod`
* `CategoryTheory.Pseudofunctor.isBiequivalence_id`
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

variable (A) in
/-- The identity is a biequivalence. -/
theorem isBiequivalence_id : (Pseudofunctor.id A).IsBiequivalence :=
  ⟨fun x => ⟨x, ⟨Bicategory.Equivalence.id x⟩⟩,
    fun a b => inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence⟩

/-- The product of two biequivalences is a biequivalence. -/
theorem IsBiequivalence.prod {F : A ⥤ᵖ C} {G : B ⥤ᵖ D} (hF : F.IsBiequivalence)
    (hG : G.IsBiequivalence) : (F.prod G).IsBiequivalence := by
  refine ⟨fun c => ?_, fun a b => ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := hF.1 c.1
    obtain ⟨y, ⟨e'⟩⟩ := hG.1 c.2
    exact ⟨(x, y), ⟨BraidedDualizability.prodEquivalence e e'⟩⟩
  · have := hF.2 a.1 b.1
    have := hG.2 a.2 b.2
    exact ((F.mapFunctor a.1 b.1).asEquivalence.prod
      (G.mapFunctor a.2 b.2).asEquivalence).isEquivalence_functor

end CategoryTheory.Pseudofunctor
