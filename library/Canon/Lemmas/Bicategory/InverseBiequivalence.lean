/-
Equivalences of bicategories are biequivalences.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.QuasiInverse

/-!
# Equivalences of bicategories are biequivalences

* `Pseudofunctor.IsEquivalence.isBiequivalence`: a homomorphism that has an inverse up to
  equivalence is surjective on objects up to equivalence, and an equivalence on every category of
  1-cells.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D}

/-- A homomorphism that has an inverse up to equivalence is a biequivalence. -/
theorem IsEquivalence.isBiequivalence (hF : F.IsEquivalence) : F.IsBiequivalence := by
  obtain ⟨K, ⟨σ, σ', ⟨η⟩, ⟨ε⟩⟩, ⟨τ, τ', ⟨η'⟩, ⟨ε'⟩⟩⟩ := hF
  exact Pseudofunctor.isBiequivalence_of_quasiInverse F K τ'
    (fun x => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ⟨ε'.inv.as.app x, ε'.hom.as.app x, congrArg (fun m => m.as.app x) ε'.inv_hom_id,
        congrArg (fun m => m.as.app x) ε'.hom_inv_id⟩
      ⟨η'.inv.as.app x, η'.hom.as.app x, congrArg (fun m => m.as.app x) η'.inv_hom_id,
        congrArg (fun m => m.as.app x) η'.hom_inv_id⟩, rfl⟩)
    σ' fun x => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ⟨ε.inv.as.app x, ε.hom.as.app x, congrArg (fun m => m.as.app x) ε.inv_hom_id,
        congrArg (fun m => m.as.app x) ε.hom_inv_id⟩
      ⟨η.inv.as.app x, η.hom.as.app x, congrArg (fun m => m.as.app x) η.inv_hom_id,
        congrArg (fun m => m.as.app x) η.hom_inv_id⟩, rfl⟩

end CategoryTheory.Pseudofunctor
