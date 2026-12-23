/-
Biequivalences of the two parts of the library as equivalences of bicategories.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Other.Proofs.Category.Biequivalence

/-!
# Biequivalences as equivalences of bicategories

* `Canon.Bridge.isEquivalence_of_isBiequivalence`: a homomorphism that is essentially surjective
  and an equivalence on categories of 1-cells, in the form `Canon.IsBiequivalence`, has a
  quasi-inverse.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Canon.Bridge

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A biequivalence in the sense of `Canon.IsBiequivalence` is an equivalence of bicategories. -/
theorem isEquivalence_of_isBiequivalence {F : A ⥤ᵖ B} (h : IsBiequivalence F) : F.IsEquivalence :=
  Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor F
    (fun b => let ⟨a, f, hf⟩ := h.essSurj b; ⟨a, f, hf⟩) h.isEquivalence_mapFunctor

end Canon.Bridge
