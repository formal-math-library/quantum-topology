import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.Lemmas.Bicategory.SymBicatInverse

/-!
# Symmetric monoidal equivalences are componentwise

A symmetric monoidal transformation is an equivalence in the bicategory of symmetric monoidal
homomorphisms exactly when its components are equivalences.

## Main results

* `CategoryTheory.Bicategory.SymmetricMonoidalTransformation.isEquivalence_iff_forall_app`
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Bicategory.SymmetricMonoidalTransformation

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}
  {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}

/-- **A symmetric monoidal transformation is an equivalence exactly when its components are.** -/
theorem isEquivalence_iff_forall_app (θ : SymmetricMonoidalTransformation H₁ H₂) :
    θ.IsEquivalence ↔ ∀ a, Bicategory.IsEquivalence (θ.app a) :=
  ⟨fun h a => ((isEquivalence_iff_isPseudonaturalEquivalence θ).1 h a).elim fun e he =>
    he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩, exists_inverse θ⟩

end CategoryTheory.Bicategory.SymmetricMonoidalTransformation
