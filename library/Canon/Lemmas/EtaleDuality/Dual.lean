import Canon.Lemmas.Algebra.Homology.DerivedCategory.TensorDual
import Canon.Lemmas.EtaleDuality.DerivedConstructible
import Canon.Lemmas.EtaleDuality.Reflexive
import Canon.Lemmas.EtaleDuality.Tensor.Basic

/-!
# Duals of complexes of étale sheaves

Let `κ` be a field. The dual of a complex `K` of étale sheaves of `κ`-modules is the complex
`RHom(K, κ)`. It is an exact contravariant functor of `K`.

## Main definitions

* `EtaleDuality.dual`: the dual.
* `EtaleDuality.toBidual`: the morphism from a complex to the dual of its dual.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

noncomputable section

namespace EtaleDuality

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable (κ : Type u) [Field κ] (X : Scheme.{u})

/-- The dual `RHom(K, κ)` of a complex `K` of étale sheaves of `κ`-modules. -/
abbrev dual : (DerivedCategory (EtaleSheaf κ X))ᵒᵖ ⥤ DerivedCategory (EtaleSheaf κ X) :=
  MonoidalClosed.internalHom.flip.obj (𝟙_ _)

instance : (dual κ X).IsOpExact :=
  DerivedTensor.isOpExact_internalHom.{u} _

/-- The morphism from a complex of étale sheaves to the dual of its dual. -/
abbrev toBidual : 𝟭 (DerivedCategory (EtaleSheaf κ X)) ⟶ (dual κ X).rightOp ⋙ dual κ X :=
  MonoidalClosed.bidualUnit _

end EtaleDuality
