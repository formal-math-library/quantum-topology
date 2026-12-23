/-
Comparison of the two values of a binary sentence with the formal inverse of an identity read as
a 1-cell of its own and as the identity.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# Two values of a binary sentence

Given 1-cells `j u` with isomorphisms `θ u : 𝟙 ≅ j u`, a binary sentence has a value in which the
formal inverse `I_u*` is read as `j u` and the canonical one, in which it is read as the identity.

* `SymMonBicat.idInvComparison`: the isomorphism between the two values of a sentence.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  (j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a)
  (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ j a)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- The invertible 2-cell from the value of the formal inverse of a structure symbol, with `j`
for those of identity symbols, to the one with identities: `θ⁻¹` at an identity symbol and the
identity elsewhere. -/
def symInvComparison : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    (N.evalSymbolInv o j x ≅ N.evalSymbolInv o (fun _ => 𝟙 _) x)
  | _, _, .id a => (θ a).symm
  | _, _, .assoc _ _ _ => Iso.refl _
  | _, _, .leftUnitor _ => Iso.refl _
  | _, _, .rightUnitor _ => Iso.refl _
  | _, _, .braid _ _ => Iso.refl _

/-- The invertible 2-cell from the value of a sentence in which `I_u*` is read as `j u` to its
canonical value, built from `θ⁻¹` by composition and tensor product. -/
def idInvComparison : {a b : FreeMonoidalCategory G₀} → (f : BinarySentence G₁ a b) →
    (N.evalSentenceWith o j m f ≅ N.evalSentence o m f)
  | _, _, .word (.gen _) => Iso.refl _
  | _, _, .word (.sym _) => Iso.refl _
  | _, _, .word (.symInv x) => N.symInvComparison o j θ x
  | _, _, .comp f g =>
    whiskerRightIso (idInvComparison g) _ ≪≫ whiskerLeftIso _ (idInvComparison f)
  | _, _, .tensor f g => N.monoidal.tensorHomIso (idInvComparison f) (idInvComparison g)

end SymMonBicat

end CategoryTheory.Bicategory
