/-
Associated composites of central algebras of families of vector spaces.
-/
import Canon.BraidedDualizability.CentralAdjunction
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Associator

/-!
# Associated composites of families

* `FamilyDual.isAssociatedComposite_centralComposite`: composites of three central algebras of
  families bracketed in the two ways are associated when the index maps to the three factors
  agree.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory PrTensor

universe u

attribute [local instance] famPreadditive famLinear

variable {k : Type u} [Field k] {S₁ S₂ S₃ S₄ K₁ K₂ K₃ J₁₂ J₂₃ J : Type u}
  {a : K₁ → S₁} {b : K₁ → S₂} {c : K₂ → S₂} {d : K₂ → S₃} {e : K₃ → S₃} {g : K₃ → S₄}
  {j₁ : J₁₂ → K₁} {j₂ : J₁₂ → K₂} {m₂ : J₂₃ → K₂} {m₃ : J₂₃ → K₃} {l : J → J₁₂} {r : J → J₂₃}

/-- Composites of three central algebras of families bracketed in the two ways are associated
when the two index maps to the middle factor agree. -/
theorem isAssociatedComposite_centralComposite
    (h₁₂ : ∀ i, b (j₁ i) = c (j₂ i)) (hU₁₂) (h₂₃ : ∀ i, d (m₂ i) = e (m₃ i)) (hU₂₃)
    (hL : ∀ i, (d ∘ j₂) (l i) = e ((m₃ ∘ r) i)) (hUL)
    (hR : ∀ i, b ((j₁ ∘ l) i) = (c ∘ m₂) (r i)) (hUR)
    (hm : ∀ i, j₂ (l i) = m₂ (r i)) :
    IsAssociatedComposite
      (centralCompositeOfUniversal (k := k) a b c d j₁ j₂ h₁₂ hU₁₂)
      (centralCompositeOfUniversal (k := k) (a ∘ j₁) (d ∘ j₂) e g l (m₃ ∘ r) hL hUL)
      (centralCompositeOfUniversal (k := k) c d e g m₂ m₃ h₂₃ hU₂₃)
      (centralCompositeOfUniversal (k := k) a b (c ∘ m₂) (g ∘ m₃) (j₁ ∘ l) r hR hUR) :=
  exists_associator_centralComposite h₁₂ hU₁₂ h₂₃ hU₂₃ hL hUL hR hUR hm

end BraidedDualizability.FamilyDual
