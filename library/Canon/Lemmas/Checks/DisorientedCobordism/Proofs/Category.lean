/-
The category of disoriented cobordisms is the category of smooth disoriented surfaces.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Classes
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Product

/-!
# The category of smooth disoriented surfaces

## Main result

* `ClarkMorrisonWalker.DisorientedCobordism.exists_homEquiv_smoothCobordism`: identities and
  composites of disoriented cobordisms in terms of smooth surfaces.
-/

open CategoryTheory

namespace ClarkMorrisonWalker.DisorientedCobordism

/-- **The category of disoriented cobordisms** is that of surfaces.  Its morphisms are the compact
smooth dotted disoriented surfaces up to homeomorphism relative to the boundary, `f ≫ g` is the
class of a surface of `g` glued on one of `f`, and a surface is in the class of the identity if and
only if no surface changes when a copy of it is glued on. -/
theorem exists_homEquiv_smoothCobordism :
    ∃ e : ∀ S T : DisorientedSmoothing,
        Quot (SmoothCobordism.Homeomorphic (S := S) (T := T)) ≃ (S ⟶ T),
      (∀ (S T U) (M : SmoothCobordism S T) (M' : SmoothCobordism T U) (N : SmoothCobordism S U),
        Nonempty (M.Gluing M' N) →
          e S T (Quot.mk _ M) ≫ e T U (Quot.mk _ M') = e S U (Quot.mk _ N)) ∧
      ∀ (T) (X : SmoothCobordism T T), e T T (Quot.mk _ X) = 𝟙 T ↔
        ∀ (S) (M N : SmoothCobordism S T) (X' : SmoothCobordism T T),
          X.Homeomorphic X' → Nonempty (M.Gluing X' N) → N.Homeomorphic M := by
  obtain ⟨-, e, he, hc, -⟩ := exists_equiv_smoothCobordism
  refine ⟨e, fun S T U M M' N h => (hc S T U M M' N h).symm, fun T X => ?_⟩
  rw [← SmoothCobordism.hasType_product_iff]
  obtain ⟨Y, hY⟩ := X.exists_hasType
  rw [he T T X Y hY]
  refine ⟨fun h => hY.of_isHomeomorphic (Quotient.exact h), fun h => Quotient.sound ?_⟩
  exact (DisorientedSurface.isHomeomorphic_iff_exists_homeomorph hY h).2 (hY.homeomorphic hY)

end ClarkMorrisonWalker.DisorientedCobordism
