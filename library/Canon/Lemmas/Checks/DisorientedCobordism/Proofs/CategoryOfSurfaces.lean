/-
The category of disoriented cobordisms in terms of smooth surfaces.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Classes

/-!
# The category of smooth disoriented surfaces

## Main result

* `ClarkMorrisonWalker.DisorientedCobordism.exists_equiv_hom`: the category of disoriented
  cobordisms is that of compact smooth dotted disoriented surfaces up to homeomorphism.
-/

namespace ClarkMorrisonWalker.DisorientedCobordism

open CategoryTheory

/-- **The category of disoriented cobordisms is that of smooth surfaces.**  Its morphisms are the
compact smooth dotted disoriented surfaces up to homeomorphism relative to the boundary.  The
identities are the classes of the surfaces of the type of a product with an interval, and the
composite is the class of the surface glued along the common end. -/
theorem exists_equiv_hom :
    ∃ e : ∀ S T : DisorientedSmoothing, Quot (@SmoothCobordism.Homeomorphic S T) ≃ (S ⟶ T),
      (∀ (S) (M : SmoothCobordism S S),
        e S S (Quot.mk _ M) = 𝟙 S ↔ M.HasType (DisorientedSurface.product S)) ∧
      (∀ (S T U) (M : SmoothCobordism S T) (M' : SmoothCobordism T U) (N : SmoothCobordism S U),
        Nonempty (M.Gluing M' N) →
          e S U (Quot.mk _ N) = e S T (Quot.mk _ M) ≫ e T U (Quot.mk _ M')) ∧
      ∀ (S T U) (f : S ⟶ T) (g : T ⟶ U),
        ∃ (M : SmoothCobordism S T) (M' : SmoothCobordism T U) (N : SmoothCobordism S U),
          e S T (Quot.mk _ M) = f ∧ e T U (Quot.mk _ M') = g ∧ Nonempty (M.Gluing M' N) := by
  obtain ⟨-, e, he, h, h'⟩ := exists_equiv_smoothCobordism
  refine ⟨e, fun S M => ⟨fun hM => ?_, he S S M _⟩, h, h'⟩
  obtain ⟨Y, hY⟩ := M.exists_hasType
  exact hY.of_isHomeomorphic (Quotient.exact ((he S S M Y hY).symm.trans hM))

end ClarkMorrisonWalker.DisorientedCobordism
