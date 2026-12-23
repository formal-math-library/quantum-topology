/-
The colour of the loops and of the finger of the model.
-/
import Canon.Lyubashenko.Proofs.Bichrome.Generator

/-!
# A projective colour with epimorphic legs

In a finite tensor category with a simple unit there is a projective object, not zero, whose leg
into the coend is an epimorphism.

## Main results

* `FieldTheoryResults.DGGPR.exists_handleColour`.
-/

open CategoryTheory MonoidalCategory TensorCat Limits

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C]

/-- **A projective colour, not zero, with an epimorphic leg.** -/
theorem exists_handleColour (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) :
    ∃ G : C, Projective G ∧ Epi (toRightCoendLeg i G) ∧ 𝟙 G ≠ 0 := by
  obtain ⟨G, hG, -, hleg, hgen⟩ := Lyubashenko.Bichrome.exists_generator hC hF
  refine ⟨G, hG, hleg, fun h => ?_⟩
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := TensorCat.IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨n, f, g, hfg⟩ := hgen (Projective.over (𝟙_ C)) inferInstance
  have h0 : 𝟙 (Projective.over (𝟙_ C)) = 0 := by
    rw [← hfg]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.id_comp (g j), h, zero_comp, comp_zero]
  refine Simple.not_isZero (𝟙_ C) ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← cancel_epi (Projective.π (𝟙_ C)), comp_zero, Category.comp_id,
    ← Category.id_comp (Projective.π (𝟙_ C)), h0, zero_comp]

end FieldTheoryResults.DGGPR

end
