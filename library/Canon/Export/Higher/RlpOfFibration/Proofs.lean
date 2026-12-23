import Canon.Bridge.Proofs.Export.Higher.KanQuillen
import Canon.Export.Higher.RlpOfFibration.Statements

/-!
# Proof that acyclic Kan fibrations over Kan complexes are trivial fibrations
-/

universe u

open CategoryTheory HomotopicalAlgebra Simplicial
open scoped SSet.modelCategoryQuillen

namespace Export

/-- An acyclic Kan fibration over a Kan complex lifts against every monomorphism.

Route: `Canon.IsWeakEquivalence.rlp_of_fibration` along
`HigherCat.Bridge.isWeakEquivalence_iff`; the clause with squares unfolds the lifting property. -/
theorem trivialFibration_of_isWeakEquivalence_proved {E B : SSet.{u}} [SSet.KanComplex B]
    (p : E ⟶ B) (hf : SSet.modelCategoryQuillen.J.rlp p) (hp : HigherCat.IsWeakEquivalence p) :
    (∀ ⦃K L : SSet.{u}⦄ (i : K ⟶ L) [Mono i] (a : K ⟶ E) (b : L ⟶ B), a ≫ p = i ≫ b →
        ∃ l : L ⟶ E, i ≫ l = a ∧ l ≫ p = b) ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  have : Fibration p := (SSet.modelCategoryQuillen.fibration_iff p).2 hf
  have h := Higher.rlp_monomorphisms_of_fibration (p := p) hp
  refine ⟨fun K L i _ a b w ↦ ?_, h⟩
  have := h i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq a i p b := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end Export
