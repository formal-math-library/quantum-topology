/-
Duality in the category of Moore and Tachikawa: proof.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Duality
import Canon.FurtherTheorems.MooreTachikawa.Statements

/-!
# Duality in the category of Moore and Tachikawa

Proof that every group is its own dual, through its cotangent bundle.
-/

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.MooreTachikawa.HS

/-- The symmetric monoidal category `HS` has duality.

Route: the page calls the zig-zag identities trivial.  Here each of them says that four copies of
`T*G`, glued in a chain along three copies of `G`, reduce to one.  This is
`Correspondence.IsComposite.isReduction` with the unit law
`Correspondence.IsCotangent.isComposite_left`.  The evaluation is symmetric by
`Correspondence.IsCotangent.isomorphic_pullSource`. -/
theorem exists_exactPairing_proved (G : HS) : ∃ P : ExactPairing G G,
    P.evaluation' = evaluation G ∧ P.coevaluation' = coevaluation G ∧
      (β_ G G).hom ≫ evaluation G = evaluation G :=
  ⟨⟨coevaluation G, evaluation G, coevaluation_evaluation G, evaluation_coevaluation G⟩, rfl, rfl,
    braiding_evaluation G⟩

end FurtherTheorems.MooreTachikawa.HS
