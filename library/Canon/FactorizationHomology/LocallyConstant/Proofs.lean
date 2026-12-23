/-
Lurie's theorem on locally constant factorization algebras on Euclidean space: proof.
-/
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.Comparison
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.CubesBoxes
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.OpensEquivalence
import Canon.FactorizationHomology.LocallyConstant.Statements

/-!
# Locally constant factorization algebras on `ℝⁿ` are `E_n`-algebras: proof

Both ∞-categories restrict by equivalences to the algebras over families of boxes in `ℝⁿ` that
invert renumberings; the composite equivalence is compared on boxes.

## Main results

* `FactorizationHomology.exists_equivalence_locallyConstant_littleCubes_proved`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory
open InfinityCat

namespace FactorizationHomology

-- So that the arrow below reads exactly as in the statement, whose imports are fewer.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver in
/-- **Lurie's theorem**: locally constant factorization algebras on `ℝⁿ` are `E_n`-algebras.

Route: Lurie, *Higher algebra*, Theorems 5.4.5.9 and 5.5.2.5. Theorem 5.4.5.9 for `ℝⁿ` is
`exists_isEquivalence_restriction_littleCubes`: the weak approximation of Lemmas 5.4.5.10–11 is the
levelwise weak equivalence `isWeakEquivalence_classificationMap_boxReading`, and Theorem 2.3.3.23 is
replaced by localisation of classification diagrams (`isLocalizationAt_boxTupleToCubes`,
`InfinityCat.exists_isEquivalence_restriction_over`). Theorem 5.5.2.5, operadic left Kan extension
to all opens, is `FactorizationHomology.exists_boxExtension`; that the extension is a factorization
algebra (multiplicativity, Theorem 5.5.3.1; Weiss descent, from Seifert–van Kampen, A.3.1) is
`isFactorizationAlgebra_boxExtension`, which also gives local constancy (Example 5.5.2.8) by
`isWeakEquivalence_level_of_homeomorph`, and that every such algebra is extended from boxes is
`BoxesIn.isExtendedFromBoxes_of_hasWeissCodescent`. Finality, Proposition 5.5.2.13(1), is proved for
boxes from covers of configuration spaces, as there
(`BoxesInOne.isWeakEquivalence_level_of_weiss`). Departures: boxes replace all disks and little
cubes replace little disks; factorizable cosheaves on the Ran space (5.5.4) are not used. -/
theorem exists_equivalence_locallyConstant_littleCubes_proved (n : ℕ) (hn : 1 ≤ n)
    (C : SymmetricMonoidalInfinityCategory.{u + 1})
    (hC : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) C.proj) :
    ∃ Φ : (locallyConstantFactorizationAlgebras (ULift.{u + 1} (Fin n → ℝ)) n C :
          SSet.{u + 1}) ⟶
        (littleCubesAlgebras n C : SSet.{u + 1}),
      IsEquivalence Φ ∧
      IsComparedOnBoxes n (locallyConstantFactorizationAlgebras (ULift.{u + 1} (Fin n → ℝ)) n C)
        (littleCubesAlgebras n C) Φ := by
  obtain ⟨R, hR, h⟩ := exists_isEquivalence_restriction_opens n C
    ⟨C.isSymmetricMonoidal, fun K hK _ => hC K hK⟩
  obtain ⟨R', hR', h'⟩ := exists_isEquivalence_restriction_littleCubes n C
  exact exists_equivalence_isComparedOnBoxes hR hR' h h'

end FactorizationHomology
