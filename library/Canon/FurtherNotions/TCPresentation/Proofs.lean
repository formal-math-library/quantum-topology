/-
The 3-category of finite tensor categories has a presentation: proof.
-/
import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels
import Canon.FurtherNotions.TCPresentation.Statements

/-!
# The 3-category of finite tensor categories has a presentation

The diagrams of finite tensor categories and their bimodules, the strings of their cells, map to the
composite algebras in the Morita category of finitely cocomplete categories.  These maps label the
part on the finite tensor categories, hence its completion.

* `ComparisonTheorems.TCPresentation.exists_isTC_and_nonempty_presentation_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat

namespace ComparisonTheorems.TCPresentation

/-- **The 3-category of finite tensor categories exists and has a presentation.**

Route: the sources have no proof of the presentation.  The Morita category is that of
Johnson-Freyd and Scheimbauer (`exists_isAlgRowsEmbedding`); their condition on `Rex_k`, that
relative tensor products exist and are preserved by products, is
`hasGoodRelativeTensorProducts_rexProj`.  That finite tensor categories and finite bimodule
categories are closed under composition and products rests, as in the source, on the existence of
relative Deligne products (`Canon.FiniteBimoduleCat.exists_isComposite`) and, for perfect `k`, on
the rigidity of Deligne products (`Canon.FiniteTensorCat.exists_externalProduct`).  The labels are
those of `Supplements.WritesStrings.isLabelling`; `exists_isTC_of_isLabelling` and
`exists_presentation_isMorphismOf` pass to the completion and to the universe of `k`. -/
theorem exists_isTC_and_nonempty_presentation_proved (k : Type w) [Field k] [PerfectField k] :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3, IsTC k A) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3, IsTC k A →
        Nonempty (TensorCat.TCPresentation k A) :=
  ⟨Supplements.exists_isTC k, fun _ => Supplements.nonempty_presentation_of_isTC⟩

end ComparisonTheorems.TCPresentation
