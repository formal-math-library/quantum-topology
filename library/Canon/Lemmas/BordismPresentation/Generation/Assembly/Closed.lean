/-
From the standard closed surfaces to all sentences.
-/
import Canon.Lemmas.BordismPresentation.Generation.Cusp
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard

/-!
# From standard closed sentences to all sentences

By bending, the 2-cells between values of sentences of a model of the anomaly-free modular
presentation are values of paragraphs as soon as those into closed sentences are; a closed
sentence is, up to values of paragraphs, a retract of a standard one, so the standard ones are
enough.

## Main results

* `BordismPresentation.Generation.isParagraphValue_of_standard`: the reduction.
-/

universe w v u₁ u

open CategoryTheory Bicategory RibbonGen₁

namespace BordismPresentation.Generation

/-- If every closed sentence is a retract, by values of paragraphs, of a standard one and every
2-cell between standard closed sentences is the value of a paragraph, then every 2-cell between
values of sentences is one. -/
theorem isParagraphValue_of_standard {N : SymMonBicat.{w, v, u₁}}
    {φ : anomalyFreeModularPresentation.{u}.Model N}
    (hretract : ∀ k : BinarySentence RibbonGen₁.{u} .unit .unit,
      ∃ (hs : List ℕ)
        (q : N.evalSentence φ.obj φ.hom k ⟶ N.evalSentence φ.obj φ.hom (closedStandard hs))
        (r : N.evalSentence φ.obj φ.hom (closedStandard hs) ⟶ N.evalSentence φ.obj φ.hom k),
        IsParagraphValue N φ.obj φ.hom φ.hom₂ k (closedStandard hs) q ∧
          IsParagraphValue N φ.obj φ.hom φ.hom₂ (closedStandard hs) k r ∧ q ≫ r = 𝟙 _)
    (hstd : ∀ (hs hs' : List ℕ)
      (x : N.evalSentence φ.obj φ.hom (closedStandard hs) ⟶
        N.evalSentence φ.obj φ.hom (closedStandard hs')),
      IsParagraphValue N φ.obj φ.hom φ.hom₂ (closedStandard hs) (closedStandard hs') x)
    {a b : FreeMonoidalCategory PUnit.{u + 1}} (f g : BinarySentence RibbonGen₁.{u} a b)
    (x : N.evalSentence φ.obj φ.hom f ⟶ N.evalSentence φ.obj φ.hom g) :
    IsParagraphValue N φ.obj φ.hom φ.hom₂ f g x := by
  refine isParagraphValue_of_closed (fun k y => ?_) f g x
  obtain ⟨hs, q, r, -, hr, hqr⟩ := hretract k
  have h := (hstd [] hs (y ≫ q)).comp hr
  have e : (y ≫ q) ≫ r = y := (Category.assoc y q r).trans ((congrArg (y ≫ ·) hqr).trans
    (Category.comp_id y))
  exact e ▸ h

end BordismPresentation.Generation
