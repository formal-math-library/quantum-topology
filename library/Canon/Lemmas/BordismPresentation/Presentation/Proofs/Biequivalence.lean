/-
The model of an input of the circle satisfies the biequivalence criterion.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BuiltModelMain
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Faithful
import Canon.Lemmas.BordismPresentation.Surfaces.Transport
import Canon.Lemmas.BordismPresentation.Surfaces.WordValues
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Equivalence

/-!
# The presentation gives the bordism bicategory

The model of an input of the circle reaches every closed 1-manifold, every surface and every class
of 3-bordisms, and its values separate exactly the classes of paragraphs of the presentation.  So
its comparison homomorphism is a biequivalence, and every bicategory free on the presentation is
equivalent to the bordism bicategory.

## Main results

* `BordismPresentation.isBiequivalence_modelOfData`.
* `BordismPresentation.exists_isEquivalence_bordismBicat_of_isFree`.
-/

open CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff

-- the quiver of the homs of a bordism bicategory is that of its category structure, as stated
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

noncomputable section

namespace BordismPresentation

open BordismPresentation.Model Generation

variable {I : BuildInput}

/-- The model of an input of the circle satisfies the biequivalence criterion. -/
theorem isBiequivalence_modelOfData (hI : I.IsCircleInput) :
    (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).IsBiequivalence :=
  ⟨fun c => exists_nonempty_equivalence_evalWord rfl c,
    fun _ _ g => Surfaces.exists_model_sentence_iso _ rfl (heq_of_eq (classOf_mul hI))
      (heq_of_eq (classOf_comul hI)) (heq_of_eq (classOf_unit hI))
      (heq_of_eq (classOf_counit hI)) g,
    fun f g x => Generation.exists_paragraph_eq_builtModel hI hI.isAnomalyFree_data f g x,
    fun p q => ⟨fun e _ ψ => paragraph_eq_of_isCircleInput hI ψ p q e,
      fun e => Universal.paragraph_eq_of_forall _ e⟩⟩

/-- A bicategory free on the anomaly-free modular presentation is equivalent to the bordism
bicategory. -/
theorem exists_isEquivalence_bordismBicat_of_isFree {F : SymMonBicat.{0, 0, 0}}
    (hF : anomalyFreeModularPresentation.{0}.IsFree F) :
    ∃ H : SymmetricMonoidalHomomorphism F (BordismBicat 1), H.IsEquivalence :=
  have ⟨_, hI⟩ := exists_isCircleInput
  Universal.exists_isEquivalence_of_isFree hF (isBiequivalence_modelOfData hI)

end BordismPresentation
