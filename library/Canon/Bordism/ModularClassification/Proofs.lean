/-
The classification of oriented extended field theories of dimension three, proved.
-/
import Canon.Bordism.ModularClassification.Statements
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Final
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BuiltModelMain
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Circle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Homomorphisms
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Image
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Faithful
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Cancel
import Canon.Lemmas.DeligneMonoidal.Structure
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid

/-!
# Oriented extended field theories of dimension three and anomaly-free modular categories: proofs

* `BordismB.BordismBicat.exists_classification_anomalyFree_modularCat_proved`: the classes of
  symmetric monoidal homomorphisms from the oriented bordism bicategory of dimensions one, two
  and three to the finite semisimple linear categories correspond to the classes of anomaly-free
  modular categories, by the category of the circle.

The homomorphism of the free bicategory on the anomaly-free modular presentation given by a
circle reaches all objects, 1-cells and 2-cells of the bordism bicategory and identifies no more
paragraphs than every model does, so homomorphisms out of the bordism bicategory are models of
the presentation, that is, anomaly-free modular objects, and these are the anomaly-free modular
categories.
-/

open CategoryTheory Bicategory TensorCat
open BordismPresentation BordismPresentation.Classification

noncomputable section

namespace BordismB.BordismBicat

/-- The classification of oriented extended field theories of dimension three by anomaly-free
modular categories, proved.

Route: Bartlett–Douglas–Schommer-Pries–Vicary, proof of Theorems 1 and 2.  Theorem 3.12 with
Definition 3.11, that the oriented bordism bicategory is free on the anomaly-free modular
presentation, is replaced by what the classification needs of it: a circle gives the data of a model
(`BordismPresentation.Classification.exists_eq_circlePseudomonoid`,
`BordismPresentation.modelOfData`), whose homomorphism reaches all objects, 1-cells and 2-cells
(`BordismPresentation.Generation.exists_paragraph_eq_builtModel`,
`BordismPresentation.Generation.reaches_of_carriesTo`), and paragraphs with one value in it have one
value in every model (`BordismPresentation.paragraph_eq_of_isCircleInput`), so a model gives a
homomorphism and homomorphisms which agree on the generators agree
(`BordismPresentation.Universal.exists_comp_isEquivalentTo_of_carriesTo`,
`BordismPresentation.Universal.isEquivalentTo_of_comp_isEquivalentTo`).  Corollary 5.15 is
`BordismPresentation.CategoryOfModularObject.exists_isAnomalyFree_category`; Proposition 6.1 is
`BordismPresentation.ModularObjectOfCategory.exists_isAnomalyFree_data`; Proposition 6.2 is
`BordismPresentation.Classification.isEquivalentTo_of_isRibbonEquivalent`; that the two maps are
inverse is `BordismPresentation.Classification.exists_classification_of_generating`.  The
computation (122) of the anomaly on a factor is
`BordismPresentation.CategoryOfModularObject.gaussSum_eq_mul_cellScalar` for a modular object and
`BordismPresentation.ModularObjectOfCategory.cellScalar_bubble_twist` for a modular category, and
Lemma 5.19 is part of `BordismPresentation.CategoryOfModularObject.isMultimodular_of_bubble`.
Departures: faithfulness is proved from the actions of the mapping class groups of standard
surfaces and surgery and not from the presentation by Morse and Cerf theory; the second hexagon is
used as a balanced relation of the presentation (`BordismPresentation.hexagonLaw'_dataOfModel`);
Lemma 5.3 and Theorem A.22 are not used: the factors of the unit are treated at once, and the proof
works in the bicategory of finite semisimple categories itself, whose Deligne product is
`CategoryTheory.FinSemisimpleLinCat.Deligne.nonempty_structure`. -/
theorem exists_classification_anomalyFree_modularCat_proved (k : Type) [Field k] [IsAlgClosed k] :
    Nonempty (FinSemisimpleLinCat.DeligneSymMonBicat.{0, 0, 0} k) ∧
      (∃ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P) ∧
      ∀ (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, 0, 0} k)
        (P : BalancedPseudomonoid (BordismBicat 1)), FurtherNotions.IsCirclePseudomonoid P →
        ∃ Φ : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat →
            ModularCat.{0, 0, 0} k,
          (∀ Z, IsAnomalyFree k (Φ Z).twist ∧
            V.IsBalancedCategoryOfImage Z P (Φ Z).carrier (Φ Z).twist) ∧
          (∀ Z Z', Z.IsEquivalentTo Z' ↔
            IsRibbonEquivalent k (Φ Z).twist (Φ Z').twist) ∧
          ∀ C : ModularCat.{0, 0, 0} k, IsAnomalyFree k C.twist →
            ∃ Z, IsRibbonEquivalent k (Φ Z).twist C.twist := by
  refine ⟨FinSemisimpleLinCat.Deligne.nonempty_structure k,
    exists_isCirclePseudomonoid.imp fun _ => FurtherNotions.isCirclePseudomonoid_iff.2,
    fun V P hP => ?_⟩
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid (FurtherNotions.isCirclePseudomonoid_iff.1 hP)
  let P := anomalyFreeModularPresentation.{0}
  let φ₀ := modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data
  have hκ := isBiequivalence_freeModel P
  have hword := (bijective_word_freeModel P).2
  have hW := carriesTo_freeCoordinates P φ₀
  obtain ⟨hobj, hhom, hfull⟩ := Generation.reaches_of_carriesTo hκ hword hW rfl
    (heq_of_eq (Generation.classOf_mul hI)) (heq_of_eq (Generation.classOf_comul hI))
    (heq_of_eq (Generation.classOf_unit hI)) (heq_of_eq (Generation.classOf_counit hI))
    fun f g x => Generation.exists_paragraph_eq_builtModel hI hI.isAnomalyFree_data f g x
  obtain ⟨Q, J, hJ⟩ := Universal.exists_presentation_of_reaches hobj hhom hfull
  exact exists_classification_of_generating V (circlePseudomonoid hI) hκ hword hW hobj hhom hfull
    (carriesTo_freeCoordinates P) (fun G => exists_isEquivalentTo_freeCoordinates P G)
    (fun Z φ h C => and_congr_right' (cellsMake_image_iff hJ Z h))
    (isEquivalentTo_of_isRibbonEquivalent V)
    (fun _ _ => Universal.isEquivalentTo_of_comp_isEquivalentTo hobj hhom hfull)
    (fun φ _ _ _ _ p q => paragraph_eq_of_isCircleInput hI φ p q)

end BordismB.BordismBicat
