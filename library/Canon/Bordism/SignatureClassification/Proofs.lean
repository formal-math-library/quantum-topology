/-
The classification of componentwise-signature field theories of dimension three, proved.
-/
import Canon.Bordism.SignatureClassification.Statements
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Final
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleAnomaly
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.GoodStructure
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RelationsHold
import Canon.Lemmas.BordismPresentation.Signature.Proofs.BicategoryExists
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Faithful
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Reach
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Classification.Assembly
import Canon.Lemmas.DeligneMonoidal.Structure

/-!
# Signature field theories of dimension three and modular categories with roots: proofs

* `exists_classification_anomalyRootedModularCat_proved`, in the namespace
  `Bordism.ComponentwiseSignatureBordismBicategory`: the classes of symmetric monoidal
  homomorphisms from a componentwise-signature bordism bicategory to the finite semisimple linear
  categories correspond to the classes of modular categories with a square root of the anomaly in
  each factor, by the category of the circle.

Every circle pseudomonoid is part of a modular object in the bordism bicategory.  The homomorphism
of the free bicategory on the braided presentation given by its model reaches all objects, 1-cells
and 2-cells, as the anomaly on the cylinder has signature `-1`, and identifies no more paragraphs
than every model does.  So homomorphisms out of the bordism bicategory are models of the
presentation, that is, modular objects, and these are the modular categories with roots.
-/

open CategoryTheory Bicategory TensorCat
open BordismPresentation BordismPresentation.Classification BordismPresentation.Signature
open BordismPresentation.Model BordismB.CSig

noncomputable section

namespace Bordism.ComponentwiseSignatureBordismBicategory

/-- The classification of componentwise-signature field theories of dimension three by modular
categories with a root of the anomaly in each factor, proved.

Route: Bartlett–Douglas–Schommer-Pries–Vicary, proof of Theorem 1.  Theorem 3.10, that the
bordism bicategory is free on the modular presentation, is replaced by what the classification
needs of it: a circle pseudomonoid is part of the data of a modular object
(`BordismPresentation.Signature.exists_isModular_data`), the homomorphism of its model reaches all
objects and 1-cells (`BordismPresentation.Signature.reaches_of_circleComparisons`) and all 2-cells
(`BordismPresentation.Signature.ForwardsData.exists_paragraph_eq`, from the signature `-1` of the
anomaly on the cylinder, `BordismPresentation.Signature.IsGoodData.isSignature_bubble_twist`), and
paragraphs with one value in it have one value in every model
(`BordismPresentation.Signature.ForwardsData.paragraph_eq`).  Corollary 5.15, with the root of the
anomaly in each factor, is `BordismPresentation.Signature.exists_rootedCat_of_data`; Proposition 6.1
is `BordismPresentation.Signature.exists_model_of_rootedCat`; Proposition 6.2 is
`BordismPresentation.Signature.isEquivalentTo_of_isEquivalent`; that the two maps are inverse is
`BordismPresentation.Signature.exists_classification_of_generating`.  Departures: the existence of
the bordism bicategory and of the target is part of the claim
(`BordismPresentation.Signature.nonempty_componentwiseSignatureBordismBicategory`,
`CategoryTheory.FinSemisimpleLinCat.Deligne.nonempty_structure`); the modular object of a modular
category is built among the semisimple categories themselves
(`BordismPresentation.ModularObjectOfCategory.exists_isModular_data`) and not among bimodules with
Theorem A.22; faithfulness is proved from that of the presentation of the oriented bordism
bicategory and the shifts by the anomaly and not from a presentation by Morse and Cerf theory;
Lemma 5.3 is not used: the factors of the unit are treated at once; nor are the internal string
diagrams of Definition 4.1 and Sections 4 and 5, a modular object being recovered from its category
and roots by comparing the cells of its pseudomonoid
(`BordismPresentation.Signature.exists_cellsCompare_of_isEquivalent`) and the adjoints of its
multiplication and unit (`BordismPresentation.Signature.exists_iso_of_adjointsCompare`). -/
theorem exists_classification_anomalyRootedModularCat_proved (k : Type) [Field k] [IsAlgClosed k] :
    Nonempty ComponentwiseSignatureBordismBicategory ∧
      Nonempty (FinSemisimpleLinCat.DeligneSymMonBicat.{0, 0, 0} k) ∧
      ∀ (B : ComponentwiseSignatureBordismBicategory)
        (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, 0, 0} k),
        (∃ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P) ∧
          ∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
            ∃ Φ : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat →
                AnomalyRootedModularCat.{0, 0, 0} k,
              (∀ Z, V.IsBalancedCategoryOfImage Z P (Φ Z).carrier (Φ Z).twist) ∧
              (∀ Z Z', Z.IsEquivalentTo Z' ↔ (Φ Z).IsEquivalent (Φ Z')) ∧
              ∀ Q : AnomalyRootedModularCat.{0, 0, 0} k, ∃ Z, (Φ Z).IsEquivalent Q := by
  refine ⟨nonempty_componentwiseSignatureBordismBicategory,
    FinSemisimpleLinCat.Deligne.nonempty_structure k, fun B V =>
      ⟨exists_circlePseudomonoid B, fun P hP => ?_⟩⟩
  obtain ⟨D, hext, hD, hG, I, hI, hx, em, ec, eu, ee, hF, hC⟩ := exists_isModular_data hP
  obtain ⟨x, hx₀⟩ := Quot.exists_rep (B.hom₂ (dataValue D anomalyCylinder.{0}))
  have hn : IsUnit (-1 : ℤ) := isUnit_one.neg
  have hξ : dataValue D anomalyCylinder.{0} = D.bubble D.twist.hom (𝟙 _) :=
    (dataValue_bubble D _ _).trans
      (congrArg (D.bubble D.twist.hom) (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ _))
  have hsig := hG.isSignature_bubble_twist (fun _ _ => weightsDetermine _ _)
    (hasGoodStructureCells B) hF hI hC (hx₀.trans (congrArg B.hom₂ hξ))
  obtain ⟨co, ce, e₁, e₂, e₁', e₂', ν, μ, ν', μ', rfl⟩ := hext
  let M := braidedPresentation.{0}
  have hW := carriesTo_freeCoordinates M (modularModelOfData _ hD)
  obtain ⟨hobj, hhom⟩ := reaches_of_circleComparisons hx em ec eu ee hI
    (invertibleOverCylinders_bicategory B) (bijective_word_freeModel M).2 hW
  exact exists_classification_of_generating V P (modularModelOfData _ hD) hobj hhom
    (Generation.exists_map₂_eq_of_carriesTo (isBiequivalence_freeModel M) hW
      fun f g γ => hF.exists_paragraph_eq hI hD hx₀ hn hsig γ)
    (fun Z C h => ⟨C.isMultimodular.2.1.1, h⟩)
    fun φ _ _ _ _ p q e => hF.paragraph_eq hI hD hx₀ hn hsig φ e

end Bordism.ComponentwiseSignatureBordismBicategory
