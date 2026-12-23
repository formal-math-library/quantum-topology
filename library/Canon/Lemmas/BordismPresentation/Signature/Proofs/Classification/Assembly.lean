/-
The classification by modular categories with roots from the properties of a generating
homomorphism.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Homomorphisms
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Algebra.RootedCompare
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Classification.RootedImage
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Cancel
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Factor

/-!
# Modular categories with roots from a generating homomorphism

Let the homomorphism `W` of the syntactic free bicategory on the braided presentation given by a
model `φ₀` in `B` reach every object, 1-morphism and 2-morphism and let every model in
`LinCat^ss_k` identify the paragraphs which `φ₀` identifies.  Then the homomorphisms from `B` to
`LinCat^ss_k` correspond to the modular categories with roots of the anomaly, by the category of
the image of the pseudomonoid of `φ₀`.

* `Signature.isEquivalentTo_of_isEquivalent`: equivalent categories with roots give equivalent
  homomorphisms.
* `Signature.exists_classification_of_generating`: the correspondence.
-/

universe uC w v u

open CategoryTheory Bicategory TensorCat

noncomputable section

namespace BordismPresentation.Signature

open FinSemisimpleLinCat DeligneSymMonBicat Classification

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Models whose categories with roots are equivalent give equivalent homomorphisms. -/
theorem isEquivalentTo_of_isEquivalent (V : DeligneSymMonBicat.{0, 0, uC} k)
    (φ φ' : braidedPresentation.{0}.Model V.toSymMonBicat)
    {Q Q' : AnomalyRootedModularCat.{0, 0, uC} k}
    (hQ : IsRootedCategoryOfData V φ.braidedData Q)
    (hQ' : IsRootedCategoryOfData V φ'.braidedData Q') (h : Q.IsEquivalent Q') :
    ((freeCoordinates braidedPresentation.{0}).homomorphism φ).IsEquivalentTo
      ((freeCoordinates braidedPresentation.{0}).homomorphism φ') := by
  have hH' := hexagonLaw'_of_isRibbon (isModular_braidedData φ').1
  obtain ⟨g, hg, sm, se, hcmp, hu⟩ := exists_cellsCompare_of_isEquivalent V
    (isModular_braidedData φ) (isModular_braidedData φ')
    (hexagonLaw'_of_isRibbon (isModular_braidedData φ).1) hH' hQ hQ' h
  refine isEquivalentTo_of_cellsCompare (S := braidedPresentation.{0}.rel) (fun _ _ h => h)
    (φ := φ) (φ' := φ') rfl rfl hg hcmp ?_
  intro _ _ _ _ _ _ _ _ _ _ _ _ φ₁ hφ₁ hA
  exact exists_iso_of_adjointsCompare V (isModular_braidedData φ') hH' hg hu
    (hφ₁ ▸ isModular_braidedData φ₁) hA

variable {B : SymMonBicat.{w, v, u}}

/-- **The classification by modular categories with roots from a generating model.** -/
theorem exists_classification_of_generating (V : DeligneSymMonBicat.{0, 0, uC} k)
    (P : BalancedPseudomonoid B) (φ₀ : braidedPresentation.{0}.Model B)
    (hobj : ∀ c : B.carrier, ∃ x, Nonempty (Bicategory.Equivalence
      (((freeCoordinates braidedPresentation.{0}).homomorphism φ₀).obj x) c))
    (hhom : ∀ (x y : braidedPresentation.{0}.freeQuotient.carrier)
      (g : ((freeCoordinates braidedPresentation.{0}).homomorphism φ₀).obj x ⟶
        ((freeCoordinates braidedPresentation.{0}).homomorphism φ₀).obj y),
      ∃ f : x ⟶ y,
        Nonempty (((freeCoordinates braidedPresentation.{0}).homomorphism φ₀).map f ≅ g))
    (hfull : ∀ (x y : braidedPresentation.{0}.freeQuotient.carrier) (f g : x ⟶ y)
      (c : ((freeCoordinates braidedPresentation.{0}).homomorphism φ₀).map f ⟶
        ((freeCoordinates braidedPresentation.{0}).homomorphism φ₀).map g),
      ∃ η : f ⟶ g, ((freeCoordinates braidedPresentation.{0}).homomorphism φ₀).map₂ η = c)
    (himage : ∀ (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
      (C : ModularCat.{0, 0, uC} k),
      let Q := pseudomonoidOfRefined (S := braidedPresentation.{0}.rel) (fun _ _ h => h) φ₀
      CellsMake V C.carrier C.twist _ _ _ (Z.mapAssoc Q) (Z.mapLeftUnit Q) (Z.mapRightUnit Q)
          (Z.mapBraid φ₀.braidedData.braid) (Z.mapTwist φ₀.braidedData.twist) →
        V.IsBalancedCategoryOfImage Z P C.carrier C.twist)
    (hcore : ∀ φ : braidedPresentation.{0}.Model V.toSymMonBicat,
      ∀ {a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
        {f g : BinarySentence braidedPresentation.{0}.gen₁ a b}
        (p q : Paragraph braidedPresentation.{0}.gen₂ f g),
        φ₀.paragraph p = φ₀.paragraph q → φ.paragraph p = φ.paragraph q) :
    ∃ Φ : SymmetricMonoidalHomomorphism B V.toSymMonBicat → AnomalyRootedModularCat.{0, 0, uC} k,
      (∀ Z, V.IsBalancedCategoryOfImage Z P (Φ Z).carrier (Φ Z).twist) ∧
      (∀ Z Z', Z.IsEquivalentTo Z' ↔ (Φ Z).IsEquivalent (Φ Z')) ∧
      ∀ Q : AnomalyRootedModularCat.{0, 0, uC} k, ∃ Z, (Φ Z).IsEquivalent Q := by
  let W := (freeCoordinates braidedPresentation.{0}).homomorphism φ₀
  let H := fun φ : braidedPresentation.{0}.Model V.toSymMonBicat =>
    (freeCoordinates braidedPresentation.{0}).homomorphism φ
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := braidedPresentation.{0}.freeQuotient) (M' := V.toSymMonBicat)
  have hW := carriesTo_freeCoordinates braidedPresentation.{0} φ₀
  obtain ⟨S, J, hJ⟩ := Universal.exists_presentation_of_reaches hobj hhom hfull
  have hsecond := fun φ : braidedPresentation.{0}.Model V.toSymMonBicat =>
    hexagonLaw'_of_isRibbon (isModular_braidedData φ).1
  have key : ∀ Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat, ∃ φ,
      (W.comp Z).IsEquivalentTo (H φ) ∧
        ∃ Q : AnomalyRootedModularCat.{0, 0, uC} k,
          IsRootedCategoryOfData V φ.braidedData Q := fun Z => by
    obtain ⟨φ, hφ⟩ := exists_isEquivalentTo_freeCoordinates _ (W.comp Z)
    exact ⟨φ, hφ, exists_rootedCat_of_data V _ (isModular_braidedData φ) (hsecond φ)⟩
  choose φ hφ Φ hdata using key
  have image : ∀ Z, V.IsBalancedCategoryOfImage Z P (Φ Z).carrier (Φ Z).twist := fun Z => by
    obtain ⟨E, hadd, hlin, hE, hθ, -⟩ :=
      (isRootedCategoryOfData_image_iff hJ Z (hφ Z)).1 (hdata Z)
    exact himage Z (Φ Z).toModularCat ⟨E, hadd, hlin, hE, hθ⟩
  -- a category with roots of the data of one model over `Z` is one of every model over `Z`
  have transfer : ∀ Z ψ, (W.comp Z).IsEquivalentTo (H ψ) →
      IsRootedCategoryOfData V ψ.braidedData (Φ Z) := fun Z ψ h =>
    (isRootedCategoryOfData_image_iff hJ Z h).2
      ((isRootedCategoryOfData_image_iff hJ Z (hφ Z)).1 (hdata Z))
  refine ⟨Φ, image, fun Z Z' => ⟨fun hZ => ?_, fun hQ => ?_⟩, fun Q => ?_⟩
  · have hW' : (W.comp Z').IsEquivalentTo (H (φ Z)) := e.trans (e.symm
      ((SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo.refl W).comp_congr hZ)) (hφ Z)
    exact isEquivalent_of_isRootedCategoryOfData V (isModular_braidedData _)
      (hsecond _) (hdata Z) (transfer Z' _ hW')
  · exact Universal.isEquivalentTo_of_comp_isEquivalentTo hobj hhom hfull (e.trans (hφ Z) (e.trans
      (isEquivalentTo_of_isEquivalent V _ _ (hdata Z) (hdata Z') hQ) (e.symm (hφ Z'))))
  · obtain ⟨ψ, -, hQ⟩ := exists_model_of_rootedCat V Q
    obtain ⟨Z, hZ⟩ := Universal.exists_comp_isEquivalentTo_of_carriesTo
      (isBiequivalence_freeModel braidedPresentation.{0})
      (bijective_word_freeModel braidedPresentation.{0}).2 hW (carriesTo_freeCoordinates _ ψ)
      hobj hhom hfull (hcore ψ)
    exact ⟨Z, isEquivalent_of_isRootedCategoryOfData V (isModular_braidedData ψ) (hsecond ψ)
      (transfer Z ψ hZ) hQ⟩

end BordismPresentation.Signature
