/-
The category of a model is the category of the image of the pseudomonoid of the generating model.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Congruence
import Canon.Lemmas.BordismPresentation.Presentation.Classification.ParagraphTransfer
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Transformation
import Canon.Lemmas.BordismPresentation.Presentation.Classification.Transport
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Assembly
import Canon.Lemmas.BordismPresentation.Universal.Proofs.UnitLaws
import Canon.Lemmas.DelignePseudomonoid.IdentityImage

/-!
# The category of the image of a generating pseudomonoid

Let `F` be the syntactic free bicategory on the anomaly-free modular presentation, let the
homomorphism `W : F → B` of a model `φ₀` reach everything, and let `W Z` be equivalent to the
homomorphism of a model `φ` in `LinCat^ss_k`. A category is made of the data of `φ` exactly when
it is made of the image under `Z` of the pseudomonoid of `φ₀`: the data are their own image under
the identity, equivalent homomorphisms have compared images, and a homomorphism of a model takes
the pseudomonoid of the free model to that of the model.

* `Classification.cellsMake_map_of_isEquivalentTo`: it depends on a homomorphism up to
  equivalence.
* `Classification.isBraidedEquivalenceOf_idHom_iff`: a braided equivalence for cells is one for
  their images under the identity.
* `Classification.cellsMake_refined_image_iff`, `Classification.cellsMake_image_iff`: the
  statement above, in both directions, for refinements of the modular presentation and for the
  anomaly-free one.
-/

universe k₀ vC uC w v u w₁ v₁ u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Classification

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type k₀} [Field k] {V : DeligneSymMonBicat.{k₀, vC, uC} k} {C : Type uC}
  [Category.{vC} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- Images under equivalent homomorphisms make the same categories. -/
theorem cellsMake_map_of_isEquivalentTo {M : SymMonBicat.{w₁, v₁, u₁}}
    {H₁ H₂ : SymmetricMonoidalHomomorphism M V.toSymMonBicat} (h : H₁.IsEquivalentTo H₂)
    (Q : Pseudomonoid M.monoidal)
    (β : Q.mul ≅ M.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul)
    (t : 𝟙 Q.carrier ≅ 𝟙 Q.carrier)
    (hC : CellsMake V C θ _ _ _ (H₁.mapAssoc Q) (H₁.mapLeftUnit Q) (H₁.mapRightUnit Q)
      (H₁.mapBraid β) (H₁.mapTwist t)) :
    CellsMake V C θ _ _ _ (H₂.mapAssoc Q) (H₂.mapLeftUnit Q) (H₂.mapRightUnit Q)
      (H₂.mapBraid β) (H₂.mapTwist t) := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨sm, se, hcmp⟩ := exists_cellsCompare_transformation η Q β t
  have := isEquivalence_functor (isEquivalence_app hη Q.carrier)
  obtain ⟨E, _, _, hE, hθ⟩ := hC
  obtain ⟨hE', hθ'⟩ := isBraidedEquivalenceOf_of_cellsCompare V (η.app Q.carrier) hcmp E hE hθ
  obtain ⟨hadd, hlin, h⟩ := hE'
  exact ⟨_, hadd, hlin, ⟨hadd, hlin, h⟩, hθ'⟩

/-- A braided equivalence onto cells is one onto their images under the identity. -/
theorem isBraidedEquivalenceOf_idHom_iff (Q : Pseudomonoid V.monoidal)
    (β : Q.mul ≅ V.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul) (E : C ≌ Q.carrier) :
    V.IsBraidedEquivalenceOf Q.mul Q.one Q.assoc Q.leftUnit Q.rightUnit β E ↔
      V.IsBraidedEquivalenceOf _ _ ((SymMonBicat.idHom V.toSymMonBicat).mapAssoc Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapLeftUnit Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapRightUnit Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapBraid β) E := by
  constructor
  · rintro ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩
    refine ⟨hadd, hlin, τ, ε, hnat, fun X Y W => ?_, fun X => ?_, fun X => ?_, fun X Y => ?_⟩
    · exact (hassoc X Y W).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.assocObj_id Q _ _ _).symm)
    · exact (hleft X).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.leftUnitObj_id Q _).symm)
    · exact (hright X).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.rightUnitObj_id Q _).symm)
    · exact (hbraid X Y).trans (congrArg (fun s => _ ≫ s) (V.braidObj_id β _ _).symm)
  · rintro ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩
    refine ⟨hadd, hlin, τ, ε, hnat, fun X Y W => ?_, fun X => ?_, fun X => ?_, fun X Y => ?_⟩
    · exact (hassoc X Y W).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.assocObj_id Q _ _ _).symm).symm
    · exact (hleft X).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.leftUnitObj_id Q _).symm).symm
    · exact (hright X).trans (congrArg (fun s => _ ≫ _ ≫ s) (V.rightUnitObj_id Q _).symm).symm
    · exact (hbraid X Y).trans (congrArg (fun s => _ ≫ s) (V.braidObj_id β _ _).symm).symm

/-- Cells make the categories that their images under the identity make. -/
theorem cellsMake_idHom_iff (Q : Pseudomonoid V.monoidal)
    (β : Q.mul ≅ V.symmetric.braiding.bApp Q.carrier Q.carrier ≫ Q.mul)
    (t : 𝟙 Q.carrier ≅ 𝟙 Q.carrier) :
    CellsMake V C θ _ _ _ Q.assoc Q.leftUnit Q.rightUnit β t ↔
      CellsMake V C θ _ _ _ ((SymMonBicat.idHom V.toSymMonBicat).mapAssoc Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapLeftUnit Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapRightUnit Q)
        ((SymMonBicat.idHom V.toSymMonBicat).mapBraid β)
        ((SymMonBicat.idHom V.toSymMonBicat).mapTwist t) := by
  constructor
  · rintro ⟨E, hadd, hlin, hE, hθ⟩
    exact ⟨E, hadd, hlin, (isBraidedEquivalenceOf_idHom_iff Q β E).1 hE,
      fun X => (hθ X).trans (V.appIso_mapTwist_id t (E.functor.obj X)).symm⟩
  · rintro ⟨E, hadd, hlin, hE, hθ⟩
    exact ⟨E, hadd, hlin, (isBraidedEquivalenceOf_idHom_iff Q β E).2 hE,
      fun X => (hθ X).trans (V.appIso_mapTwist_id t _)⟩

attribute [local instance] Canon.Bridge.symMon

variable {B : SymMonBicat.{w, v, u}}

/-- A category is of the data of `φ` exactly when it is that of the image of the pseudomonoid of
`φ₀` under `Z`, if the bicategory of `φ₀` is presented and the homomorphism of `φ₀` followed by
`Z` is equivalent to that of `φ`, for models of a refinement of the modular presentation. -/
theorem cellsMake_refined_image_iff {S : ParagraphRelation.{0}} (hS : RefinesModular S)
    {φ₀ : (refinedPresentation S).Model B} {P : Canon.SymmetricMonoidalPresentation.{0}}
    {I : P.Model B.carrier}
    (hI : Canon.IsBiequivalence (Canon.SymmetricMonoidalPresentation.Free.evalPseudofunctor I))
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
    {φ : (refinedPresentation S).Model V.toSymMonBicat}
    (hZ : (((freeCoordinates (refinedPresentation.{0} S)).homomorphism φ₀).comp
      Z).IsEquivalentTo ((freeCoordinates (refinedPresentation.{0} S)).homomorphism φ)) :
    CellsMake V C θ _ _ _ (refinedData hS φ).assoc (refinedData hS φ).leftUnit
        (refinedData hS φ).rightUnit (refinedData hS φ).braid (refinedData hS φ).twist ↔
      CellsMake V C θ _ _ _ (Z.mapAssoc (pseudomonoidOfRefined hS φ₀))
        (Z.mapLeftUnit (pseudomonoidOfRefined hS φ₀))
        (Z.mapRightUnit (pseudomonoidOfRefined hS φ₀))
        (Z.mapBraid (refinedData hS φ₀).braid) (Z.mapTwist (refinedData hS φ₀).twist) := by
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := (refinedPresentation.{0} S).freeQuotient) (M' := V.toSymMonBicat)
  have e' := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := V.toSymMonBicat) (M' := V.toSymMonBicat)
  have e'' := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := B) (M' := V.toSymMonBicat)
  have hid := Universal.comp_idHom_isEquivalentTo (SymMonBicat.idHom V.toSymMonBicat)
  have hW := e.trans (Universal.comp_idHom_isEquivalentTo _) (e.symm hZ)
  refine (cellsMake_idHom_iff (pseudomonoidOfRefined hS φ) _ _).trans
    (Iff.trans ⟨cellsMake_map_of_isEquivalentTo (e'.symm hid) _ _ _,
      cellsMake_map_of_isEquivalentTo hid _ _ _⟩ ?_)
  refine ((cells_homomorphism_comp hS φ (SymMonBicat.idHom V.toSymMonBicat)
    (fun A m e α l r c t _ => CellsMake V C θ A m e α l r c t) (Iso.refl _)).symm).trans
      (Iff.trans ⟨cellsMake_map_of_isEquivalentTo hW _ _ _,
      cellsMake_map_of_isEquivalentTo (e.symm hW) _ _ _⟩ ?_)
  exact (cells_homomorphism_comp hS φ₀ Z
    (fun A m e α l r c t _ => CellsMake V C θ A m e α l r c t) (Iso.refl _)).trans
    ⟨cellsMake_map_of_isEquivalentTo (Universal.idHom_comp_isEquivalentTo hI Z) _ _ _,
      cellsMake_map_of_isEquivalentTo (e''.symm (Universal.idHom_comp_isEquivalentTo hI Z)) _ _ _⟩

/-- The same for models of the anomaly-free modular presentation. -/
theorem cellsMake_image_iff {φ₀ : anomalyFreeModularPresentation.{0}.Model B}
    {P : Canon.SymmetricMonoidalPresentation.{0}} {I : P.Model B.carrier}
    (hI : Canon.IsBiequivalence (Canon.SymmetricMonoidalPresentation.Free.evalPseudofunctor I))
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
    {φ : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat}
    (hZ : (((freeCoordinates anomalyFreeModularPresentation.{0}).homomorphism φ₀).comp
      Z).IsEquivalentTo ((freeCoordinates anomalyFreeModularPresentation.{0}).homomorphism φ)) :
    CellsMake V C θ _ _ _ (dataOfModel φ).assoc (dataOfModel φ).leftUnit
        (dataOfModel φ).rightUnit (dataOfModel φ).braid (dataOfModel φ).twist ↔
      CellsMake V C θ _ _ _ (Z.mapAssoc (pseudomonoidOfModel φ₀))
        (Z.mapLeftUnit (pseudomonoidOfModel φ₀)) (Z.mapRightUnit (pseudomonoidOfModel φ₀))
        (Z.mapBraid (dataOfModel φ₀).braid) (Z.mapTwist (dataOfModel φ₀).twist) :=
  cellsMake_refined_image_iff refinesModular_anomalyFree hI Z hZ

end BordismPresentation.Classification
