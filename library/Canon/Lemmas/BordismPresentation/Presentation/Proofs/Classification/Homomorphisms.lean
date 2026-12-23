/-
Homomorphisms out of the free bicategory on the anomaly-free modular presentation.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Unique
import Canon.Lemmas.BordismPresentation.Presentation.Classification.FreeModel
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.EquivalentModels
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.RibbonCompare
import Canon.Lemmas.BordismPresentation.Presentation.SecondHexagon
import Canon.Lemmas.BordismPresentation.Universal.Proofs.ModelEquivalence

/-!
# Homomorphisms out of the free modular bicategory and their categories

For a bicategory `F` free on the anomaly-free modular presentation, the homomorphisms given by
models in `LinCat^ss_k` exhaust all homomorphisms up to equivalence, and those of two models
whose categories are ribbon equivalent are equivalent.

* `Classification.exists_isEquivalentTo_freeCoordinates`: the model of a homomorphism.
* `Classification.isEquivalentTo_of_cellsCompare`: compared models of a refinement of the modular
  presentation give equivalent homomorphisms, given isomorphic adjoints.
* `Classification.isEquivalentTo_of_isRibbonEquivalent`: ribbon equivalent categories give
  equivalent homomorphisms.
-/

universe k₀ vC uC w v t u

open CategoryTheory Bicategory TensorCat

namespace BordismPresentation.Classification

open FinSemisimpleLinCat DeligneSymMonBicat Canon.Bridge BordismPresentation.Universal

attribute [local instance] symMon

/-- Every homomorphism out of the syntactic free bicategory on a presentation is, up to
equivalence, the one given by a model. -/
theorem exists_isEquivalentTo_freeCoordinates (P : SymmetricMonoidalPresentation.{u})
    {N : SymMonBicat.{w, v, t}} (G : SymmetricMonoidalHomomorphism P.freeQuotient N) :
    ∃ φ : P.Model N, G.IsEquivalentTo ((freeCoordinates P).homomorphism φ) :=
  exists_isEquivalentTo_homomorphism (isBiequivalence_freeModel P)
    (fun φ => carriesTo_freeCoordinates P φ) G

/-- Models whose balanced pseudomonoids are compared along an equivalence give equivalent
homomorphisms, as soon as adjoints to which the first transports are isomorphic to those of the
second. -/
theorem isEquivalentTo_of_cellsCompare {N : SymMonBicat.{w, v, t}} {S : ParagraphRelation.{u}}
    (hS : RefinesModular S) {φ φ' : (refinedPresentation S).Model N} {D D' : ModularObjectData N}
    (hD : refinedData hS φ = D) (hD' : refinedData hS φ' = D') {g : D.obj ⟶ D'.obj}
    (hg : Nonempty (Σ g' : D'.obj ⟶ D.obj, Canon.WeakInverse g g'))
    {sm : N.monoidal.tensorHom g g ≫ D'.mul ≅ D.mul ≫ g}
    {se : 𝟙 N.monoidal.tensorUnit.unit ≫ D'.unit ≅ D.unit ≫ g}
    (hC : CellsCompare N g sm se D.assoc D.leftUnit D.rightUnit D.braid D.twist
      D'.assoc D'.leftUnit D'.rightUnit D'.braid D'.twist)
    (hiso : ∀ (comul : D'.obj ⟶ N.monoidal.tensorObj D'.obj D'.obj)
      (counit : D'.obj ⟶ N.monoidal.tensorUnit.unit) (eta epsilon etaDagger epsilonDagger
        nu mu nuDagger muDagger sd sc) (φ₁ : (refinedPresentation S).Model N),
      refinedData hS φ₁ = { D' with
        comul := comul, counit := counit, eta := eta, epsilon := epsilon,
        etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
        nuDagger := nuDagger, muDagger := muDagger } →
      AdjointsCompare D { D' with
        comul := comul, counit := counit, eta := eta, epsilon := epsilon,
        etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
        nuDagger := nuDagger, muDagger := muDagger } g sm sd se sc →
      ∃ (δ : D'.comul ≅ comul) (γ : D'.counit ≅ counit),
        (D'.eta ≫ D'.mul ◁ δ.hom = eta ∧ δ.hom ▷ D'.mul ≫ epsilon = D'.epsilon ∧
          D'.epsilonDagger ≫ δ.hom ▷ D'.mul = epsilonDagger ∧
          D'.mul ◁ δ.hom ≫ etaDagger = D'.etaDagger) ∧
        D'.nu ≫ D'.unit ◁ γ.hom = nu ∧ γ.hom ▷ D'.unit ≫ mu = D'.mu ∧
          D'.muDagger ≫ γ.hom ▷ D'.unit = muDagger ∧
          D'.unit ◁ γ.hom ≫ nuDagger = D'.nuDagger) :
    ((freeCoordinates (refinedPresentation.{u} S)).homomorphism φ).IsEquivalentTo
      ((freeCoordinates (refinedPresentation.{u} S)).homomorphism φ') := by
  obtain ⟨I, hI⟩ := exists_translatedModel (refinedPresentation.{u} S).freeModel
  have hb := isBiequivalence_freeModel (refinedPresentation.{u} S)
  obtain ⟨J, hJ⟩ := exists_matching_model hb hI φ
  obtain ⟨J', hJ'⟩ := exists_matching_model hb hI φ'
  exact isEquivalentTo_homomorphism_of_matches hb hI
    (fun φ => carriesTo_freeCoordinates (refinedPresentation.{u} S) φ) hJ hJ'
    (areEquivalentObjects_of_cellsCompare hS (fun _ _ r => translatedKernel_rel hI r) hJ hJ'
      hD hD' hg hC hiso)

variable {k : Type k₀} [Field k] [IsAlgClosed k]

/-- Models whose categories are ribbon equivalent give equivalent
homomorphisms. -/
theorem isEquivalentTo_of_isRibbonEquivalent (V : DeligneSymMonBicat.{k₀, vC, uC} k)
    (φ φ' : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat)
    (C C' : ModularCat.{k₀, vC, uC} k)
    (hC : IsCategoryOfData V (dataOfModel φ) C.carrier C.twist)
    (hC' : IsCategoryOfData V (dataOfModel φ') C'.carrier C'.twist)
    (h : IsRibbonEquivalent k C.twist C'.twist) :
    ((freeCoordinates anomalyFreeModularPresentation.{0}).homomorphism φ).IsEquivalentTo
      ((freeCoordinates anomalyFreeModularPresentation.{0}).homomorphism φ') := by
  obtain ⟨g, hg, sm, se, hcmp⟩ := exists_cellsCompare_of_isRibbonEquivalent V
    (isAnomalyFree_dataOfModel φ) (isAnomalyFree_dataOfModel φ') (hexagonLaw'_dataOfModel φ)
    (hexagonLaw'_dataOfModel φ') hC hC' h
  refine isEquivalentTo_of_cellsCompare refinesModular_anomalyFree rfl rfl hg hcmp ?_
  intro _ _ η ε η' ε' ν μ ν' μ' _ _ φ₁ hφ₁ _
  exact CategoryOfModularObject.exists_iso_of_isAnomalyFree V (dataOfModel φ')
    (isAnomalyFree_dataOfModel φ') (hexagonLaw'_dataOfModel φ') _ _ η ε η' ε' ν μ ν' μ'
    (hφ₁ ▸ isAnomalyFree_dataOfModel φ₁)

end BordismPresentation.Classification
