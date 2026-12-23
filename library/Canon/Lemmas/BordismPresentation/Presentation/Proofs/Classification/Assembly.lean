/-
The classification of field theories from the properties of a generating homomorphism.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Modular
import Canon.Lemmas.BordismPresentation.Presentation.Classification.BraidedFunctor
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Model
import Canon.Lemmas.BordismPresentation.Presentation.SecondHexagon
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Factor
import Canon.Lemmas.DelignePseudomonoid.BraidedEquivalence
import Canon.Lemmas.TensorCat.Equivalence.Modular

/-!
# The classification from a generating homomorphism

Let `W : F → B` carry a generating model `κ` to `φ₀`, reach every object, 1-morphism and
2-morphism, and let `H φ : F → LinCat^ss_k` carry `κ` to `φ`.  If the homomorphisms out of `F`
are the `H φ` up to equivalence, the category of the data of `φ` is that of the image of a
pseudomonoid `P` under `Z` whenever `W Z` is equivalent to `H φ`, ribbon equivalent categories
give equivalent homomorphisms, `W` cancels and models identify what `φ₀` identifies, then
homomorphisms out of `B` correspond to anomaly-free modular categories by the image of `P`.

* `Classification.CellsMake`, `IsCategoryOfData`: a category is made of cells, or of data.
* `Classification.isRibbonEquivalent_category`: a category of data is ribbon equivalent to their
  object with the structure of the cells, so two categories of the same data to each other.
* `Classification.exists_classification_of_generating`: this reduction.
-/

universe k₀ vC uC w v u

open CategoryTheory Bicategory TensorCat

noncomputable section

namespace BordismPresentation.Classification

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type k₀} [Field k]

/-- A braided equivalence from `C` onto the category `A` with the structure of the cells takes
`θ` to the twist cell. -/
def CellsMake (V : DeligneSymMonBicat.{k₀, vC, uC} k) (C : Type uC) [Category.{vC} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (A : FinSemisimpleLinCat.{k₀, vC, uC} k) (m : V.monoidal.tensorObj A A ⟶ A)
    (e : V.monoidal.tensorUnit.unit ⟶ A)
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
    (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) (t : 𝟙 A ≅ 𝟙 A) : Prop :=
  ∃ (E : C ≌ A) (_ : E.functor.Additive) (_ : E.functor.Linear k),
    V.IsBraidedEquivalenceOf m e α l r c E ∧
      ∀ X : C, E.functor.map (θ.hom.app X) = (appIso (C := A) (D := A) t (E.functor.obj X)).hom

/-- The category `C` with the twist `θ` is made of the object and the cells of the balanced
pseudomonoid of modular data. -/
def IsCategoryOfData (V : DeligneSymMonBicat.{k₀, vC, uC} k) (D : ModularObjectData V.toSymMonBicat)
    (C : Type uC) [Category.{vC} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsTwist θ ∧ CellsMake V C θ D.obj D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid D.twist

variable [IsAlgClosed k]

/-- Anomaly-free data have an anomaly-free modular category. -/
theorem exists_modularCat_of_data (V : DeligneSymMonBicat.{k₀, vC, uC} k)
    (D : ModularObjectData V.toSymMonBicat) (hD : D.IsAnomalyFree) :
    ∃ C : ModularCat.{k₀, vC, uC} k, IsAnomalyFree k C.twist ∧
      IsCategoryOfData V D C.carrier C.twist := by
  obtain ⟨i, j, hR, θ, hθ, hθD, hE⟩ :=
    CategoryOfModularObject.exists_isAnomalyFree_category V D hD
      (hexagonLaw'_of_isRibbon hD.1.1)
  let A : FinSemisimpleLinCat.{k₀, vC, uC} k := D.obj
  exact ⟨{ carrier := A.carrier, twist := θ, isMultimodular := hθ.1 }, hθ, hθ.1.2.1.1,
    CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 A.carrier).Additive,
    inferInstanceAs ((𝟭 A.carrier).Linear k), hE, fun X => hθD ▸ rfl⟩

/-- A category of data is ribbon equivalent to the object of the data, if this has the structure
of the cells and a twist over the twist cell. -/
theorem isRibbonEquivalent_category (V : DeligneSymMonBicat.{k₀, vC, uC} k)
    {A : FinSemisimpleLinCat.{k₀, vC, uC} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [RightRigidCategory A.carrier]
    {m : V.monoidal.tensorObj A A ⟶ A} {e : V.monoidal.tensorUnit.unit ⟶ A}
    {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
    {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
    {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
    {c : m ≅ V.symmetric.braiding.bApp A A ≫ m} {t : 𝟙 A ≅ 𝟙 A}
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : IsRibbon θ) (hθt : twistCell θ = t)
    (hA : V.IsBraidedEquivalenceOf m e α l r c
      (CategoryTheory.Equivalence.refl (C := A.carrier)))
    (C : ModularCat.{k₀, vC, uC} k) (hC : CellsMake V C.carrier C.twist A m e α l r c t) :
    IsRibbonEquivalent k C.twist θ := by
  obtain ⟨E, hadd, hlin, hE, ht⟩ := hC
  obtain ⟨hB⟩ := nonempty_braided_functor V hA hE
  exact isRibbonEquivalent_iff_exists_equivalence.2
    ⟨C.isMultimodular.2.1, hθ, E, hB, hadd, hlin, fun X => (ht X).trans (hθt ▸ rfl)⟩

/-- Two modular categories of the same anomaly-free data are ribbon equivalent. -/
theorem isRibbonEquivalent_of_isCategoryOfData (V : DeligneSymMonBicat.{k₀, vC, uC} k)
    {D : ModularObjectData V.toSymMonBicat} (hD : D.IsAnomalyFree)
    {C C' : ModularCat.{k₀, vC, uC} k} (hC : IsCategoryOfData V D C.carrier C.twist)
    (hC' : IsCategoryOfData V D C'.carrier C'.twist) :
    IsRibbonEquivalent k C.twist C'.twist := by
  let A : FinSemisimpleLinCat.{k₀, vC, uC} k := D.obj
  obtain ⟨i, j, hR, (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier), hθ, hθD, hA⟩ :=
    CategoryOfModularObject.exists_isAnomalyFree_category V D hD
      (hexagonLaw'_of_isRibbon hD.1.1)
  exact (isRibbonEquivalent_category V (A := A) hθ.1.2.1 hθD hA C hC.2).trans
    (isRibbonEquivalent_category V (A := A) hθ.1.2.1 hθD hA C' hC'.2).symm

/-- An anomaly-free modular category is that of the data of some model. -/
theorem exists_model_of_modularCat (V : DeligneSymMonBicat.{k₀, vC, uC} k)
    (C : ModularCat.{k₀, vC, uC} k) (h : IsAnomalyFree k C.twist) :
    ∃ φ : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat,
      IsCategoryOfData V (dataOfModel φ) C.carrier C.twist := by
  obtain ⟨K, φ, Δ, cap, adjm, adje, tA, t₂, t₁, hd⟩ :=
    ModularObjectOfCategory.exists_model.{k₀, vC, uC} V C h
  refine ⟨φ, ?_⟩
  rw [hd]
  let A := ModularObjectOfCategory.ofModularCat C
  let _ : MonoidalCategory A.carrier := C.monoidalCategory
  let _ : BraidedCategory A.carrier := C.braidedCategory
  exact ⟨h.1.2.1.1, CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 A.carrier).Additive,
    inferInstanceAs ((𝟭 A.carrier).Linear k), K.isBraidedEquivalenceOf_refl, fun _ => rfl⟩

/-- **The classification from a generating homomorphism.** -/
theorem exists_classification_of_generating {F : SymMonBicat.{0, 0, 0}}
    {B : SymMonBicat.{w, v, u}} (V : DeligneSymMonBicat.{k₀, vC, uC} k)
    (P : BalancedPseudomonoid B) {κ : anomalyFreeModularPresentation.{0}.Model F}
    (hκ : κ.IsBiequivalence) (hword : Function.Surjective κ.word)
    {φ₀ : anomalyFreeModularPresentation.{0}.Model B}
    {W : SymmetricMonoidalHomomorphism F B} (hW : CarriesComposites W κ φ₀)
    (hobj : ∀ c : B.carrier, ∃ x : F.carrier, Nonempty (Bicategory.Equivalence (W.obj x) c))
    (hhom : ∀ (x y : F.carrier) (g : W.obj x ⟶ W.obj y), ∃ f : x ⟶ y, Nonempty (W.map f ≅ g))
    (hfull : ∀ (x y : F.carrier) (f g : x ⟶ y) (c : W.map f ⟶ W.map g),
      ∃ η : f ⟶ g, W.map₂ η = c)
    {H : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat →
      SymmetricMonoidalHomomorphism F V.toSymMonBicat}
    (hH : ∀ φ, CarriesComposites (H φ) κ φ)
    (hmodel : ∀ G : SymmetricMonoidalHomomorphism F V.toSymMonBicat,
      ∃ φ, G.IsEquivalentTo (H φ))
    (himage : ∀ Z φ, (W.comp Z).IsEquivalentTo (H φ) → ∀ C : ModularCat.{k₀, vC, uC} k,
      IsCategoryOfData V (dataOfModel φ) C.carrier C.twist ↔
        V.IsBalancedCategoryOfImage Z P C.carrier C.twist)
    (hequiv : ∀ φ φ',
      ∀ C C' : ModularCat.{k₀, vC, uC} k, IsCategoryOfData V (dataOfModel φ) C.carrier C.twist →
        IsCategoryOfData V (dataOfModel φ') C'.carrier C'.twist →
          IsRibbonEquivalent k C.twist C'.twist → (H φ).IsEquivalentTo (H φ'))
    (hcancel : ∀ Z Z' : SymmetricMonoidalHomomorphism B V.toSymMonBicat,
      (W.comp Z).IsEquivalentTo (W.comp Z') → Z.IsEquivalentTo Z')
    (hcore : ∀ φ : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat,
      ∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
        {f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
        (p q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
        φ₀.paragraph p = φ₀.paragraph q → φ.paragraph p = φ.paragraph q) :
    ∃ Φ : SymmetricMonoidalHomomorphism B V.toSymMonBicat → ModularCat.{k₀, vC, uC} k,
      (∀ Z, IsAnomalyFree k (Φ Z).twist ∧
        V.IsBalancedCategoryOfImage Z P (Φ Z).carrier (Φ Z).twist) ∧
      (∀ Z Z', Z.IsEquivalentTo Z' ↔ IsRibbonEquivalent k (Φ Z).twist (Φ Z').twist) ∧
      ∀ C : ModularCat.{k₀, vC, uC} k, IsAnomalyFree k C.twist →
        ∃ Z, IsRibbonEquivalent k (Φ Z).twist C.twist := by
  have e :=
    SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo (M := F) (M' := V.toSymMonBicat)
  have key : ∀ Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat, ∃ φ,
      (W.comp Z).IsEquivalentTo (H φ) ∧
        ∃ C : ModularCat.{k₀, vC, uC} k, IsAnomalyFree k C.twist ∧
          IsCategoryOfData V (dataOfModel φ) C.carrier C.twist := fun Z => by
    obtain ⟨φ, hφ⟩ := hmodel (W.comp Z)
    exact ⟨φ, hφ, exists_modularCat_of_data V _ (isAnomalyFree_dataOfModel φ)⟩
  choose φ hφ Φ hΦ hdata using key
  have image : ∀ Z, V.IsBalancedCategoryOfImage Z P (Φ Z).carrier (Φ Z).twist :=
    fun Z => (himage Z (φ Z) (hφ Z) (Φ Z)).1 (hdata Z)
  refine ⟨Φ, fun Z => ⟨hΦ Z, image Z⟩, fun Z Z' => ⟨fun hZ => ?_, fun hC => ?_⟩, fun C hC => ?_⟩
  · have hW' : (W.comp Z').IsEquivalentTo (H (φ Z)) := e.trans (e.symm
      ((SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo.refl W).comp_congr hZ)) (hφ Z)
    exact isRibbonEquivalent_of_isCategoryOfData V (isAnomalyFree_dataOfModel _) (hdata Z)
      ((himage Z' (φ Z) hW' (Φ Z')).2 (image Z'))
  · exact hcancel Z Z' (e.trans (hφ Z) (e.trans
      (hequiv _ _ _ _ (hdata Z) (hdata Z') hC) (e.symm (hφ Z'))))
  · obtain ⟨ψ, hCd⟩ := exists_model_of_modularCat V C hC
    obtain ⟨Z, hZ⟩ := Universal.exists_comp_isEquivalentTo_of_carriesTo hκ hword hW (hH ψ) hobj
      hhom hfull (hcore ψ)
    exact ⟨Z, isRibbonEquivalent_of_isCategoryOfData V (isAnomalyFree_dataOfModel _)
      ((himage Z ψ hZ (Φ Z)).2 (image Z)) hCd⟩

end BordismPresentation.Classification
