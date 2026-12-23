import Canon.CategoryTheory.Localization.Enriched.Basic
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Simplicial sets as a homotopical category

With the weak homotopy equivalences, simplicial sets form a closed symmetric monoidal homotopical
category: every simplicial set is cofibrant, and the fibrant ones are the Kan complexes.

## Main definitions

* `ComplementaryLemmas.kanReplacement`: the functorial replacement by Kan complexes.
* `ComplementaryLemmas.simplicialClosedSymmetricMonoidalHomotopicalCategory`: the homotopical structure.
* `ComplementaryLemmas.simplicialEnrichedHomotopicalCategory`: simplicial sets enriched over themselves.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra HigherCat

universe u

namespace ComplementaryLemmas

/-- Simplicial sets form a homotopical category with the weak homotopy equivalences. -/
instance simplicialHomotopicalCategory : HomotopicalCategory SSet.{u} where
  weakEquivalences _ _ f := IsWeakEquivalence f
  isMultiplicative :=
    { id_mem := isWeakEquivalence_id
      comp_mem := fun _ _ hf hg => hf.comp hg }
  twoOutOfSix := ⟨fun f g h hfg hgh => by
    have hg : IsWeakEquivalence g := IsWeakEquivalence.of_comp_of_comp hfg hgh
    have hf : IsWeakEquivalence f := hg.of_comp_right hfg
    have hh : IsWeakEquivalence h := hg.of_comp_left hgh
    exact ⟨hf, hg, hh, hf.comp (hg.comp hh)⟩⟩

/-- Composition with homotopic maps `W ⟶ W'` gives homotopic maps of function complexes. -/
theorem mk_ihom_map_eq (X : SSet.{u}) {W W' : SSet.{u}} {g g' : W ⟶ W'}
    (h : HomotopyClass.mk g = HomotopyClass.mk g') :
    HomotopyClass.mk ((ihom X).map g) = HomotopyClass.mk ((ihom X).map g') := by
  have key (k : W ⟶ W') : (ihom X).map k = curry ((ihom.ev X).app W ≫ k) := by
    rw [eq_curry_iff, uncurry_eq]
    exact (ihom.ev X).naturality k
  rw [key, key]
  exact congrArg (homotopyClassCurry X _ W') (HomotopyClass.mk_comp_congr_right _ h)

/-- Composition with a weak homotopy equivalence of Kan complexes is a weak homotopy equivalence of
function complexes. -/
theorem isWeakEquivalence_ihom_map (X : SSet.{u}) {W W' : SSet.{u}} [SSet.KanComplex W]
    [SSet.KanComplex W'] {g : W ⟶ W'} (hg : IsWeakEquivalence g) :
    IsWeakEquivalence ((ihom X).map g) := by
  obtain ⟨k, h₁, h₂⟩ := hg.exists_homotopyInverse
  refine isWeakEquivalence_of_homotopyInverse _ ((ihom X).map k) ?_ ?_
  · rw [← CategoryTheory.Functor.map_comp, mk_ihom_map_eq X h₁, CategoryTheory.Functor.map_id]
  · rw [← CategoryTheory.Functor.map_comp, mk_ihom_map_eq X h₂, CategoryTheory.Functor.map_id]

/-- A functorial replacement of simplicial sets by Kan complexes. -/
noncomputable def kanReplacement : RightDeformation SSet.{u} where
  functor := exists_functor_isWeakEquivalence_kanComplex.{u}.choose
  ι := exists_functor_isWeakEquivalence_kanComplex.{u}.choose_spec.choose
  weakEquivalence_ι_app :=
    exists_functor_isWeakEquivalence_kanComplex.{u}.choose_spec.choose_spec.2

/-- Simplicial sets form a closed symmetric monoidal homotopical category with the weak homotopy
equivalences: all of them are cofibrant, and the fibrant ones are the Kan complexes. -/
noncomputable instance simplicialClosedSymmetricMonoidalHomotopicalCategory :
    ClosedSymmetricMonoidalHomotopicalCategory SSet.{u} where
  leftDeformation :=
    { functor := 𝟭 _
      ι := 𝟙 _
      weakEquivalence_ι_app := isWeakEquivalence_id }
  cofibrantObjects := ⊤
  isCofibrantObjects _ := trivial
  rightDeformation := kanReplacement
  fibrantObjects := SSet.KanComplex
  isFibrantObjects := exists_functor_isWeakEquivalence_kanComplex.{u}.choose_spec.choose_spec.1
  isHomotopicalOn_tensor _ _ _ _ f g _ _ _ _ hf hg := (hf.tensor_right _).comp (hg.tensor_left _)
  isHomotopicalOn_internalHom _ _ W W' f g _ _ hW hW' hf hg := by
    have : SSet.KanComplex W := hW
    have : SSet.KanComplex W' := hW'
    exact (IsWeakEquivalence.pre_app hf W).comp (isWeakEquivalence_ihom_map _ hg)
  tensor_cofibrant _ _ := trivial
  weakEquivalence_unit_tensor {X} _ := by
    change IsWeakEquivalence (𝟙 _ ▷ X ≫ (λ_ X).hom)
    exact isWeakEquivalence_of_isIso _
  internalHom_fibrant {X Y} _ hY := by
    have : SSet.KanComplex Y := hY
    exact inferInstanceAs (SSet.KanComplex ((ihom X).obj Y))
  weakEquivalence_unit_internalHom {X} _ := by
    change IsWeakEquivalence ((unitNatIso.app X).hom ≫ (pre (𝟙 _)).app X)
    rw [pre_id]
    exact isWeakEquivalence_of_isIso _

/-- Simplicial sets as a module over themselves: the action is the product, and the cotensor and the
mapping spaces are the function complexes. -/
noncomputable def simplicialClosedModule : ClosedModule SSet.{u} SSet.{u} where
  cotensor := internalHom
  enrichedHom := internalHom
  twoVariableAdjunction :=
    { adj₁ := internalHomAdjunction₂
      adj₂ := .mk'
        (fun X => (ihom.adjunction X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X))
        (by
          intro X₁ Y₁ f X₂ X₃ (g : X₂ ⊗ Y₁ ⟶ X₃)
          change curry ((β_ X₁ X₂).hom ≫ X₂ ◁ f ≫ g) =
            curry ((β_ Y₁ X₂).hom ≫ g) ≫ (pre f).app X₃
          rw [curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]) }

/-- Simplicial sets are enriched over themselves as a homotopical category. -/
noncomputable instance simplicialEnrichedHomotopicalCategory :
    EnrichedHomotopicalCategory SSet.{u} SSet.{u} where
  closedModule := simplicialClosedModule
  leftDeformation := ClosedSymmetricMonoidalHomotopicalCategory.leftDeformation
  cofibrantObjects := ⊤
  isCofibrantObjects _ := trivial
  rightDeformation := kanReplacement
  fibrantObjects := SSet.KanComplex
  isFibrantObjects := ClosedSymmetricMonoidalHomotopicalCategory.isFibrantObjects
  isHomotopicalOn_action := ClosedSymmetricMonoidalHomotopicalCategory.isHomotopicalOn_tensor
  isHomotopicalOn_cotensor := ClosedSymmetricMonoidalHomotopicalCategory.isHomotopicalOn_internalHom
  isHomotopicalOn_enrichedHom :=
    ClosedSymmetricMonoidalHomotopicalCategory.isHomotopicalOn_internalHom
  action_cofibrant _ _ := trivial
  weakEquivalence_unit_action _ :=
    ClosedSymmetricMonoidalHomotopicalCategory.weakEquivalence_unit_tensor trivial
  cotensor_fibrant := ClosedSymmetricMonoidalHomotopicalCategory.internalHom_fibrant
  weakEquivalence_unit_cotensor {X} _ := by
    change IsWeakEquivalence ((pre (𝟙 _)).app X)
    rw [pre_id]
    exact isWeakEquivalence_of_isIso _

end ComplementaryLemmas
