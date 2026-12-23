import Canon.CategoryTheory.Localization.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Isomorphisms as weak equivalences

Every category is homotopical with its isomorphisms as weak equivalences, and a closed symmetric
monoidal one is then a closed symmetric monoidal homotopical category with all objects cofibrant
and fibrant. The structures are not instances; a file that needs them makes them local ones.

## Main results

* `AdditionalLemmas.isoHomotopicalCategory`, `AdditionalLemmas.isoClosedSymmetricMonoidalHomotopicalCategory`:
  the structures.
* `AdditionalLemmas.nonempty_closedModule_sets`: sets are tensored and cotensored over themselves.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace AdditionalLemmas

variable (V : Type*) [Category* V]

/-- A category with its isomorphisms as weak equivalences. -/
abbrev isoHomotopicalCategory : HomotopicalCategory V where
  weakEquivalences := .isomorphisms V
  isMultiplicative := inferInstance
  twoOutOfSix := ⟨fun f g h (hfg : IsIso (f ≫ g)) (hgh : IsIso (g ≫ h)) => by
    have : IsSplitEpi g := ⟨⟨⟨inv (f ≫ g) ≫ f, by simp⟩⟩⟩
    have : IsSplitMono g := ⟨⟨⟨h ≫ inv (g ≫ h), by simp [← Category.assoc]⟩⟩⟩
    have hg : IsIso g := isIso_of_mono_of_isSplitEpi g
    have hf : IsIso f := IsIso.of_isIso_comp_right f g
    have hh : IsIso h := IsIso.of_isIso_comp_left g h
    exact ⟨hf, hg, hh, inferInstanceAs (IsIso (f ≫ g ≫ h))⟩⟩

attribute [local instance] isoHomotopicalCategory

/-- The identity is a localization at the isomorphisms. -/
theorem isLocalization_id : (𝟭 V).IsLocalization (weakEquivalences V) :=
  inferInstanceAs ((𝟭 V).IsLocalization (.isomorphisms V))

/-- A closed symmetric monoidal category with its isomorphisms as weak equivalences. -/
abbrev isoClosedSymmetricMonoidalHomotopicalCategory [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] : ClosedSymmetricMonoidalHomotopicalCategory V where
  leftDeformation := ⟨𝟭 V, 𝟙 _, fun X => inferInstanceAs (IsIso (𝟙 X))⟩
  cofibrantObjects := ⊤
  isCofibrantObjects _ := trivial
  rightDeformation := ⟨𝟭 V, 𝟙 _, fun X => inferInstanceAs (IsIso (𝟙 X))⟩
  fibrantObjects := ⊤
  isFibrantObjects _ := trivial
  isHomotopicalOn_tensor _ _ _ _ f g _ _ _ _ (_ : IsIso f) (_ : IsIso g) :=
    inferInstanceAs (IsIso (f ▷ _ ≫ _ ◁ g))
  isHomotopicalOn_internalHom _ _ _ _ f g _ _ _ _ (hf : IsIso f.unop) (_ : IsIso g) := by
    have : IsIso f := (isIso_unop_iff f).1 hf
    exact inferInstanceAs (IsIso ((internalHom.map f).app _ ≫ (internalHom.obj _).map g))
  tensor_cofibrant _ _ := trivial
  weakEquivalence_unit_tensor _ := inferInstanceAs (IsIso (𝟙 (𝟙_ V) ▷ _ ≫ (λ_ _).hom))
  internalHom_fibrant _ _ := trivial
  weakEquivalence_unit_internalHom {X} _ := by
    change IsIso ((unitNatIso.app X).hom ≫ (pre (𝟙 (𝟙_ V))).app X)
    rw [pre_id]
    infer_instance

/-- Sets form a closed module over themselves, with products as tensors and sets of maps as
cotensors and as hom-objects. -/
theorem nonempty_closedModule_sets : Nonempty (ClosedModule Type Type) :=
  ⟨{  cotensor := internalHom
      enrichedHom := internalHom
      twoVariableAdjunction.adj₁ := internalHomAdjunction₂
      twoVariableAdjunction.adj₂ := ParametrizedAdjunction.mk'
        (fun X => (ihom.adjunction X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X))
        fun {X Y} f A B g => by
          have hX := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction X)
            (BraidedCategory.tensorLeftIsoTensorRight X) (((curriedTensor _).flip.map f).app A ≫ g)
          have hY := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction Y)
            (BraidedCategory.tensorLeftIsoTensorRight Y) g
          refine hX.trans (Eq.trans ?_ (congrArg (· ≫ (pre f).app B) hY).symm)
          rw [homEquiv_apply_eq, homEquiv_apply_eq, curry_pre_app]
          congr 1 }⟩

end AdditionalLemmas
