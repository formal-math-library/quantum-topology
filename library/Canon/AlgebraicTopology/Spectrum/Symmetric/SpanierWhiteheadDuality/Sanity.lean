import Canon.AlgebraicTopology.Spectrum.Symmetric.SpanierWhiteheadDuality
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

universe w v v' u u'

open CategoryTheory MonoidalCategory Opposite Limits

namespace SymmetricSpectrum

section General

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D]
  [MonoidalClosed D]

/-- `− ∧^L S` is isomorphic to the identity functor. -/
noncomputable def tensorRightUnitIso : 𝟭 D ≅ tensorRight (𝟙_ D) :=
  NatIso.ofComponents (fun Y => (ρ_ Y).symm) (by intros; simp)

omit [SymmetricCategory D] in
/-- The dual of the sphere is the sphere: `DS = F(S, S) ≅ S`.
Catalogue: ht-def-spanier-whitehead-dual-of-a-spectrum. -/
theorem spanierWhiteheadDual_unit_iso : Nonempty (spanierWhiteheadDual (𝟙_ D) ≅ 𝟙_ D) :=
  ⟨(MonoidalClosed.unitNatIso.app (𝟙_ D)).symm⟩

open scoped ZeroObject in
/-- The dual of the zero spectrum is zero: `D0 = F(0, S)` is a zero object (computed through the
duality functor `F(−, S)`).
Catalogue: ht-def-spanier-whitehead-dual-of-a-spectrum. -/
theorem isZero_spanierWhiteheadDualFunctor_obj_zero [HasZeroObject D] :
    IsZero ((spanierWhiteheadDualFunctor D).obj (op 0)) := by
  show IsZero ((ihom (0 : D)).obj (𝟙_ D))
  have uniq : ∀ (A : D) (f g : A ⟶ (ihom (0 : D)).obj (𝟙_ D)), f = g := fun A f g =>
    (((ihom.adjunction (0 : D)).homEquiv A (𝟙_ D)).symm.trans
      ((derivedFunctionSpectrumAdjunction A).homEquiv 0 (𝟙_ D))).injective
        ((isZero_zero D).eq_of_src _ _)
  refine IsZero.of_iso (isZero_zero D)
    { hom := (isZero_zero D).from_ _, inv := (isZero_zero D).to_ _,
      hom_inv_id := uniq _ _ _, inv_hom_id := (isZero_zero D).eq_of_src _ _ }

/-- The evaluation `ε_{S,S} : DS ∧^L S → S` of the sphere is an isomorphism.
Catalogue: ht-con-evaluation-morphism-and-the-comparison-map-y-l-dx-f-x-y. -/
theorem isIso_dualEvaluation_unit : IsIso (dualEvaluation (𝟙_ D)) := by
  have : (tensorRight (𝟙_ D)).IsEquivalence := Functor.isEquivalence_of_iso tensorRightUnitIso
  exact (derivedFunctionSpectrumAdjunction (𝟙_ D)).isIso_counit_app_of_iso (ρ_ (𝟙_ D)).symm

/-- The sphere spectrum is strongly dualizable: `Y ∧^L DS → F(S, Y)` is an isomorphism for every
`Y`.
Catalogue: ht-def-strongly-dualizable-object. -/
theorem stronglyDualizable_unit : StronglyDualizable (𝟙_ D) := by
  intro Y
  have : (tensorRight (𝟙_ D)).IsEquivalence := Functor.isEquivalence_of_iso tensorRightUnitIso
  have := isIso_dualEvaluation_unit (D := D)
  have : IsIso ((derivedFunctionSpectrumAdjunction (𝟙_ D)).counit.app Y) :=
    (derivedFunctionSpectrumAdjunction (𝟙_ D)).isIso_counit_app_of_iso (ρ_ Y).symm
  have key : ((derivedFunctionSpectrumAdjunction (𝟙_ D)).homEquiv _ _).symm
      (dualComparison (𝟙_ D) Y) = (α_ Y (spanierWhiteheadDual (𝟙_ D)) (𝟙_ D)).hom ≫
        Y ◁ dualEvaluation (𝟙_ D) ≫ (ρ_ Y).hom :=
    ((derivedFunctionSpectrumAdjunction (𝟙_ D)).eq_homEquiv_apply _ _).1 rfl
  rw [Adjunction.homEquiv_counit] at key
  have hm : IsIso ((α_ Y (spanierWhiteheadDual (𝟙_ D)) (𝟙_ D)).hom ≫
      Y ◁ dualEvaluation (𝟙_ D) ≫ (ρ_ Y).hom) := inferInstance
  rw [← key] at hm
  have : IsIso ((tensorRight (𝟙_ D)).map (dualComparison (𝟙_ D) Y)) :=
    IsIso.of_isIso_comp_right _ ((derivedFunctionSpectrumAdjunction (𝟙_ D)).counit.app Y)
  exact isIso_of_fully_faithful (tensorRight (𝟙_ D)) _

/-- Spanier–Whitehead duality is defined on the sphere, a finite spectrum, and sends it to
`DS ≅ S`.
Catalogue: ht-def-spanier-whitehead-duality. -/
theorem spanierWhiteheadDuality_obj_unit :
    Nonempty ((spanierWhiteheadDuality D).obj (op ⟨𝟙_ D, stronglyDualizable_unit⟩) ≅ 𝟙_ D) :=
  ⟨(MonoidalClosed.unitNatIso.app (𝟙_ D)).symm⟩

/-- Spanier–Whitehead duality is contravariant, acting on a map `f : X → Y` of finite spectra by
precomposition `F(f, S) : DY → DX`.
Catalogue: ht-def-spanier-whitehead-duality. -/
theorem spanierWhiteheadDuality_map
    {X Y : ObjectProperty.FullSubcategory (StronglyDualizable (D := D))} (f : X ⟶ Y) :
    (spanierWhiteheadDuality D).map f.op = (MonoidalClosed.pre f.hom).app (𝟙_ D) :=
  rfl

end General

section Types

/-- In types, the comparison `Y × DX → (X → Y)` is `(y, φ) ↦ const y`.
Catalogue: ht-con-evaluation-morphism-and-the-comparison-map-y-l-dx-f-x-y. -/
theorem dualComparison_types_apply (X Y : Type u) (y : Y) (φ : spanierWhiteheadDual X) :
    dualComparison X Y ((y, φ) : Y ⊗ spanierWhiteheadDual X) = ↾fun _ => y :=
  rfl

/-- In types the dual `DX = (X → PUnit)` of any type is a point; in particular `D(Bool)` is a
subsingleton.
Catalogue: ht-def-spanier-whitehead-dual-of-a-spectrum. -/
theorem subsingleton_spanierWhiteheadDual_bool :
    Subsingleton (spanierWhiteheadDual (Bool : Type)) :=
  ⟨fun f g => ConcreteCategory.hom_ext f g fun _ => rfl⟩

/-- In types, `Bool` is not strongly dualizable: `Bool × D(Bool) → (Bool → Bool)` misses `not`.
Catalogue: ht-def-strongly-dualizable-object. -/
theorem not_stronglyDualizable_bool : ¬ StronglyDualizable (Bool : Type) := by
  intro h
  obtain ⟨⟨y, φ⟩, hp⟩ := ((isIso_iff_bijective _).1 (h Bool)).2 (↾not : Bool ⟶ Bool)
  rw [dualComparison_types_apply] at hp
  have h1 := ConcreteCategory.congr_hom hp (true : Bool)
  have h2 := ConcreteCategory.congr_hom hp (false : Bool)
  change y = false at h1
  change y = true at h2
  exact Bool.noConfusion (h1.symm.trans h2)

/-- In types, the empty type is not strongly dualizable: `Bool × D(∅) → (∅ → Bool)` is not
injective.
Catalogue: ht-def-strongly-dualizable-object. -/
theorem not_stronglyDualizable_empty : ¬ StronglyDualizable (PEmpty : Type) := by
  intro h
  let φ : spanierWhiteheadDual (PEmpty : Type) := ↾fun x => x.elim
  have e : dualComparison PEmpty Bool ((true, φ) : Bool ⊗ spanierWhiteheadDual PEmpty) =
      dualComparison PEmpty Bool ((false, φ) : Bool ⊗ spanierWhiteheadDual PEmpty) := by
    exact ConcreteCategory.hom_ext _ _ fun x => x.elim
  have := congrArg Prod.fst (((isIso_iff_bijective _).1 (h Bool)).1 e)
  exact Bool.noConfusion this

/-- In types, the one-point type (the unit `S`) is finite.
Catalogue: ht-def-finite-spectrum. -/
theorem isFinite_punit : IsFinite (PUnit.{1} : Type) :=
  ⟨↾fun _ => (PUnit.unit, ↾fun _ => PUnit.unit), by ext⟩

/-- In types, `Bool` is not finite: the zigzag `X → X ∧ DX ∧ X → X` is constant at the first
component of `η`, never the identity of `Bool`.
Catalogue: ht-def-finite-spectrum. -/
theorem not_isFinite_bool : ¬ IsFinite (Bool : Type) := by
  rintro ⟨η, hη⟩
  have h1 : ((η PUnit.unit : Bool × spanierWhiteheadDual Bool).1, PUnit.unit) =
      (true, PUnit.unit) := ConcreteCategory.congr_hom hη (⟨PUnit.unit, true⟩ : 𝟙_ Type ⊗ Bool)
  have h2 : ((η PUnit.unit : Bool × spanierWhiteheadDual Bool).1, PUnit.unit) =
      (false, PUnit.unit) := ConcreteCategory.congr_hom hη (⟨PUnit.unit, false⟩ : 𝟙_ Type ⊗ Bool)
  exact Bool.noConfusion ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1)

end Types

end SymmetricSpectrum

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
  [Preadditive D] [MonoidalPreadditive D] {L : C ⥤ D} [L.IsLocalization S.stableEquivalence]

/-- For every strongly dualizable (finite) `X` the map (7.7) `E_k(DX) → E^{-k}(X)` is a bijection,
for every `E` and `k`.
Catalogue: ht-con-comparison-map-from-e-homology-of-the-dual-to-e-cohomology. -/
theorem bijective_dualHomologyToCohomology (P : SpherePairingData S L) (E X : D) (k : ℤ)
    [(S.trueHomotopyLift L k).Additive] (hX : StronglyDualizable X) :
    Function.Bijective (dualHomologyToCohomology P E X k) := by
  have : IsIso (dualComparison X E) := hX E
  have h1 : Function.Bijective ((S.trueHomotopyLift L k).map (dualComparison X E)) :=
    ConcreteCategory.bijective_of_isIso _
  have h4 : Function.Bijective (fun f : S.sphereObj L k ⊗ X ⟶ E =>
      eqToHom (congrArg (S.sphereObj L) (neg_neg k)) ▷ X ≫ f) :=
    ⟨fun f g h => (cancel_epi _).1 h, fun f =>
      ⟨inv (eqToHom (congrArg (S.sphereObj L) (neg_neg k)) ▷ X) ≫ f, by simp⟩⟩
  exact h4.comp
    (((derivedFunctionSpectrumAdjunction X).homEquiv (S.sphereObj L k) E).symm.bijective.comp
      ((P.evalEquiv k ((ihom X).obj E)).symm.bijective.comp h1))

/-- For `X = S` the map (7.7) `E_k(DS) → E^{-k}(S)` is a bijection, for every `E` and `k`.
Catalogue: ht-con-comparison-map-from-e-homology-of-the-dual-to-e-cohomology. -/
theorem bijective_dualHomologyToCohomology_unit (P : SpherePairingData S L) (E : D) (k : ℤ)
    [(S.trueHomotopyLift L k).Additive] :
    Function.Bijective (dualHomologyToCohomology P E (𝟙_ D) k) :=
  bijective_dualHomologyToCohomology P E _ k stronglyDualizable_unit

/-- The map (7.7) is additive: `E_k(DX) → E^{-k}(X)` is a homomorphism of abelian groups.
Catalogue: ht-con-comparison-map-from-e-homology-of-the-dual-to-e-cohomology. -/
theorem dualHomologyToCohomology_add (P : SpherePairingData S L) (E X : D) (k : ℤ)
    [(S.trueHomotopyLift L k).Additive]
    (a b : (S.generalizedHomology L E k).obj (spanierWhiteheadDual X)) :
    dualHomologyToCohomology P E X k (a + b) =
      dualHomologyToCohomology P E X k a + dualHomologyToCohomology P E X k b :=
  map_add _ a b

omit [Preadditive D] [MonoidalPreadditive D] in
/-- The comparison `Y ∧^L DX → F(X, Y)` is natural in `Y`. -/
theorem dualComparison_naturality (X : D) {Y Y' : D} (f : Y ⟶ Y') :
    f ▷ spanierWhiteheadDual X ≫ dualComparison X Y' = dualComparison X Y ≫ (ihom X).map f := by
  simp only [dualComparison]
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  congr 1
  change (f ▷ _) ▷ X ≫ _ = _
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    Category.assoc, Category.assoc]

/-- The map (7.7) is natural in `E`: for `f : E → E'`, `E_k(DX) → E'_k(DX)` (`π_k(f ∧ DX)`)
followed by (7.7) for `E'` is (7.7) for `E` followed by `f_* : E^{-k}(X) → E'^{-k}(X)`.
Catalogue: ht-con-comparison-map-from-e-homology-of-the-dual-to-e-cohomology. -/
theorem dualHomologyToCohomology_naturality (P : SpherePairingData S L) {E E' : D} (f : E ⟶ E')
    (X : D) (k : ℤ) [(S.trueHomotopyLift L k).Additive]
    (a : (S.trueHomotopyLift L k).obj (E ⊗ spanierWhiteheadDual X)) :
    dualHomologyToCohomology P E' X k ((S.trueHomotopyLift L k).map (f ▷ _) a) =
      (show S.sphereObj L (-(-k)) ⊗ X ⟶ E from dualHomologyToCohomology P E X k a) ≫ f := by
  have ev : ∀ {Y Z : D} (h : Y ⟶ Z) (y : (S.trueHomotopyLift L k).obj Y),
      (P.evalEquiv k Z).symm ((S.trueHomotopyLift L k).map h y) =
        (P.evalEquiv k Y).symm y ≫ h := fun {Y Z} h y => by
    apply (P.evalEquiv k Z).injective
    rw [Equiv.apply_symm_apply]
    change _ = (S.trueHomotopyLift L k).map (_ ≫ h) (S.shcFundamentalClass L k)
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
    exact congrArg _ ((P.evalEquiv k Y).apply_symm_apply y).symm
  change eqToHom (congrArg (S.sphereObj L) (neg_neg k)) ▷ X ≫
      ((derivedFunctionSpectrumAdjunction X).homEquiv _ _).symm
        ((P.evalEquiv k _).symm ((S.trueHomotopyLift L k).map (dualComparison X E')
          ((S.trueHomotopyLift L k).map (f ▷ _) a))) =
    (eqToHom (congrArg (S.sphereObj L) (neg_neg k)) ▷ X ≫
      ((derivedFunctionSpectrumAdjunction X).homEquiv _ _).symm
        ((P.evalEquiv k _).symm ((S.trueHomotopyLift L k).map (dualComparison X E) a))) ≫ f
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, dualComparison_naturality,
    Functor.map_comp, ConcreteCategory.comp_apply, ev,
    Adjunction.homEquiv_naturality_right_symm, Category.assoc]

end SymmetricSpectrum.HomotopySetting
