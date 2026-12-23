import Canon.AlgebraicTopology.ModelCategory.Enriched
import Canon.CategoryTheory.ModelCategory.FibrantObjects
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalClosed
open Opposite HomotopicalAlgebra

namespace CategoryTheory.EnrichedModelCategorySanity

/-- In a braided closed monoidal category, the tensor product and two copies of the
internal hom form a two-variable adjunction `(⊗, [-,-], [-,-])`. -/
noncomputable def closedTwoVariableAdjunction
    (E : Type u) [Category.{v₁} E]
    [MonoidalCategory E] [BraidedCategory E] [MonoidalClosed E] :
    TwoVariableAdjunction (curriedTensor E)
      internalHom internalHom where
  adj₁ := internalHomAdjunction₂
  adj₂ := ParametrizedAdjunction.mk'
    (fun P => (ihom.adjunction P).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight P))
    (by
      intro P Q p L R h
      have hP := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction P)
        (BraidedCategory.tensorLeftIsoTensorRight P) (((curriedTensor E).flip.map p).app L ≫ h)
      have hQ := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction Q)
        (BraidedCategory.tensorLeftIsoTensorRight Q) h
      -- Both transposes become curryings, which are compared before currying.
      refine hP.trans (Eq.trans ?_ (congrArg (· ≫ (pre p).app R) hQ).symm)
      rw [homEquiv_apply_eq]
      rw [homEquiv_apply_eq, curry_pre_app]
      congr 1
      simp only [Functor.flip_obj_obj, Functor.flip_map_app, curriedTensor_obj_obj,
        curriedTensor_obj_map, BraidedCategory.tensorLeftIsoTensorRight_hom_app,
        BraidedCategory.braiding_naturality_left_assoc])

/-- The closed module structure of a braided closed monoidal category over itself; the
internal hom serves both as the cotensor and as the enriched hom. -/
noncomputable def selfClosedModule
    (E : Type u) [Category.{v₁} E]
    [MonoidalCategory E] [BraidedCategory E] [MonoidalClosed E] :
    ClosedModule E E where
  cotensor := internalHom
  enrichedHom := internalHom
  twoVariableAdjunction :=
    closedTwoVariableAdjunction E

/-- Take the weak equivalences of `Type u` to be the isomorphisms. -/
abbrev isoWeakEquivalences :
    CategoryWithWeakEquivalences (Type u) :=
  ⟨MorphismProperty.isomorphisms _⟩

/-- Take all maps of `Type u` to be cofibrations. -/
abbrev topCofibrations :
    CategoryWithCofibrations (Type u) :=
  ⟨⊤⟩

/-- Take all maps of `Type u` to be fibrations. -/
abbrev topFibrations :
    CategoryWithFibrations (Type u) :=
  ⟨⊤⟩

section Trivial

attribute [local instance]
  isoWeakEquivalences topCofibrations topFibrations

/-- A map is a weak equivalence of the trivial structure exactly when it is an
isomorphism. -/
theorem weakEquivalence_iff_isIso' {X Y : Type u} (f : X ⟶ Y) : WeakEquivalence f ↔ IsIso f := by
  constructor
  · intro hf
    exact hf.mem
  · intro hf
    exact ⟨hf⟩

/-- `Type u` with its trivial model structure. -/
abbrev trivialModelCategory :
    ModelCategory (Type u) where
  categoryWithFibrations := topFibrations.{u}
  categoryWithCofibrations := topCofibrations.{u}
  categoryWithWeakEquivalences := isoWeakEquivalences.{u}
  cm2 := by
    change (MorphismProperty.isomorphisms (Type u)).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := .isomorphisms
  cm3b := ⟨fun _ _ => trivial⟩
  cm3c := ⟨fun _ _ => trivial⟩
  cm4a j q _ _ _ := by
    haveI : IsIso j := (weakEquivalence_iff_isIso' j).mp inferInstance
    infer_instance
  cm4b j q _ _ _ := by
    haveI : IsIso q := (weakEquivalence_iff_isIso' q).mp inferInstance
    infer_instance
  cm5a := ⟨fun g => ⟨{
    Z := _
    i := 𝟙 _
    p := g
    hi := ⟨trivial,
      (inferInstance : IsIso (𝟙 _))⟩
    hp := trivial }⟩⟩
  cm5b := ⟨fun g => ⟨{
    Z := _
    i := g
    p := 𝟙 _
    hi := trivial
    hp := ⟨trivial,
      (inferInstance : IsIso (𝟙 _))⟩ }⟩⟩

end Trivial

section PushoutProduct

variable {P₁ P₂ P₃ : Type*}
  [Category P₁] [Category P₂] [Category P₃]
  (G : P₁ ⥤ P₂ ⥤ P₃)

/-- If the map in the first variable is invertible, then so is the Leibniz pushout
map. -/
theorem isIso_leibniz_left {A B : P₁} (a : A ⟶ B) [IsIso a]
    {R S : P₂} (r : R ⟶ S)
    [HasPushout ((G.map a).app R) ((G.obj A).map r)] :
    IsIso (Functor.PushoutObjObj.ofHasPushout G a r).ι := by
  let sq := Functor.PushoutObjObj.ofHasPushout G a r
  haveI : IsIso sq.inr := sq.isPushout.isIso_inr_of_isIso
  exact IsIso.of_isIso_fac_left sq.inr_ι

/-- If the map in the second variable is invertible, then so is the Leibniz pushout
map. -/
theorem isIso_leibniz_right {A B : P₁} (a : A ⟶ B)
    {R S : P₂} (r : R ⟶ S) [IsIso r]
    [HasPushout ((G.map a).app R) ((G.obj A).map r)] :
    IsIso (Functor.PushoutObjObj.ofHasPushout G a r).ι := by
  let sq := Functor.PushoutObjObj.ofHasPushout G a r
  haveI : IsIso sq.inl := sq.isPushout.isIso_inl_of_isIso
  exact IsIso.of_isIso_fac_left sq.inl_ι

variable {U : Type u₁} [Category.{v₁} U] [MonoidalCategory U]
  {N : Type u₂} [Category.{v₂} N]
  [MonoidalLeftAction U N] [HasPushouts N]

/-- Degenerate case: when `a` is an isomorphism of `U`, for instance an identity, the pushout
product `r □ a` is an isomorphism whatever `r` is.
Catalogue: ht-con-pushout-product. -/
theorem isIso_pushoutProduct_of_isIso_left
    {A B : U} (a : A ⟶ B) [IsIso a] {R S : N} (r : R ⟶ S) :
    IsIso (((MonoidalLeftAction.pushoutProduct U N).obj (Arrow.mk a)).obj (Arrow.mk r)).hom := by
  have key := isIso_leibniz_left (curriedAction U N) a r
  exact key

/-- Degenerate case: when `r` is an isomorphism of `N`, the pushout product `r □ a` is an
isomorphism whatever `a` is.
Catalogue: ht-con-pushout-product. -/
theorem isIso_pushoutProduct_of_isIso_right
    {A B : U} (a : A ⟶ B) {R S : N} (r : R ⟶ S) [IsIso r] :
    IsIso (((MonoidalLeftAction.pushoutProduct U N).obj (Arrow.mk a)).obj (Arrow.mk r)).hom := by
  have key := isIso_leibniz_right (curriedAction U N) a r
  exact key

/-- Agreement: the pushout product for the action of a monoidal category on itself coincides with
the pushout product `f □ g` that Mathlib builds from the tensor product.
Catalogue: ht-con-pushout-product. -/
theorem pushoutProduct_self (E : Type u)
    [Category.{v₁} E] [MonoidalCategory E] [HasPushouts E] :
    MonoidalLeftAction.pushoutProduct E E =
      MonoidalCategory.Arrow.pushoutProduct :=
  rfl

/-- The map `∅ ⟶ *` of `Type u`, including the empty boundary into the point. -/
def boundary : (PEmpty.{u + 1} : Type u) ⟶ PUnit.{u + 1} := TypeCat.ofHom fun e => e.elim

/-- Let `Type u` act on itself by the product. The pushout product of `∅ ⟶ *` with itself
is the map `∅ × * ⊔_{∅ × ∅} * × ∅ = ∅ ⟶ * × *`, so its source has no elements.
Catalogue: ht-con-pushout-product. -/
theorem isEmpty_pushoutProduct_boundary : IsEmpty
    (((MonoidalLeftAction.pushoutProduct (Type u) (Type u)).obj (Arrow.mk boundary)).obj
      (Arrow.mk boundary)).left := by
  -- Each summand projects onto its empty factor, so the pushout maps to the empty type.
  let collapse :
      (Functor.PushoutObjObj.ofHasPushout
        (curriedAction (Type u) (Type u)) boundary boundary).pt ⟶
          PEmpty.{u + 1} :=
    pushout.desc
      (CartesianMonoidalCategory.snd _ _)
      (CartesianMonoidalCategory.fst _ _)
      (by
        ext z
        have e : PEmpty.{u + 1} := (CartesianMonoidalCategory.fst _ _ :
          (PEmpty.{u + 1} : Type u) ⊗ PEmpty.{u + 1} ⟶ PEmpty.{u + 1}) z
        exact e.elim)
  refine ⟨fun w => ?_⟩
  exact (collapse w).elim

end PushoutProduct

section PullbackPower

variable {U : Type u₁} [Category.{v₁} U] [MonoidalCategory U]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction U N]
  [HasPullbacks N] (Q : ClosedModule U N)

/-- Degenerate case: when `a` is an isomorphism of `U`, for instance an identity, the pullback
power `⋔[a, r]` is an isomorphism whatever `r` is.
Catalogue: ht-con-pullback-power-cotensor-corner-map. -/
theorem isIso_pullbackPower_of_isIso_left
    {A B : U} (a : A ⟶ B) [IsIso a] {R S : N} (r : R ⟶ S) :
    IsIso ((Q.pullbackPower.obj (op (Arrow.mk a))).obj (Arrow.mk r)).hom := by
  let sq := Functor.PullbackObjObj.ofHasPullback Q.cotensor a r
  haveI : IsIso sq.fst := sq.isPullback.isIso_fst_of_isIso
  have key : IsIso sq.π := IsIso.of_isIso_fac_right sq.π_fst
  exact key

/-- Degenerate case: when `r` is an isomorphism of `N`, the pullback power `⋔[a, r]` is an
isomorphism whatever `a` is.
Catalogue: ht-con-pullback-power-cotensor-corner-map. -/
theorem isIso_pullbackPower_of_isIso_right
    {A B : U} (a : A ⟶ B) {R S : N} (r : R ⟶ S) [IsIso r] :
    IsIso ((Q.pullbackPower.obj (op (Arrow.mk a))).obj (Arrow.mk r)).hom := by
  let sq := Functor.PullbackObjObj.ofHasPullback Q.cotensor a r
  haveI : IsIso sq.snd := sq.isPullback.isIso_snd_of_isIso
  have key : IsIso sq.π := IsIso.of_isIso_fac_right sq.π_snd
  exact key

/-- Agreement: regard a braided closed monoidal category as a closed module over itself. Its
pullback power coincides with the pullback-hom `f ⋔ g` that Mathlib builds from the internal hom.
Catalogue: ht-con-pullback-power-cotensor-corner-map. -/
theorem pullbackPower_self (E : Type u) [Category.{v₁} E]
    [MonoidalCategory E] [BraidedCategory E] [MonoidalClosed E]
    [HasPullbacks E] :
    (selfClosedModule E).pullbackPower =
      MonoidalCategory.Arrow.pullbackHom :=
  rfl

end PullbackPower

section EnrichedModelCategory

section Trivial

attribute [local instance]
  isoWeakEquivalences topCofibrations topFibrations
  trivialModelCategory

/-- The tensor product of `Type u` satisfies the pushout-product axiom for the trivial
structure. -/
theorem isLeftQuillenBifunctor_trivial : IsLeftQuillenBifunctor
    (curriedAction (Type u) (Type u)) := by
  intro A₁ B₁ A₂ B₂ g₁ g₂ _ _
  refine ⟨⟨trivial⟩, fun hg => (weakEquivalence_iff_isIso' _).mpr ?_⟩
  obtain hg₁ | hg₂ := hg
  · haveI : IsIso g₁ := (weakEquivalence_iff_isIso' g₁).mp hg₁
    exact isIso_leibniz_left _ g₁ g₂
  · haveI : IsIso g₂ := (weakEquivalence_iff_isIso' g₂).mp hg₂
    exact isIso_leibniz_right _ g₁ g₂

/-- Instance: the trivial model structure makes `Type u` a `V`-model category over itself, a case
of the fact that closed monoidal model categories are self-enriched (Riehl, Example 11.4.8).
Catalogue: ht-def-v-model-category. -/
theorem enrichedModelCategory_trivial :
    MonoidalEnrichedModelCategory (Type u) (Type u) where
  monoidalModelCategory := ⟨isLeftQuillenBifunctor_trivial.{u}⟩
  weakEquivalence_unit_tensor r _ hr A _ := by
    haveI : IsIso r := (weakEquivalence_iff_isIso' r).mp hr
    refine (weakEquivalence_iff_isIso' _).mpr ?_
    infer_instance
  weakEquivalence_tensor_unit r _ hr A _ := by
    haveI : IsIso r := (weakEquivalence_iff_isIso' r).mp hr
    refine (weakEquivalence_iff_isIso' _).mpr ?_
    infer_instance
  nonempty_closedModule := Nonempty.intro (selfClosedModule (Type u))
  hasLimits := inferInstance
  hasColimits := inferInstance
  isLeftQuillenBifunctor_action := isLeftQuillenBifunctor_trivial.{u}
  weakEquivalence_unit_action r _ hr A _ := by
    haveI : IsIso r := (weakEquivalence_iff_isIso' r).mp hr
    refine (weakEquivalence_iff_isIso' _).mpr ?_
    infer_instance

/-- The cylinder on the point of `Type u` whose structure maps are all the identity
`𝟙_ ⟶ 𝟙_`. -/
def unitCylinder :
    Cylinder (𝟙_ (Type u)) where
  I := 𝟙_ (Type u)
  i₀ := 𝟙 _
  i₁ := 𝟙 _
  π := 𝟙 _
  weakEquivalence_π :=
    (weakEquivalence_iff_isIso' _).mpr inferInstance

/-- Instance of the addendum: with `Type u` trivially a model category and a closed module over
itself, the trivial cylinder on the unit is classical.
Catalogue: ht-def-classical-homotopy. -/
theorem unitCylinder_isClassical :
    unitCylinder.{u}.IsClassical (selfClosedModule (Type u)) where
  isGood := ⟨⟨trivial⟩⟩
  weakEquivalence_action A _ := by
    refine (weakEquivalence_iff_isIso' _).mpr ?_
    dsimp [unitCylinder]
    infer_instance
  weakEquivalence_cotensor B _ := by
    refine (weakEquivalence_iff_isIso' _).mpr ?_
    dsimp [unitCylinder]
    infer_instance

end Trivial

variable {V : Type u₁} [Category.{v₁} V]
  [MonoidalCategory V] [ModelCategory V]
  {M : Type u₂} [Category.{v₂} M] [ModelCategory M]
  [MonoidalLeftAction V M]

/-- Characterisation: let `a` be an acyclic cofibration of `V` and `r` a cofibration of a
`V`-model category `M`. Then their pushout product is an acyclic cofibration.
Catalogue: ht-def-v-model-category. -/
theorem trivialCofibration_pushoutProduct
    [MonoidalEnrichedModelCategory V M]
    {A B : V} (a : A ⟶ B) [Cofibration a] [WeakEquivalence a]
    {R S : M} (r : R ⟶ S) [Cofibration r] :
    Cofibration
        (((MonoidalLeftAction.pushoutProduct V M).obj (Arrow.mk a)).obj (Arrow.mk r)).hom ∧
      WeakEquivalence
        (((MonoidalLeftAction.pushoutProduct V M).obj (Arrow.mk a)).obj (Arrow.mk r)).hom := by
  have quillen :=
    MonoidalEnrichedModelCategory.isLeftQuillenBifunctor_action (V := V) (M := M)
  obtain ⟨hc, hw⟩ := quillen a r inferInstance inferInstance
  refine ⟨hc, hw ?_⟩
  exact Or.inl inferInstance

/-- Characterisation (Lemma 16.4.5, (ii) ⇒ (iii)): let `M` be a `V`-model category and `Q` any
closed `V`-module structure on it. If `a` is a cofibration of `V` and `r` a fibration of `M`, then
the pullback power `⋔[a, r]` is a fibration, and it is acyclic as soon as one of `a`, `r` is.
Original citation: May, Ponto, More Concise Algebraic Topology, Lemma 16.4.5.
See more: Guillou–May, Enriched model categories and presheaf categories, arXiv:1110.3567, §4, after
Definition 4.19: (4.20)⇔(4.21)⇔(4.22).
Catalogue: ht-def-v-model-category. -/
theorem fibration_pullbackPower
    [MonoidalEnrichedModelCategory V M]
    (Q : ClosedModule V M) {A B : V} (a : A ⟶ B) [Cofibration a]
    {R S : M} (r : R ⟶ S) [Fibration r] :
    haveI hlim := MonoidalEnrichedModelCategory.hasLimits V (M := M)
    Fibration
        ((Q.pullbackPower.obj (op (Arrow.mk a))).obj (Arrow.mk r)).hom ∧
      (WeakEquivalence a ∨ WeakEquivalence r →
        WeakEquivalence
          ((Q.pullbackPower.obj (op (Arrow.mk a))).obj (Arrow.mk r)).hom) := by
  have hlim := MonoidalEnrichedModelCategory.hasLimits V (M := M)
  have hcolim := MonoidalEnrichedModelCategory.hasColimits V (M := M)
  -- A cofibration lifts against the pullback power once any of the three maps is acyclic.
  have lifts {X Y : M} (g : X ⟶ Y) (hg : Cofibration g)
      (acyclic : WeakEquivalence r ∨ (WeakEquivalence a ∨ WeakEquivalence g)) :
      HasLiftingProperty g
        ((Q.pullbackPower.obj (op (Arrow.mk a))).obj (Arrow.mk r)).hom := by
    have corner :
        Cofibration
            (((MonoidalLeftAction.pushoutProduct V M).obj (Arrow.mk a)).obj (Arrow.mk g)).hom ∧
          (WeakEquivalence a ∨ WeakEquivalence g →
            WeakEquivalence
              (((MonoidalLeftAction.pushoutProduct V M).obj (Arrow.mk a)).obj
                (Arrow.mk g)).hom) :=
      MonoidalEnrichedModelCategory.isLeftQuillenBifunctor_action (V := V) (M := M) a g
        inferInstance hg
    have transpose :
        HasLiftingProperty
            (((MonoidalLeftAction.pushoutProduct V M).obj (Arrow.mk a)).obj (Arrow.mk g)).hom r ↔
          HasLiftingProperty g
            ((Q.pullbackPower.obj (op (Arrow.mk a))).obj (Arrow.mk r)).hom :=
      Q.twoVariableAdjunction.adj₁.hasLiftingProperty_iff (Functor.PushoutObjObj.ofHasPushout _ a g)
        (Functor.PullbackObjObj.ofHasPullback _ a r)
    have cof := corner.1
    refine transpose.mp ?_
    rcases acyclic with hr | hag
    · infer_instance
    · have we := corner.2 hag
      infer_instance
  refine ⟨⟨?_⟩, fun har => ?_⟩
  · rw [← trivialCofibrations_rlp]
    intro X Y g hg
    rw [mem_trivialCofibrations_iff] at hg
    exact lifts g hg.1 (Or.inr (Or.inr hg.2))
  · have triv : trivialFibrations M
        ((Q.pullbackPower.obj (op (Arrow.mk a))).obj (Arrow.mk r)).hom := by
      rw [← cofibrations_rlp]
      intro X Y g hg
      exact lifts g ⟨hg⟩ (har.elim (fun ha => Or.inr (Or.inl ha)) (fun hr => Or.inl hr))
    exact ((mem_trivialFibrations_iff _).mp triv).2

/-- Characterisation: if the cylinder is classical and `A` is cofibrant, then including `A` at the
first end, `A ≅ 𝟙_ V ⊙ A ⟶ Cyl(I) ⊙ A`, is a weak equivalence.
Catalogue: ht-def-classical-homotopy. -/
theorem weakEquivalence_i₀_action
    (Q : ClosedModule V M) (J : Cylinder (𝟙_ V)) [J.IsClassical Q]
    (A : M) [IsCofibrant A] :
    WeakEquivalence
      ((λₗ A).inv ≫ J.i₀ ⊵ₗ A) := by
  have collapse := Cylinder.IsClassical.weakEquivalence_action (P := J) (C := Q) A
  have retr : ((λₗ A).inv ≫ J.i₀ ⊵ₗ A) ≫ (J.π ⊵ₗ A ≫ (λₗ A).hom) = 𝟙 A := by
    calc
      ((λₗ A).inv ≫ J.i₀ ⊵ₗ A) ≫ (J.π ⊵ₗ A ≫ (λₗ A).hom) =
          (λₗ A).inv ≫ (J.i₀ ≫ J.π) ⊵ₗ A ≫ (λₗ A).hom := by
        rw [Category.assoc, comp_actionHomLeft_assoc]
      _ = 𝟙 A := by
        rw [J.i₀_π]
        simp only [Category.id_comp, id_actionHomLeft, Iso.inv_hom_id]
  exact weakEquivalence_of_postcomp_of_fac retr

/-- In a `V`-model category the initial object of `V` takes every `X` to the initial object, since
`- ⊙ X` has a right adjoint, the hom object.
Catalogue: ht-def-v-model-category. -/
theorem nonempty_initial_action_iso {V : Type 1} [Category.{0} V] [MonoidalCategory V]
    [ModelCategory V] {M : Type} [Category.{0} M] [ModelCategory M] [MonoidalLeftAction V M]
    [MonoidalEnrichedModelCategory V M] (X : M) : Nonempty ((⊥_ V) ⊙ₗ X ≅ ⊥_ M) := by
  obtain ⟨C⟩ := MonoidalEnrichedModelCategory.nonempty_closedModule (V := V) (M := M)
  have := (C.twoVariableAdjunction.adj₂.adj X).isLeftAdjoint
  exact ⟨(initialIsInitial.isInitialObj ((curriedAction V M).flip.obj X)).uniqueUpToIso
    initialIsInitial⟩

section CartesianClosed

variable
  {V : Type u₁} [Category.{v₁} V] [CartesianMonoidalCategory V]
  [MonoidalClosed V] [ModelCategory V]
  [IsCartesianClosedModelCategory V]
  [HasLimits V] [HasColimits V]
  {M : Type u₂} [Category.{v₂} M]
  [ModelCategory M] [MonoidalLeftAction V M]
  [HasLimits M] [HasColimits M]

/-- Agreement: for a cartesian closed model category `V` and `M`, both complete and cocomplete, a
`V`-model category in the sense of Riehl–Verity C.3.11 (Canon's `EnrichedModelCategory`) is one in
the sense of May–Ponto 16.4.7. The closed module is built from the two parametrized adjunctions,
and the pushout-product and unit fields are specialised to the chosen pushouts.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.3.11.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.11.
Catalogue: ht-def-v-model-category. -/
theorem monoidalEnrichedModelCategory_of_enrichedModelCategory
    (E : EnrichedModelCategory V M) : MonoidalEnrichedModelCategory V M where
  isCosmos :=
    let : BraidedCategory V := .ofCartesianMonoidalCategory
    ⟨inferInstance, inferInstance, ⟨inferInstance, inferInstance⟩⟩
  monoidalModelCategory := ⟨fun _ _ _ _ g₁ g₂ hg₁ hg₂ =>
    ⟨IsCartesianClosedModelCategory.cofibration_ι _ hg₁ hg₂,
      IsCartesianClosedModelCategory.weakEquivalence_ι _ hg₁ hg₂⟩⟩
  weakEquivalence_unit_tensor q _ hq A _ :=
    IsCartesianClosedModelCategory.weakEquivalence_unit q inferInstance hq inferInstance
  weakEquivalence_tensor_unit {T} q _ hq A _ := by
    have unitLeft := IsCartesianClosedModelCategory.weakEquivalence_unit (X := A) q
      inferInstance hq inferInstance
    -- The symmetry of the product turns this condition into the other unit condition.
    let swap : A ⊗ T ≅ T ⊗ A := {
      hom := CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd A T) (CartesianMonoidalCategory.fst A T)
      inv := CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.snd T A) (CartesianMonoidalCategory.fst T A) }
    haveI swapIso : IsIso swap.hom := Iso.isIso_hom swap
    have exchange : A ◁ q ≫ (ρ_ A).hom = swap.hom ≫ (q ▷ A ≫ (λ_ A).hom) := by
      simp only [swap,
        CartesianMonoidalCategory.leftUnitor_hom, CartesianMonoidalCategory.rightUnitor_hom,
        CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_snd]
    rw [exchange]
    infer_instance
  nonempty_closedModule := Nonempty.intro {
    cotensor := E.cotensor
    enrichedHom := E.hom
    twoVariableAdjunction := {
      adj₁ := E.cotensorAdj
      adj₂ := E.homAdj } }
  hasLimits := inferInstance
  hasColimits := inferInstance
  isLeftQuillenBifunctor_action _ _ _ _ g₁ g₂ hg₁ hg₂ :=
    ⟨E.cofibration_ι _ hg₁ hg₂, E.weakEquivalence_ι _ hg₁ hg₂⟩
  weakEquivalence_unit_action q _ hq A _ :=
    E.weakEquivalence_unit q inferInstance hq inferInstance

end CartesianClosed

section Coproduct

attribute [local instance] monoidalOfHasFiniteCoproducts

/-- Non-example: the coproduct, as a tensor product, has no internal hom, although the
pushout-product axiom holds for it in every model category. With this tensor product `V` is the
base of a `V`-model category only if all its objects are initial, so never for sets.
Catalogue: ht-def-v-model-category. -/
theorem nonempty_iso_initial_of_coproduct {V : Type 1} [Category.{0} V] [ModelCategory V]
    {M : Type} [Category.{0} M] [ModelCategory M] [MonoidalLeftAction V M]
    [MonoidalEnrichedModelCategory V M] (X : V) : Nonempty (X ≅ ⊥_ V) := by
  obtain ⟨_, _, _⟩ := MonoidalEnrichedModelCategory.isCosmos (V := V) M
  exact ⟨(ρ_ X).symm ≪≫ (initialIsInitial.isInitialObj (tensorLeft X)).uniqueUpToIso
    initialIsInitial⟩

end Coproduct

end EnrichedModelCategory

section ClassicalHomotopy

variable
  {V : Type u₁} [Category.{v₁} V]
  [MonoidalCategory V] [CategoryWithWeakEquivalences V]
  {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction V M]
  (J : Cylinder (𝟙_ V))

/-- Characterisation: classical homotopy is reflexive; the constant homotopy at `r` is the
composite `Cyl(I) ⊙ A ⟶ 𝟙_ V ⊙ A ≅ A ⟶ B`.
Catalogue: ht-def-classical-homotopy. -/
theorem nonempty_classicalHomotopy_refl
    {A B : M} (r : A ⟶ B) :
    Nonempty (ClassicalHomotopy J r r) := by
  refine Nonempty.intro {
    h := J.π ⊵ₗ A ≫ (λₗ A).hom ≫ r
    h₀ := ?_
    h₁ := ?_ }
  · rw [← comp_actionHomLeft_assoc, J.i₀_π, id_actionHomLeft, Category.id_comp]
  · rw [← comp_actionHomLeft_assoc, J.i₁_π, id_actionHomLeft, Category.id_comp]

/-- Characterisation: swapping the two ends of the cylinder turns a classical homotopy from `r`
to `s` into one from `s` to `r`.
Catalogue: ht-def-classical-homotopy. -/
theorem nonempty_classicalHomotopy_symm
    {A B : M} {r s : A ⟶ B}
    (K : ClassicalHomotopy J r s) : Nonempty (ClassicalHomotopy J.symm s r) :=
  ⟨{ h := K.h, h₀ := K.h₁, h₁ := K.h₀ }⟩

/-- The class of all maps of `TopCat`, taken as weak equivalences; the notion of classical
homotopy is insensitive to this choice. -/
abbrev topCatWeakEquivalences :
    CategoryWithWeakEquivalences TopCat.{0} :=
  ⟨⊤⟩

attribute [local instance]
  topCatWeakEquivalences

/-- The cylinder on the point of `TopCat` given by the unit interval, whose ends are the
points `0` and `1`. -/
noncomputable def intervalCylinder :
    Cylinder (𝟙_ TopCat.{0}) where
  I := TopCat.I
  i₀ := TopCat.const 0
  i₁ := TopCat.const 1
  π :=
    CartesianMonoidalCategory.toUnit _
  i₀_π :=
    CartesianMonoidalCategory.toUnit_unique _ _
  i₁_π :=
    CartesianMonoidalCategory.toUnit_unique _ _
  weakEquivalence_π := ⟨trivial⟩

/-- For the unit interval as cylinder on the point of `TopCat`, classical homotopies from
`r` to `s` exist exactly when there is a homotopy `I × A ⟶ B` from `r` to `s` in the usual sense.
Catalogue: ht-def-classical-homotopy. -/
theorem nonempty_classicalHomotopy_iff
    {A B : TopCat.{0}} (r s : A ⟶ B) : Nonempty (ClassicalHomotopy intervalCylinder r s) ↔
      Nonempty (ContinuousMap.Homotopy r.hom s.hom) := by
  constructor
  · rintro ⟨L⟩
    refine Nonempty.intro {
      toFun := fun z => L.h ((ULift.up z.1, z.2) : ↑(TopCat.I ⊗ A))
      continuous_toFun :=
        L.h.hom.continuous.comp ((continuous_uliftUp.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }
    · exact ConcreteCategory.congr_hom L.h₀ ((PUnit.unit, x) : ↑(𝟙_ TopCat.{0} ⊗ A))
    · exact ConcreteCategory.congr_hom L.h₁ ((PUnit.unit, x) : ↑(𝟙_ TopCat.{0} ⊗ A))
  · rintro ⟨F⟩
    refine Nonempty.intro {
      h := TopCat.ofHom
        ⟨fun w : ↑(TopCat.I ⊗ A) => F (w.1.down, w.2),
          F.continuous.comp ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd)⟩
      h₀ := ?_
      h₁ := ?_ }
    · ext w
      exact F.apply_zero w.2
    · ext w
      exact F.apply_one w.2

end ClassicalHomotopy

end EnrichedModelCategorySanity

namespace EnrichedModelCategorySanity.Inhabitants

noncomputable section

/-- Injections of `Type` lift on the left against surjections. -/
theorem types_hasLiftingProperty
    {A B R S : Type} (a : A ⟶ B) (r : R ⟶ S)
    (ha : Function.Injective a) (hr : Function.Surjective r) :
    HasLiftingProperty a r := by
  classical
  -- On the image of `a` the lift is given by the top map, elsewhere by a section of `r`.
  refine ⟨fun {top bot} sq => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun y =>
      if h : (∃ x, a x = y) then top h.choose else Function.surjInv hr (bot y)) ?_ ?_⟩⟩⟩
  · ext x
    have hex : ∃ c, a c = a x := ⟨x, rfl⟩
    simp [ha hex.choose_spec]
  · ext y
    by_cases hy : ∃ x, a x = y
    · obtain ⟨x, rfl⟩ := hy
      have hex : ∃ c, a c = a x := ⟨x, rfl⟩
      simpa [ha hex.choose_spec] using ConcreteCategory.congr_hom sq.w x
    · simp [dif_neg hy, Function.surjInv_eq]

/-- A map whose target is empty lifts on the left against any map. -/
theorem types_hasLiftingProperty_of_isEmpty
    {A B R S : Type} (a : A ⟶ B) (r : R ⟶ S)
    [IsEmpty B] :
    HasLiftingProperty a r := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun y => isEmptyElim y) ?_ ?_⟩⟩⟩
  · ext x
    exact isEmptyElim (a x)
  · ext y
    exact isEmptyElim y

/-- The weak equivalences of the (−1)-truncated model structure on `Type`: a map
`A ⟶ B` is one when `A` and `B` are both nonempty or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun A B _ => Nonempty A ↔ Nonempty B⟩

/-- The fibrations of the (−1)-truncated model structure: maps that are surjective or have
empty source. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun A _ r => IsEmpty A ∨ Function.Surjective r⟩

/-- The cofibrations of the (−1)-truncated model structure: the injective maps. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type :=
  ⟨MorphismProperty.monomorphisms _⟩

attribute [local instance]
  truncWeakEquivalences truncFibrations truncCofibrations

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff
    {A B : Type} (r : A ⟶ B) :
    weakEquivalences Type r ↔ (Nonempty A ↔ Nonempty B) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff
    {A B : Type} (r : A ⟶ B) :
    fibrations Type r ↔ IsEmpty A ∨ Function.Surjective r :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff
    {A B : Type} (r : A ⟶ B) :
    cofibrations Type r ↔ Function.Injective r :=
  mono_iff_injective r

/-- Trivial fibrations of the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration
    {A B : Type} (r : A ⟶ B)
    (hr : trivialFibrations Type r) :
    Function.Surjective r := by
  obtain ⟨hempty | hsurj, hw⟩ := hr
  · intro y
    obtain ⟨x⟩ := ((trunc_weakEquivalences_iff r).mp hw).mpr ⟨y⟩
    exact (hempty.false x).elim
  · exact hsurj

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ h₁ h₂ := Iff.trans h₁ h₂
  of_postcomp _ _ h₂ h₁₂ := Iff.trans h₁₂ (Iff.symm h₂)
  of_precomp _ _ h₁ h₁₂ := Iff.trans (Iff.symm h₁) h₁₂

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ρ hw =>
    ⟨fun ⟨x⟩ => ⟨ρ.r.right ((hw.1 ⟨ρ.i.left x⟩).some)⟩,
      fun ⟨y⟩ => ⟨ρ.r.left ((hw.2 ⟨ρ.i.right y⟩).some)⟩⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ρ hfib => by
    rcases hfib with hempty | hsurj
    · exact Or.inl ⟨fun x => hempty.false (ρ.i.left x)⟩
    · refine Or.inr fun y => ?_
      obtain ⟨z, hz⟩ := hsurj (ρ.i.right y)
      refine ⟨ρ.r.left z, ?_⟩
      have hsq := ConcreteCategory.congr_hom ρ.r.w z
      have hid := ConcreteCategory.congr_hom ρ.retract_right y
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at hsq hid
      rw [hsq, hz, hid]
      rfl⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a
    {A B R S : Type} (a : A ⟶ B) (r : R ⟶ S)
    [Cofibration a] [WeakEquivalence a] [Fibration r] :
    HasLiftingProperty a r := by
  rcases (trunc_fibrations_iff r).mp (mem_fibrations r) with hempty | hsurj
  · have hw := (trunc_weakEquivalences_iff a).mp (mem_weakEquivalences a)
    refine ⟨fun {top bot} sq => ?_⟩
    -- If `B` had a point, so would `A`, and the top map would send it into the empty type `R`.
    haveI : IsEmpty B := ⟨fun y => hempty.false (top (hw.2 ⟨y⟩).some)⟩
    have lp := types_hasLiftingProperty_of_isEmpty a r
    exact lp.sq_hasLift sq
  · have hinj := (trunc_cofibrations_iff a).mp (mem_cofibrations a)
    exact types_hasLiftingProperty a r hinj hsurj

/-- CM4b for the (−1)-truncated structure, namely that every cofibration has the left
lifting property against every trivial fibration. -/
theorem trunc_cm4b
    {A B R S : Type} (a : A ⟶ B) (r : R ⟶ S)
    [Cofibration a] [Fibration r] [WeakEquivalence r] :
    HasLiftingProperty a r :=
  types_hasLiftingProperty a r
    ((trunc_cofibrations_iff a).mp (mem_cofibrations a))
    (trunc_surjective_of_trivialFibration r
      ⟨mem_fibrations r, mem_weakEquivalences r⟩)

/-- CM5a for the (−1)-truncated structure. A map `A ⟶ B` factors through `A ⊕ (A × B)`,
first by a trivial cofibration and then by a fibration. -/
instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization
      (fibrations Type) :=
  ⟨fun {A B} r => Nonempty.intro {
    Z := A ⊕ (A × B)
    i := TypeCat.ofHom Sum.inl
    p := TypeCat.ofHom (Sum.elim (fun x => r x) (fun t => t.2))
    fac := by
      ext x
      rfl
    hi := ⟨(trunc_cofibrations_iff _).mpr Sum.inl_injective,
      ⟨fun ⟨x⟩ => ⟨Sum.inl x⟩,
        fun ⟨z⟩ => ⟨Sum.elim (fun x => x) (fun t => t.1) z⟩⟩⟩
    hp := by
      rcases isEmpty_or_nonempty A with hA | ⟨⟨x⟩⟩
      · exact Or.inl ⟨fun z => z.elim (fun x => hA.false x) (fun t => hA.false t.1)⟩
      · exact Or.inr fun y => ⟨Sum.inr (x, y), rfl⟩ }⟩

/-- CM5b for the (−1)-truncated structure. A map `A ⟶ B` factors through `A ⊕ B`, first by
a cofibration and then by a trivial fibration. -/
instance trunc_cm5b :
    (cofibrations Type).HasFactorization
      (trivialFibrations Type) :=
  ⟨fun {A B} r => Nonempty.intro {
    Z := A ⊕ B
    i := TypeCat.ofHom Sum.inl
    p := TypeCat.ofHom (Sum.elim (fun x => r x) (fun y => y))
    fac := by
      ext x
      rfl
    hi := (trunc_cofibrations_iff _).mpr Sum.inl_injective
    hp := ⟨Or.inr fun y => ⟨Sum.inr y, rfl⟩,
      ⟨fun ⟨z⟩ => ⟨Sum.elim (fun x => r x) (fun y => y) z⟩,
        fun ⟨y⟩ => ⟨Sum.inr y⟩⟩⟩ }⟩

/-- `Type` with its (−1)-truncated model structure. The cofibrations are the injections,
a map `A ⟶ B` is a weak equivalence when `Nonempty A ↔ Nonempty B`, and the fibrations are the
surjections together with all maps whose source is empty. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The pushout-product of injections, in terms of elements. Let `T` be covered by
`B₁ × A₂` and `A₁ × B₂`, agreeing on `A₁ × A₂`; if `f₁` and `f₂` are injective, then so is the
induced map from `T` to `B₁ × B₂`. -/
theorem pushoutProduct_injective_aux
    {A₁ B₁ A₂ B₂ T : Type}
    {f₁ : A₁ → B₁} {f₂ : A₂ → B₂}
    {inl : B₁ × A₂ → T} {inr : A₁ × B₂ → T}
    {m : T → B₁ × B₂}
    (ml : ∀ z, m (inl z) = (z.1, f₂ z.2))
    (mr : ∀ z, m (inr z) = (f₁ z.1, z.2))
    (glue : ∀ z : A₁ × A₂, inl (f₁ z.1, z.2) = inr (z.1, f₂ z.2))
    (cover : ∀ t, (∃ z, inl z = t) ∨ ∃ z, inr z = t)
    (inj₁ : Function.Injective f₁)
    (inj₂ : Function.Injective f₂) :
    Function.Injective m := by
  intro s t hst
  rcases cover s with ⟨⟨b, a⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
  · rcases cover t with ⟨⟨b', a'⟩, rfl⟩ | ⟨⟨a', b'⟩, rfl⟩
    · have e : (b, f₂ a) = (b', f₂ a') :=
        (ml (b, a)).symm.trans (hst.trans (ml (b', a')))
      obtain ⟨rfl, ha⟩ := Prod.mk.inj e
      rw [inj₂ ha]
    · have e : (b, f₂ a) = (f₁ a', b') :=
        (ml (b, a)).symm.trans (hst.trans (mr (a', b')))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact glue (a', a)
  · rcases cover t with ⟨⟨b', a'⟩, rfl⟩ | ⟨⟨a', b'⟩, rfl⟩
    · have e : (f₁ a, b) = (b', f₂ a') :=
        (mr (a, b)).symm.trans (hst.trans (ml (b', a')))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact (glue (a, a')).symm
    · have e : (f₁ a, b) = (f₁ a', b') :=
        (mr (a, b)).symm.trans (hst.trans (mr (a', b')))
      obtain ⟨ha, rfl⟩ := Prod.mk.inj e
      rw [inj₁ ha]

/-- For the cartesian product on `Type`, two injections have an injective
pushout-product. -/
theorem curriedTensor_injective_ι
    {A₁ B₁ A₂ B₂ : Type}
    {a₁ : A₁ ⟶ B₁} {a₂ : A₂ ⟶ B₂}
    (po : (curriedTensor Type).PushoutObjObj a₁ a₂)
    (inj₁ : Function.Injective a₁)
    (inj₂ : Function.Injective a₂) :
    Function.Injective po.ι :=
  pushoutProduct_injective_aux
    (f₁ := a₁) (f₂ := a₂)
    (inl := po.inl) (inr := po.inr)
    (fun t => ConcreteCategory.congr_hom po.inl_ι t)
    (fun t => ConcreteCategory.congr_hom po.inr_ι t)
    (fun t => ConcreteCategory.congr_hom po.isPushout.w t)
    (Types.eq_or_eq_of_isPushout po.isPushout)
    inj₁ inj₂

/-- The pushout-product condition for `×` on `Type` with the (−1)-truncated model
structure. Injections have an injective pushout-product; when one of them is moreover a weak
equivalence, a point of the target yields a point of the pushout. -/
theorem trunc_pushoutProduct :
    HomotopicalAlgebra.IsLeftQuillenBifunctor
      (curriedTensor Type) := by
  intro A₁ B₁ A₂ B₂ a₁ a₂ c₁ c₂
  let po :=
    Functor.PushoutObjObj.ofHasPushout
      (curriedTensor Type) a₁ a₂
  refine ⟨?_, fun hw => ?_⟩
  · have hinj := curriedTensor_injective_ι po
      ((trunc_cofibrations_iff a₁).mp (mem_cofibrations a₁))
      ((trunc_cofibrations_iff a₂).mp (mem_cofibrations a₂))
    exact (cofibration_iff _).mpr ((trunc_cofibrations_iff _).mpr hinj)
  · refine (weakEquivalence_iff _).mpr
      ((trunc_weakEquivalences_iff _).mpr ⟨fun ⟨t⟩ => ⟨po.ι t⟩, ?_⟩)
    rintro ⟨y⟩
    obtain ⟨b₁, b₂⟩ : B₁ × B₂ := y
    rcases hw with hw | hw
    · obtain ⟨x⟩ := ((trunc_weakEquivalences_iff a₁).mp hw.mem).mpr ⟨b₁⟩
      exact ⟨po.inr ((x, b₂) : A₁ × B₂)⟩
    · obtain ⟨x⟩ := ((trunc_weakEquivalences_iff a₂).mp hw.mem).mpr ⟨b₂⟩
      exact ⟨po.inl ((b₁, x) : B₁ × A₂)⟩

/-- If `s : S ⟶ 𝟙_ Type` is a weak equivalence of the (−1)-truncated structure, then `S`
has an element. -/
theorem trunc_nonempty_of_weakEquivalence
    {S : Type} (s : S ⟶ 𝟙_ Type)
    [WeakEquivalence s] :
    Nonempty S :=
  ((trunc_weakEquivalences_iff s).mp (mem_weakEquivalences s)).mpr ⟨PUnit.unit⟩

/-- When `S` has an element, `S × A ⟶ A` is a weak equivalence of the (−1)-truncated
structure. -/
theorem trunc_weakEquivalence_snd
    {S A : Type} [Nonempty S]
    (r : S ⊗ A ⟶ A) :
    WeakEquivalence r := by
  refine (weakEquivalence_iff r).mpr ((trunc_weakEquivalences_iff r).mpr ⟨?_, ?_⟩)
  · rintro ⟨t⟩
    exact ⟨r t⟩
  · rintro ⟨x⟩
    exact ⟨((Classical.arbitrary S, x) : S × A)⟩

/-- When `S` has an element, `A × S ⟶ A` is a weak equivalence of the (−1)-truncated
structure. -/
theorem trunc_weakEquivalence_fst
    {S A : Type} [Nonempty S]
    (r : A ⊗ S ⟶ A) :
    WeakEquivalence r := by
  refine (weakEquivalence_iff r).mpr ((trunc_weakEquivalences_iff r).mpr ⟨?_, ?_⟩)
  · rintro ⟨t⟩
    exact ⟨r t⟩
  · rintro ⟨x⟩
    exact ⟨((x, Classical.arbitrary S) : A × S)⟩

/-- `Bool` as a cylinder on the point of `Type`; its ends are the two points `false` and
`true`. -/
def boolCylinder :
    Cylinder (𝟙_ Type) where
  I := Bool
  i₀ := TypeCat.ofHom (fun _ => false)
  i₁ := TypeCat.ofHom (fun _ => true)
  π := TypeCat.ofHom (fun _ => PUnit.unit)
  weakEquivalence_π := by
    refine (weakEquivalence_iff _).mpr ((trunc_weakEquivalences_iff _).mpr ?_)
    exact iff_of_true ⟨true⟩ ⟨PUnit.unit⟩

/-- The inclusion of the ends `𝟙_ ⨿ 𝟙_ ⟶ Bool` of the two-point cylinder is monic; in fact
it is bijective. -/
theorem boolCylinder_mono_i :
    Mono boolCylinder.i := by
  let ends :
      (𝟙_ Type ⊕ 𝟙_ Type) ⟶ boolCylinder.I :=
    TypeCat.ofHom (Sum.elim (fun _ => false) fun _ => true)
  have hends : Mono ends := by
    refine (mono_iff_injective ends).mpr ?_
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) (⟨⟨⟩⟩ | ⟨⟨⟩⟩) hst
    · rfl
    · exact Bool.noConfusion hst
    · exact Bool.noConfusion hst
    · rfl
  have hfac : boolCylinder.i = (Types.binaryCoproductIso _ _).hom ≫ ends := by
    refine coprod.hom_ext ?_ ?_
    · rw [Precylinder.inl_i, ← Category.assoc,
        Types.binaryCoproductIso_inl_comp_hom]
      rfl
    · rw [Precylinder.inr_i, ← Category.assoc,
        Types.binaryCoproductIso_inr_comp_hom]
      rfl
  rw [hfac]
  infer_instance

/-- `TopCat` with the homotopy equivalences as its weak equivalences, as in Strøm's model
structure. -/
abbrev homotopyEquivalences :
    CategoryWithWeakEquivalences TopCat.{0} :=
  ⟨fun A B r =>
    ∃ k : ContinuousMap.HomotopyEquiv A B, ⇑k.toFun = ⇑r.hom⟩

attribute [local instance]
  homotopyEquivalences

/-- `TopCat.I`, the unit interval, is a contractible space. -/
theorem contractibleSpace_I :
    ContractibleSpace TopCat.I.{0} := by
  haveI : ContractibleSpace unitInterval := by
    refine Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ?_
    exact ⟨0, unitInterval.zero_mem⟩
  exact TopCat.I.homeomorph.contractibleSpace

/-- The cylinder on the point of `TopCat` given by the unit interval and its endpoints `0`
and `1`; the projection to the point is a homotopy equivalence. -/
def unitIntervalCylinder :
    Cylinder (𝟙_ TopCat.{0}) where
  I := TopCat.I
  i₀ := TopCat.const 0
  i₁ := TopCat.const 1
  π :=
    CartesianMonoidalCategory.toUnit _
  i₀_π :=
    CartesianMonoidalCategory.toUnit_unique _ _
  i₁_π :=
    CartesianMonoidalCategory.toUnit_unique _ _
  weakEquivalence_π := by
    haveI hint := contractibleSpace_I
    haveI hunit : ContractibleSpace (𝟙_ TopCat.{0}) :=
      inferInstanceAs (ContractibleSpace PUnit)
    rcases ContractibleSpace.hequiv
      TopCat.I.{0} (𝟙_ TopCat.{0}) with ⟨k⟩
    exact ⟨⟨k, funext fun _ => rfl⟩⟩

/-- `ℝ` with its usual topology, seen in `TopCat`. -/
abbrev realLine :
    TopCat.{0} :=
  TopCat.of ℝ

/-- Example: a closed monoidal model category in which the unit axioms hold is enriched over itself
(Riehl, *Categorical homotopy theory*, Example 11.4.8). Here this is seen for `Type` acting on
itself by the cartesian product, with the (−1)-truncated model structure: its cofibrations are the
injections, and its weak equivalences are the maps `A ⟶ B` with `Nonempty A ↔ Nonempty B`,
which include maps that are not isomorphisms.
Catalogue: ht-def-v-model-category. -/
theorem truncEnrichedModelCategory_prepWitness :
    MonoidalEnrichedModelCategory Type Type where
  monoidalModelCategory :=
    ⟨trunc_pushoutProduct⟩
  weakEquivalence_unit_tensor s _ _ A _ := by
    haveI := trunc_nonempty_of_weakEquivalence s
    exact trunc_weakEquivalence_snd _
  weakEquivalence_tensor_unit s _ _ A _ := by
    haveI := trunc_nonempty_of_weakEquivalence s
    exact trunc_weakEquivalence_fst _
  nonempty_closedModule := Nonempty.intro (selfClosedModule Type)
  hasLimits := inferInstance
  hasColimits := inferInstance
  isLeftQuillenBifunctor_action :=
    trunc_pushoutProduct
  weakEquivalence_unit_action s _ _ A _ := by
    haveI := trunc_nonempty_of_weakEquivalence s
    exact trunc_weakEquivalence_snd _

/-- Example: consider `Type` as a closed module over itself, with the (−1)-truncated model
structure. The cylinder `Bool` on the point, whose ends `false` and `true` differ, is then classical
in the sense of May–Ponto, Addendum 16.4.10.
Catalogue: ht-def-classical-homotopy. -/
theorem boolCylinder_isClassical_prepWitness :
    boolCylinder.IsClassical
      (selfClosedModule Type) where
  isGood := ⟨(cofibration_iff _).mpr boolCylinder_mono_i⟩
  weakEquivalence_action A _ := by
    haveI : Nonempty boolCylinder.I := ⟨false⟩
    exact trunc_weakEquivalence_snd _
  weakEquivalence_cotensor B _ := by
    let restr :=
      ((selfClosedModule Type).cotensor.map boolCylinder.π.op).app B
    refine (weakEquivalence_iff _).mpr ((trunc_weakEquivalences_iff _).mpr ⟨?_, ?_⟩)
    · rintro ⟨k⟩
      exact ⟨restr k⟩
    · rintro ⟨k⟩
      exact ⟨show 𝟙_ Type ⟶ B from
        TypeCat.ofHom fun _ => (show Bool ⟶ B from k) false⟩

/-- The inhabitant: a classical homotopy between two different maps, the identity of `ℝ` and the
constant map `0`. It is the contraction `(t, x) ↦ (1 - t) x`, taken for the unit interval in
`TopCat` with the homotopy equivalences as weak equivalences.
Catalogue: ht-def-classical-homotopy. -/
def realContraction_prepWitness :
    ClassicalHomotopy (M := TopCat.{0})
      unitIntervalCylinder
      (𝟙 realLine) (TopCat.const 0) where
  h := TopCat.ofHom
    ⟨fun w : ↑(TopCat.I ⊗ realLine) => (1 - (w.1.down : ℝ)) * w.2,
      (continuous_const.sub
        (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst))).mul
        continuous_snd⟩
  h₀ := by
    ext w
    change (1 - ((0 : unitInterval) : ℝ)) * w.2 = w.2
    simp
  h₁ := by
    ext w
    change (1 - ((1 : unitInterval) : ℝ)) * w.2 = 0
    simp

end

end EnrichedModelCategorySanity.Inhabitants

end CategoryTheory
