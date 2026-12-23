import Canon.CategoryTheory.ModelCategory.FibrantObjects
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Adjunction.ParametrizedLimits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Yoneda

universe v u

open CategoryTheory
open Limits MorphismProperty Opposite HomotopicalAlgebra

namespace CategoryTheory
namespace FibrantObjectsSanity

/-- Every category carries the weak factorization system whose left class is the
isomorphisms and whose right class is everything.
Catches: lifting or saturation conditions with the two classes interchanged.
Catalogue: ht-def-weak-factorization-system. -/
theorem isWeakFactorizationSystem_isomorphisms_top (E : Type u) [Category.{v} E] :
    IsWeakFactorizationSystem (isomorphisms E) ⊤ := by
  have hfac : HasFactorization (isomorphisms E) ⊤ :=
    ⟨fun {A _} q => ⟨⟨A, 𝟙 A, q, Category.id_comp q, (inferInstance : IsIso (𝟙 A)), trivial⟩⟩⟩
  have hretract : (⊤ : MorphismProperty E).IsStableUnderRetracts := ⟨fun _ _ => trivial⟩
  refine IsWeakFactorizationSystem.mk' _ _ (fun j q hj _ => ?_)
  have hiso : IsIso j := hj
  infer_instance

/-- Dually, everything on the left and the isomorphisms on the right also form a weak
factorization system.
Catalogue: ht-def-weak-factorization-system. -/
theorem isWeakFactorizationSystem_top_isomorphisms (E : Type u) [Category.{v} E] :
    IsWeakFactorizationSystem ⊤ (isomorphisms E) := by
  have hfac : HasFactorization ⊤ (isomorphisms E) :=
    ⟨fun {_ B} j => ⟨⟨B, j, 𝟙 B, Category.comp_id j, trivial, (inferInstance : IsIso (𝟙 B))⟩⟩⟩
  have hretract : (⊤ : MorphismProperty E).IsStableUnderRetracts := ⟨fun _ _ => trivial⟩
  refine IsWeakFactorizationSystem.mk' _ _ (fun j q _ hq => ?_)
  have hiso : IsIso q := hq
  infer_instance

/-- The identity functor, adjoint to itself, is an adjunction of weak factorization systems from
(isos, all) to (all, isos).
Catches: a definition in which the left adjoint has to respect the right classes, or the right
adjoint the left classes.
Catalogue: ht-def-adjunction-of-weak-factorization-systems. -/
theorem id_isWeakFactorizationSystemAdjunction (E : Type u) [Category.{v} E] :
    (Adjunction.id : 𝟭 E ⊣ 𝟭 E).IsWeakFactorizationSystemAdjunction
      (isomorphisms E) ⊤ ⊤ (isomorphisms E) := by
  refine ⟨isWeakFactorizationSystem_isomorphisms_top E,
    isWeakFactorizationSystem_top_isomorphisms E, ?_, ?_⟩
  · exact fun _ _ => trivial
  · exact fun _ _ => trivial

/-- Non-instance: on `Type`, the identity adjunction fails to go from (all, isos) to (isos, all).
Indeed `Bool → Unit` lies in the left class of the source, but it is not invertible.
Catches: omission of the requirement on left classes.
Catalogue: ht-def-adjunction-of-weak-factorization-systems. -/
theorem not_id_isWeakFactorizationSystemAdjunction : ¬
    (Adjunction.id : 𝟭 Type ⊣ 𝟭 Type).IsWeakFactorizationSystemAdjunction
      ⊤ (isomorphisms _) (isomorphisms _) ⊤ := by
  intro hadj
  have hiso : IsIso (TypeCat.ofHom (fun _ : Bool => ())) := hadj.map_left _ trivial
  have hbij := (isIso_iff_bijective _).1 hiso
  have hbool := hbij.1 (a₁ := true) (a₂ := false) (Subsingleton.elim _ _)
  exact Bool.noConfusion hbool

section RightExact

open Bicategory

variable {K : Type u} [Bicategory.{v, v} K]
  {x y z x' y' z' : K}
  {p : y ⟶ x} {q : z ⟶ x} {p' : y' ⟶ x'} {q' : z' ⟶ x'}
  {k : z ⟶ z'} {l : y ⟶ y'} {m : x ⟶ x'}

/-- `exactnessCell` is characterised by its universal property: a 2-cell `τ : r v ⇒ u r′` equals
it exactly when pasting `τ ▷ f′` with `u ◁ ρ′` yields the composite
`r v f′ ≅ r f w ⇒ g w ≅ u g′`.
Catches: an induced cell coming from another pasting, with `ρ`, `β` or `γ` whiskered wrongly.
Catalogue: ht-def-right-exact-transformation. -/
theorem exactnessCell_eq_iff (s : RightLift p q) {s' : RightLift p' q'} (hs' : s'.IsAbsKan)
    (φ : l ≫ p' ≅ p ≫ m) (ψ : q ≫ m ≅ k ≫ q') (θ : s.lift ≫ l ⟶ k ≫ s'.lift) :
    θ = RightLift.exactnessCell s hs' φ ψ ↔
      θ ▷ p' ≫ (α_ k s'.lift p').hom ≫ k ◁ s'.counit =
        (α_ _ _ _).hom ≫ s.lift ◁ φ.hom ≫ (α_ _ _ _).inv ≫ s.counit ▷ m ≫ ψ.hom := by
  refine ⟨fun hθ => ?_, fun hθ => ?_⟩
  · subst hθ
    exact (hs' k).fac _
  · apply (hs' k).hom_ext
    rw [RightLift.exactnessCell]
    rw [RightLift.IsKan.fac]
    exact hθ

/-- Degenerate case: when all three 1-cells are identities and the squares are filled by unitors,
`exactnessCell` reduces to the canonical cell `r 𝟙 ≅ r ≅ 𝟙 r`.
Catalogue: ht-def-right-exact-transformation. -/
theorem exactnessCell_id (s : RightLift p q) (hs : s.IsAbsKan) :
    RightLift.exactnessCell s hs (λ_ p ≪≫ (ρ_ p).symm) (ρ_ q ≪≫ (λ_ q).symm) =
      (ρ_ s.lift).hom ≫ (λ_ s.lift).inv := by
  symm
  rw [exactnessCell_eq_iff]
  dsimp
  rw [rightUnitor_naturality_assoc]
  rw [leftUnitor_inv_naturality]
  bicategory

/-- Degenerate case: on any absolute right lift, the trio `(𝟙, 𝟙, 𝟙)` with unitor squares is right
exact, whether or not the counit of the lift is invertible.
Catches: a definition of right exactness that asks for the counit `ρ` to be an isomorphism.
Catalogue: ht-def-right-exact-transformation. -/
theorem isRightExact_id (s : RightLift p q) (hs : s.IsAbsKan) :
    s.IsRightExact (u := 𝟙 z) (v := 𝟙 y) (w := 𝟙 x) hs
      (λ_ p ≪≫ (ρ_ p).symm) (ρ_ q ≪≫ (λ_ q).symm) := by
  unfold RightLift.IsRightExact
  rw [exactnessCell_id]
  exact inferInstance

end RightExact

/-- Degenerate case: the limit of a tower of isomorphisms is again an isomorphism.
Catalogue: ht-def-tower-and-transfinite-composite. -/
theorem isomorphisms_isStableUnderTowerLimits (E : Type u) [Category.{v} E] :
    (isomorphisms E).IsStableUnderTowerLimits := by
  change (isomorphisms E).op.IsStableUnderInfiniteComposition
  rw [op_isomorphisms]
  exact inferInstance

/-- Characterisation: a class of the form `T.rlp`, defined by right lifting, is always stable under
limits of towers.
Catches: confusing towers with `ℕ`-sequences and their colimits, for which this stability fails.
Catalogue: ht-def-tower-and-transfinite-composite. -/
theorem rlp_isStableUnderTowerLimits {E : Type u} [Category.{v} E] (W : MorphismProperty E) :
    W.rlp.IsStableUnderTowerLimits := by
  have hop : W.rlp.op = W.op.llp := by
    ext X Y k
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · intro _ _ q hq
      exact (hk q.unop hq).op
    · intro _ _ j hj
      exact (hk j.op hj).unop
  change W.rlp.op.IsStableUnderInfiniteComposition
  rw [hop]
  exact inferInstance

/-- Degenerate case: declaring all maps of `Type` to be both weak equivalences and fibrations gives
a category of fibrant objects.
Catalogue: ht-def-category-of-fibrant-objects-2. -/
theorem type_isCategoryOfFibrantObjects_top : letI := (⟨⊤⟩ : CategoryWithWeakEquivalences Type)
    letI := (⟨⊤⟩ : CategoryWithFibrations Type); IsCategoryOfFibrantObjects Type := by
  letI := (⟨⊤⟩ : CategoryWithWeakEquivalences Type)
  letI := (⟨⊤⟩ : CategoryWithFibrations Type)
  have hmul : (⊤ : MorphismProperty Type).IsMultiplicative := inferInstance
  have htwo : (⊤ : MorphismProperty Type).HasTwoOutOfThreeProperty := inferInstance
  have hbase : (⊤ : MorphismProperty Type).IsStableUnderBaseChange := ⟨fun _ _ ↦ trivial⟩
  have htower : (⊤ : MorphismProperty Type).IsStableUnderTowerLimits :=
    ⟨fun _ _ _ _ ↦ trivial⟩
  exact
    { weakEquivalences_isMultiplicative := hmul
      fibrations_isMultiplicative := hmul
      twoOutOfThree := htwo
      fibrations_products _ := ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩
      trivialFibrations_products _ := ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩⟩
      hasPullback _ _ _ := inferInstance
      fibrations_baseChange := hbase
      trivialFibrations_baseChange := ⟨fun _ _ ↦ ⟨trivial, trivial⟩⟩
      hasLimit_tower _ _ := inferInstance
      fibrations_towerLimits := htower
      trivialFibrations_towerLimits := ⟨fun _ _ _ _ ↦ ⟨trivial, trivial⟩⟩
      exists_pathObject := fun A =>
        ⟨{ P := A, p₀ := 𝟙 A, p₁ := 𝟙 A, ι := 𝟙 A, weakEquivalence_ι := ⟨trivial⟩ },
          ⟨⟨trivial⟩⟩⟩
      isFibrant := fun _ => ⟨trivial⟩ }

/-- Non-instance: if all maps of `Type` are weak equivalences but the fibrations are just the
isomorphisms, then `Bool` is not fibrant, so this is no category of fibrant objects.
Catches: dropping condition (vi), which says that all objects are fibrant.
Catalogue: ht-def-category-of-fibrant-objects-2. -/
theorem type_not_isCategoryOfFibrantObjects_isomorphisms : ¬
    letI := (⟨⊤⟩ : CategoryWithWeakEquivalences Type)
    letI := (⟨isomorphisms Type⟩ : CategoryWithFibrations Type)
    IsCategoryOfFibrantObjects Type := by
  letI := (⟨⊤⟩ : CategoryWithWeakEquivalences Type)
  letI := (⟨isomorphisms Type⟩ : CategoryWithFibrations Type)
  intro hfib
  have hiso : IsIso (terminal.from Bool) := (fibration_iff _).1 (hfib.isFibrant Bool)
  have hsub : ∀ s t : ⊤_ Type, s = t := by
    intro s t
    have hst := terminal.hom_ext (TypeCat.ofHom (fun _ : PUnit => s))
      (TypeCat.ofHom (fun _ : PUnit => t))
    simpa using congrArg (fun φ => φ PUnit.unit) hst
  have hbij := (isIso_iff_bijective _).1 hiso
  have hbool := hbij.1 (a₁ := true) (a₂ := false) (hsub _ _)
  exact Bool.noConfusion hbool

/-- Degenerate case: `Type` is right proper when its weak equivalences are the isomorphisms and all
of its maps are fibrations.
Catches: a version of right properness whose conclusion is about the pulled back fibration rather
than the pulled back weak equivalence.
Catalogue: ht-def-right-properness. -/
theorem type_isRightProper_isomorphisms : letI := (⟨⊤⟩ : CategoryWithFibrations Type)
    letI := (⟨isomorphisms Type⟩ : CategoryWithWeakEquivalences Type)
    IsRightProper Type := by
  letI := (⟨⊤⟩ : CategoryWithFibrations Type)
  letI := (⟨isomorphisms Type⟩ : CategoryWithWeakEquivalences Type)
  refine ⟨fun sq _ hwe => ?_⟩
  exact IsStableUnderBaseChange.of_isPullback (P := isomorphisms Type) sq.flip hwe

/-- Characterisation: right properness is automatic for a category of fibrant objects whose
fibrations are all the maps.
Catalogue: ht-def-right-properness. -/
theorem isRightProper_of_fibrations_eq_top {E : Type u} [Category.{v} E]
    [CategoryWithWeakEquivalences E] [CategoryWithFibrations E] [HasProducts.{v} E]
    [hE : IsCategoryOfFibrantObjects E] (htop : fibrations E = ⊤) : IsRightProper E := by
  have hbase := hE.trivialFibrations_baseChange
  refine ⟨fun sq _ hwe => ?_⟩
  exact (IsStableUnderBaseChange.of_isPullback (P := trivialFibrations E) sq.flip
    ⟨by rw [htop]; trivial, hwe⟩).2

/-- Condition (i) for arbitrary small index types: given `J : Type v` (for instance `ℕ`), the
product `∏ fⱼ` of a `J`-indexed family of fibrations is a fibration, and likewise for trivial
fibrations. Brown's definition asks this for finite products only; see Riehl–Verity, Remark C.1.2.
Catches: condition (i) stated for finite products, as in Brown, where the source has small ones.
Catalogue: ht-def-category-of-fibrant-objects-2. -/
theorem fibrations_pi_map {E : Type u} [Category.{v} E] [CategoryWithWeakEquivalences E]
    [CategoryWithFibrations E] [HasProducts.{v} E] [hE : IsCategoryOfFibrantObjects E]
    {J : Type v} {A A' : J → E} (p : ∀ i, A i ⟶ A' i) :
    ((∀ i, fibrations E (p i)) → fibrations E (Limits.Pi.map p)) ∧
      ((∀ i, trivialFibrations E (p i)) → trivialFibrations E (Limits.Pi.map p)) := by
  constructor
  · intro hp
    have hprod := hE.fibrations_products J
    exact MorphismProperty.limMap _ fun k => hp k.as
  · intro hp
    have hprod := hE.trivialFibrations_products J
    exact MorphismProperty.limMap _ fun k => hp k.as

section Leibniz

variable {C₁ C₂ C₃ : Type u}
variable [Category.{0} C₁] [Category.{0} C₂] [Category.{0} C₃]

/-- Degenerate case: let `X₂` be initial with `∅ → Y₂` in `L₂`. The pushout-product of `f₁` with
`∅ → Y₂` is just `f₁ ⊗ Y₂`, so a left Leibniz bifunctor sends `f₁ ∈ L₁` to `f₁ ⊗ Y₂ ∈ L₃`.
Catches: a Leibniz condition about the composite `f₁ ⊗ f₂` rather than the pushout-product.
Catalogue: ht-def-leibniz-bifunctor. -/
theorem IsLeftLeibniz.mem_app_of_isInitial {T : C₁ ⥤ C₂ ⥤ C₃}
    {U : MorphismProperty C₁} {V : MorphismProperty C₂} {W : MorphismProperty C₃}
    (hT : T.IsLeftLeibniz U V W) {A B : C₁} {i : A ⟶ B} {X Y : C₂}
    (hX : IsInitial X) (hi : U i) (hY : V (hX.to Y)) : W ((T.map i).app Y) := by
  have hsource := hT.preservesColimits_obj A
  have htarget := hT.preservesColimits_obj B
  exact hT.mem_ι (Functor.PushoutObjObj.ofIsInitialRight T i (hX.to Y) hX) hi hY

/-- Degenerate case in the other variable: if `X₁` is initial and `∅ → Y₁` belongs to `L₁`, then
`f₂ ∈ L₂` gives `Y₁ ⊗ f₂ ∈ L₃`.
Catalogue: ht-def-leibniz-bifunctor. -/
theorem IsLeftLeibniz.mem_map_of_isInitial {T : C₁ ⥤ C₂ ⥤ C₃}
    {U : MorphismProperty C₁} {V : MorphismProperty C₂} {W : MorphismProperty C₃}
    (hT : T.IsLeftLeibniz U V W) {A B : C₁} {X Y : C₂} {j : X ⟶ Y}
    (hA : IsInitial A) (hB : U (hA.to B)) (hj : V j) : W ((T.obj B).map j) := by
  have hsource := hT.preservesColimits_flip_obj X
  have htarget := hT.preservesColimits_flip_obj Y
  exact hT.mem_ι (Functor.PushoutObjObj.ofIsInitialLeft T (hA.to B) j hA) hB hj

/-- Degenerate case: let `X₁` be initial with `∅ → Y₁` in `L₁`. A right Leibniz bifunctor then
sends `f₃ ∈ R₃` to `{Y₁, f₃} ∈ R₂`.
Catches: a right Leibniz condition about a composite rather than the Leibniz cotensor.
Catalogue: ht-def-leibniz-bifunctor. -/
theorem IsRightLeibniz.mem_map_of_isInitial {S : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    {U : MorphismProperty C₁} {V : MorphismProperty C₃} {W : MorphismProperty C₂}
    (hS : S.IsRightLeibniz U V W) {A B : C₁} {X Y : C₃} {q : X ⟶ Y}
    (hA : IsInitial A) (hB : U (hA.to B)) (hq : V q) : W ((S.obj (op B)).map q) := by
  have hsource := hS.preservesLimits_flip_obj X
  have htarget := hS.preservesLimits_flip_obj Y
  exact hS.mem_π (Functor.PullbackObjObj.ofIsInitial S (hA.to B) q hA) hB hq

/-- Degenerate case: let `Y₃` be terminal with `X₃ → ∗` in `R₃`. A right Leibniz bifunctor then
sends `f₁ ∈ L₁` to `{f₁, X₃} ∈ R₂`.
Catalogue: ht-def-leibniz-bifunctor. -/
theorem IsRightLeibniz.mem_app_of_isTerminal {S : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    {U : MorphismProperty C₁} {V : MorphismProperty C₃} {W : MorphismProperty C₂}
    (hS : S.IsRightLeibniz U V W) {A B : C₁} {i : A ⟶ B} {X Y : C₃}
    (hY : IsTerminal Y) (hi : U i) (hX : V (hY.from X)) : W ((S.map i.op).app X) := by
  have hsource := hS.preservesLimits_obj (op A)
  have htarget := hS.preservesLimits_obj (op B)
  exact hS.mem_π (Functor.PullbackObjObj.ofIsTerminal S i (hY.from X) hY) hi hX

variable {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
  {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} [HasPushouts C₃]

/-- Characterisation (Lemma C.2.11): in a Leibniz two-variable adjunction, the Leibniz cotensor
`{i, q}^` of a map `i ∈ U₁` with a map `q ∈ V₃` belongs to `V₂`.
Catches: a pushout-product required to lie in the right class `V₃` rather than in `U₃`.
Catalogue: ht-def-leibniz-two-variable-adjunction. -/
theorem IsLeibniz.mem_π_cotensor
    {τ : F ⊣₂ G} {τ' : F.flip ⊣₂ H} {U₁ V₁ : MorphismProperty C₁}
    {U₂ V₂ : MorphismProperty C₂} {U₃ V₃ : MorphismProperty C₃}
    (h : τ.IsLeibniz τ' U₁ V₁ U₂ V₂ U₃ V₃)
    {A B : C₁} {X Y : C₃} {i : A ⟶ B} {q : X ⟶ Y}
    (S : G.PullbackObjObj i q) (hi : U₁ i) (hq : V₃ q) : V₂ S.π := by
  have w₂ := h.wfs₂
  have w₃ := h.wfs₃
  rw [← rlp_eq_of_wfs U₂ V₂]
  intro _ _ j hj
  let P := Functor.PushoutObjObj.ofHasPushout F i j
  have hP : U₃ P.ι := h.isLeftLeibniz.mem_ι P hi hj
  have hlift : HasLiftingProperty P.ι q := hasLiftingProperty_of_wfs _ _ hP hq
  exact (τ.hasLiftingProperty_iff P S).1 hlift

/-- Characterisation (Lemma C.2.11): in a Leibniz two-variable adjunction, the Leibniz hom
`hom(j, q)^` out of `j ∈ U₂` into `q ∈ V₃` belongs to `V₁`.
Catalogue: ht-def-leibniz-two-variable-adjunction. -/
theorem IsLeibniz.mem_π_hom
    {τ : F ⊣₂ G} {τ' : F.flip ⊣₂ H} {U₁ V₁ : MorphismProperty C₁}
    {U₂ V₂ : MorphismProperty C₂} {U₃ V₃ : MorphismProperty C₃}
    (h : τ.IsLeibniz τ' U₁ V₁ U₂ V₂ U₃ V₃)
    {A B : C₂} {X Y : C₃} {j : A ⟶ B} {q : X ⟶ Y}
    (S : H.PullbackObjObj j q) (hj : U₂ j) (hq : V₃ q) : V₁ S.π := by
  have w₁ := h.wfs₁
  have w₃ := h.wfs₃
  rw [← rlp_eq_of_wfs U₁ V₁]
  intro _ _ i hi
  exact (τ'.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout F i j).flip S).1 <|
      hasLiftingProperty_of_wfs _ _ (h.isLeftLeibniz.mem_ι _ hi hj) hq

end Leibniz

section Quillen

variable {M : Type u} [Category.{v} M] [ModelCategory M]
variable {N : Type u} [Category.{v} N] [ModelCategory N]

/-- `𝟭 M` is a left Quillen functor.
Catalogue: ht-def-quillen-functor. -/
theorem id_isLeftQuillenRV : (𝟭 M).IsLeftQuillenRV := by
  refine ⟨?_, ?_, ?_⟩ <;> exact fun _ hk => hk

/-- `𝟭 M` is a right Quillen functor.
Catalogue: ht-def-quillen-functor. -/
theorem id_isRightQuillenRV : (𝟭 M).IsRightQuillenRV := by
  refine ⟨?_, ?_, ?_⟩ <;> exact fun _ hk => hk

/-- Characterisation: the image of a trivial cofibration under a left Quillen functor is a weak
equivalence.
Catches: a definition demanding that left Quillen functors preserve every weak equivalence, not
just the trivial cofibrations.
Catalogue: ht-def-quillen-functor. -/
theorem IsLeftQuillenRV.weakEquivalence_map
    (Φ : M ⥤ N) [Φ.IsLeftQuillenRV] {A B : M} (j : A ⟶ B)
    [Cofibration j] [WeakEquivalence j] : WeakEquivalence (Φ.map j) := by
  have hj : trivialCofibrations M j := ⟨mem_cofibrations j, mem_weakEquivalences j⟩
  have hΦ : trivialCofibrations N (Φ.map j) :=
    Functor.IsLeftQuillenRV.trivialCofibration_map j hj
  exact ⟨hΦ.2⟩

/-- Characterisation: the image of a trivial fibration under a right Quillen functor is a weak
equivalence.
Catches: a definition demanding that right Quillen functors preserve every weak equivalence, not
just the trivial fibrations.
Catalogue: ht-def-quillen-functor. -/
theorem IsRightQuillenRV.weakEquivalence_map
    (Φ : M ⥤ N) [Φ.IsRightQuillenRV] {A B : M} (q : A ⟶ B)
    [Fibration q] [WeakEquivalence q] : WeakEquivalence (Φ.map q) := by
  have hq : trivialFibrations M q := ⟨mem_fibrations q, mem_weakEquivalences q⟩
  have hΦ : trivialFibrations N (Φ.map q) :=
    Functor.IsRightQuillenRV.trivialFibration_map q hq
  exact ⟨hΦ.2⟩

end Quillen

section Enriched

open MonoidalCategory
open scoped CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {S : Type u} [Category.{v} S]
variable [CartesianMonoidalCategory S] [MonoidalClosed S]
variable [ModelCategory S] [IsCartesianClosedModelCategory S]

/-- Characterisation: in a cartesian closed model category, a trivial cofibration and a cofibration
have a pushout-product that is a weak equivalence.
Catches: triviality of the pushout-product required only if both factors are trivial.
Catalogue: ht-def-cartesian-closed-model-category. -/
theorem weakEquivalence_pushoutProduct
    {A B X Y : S} {i : A ⟶ B} {j : X ⟶ Y} (P : (curriedTensor S).PushoutObjObj i j)
    [Cofibration i] [WeakEquivalence i] [Cofibration j] : WeakEquivalence P.ι :=
  IsCartesianClosedModelCategory.weakEquivalence_ι P inferInstance inferInstance
    (Or.inl inferInstance)

/-- Characterisation: let `r : R ⥲ 1` be a cofibrant replacement of the unit in a cartesian closed
model category. Then `r × A : R × A → 1 × A` is a weak equivalence whenever `A` is cofibrant.
Catalogue: ht-def-cartesian-closed-model-category. -/
theorem weakEquivalence_whiskerRight_unit
    {R A : S} (r : R ⟶ 𝟙_ S) [IsCofibrant R] [WeakEquivalence r] [IsCofibrant A] :
    WeakEquivalence (r ▷ A) := by
  have hunit := IsCartesianClosedModelCategory.weakEquivalence_unit r inferInstance inferInstance
    (inferInstance : IsCofibrant A)
  exact weakEquivalence_of_postcomp (r ▷ A) (λ_ A).hom

variable {N : Type u} [Category.{v} N] [ModelCategory N]
variable [MonoidalLeftAction S N]

/-- Characterisation: for an `S`-model category `N`, a cofibration `i` of `S` and a fibration `q` of
`N`, the Leibniz cotensor `{i, q}^` is a fibration.
Catches: triviality of the action's pushout-product required only if both factors are trivial.
Catalogue: ht-def-enriched-model-category. -/
theorem EnrichedModelCategory.fibration_π
    (K : EnrichedModelCategory S N) {A B : S} {X Y : N} {i : A ⟶ B} {q : X ⟶ Y}
    (P : K.cotensor.PullbackObjObj i q) [Cofibration i] [Fibration q] :
    Fibration P.π := by
  refine (fibration_iff _).2 ?_
  rw [← rlp_eq_of_wfs (trivialCofibrations N) (fibrations N)]
  intro _ _ j hj
  have hcof : Cofibration j := ⟨hj.1⟩
  have hweq : WeakEquivalence j := ⟨hj.2⟩
  let T := Functor.PushoutObjObj.ofHasPushout (MonoidalLeftAction.curriedAction S N) i j
  have hT : Cofibration T.ι := K.cofibration_ι T inferInstance inferInstance
  have hT' : WeakEquivalence T.ι :=
    K.weakEquivalence_ι T inferInstance inferInstance (Or.inr inferInstance)
  have hlift : HasLiftingProperty T.ι q := inferInstance
  exact (K.cotensorAdj.hasLiftingProperty_iff T P).1 hlift

/-- Characterisation: let `r : R ⥲ 1` be a cofibrant replacement of the unit of `S`. In an `S`-model
category, `r ⊙ n : R ⊙ n → 1 ⊙ n` is a weak equivalence whenever `n` is cofibrant.
Catalogue: ht-def-enriched-model-category. -/
theorem EnrichedModelCategory.weakEquivalence_actionHomLeft
    (K : EnrichedModelCategory S N) {R : S} {n : N} (r : R ⟶ 𝟙_ S)
    [IsCofibrant R] [WeakEquivalence r] [IsCofibrant n] :
    WeakEquivalence (r ⊵ₗ n) := by
  have hunit := K.weakEquivalence_unit r inferInstance inferInstance
    (inferInstance : IsCofibrant n)
  exact weakEquivalence_of_postcomp (r ⊵ₗ n) (λₗ n).hom

end Enriched

section TruncatedSet

open MonoidalCategory

/-- Injections of types lift against surjections. -/
theorem types_hasLiftingProperty
    {S T U W : Type} (j : S ⟶ T) (q : U ⟶ W) (hj : Function.Injective j)
    (hq : Function.Surjective q) : HasLiftingProperty j q := by
  refine ⟨fun {f g} sq => ?_⟩
  -- pointwise, a value of the lift exists: forced on the image of `j`, arbitrary elsewhere
  have hval : ∀ t : T, ∃ u : U, q u = g t ∧ ∀ s : S, j s = t → f s = u := by
    intro t
    by_cases ht : ∃ s : S, j s = t
    · obtain ⟨s, rfl⟩ := ht
      refine ⟨f s, ?_, fun s' hs' => ?_⟩
      · simpa using ConcreteCategory.congr_hom sq.w s
      · rw [hj hs']
    · obtain ⟨u, hu⟩ := hq (g t)
      exact ⟨u, hu, fun s hs => (ht ⟨s, hs⟩).elim⟩
  choose d hd hd' using hval
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom d) ?_ ?_⟩⟩
  · ext s
    exact (hd' (j s) s rfl).symm
  · ext t
    exact hd t

/-- Any map whose codomain is empty lifts against every map of types. -/
theorem types_hasLiftingProperty_of_isEmpty
    {S T U W : Type} (j : S ⟶ T) (q : U ⟶ W) [IsEmpty T] :
    HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (j s)
  · ext t
    exact isEmptyElim t

/-- Injections and surjections form a weak factorization system on `Type`.
Catalogue: ht-def-weak-factorization-system. -/
theorem isWeakFactorizationSystem_monomorphisms_epimorphisms : IsWeakFactorizationSystem
    (monomorphisms Type) (epimorphisms Type) := by
  have hfac : HasFactorization (monomorphisms Type) (epimorphisms Type) := by
    refine ⟨fun {S T} k => ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl, TypeCat.ofHom (Sum.elim k id),
      ?_, ?_, ?_⟩⟩⟩
    · ext
      rfl
    · exact (mono_iff_injective _).2 Sum.inl_injective
    · exact (epi_iff_surjective _).2 fun t => ⟨Sum.inr t, rfl⟩
  refine IsWeakFactorizationSystem.mk' _ _ (fun j q hj hq => ?_)
  exact types_hasLiftingProperty j q ((mono_iff_injective j).1 hj) ((epi_iff_surjective q).1 hq)

/-- The weak equivalences for the (−1)-truncated model structure on `Type`, i.e. the homotopy
theory of propositions: a map counts as one when its source and target are either both inhabited
or both empty. -/
def truncWeq : MorphismProperty Type := fun S T _ => (Nonempty S ↔ Nonempty T)

/-- The fibrations for the (−1)-truncated model structure: maps that are surjective or have empty
source. -/
def truncFib : MorphismProperty Type := fun S _ q => IsEmpty S ∨ Function.Surjective q

/-- `Type` equipped with the (−1)-truncated weak equivalences. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨truncWeq⟩

/-- `Type` equipped with the (−1)-truncated fibrations. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨truncFib⟩

/-- `Type` equipped with the (−1)-truncated cofibrations, namely the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type :=
  ⟨monomorphisms Type⟩

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations
attribute [local instance] truncCofibrations

theorem trunc_weakEquivalences_iff {S T : Type} (k : S ⟶ T) :
    weakEquivalences Type k ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

theorem trunc_fibrations_iff {S T : Type} (k : S ⟶ T) :
    fibrations Type k ↔ IsEmpty S ∨ Function.Surjective k :=
  Iff.rfl

theorem trunc_cofibrations_iff {S T : Type} (k : S ⟶ T) :
    cofibrations Type k ↔ Function.Injective k :=
  mono_iff_injective k

/-- Trivial fibrations of the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (q : S ⟶ T)
    (hq : trivialFibrations Type q) : Function.Surjective q := by
  obtain ⟨hfib, hweq⟩ := hq
  intro t
  rcases (trunc_fibrations_iff q).1 hfib with hS | hsurj
  · have hne : Nonempty S := ((trunc_weakEquivalences_iff q).1 hweq).2 ⟨t⟩
    exact (hS.false hne.some).elim
  · exact hsurj t

instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ h₁ h₂ := Iff.trans h₁ h₂
  of_postcomp _ _ h₂ h₁₂ := Iff.symm (Iff.trans h₂ (Iff.symm h₁₂))
  of_precomp _ _ h₁ h₁₂ := Iff.symm (Iff.trans (Iff.symm h₁₂) h₁)

instance trunc_weakEquivalences_retracts : (weakEquivalences Type).IsStableUnderRetracts := by
  refine ⟨fun {S T S' T' k k'} ρ hk' => ?_⟩
  have hiff := (trunc_weakEquivalences_iff k').1 hk'
  refine (trunc_weakEquivalences_iff k).2 ⟨?_, ?_⟩
  · rintro ⟨s⟩
    exact ⟨ρ.r.right ((hiff.1 ⟨ρ.i.left s⟩).some)⟩
  · rintro ⟨t⟩
    exact ⟨ρ.r.left ((hiff.2 ⟨ρ.i.right t⟩).some)⟩

instance trunc_fibrations_retracts : (fibrations Type).IsStableUnderRetracts := by
  refine ⟨fun {S T S' T' k k'} ρ hk' => ?_⟩
  rcases hk' with hempty | hsurj
  · exact Or.inl ⟨fun s => hempty.false (ρ.i.left s)⟩
  · refine Or.inr fun t => ?_
    -- lift `i t` along `k'`, then retract the preimage
    obtain ⟨z, hz⟩ := hsurj (ρ.i.right t)
    refine ⟨ρ.r.left z, ?_⟩
    have hsq := ConcreteCategory.congr_hom ρ.r.w z
    have hid := ConcreteCategory.congr_hom ρ.retract_right t
    simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at hsq hid
    rw [hsq, hz, hid]
    rfl

instance trunc_cofibrations_retracts : (cofibrations Type).IsStableUnderRetracts := by
  change (monomorphisms Type).IsStableUnderRetracts
  infer_instance

theorem trunc_cm4a {S T U W : Type} (j : S ⟶ T) (q : U ⟶ W)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  have hST := (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with hU | hq
  · refine ⟨fun {f g} sq => ?_⟩
    have hT : IsEmpty T := ⟨fun t => (hST.2 ⟨t⟩).elim fun s => hU.false (f s)⟩
    have hlift := types_hasLiftingProperty_of_isEmpty j q
    exact hlift.sq_hasLift sq
  · exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) hq

theorem trunc_cm4b {S T U W : Type} (j : S ⟶ T) (q : U ⟶ W)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q := by
  have hq := trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩
  exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) hq

instance trunc_cm5a : HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {S T} k => ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => k s) (fun w => w.2)), ?_, ?_, ?_⟩⟩⟩
  · ext
    rfl
  · exact ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective,
      ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩, fun ⟨z⟩ => z.elim (fun s => ⟨s⟩) (fun w => ⟨w.1⟩)⟩⟩
  · rcases isEmpty_or_nonempty S with hS | hS
    · exact Or.inl ⟨fun z => z.elim (fun s => hS.false s) (fun w => hS.false w.1)⟩
    · exact Or.inr fun t => ⟨Sum.inr (hS.some, t), rfl⟩

instance trunc_cm5b : HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {S T} k => ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => k s) id), ?_, ?_, ?_⟩⟩⟩
  · ext
    rfl
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact ⟨Or.inr fun t => ⟨Sum.inr t, rfl⟩,
      ⟨fun ⟨z⟩ => ⟨Sum.elim (fun s => k s) id z⟩, fun ⟨t⟩ => ⟨Sum.inr t⟩⟩⟩

/-- `Type` with its (−1)-truncated model structure. Cofibrations are injections; `k : S ⟶ T` is a
weak equivalence when `Nonempty S ↔ Nonempty T`, and a fibration when it is surjective or `S` is
empty. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

end TruncatedSet

section TruncatedInhabitants

open MonoidalCategory
open MonoidalClosed

attribute [local instance]
  truncModelCategory

theorem trunc_terminal_eq (s t : ⊤_ Type) : s = t := by
  have hst := terminal.hom_ext (TypeCat.ofHom (fun _ : PUnit => s))
    (TypeCat.ofHom (fun _ : PUnit => t))
  simpa using congrArg (fun φ => φ PUnit.unit) hst

/-- In the (−1)-truncated model structure all objects are fibrant. -/
theorem trunc_isFibrant (S : Type) : IsFibrant S := by
  rw [isFibrant_iff, fibration_iff]
  rcases isEmpty_or_nonempty S with hS | hS
  · exact Or.inl hS
  · exact Or.inr fun z => ⟨hS.some, trunc_terminal_eq _ _⟩

/-- Test (Riehl–Verity, Example C.1.4): `Type` with the (−1)-truncated model structure, all of
whose objects are fibrant, is a category of fibrant objects. The product `B × B` serves as path
object of `B`.
Catches: fields of the wrong shape in Brown's condition (i) on finite products.
Catalogue: ht-def-category-of-fibrant-objects-2. -/
theorem trunc_isCategoryOfFibrantObjects :
    IsCategoryOfFibrantObjects Type where
  weakEquivalences_isMultiplicative :=
    { id_mem := fun S => Iff.refl (Nonempty S) }
  fibrations_isMultiplicative := by infer_instance
  fibrations_products _ := by
    rw [← trivialCofibrations_rlp]
    exact rlp_isStableUnderProductsOfShape ..
  trivialFibrations_products _ := by
    rw [← cofibrations_rlp]
    exact rlp_isStableUnderProductsOfShape ..
  twoOutOfThree := inferInstance
  hasPullback _ _ _ := inferInstance
  fibrations_baseChange := by infer_instance
  trivialFibrations_baseChange := by
    rw [← cofibrations_rlp]
    infer_instance
  hasLimit_tower _ _ := inferInstance
  fibrations_towerLimits := by
    rw [← trivialCofibrations_rlp]
    apply rlp_isStableUnderTowerLimits
  trivialFibrations_towerLimits := by rw [← cofibrations_rlp]; apply rlp_isStableUnderTowerLimits
  exists_pathObject B := by
    have hid : prod.lift (prod.fst : B ⨯ B ⟶ B) prod.snd = 𝟙 _ := by ext <;> simp
    have hdiag : WeakEquivalence (prod.lift (𝟙 B) (𝟙 B)) :=
      (weakEquivalence_iff _).2 ⟨fun ⟨b⟩ => ⟨prod.lift (𝟙 B) (𝟙 B) b⟩,
        fun ⟨z⟩ => ⟨(prod.fst : B ⨯ B ⟶ B) z⟩⟩
    refine ⟨{ P := B ⨯ B, p₀ := prod.fst, p₁ := prod.snd, ι := prod.lift (𝟙 B) (𝟙 B)
              ι_p₀ := prod.lift_fst (𝟙 B) (𝟙 B)
              ι_p₁ := prod.lift_snd (𝟙 B) (𝟙 B)
              weakEquivalence_ι := hdiag }, ⟨?_⟩⟩
    rw [fibration_iff]
    refine Or.inr fun z => ⟨z, ?_⟩
    exact (ConcreteCategory.congr_hom hid z)
  isFibrant := trunc_isFibrant

/-- Right properness holds for the (−1)-truncated model structure on `Type`.
Catches: a definition whose conclusion is about the base change of the fibration.
Catalogue: ht-def-right-properness. -/
theorem trunc_isRightProper :
    IsRightProper Type where
  weakEquivalence_of_isPullback {T S U V a b q k} hsq hq hk := by
    refine ⟨fun ⟨t⟩ => ⟨a t⟩, fun ⟨s⟩ => ?_⟩
    obtain hS | hsurj := hq
    · exact (hS.false s).elim
    · obtain ⟨u⟩ := hk.2 ⟨q s⟩
      obtain ⟨s₀, hs₀⟩ := hsurj (k u)
      exact ⟨(Types.exists_of_isPullback hsq s₀ u hs₀).choose⟩

theorem types_whiskerLeft_apply (A : Type) {S T : Type} (k : S ⟶ T) (a : A) (s : S) :
    (A ◁ k) (a, s) = (a, k s) := rfl

theorem types_whiskerLeft_injective (A : Type) {S T : Type} (k : S ⟶ T)
    (hk : Function.Injective k) : Function.Injective (A ◁ k) := by
  rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ heq
  obtain ⟨ha, hs⟩ := Prod.mk.inj (show (a₁, k s₁) = (a₂, k s₂) from heq)
  rw [ha, hk hs]

/-- Surjections are preserved by the functor `(Bool → -)`. -/
theorem coyoneda_map_surjective {S T : Type} (q : S ⟶ T) (hq : Function.Surjective q) :
    Function.Surjective ((coyoneda.obj (op Bool)).map q) := by
  intro g
  let g' : Bool ⟶ T := g
  refine ⟨(TypeCat.ofHom fun b => (hq (g' b)).choose : Bool ⟶ S), ?_⟩
  change TypeCat.ofHom (fun b => (hq (g' b)).choose) ≫ q = g'
  ext b
  exact (hq (g' b)).choose_spec

/-- Taking the product with a two-point set, `Bool × -`, is a left Quillen functor for
the (−1)-truncated model structure.
Catalogue: ht-def-quillen-functor. -/
theorem tensorLeft_isLeftQuillenRV :
    Functor.IsLeftQuillenRV (tensorLeft Bool) where
  cofibration_map j hj := by
    have hinj := (trunc_cofibrations_iff j).1 hj
    exact (trunc_cofibrations_iff _).2 (types_whiskerLeft_injective Bool j hinj)
  trivialCofibration_map j hj := by
    have hinj := (trunc_cofibrations_iff j).1 hj.1
    exact ⟨(trunc_cofibrations_iff _).2 (types_whiskerLeft_injective Bool j hinj),
      ⟨fun ⟨(b, s)⟩ => ⟨(b, (hj.2.1 ⟨s⟩).some)⟩,
        fun ⟨(b, t)⟩ => ⟨(b, (hj.2.2 ⟨t⟩).some)⟩⟩⟩
  isCofibrant_obj _ _ := by
    rw [isCofibrant_iff, cofibration_iff]
    refine (trunc_cofibrations_iff _).2 ?_
    intro e
    exact isEmptyElim ((initial.to PEmpty : ⊥_ Type ⟶ PEmpty) e)

/-- Mapping out of a two-point set, `(Bool → -)`, is a right Quillen functor for the
(−1)-truncated model structure.
Catalogue: ht-def-quillen-functor. -/
theorem coyoneda_isRightQuillenRV :
    Functor.IsRightQuillenRV (coyoneda.obj (op Bool)) where
  fibration_map q hq := by
    obtain hE | hs := (trunc_fibrations_iff q).1 hq
    · exact Or.inl ⟨fun g => hE.false ((show Bool ⟶ _ from g) true)⟩
    · exact Or.inr (coyoneda_map_surjective q hs)
  trivialFibration_map q hq := by
    have hsurj := coyoneda_map_surjective q (trunc_surjective_of_trivialFibration q hq)
    refine ⟨Or.inr hsurj, fun ⟨g⟩ => ⟨(coyoneda.obj (op Bool)).map q g⟩, fun ⟨g⟩ => ?_⟩
    obtain ⟨l, -⟩ := hsurj g
    exact ⟨l⟩
  isFibrant_obj _ _ := trunc_isFibrant _

/-- For the weak factorization system (injections, surjections) on `Type`, taken on both
sides, the product-exponential adjunction `Bool × - ⊣ (Bool → -)` is an adjunction of weak
factorization systems.
Catalogue: ht-def-adjunction-of-weak-factorization-systems. -/
theorem nonempty_wfsAdjunction :
    Nonempty ((Types.tensorProductAdjunction Bool).IsWeakFactorizationSystemAdjunction
      (monomorphisms Type) (epimorphisms Type)
      (monomorphisms Type) (epimorphisms Type)) := by
  refine ⟨⟨isWeakFactorizationSystem_monomorphisms_epimorphisms,
    isWeakFactorizationSystem_monomorphisms_epimorphisms, fun j hj => ?_, fun q hq => ?_⟩⟩
  · exact (mono_iff_injective _).2
      (types_whiskerLeft_injective Bool j ((mono_iff_injective j).1 hj))
  · exact (epi_iff_surjective _).2
      (coyoneda_map_surjective q ((epi_iff_surjective q).1 hq))

/-- Pushout-products of injections, on the level of sets: if `Q` is a pushout of
`T₁ × S₂ ← S₁ × S₂ → S₁ × T₂` along injections `f₁` and `f₂`, then the induced map
`Q → T₁ × T₂` is injective. -/
theorem pushoutProduct_injective_aux {S₁ T₁ S₂ T₂ Q : Type} {f₁ : S₁ → T₁} {f₂ : S₂ → T₂}
    {inl : T₁ × S₂ → Q} {inr : S₁ × T₂ → Q} {φ : Q → T₁ × T₂}
    (hinl : ∀ t, φ (inl t) = (t.1, f₂ t.2))
    (hinr : ∀ t, φ (inr t) = (f₁ t.1, t.2))
    (hglue : ∀ s : S₁ × S₂, inl (f₁ s.1, s.2) = inr (s.1, f₂ s.2))
    (hcover : ∀ z, (∃ t, inl t = z) ∨ ∃ t, inr t = z)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    Function.Injective φ := by
  intro a b hab
  rcases hcover a with ⟨⟨t, s⟩, rfl⟩ | ⟨⟨s, t⟩, rfl⟩
  · rcases hcover b with ⟨⟨t', s'⟩, rfl⟩ | ⟨⟨s', t'⟩, rfl⟩
    · simp only [hinl, Prod.mk.injEq] at hab
      obtain ⟨ht, hs⟩ := hab
      rw [ht, hf₂ hs]
    · simp only [hinl, hinr, Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      exact hglue (s', s)
  · rcases hcover b with ⟨⟨t', s'⟩, rfl⟩ | ⟨⟨s', t'⟩, rfl⟩
    · simp only [hinl, hinr, Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      exact (hglue (s, s')).symm
    · simp only [hinr, Prod.mk.injEq] at hab
      obtain ⟨hs, ht⟩ := hab
      rw [hf₁ hs, ht]

/-- The cartesian pushout-product of two injections in `Type` is again an injection. -/
theorem curriedTensor_injective_ι {S₁ T₁ S₂ T₂ : Type} {j₁ : S₁ ⟶ T₁} {j₂ : S₂ ⟶ T₂}
    (po : (curriedTensor Type).PushoutObjObj j₁ j₂)
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) :
    Function.Injective po.ι := by
  refine pushoutProduct_injective_aux (f₁ := j₁) (f₂ := j₂) (inl := po.inl) (inr := po.inr)
    (fun t => ?_) (fun t => ?_) (fun t => ?_) ?_ hj₁ hj₂
  · exact ConcreteCategory.congr_hom po.inl_ι t
  · exact ConcreteCategory.congr_hom po.inr_ι t
  · exact ConcreteCategory.congr_hom po.isPushout.w t
  · exact Types.eq_or_eq_of_isPushout po.isPushout

/-- Test (Riehl–Verity, Lemma C.2.13, with `M = Set`): with respect to the weak factorization
system (injections, surjections), the cartesian product `Type × Type → Type` is a left Leibniz
bifunctor.
Catalogue: ht-def-leibniz-bifunctor. -/
theorem nonempty_isLeftLeibniz :
    Nonempty (Functor.IsLeftLeibniz (curriedTensor Type) (monomorphisms Type)
      (monomorphisms Type) (monomorphisms Type)) :=
  ⟨{ preservesColimits_obj := fun S => inferInstanceAs (PreservesColimits (tensorLeft S))
     preservesColimits_flip_obj := fun S =>
       preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight S)
     mem_ι := fun po h₁ h₂ => by
       have hinj₁ := (mono_iff_injective _).1 h₁
       have hinj₂ := (mono_iff_injective _).1 h₂
       exact (mono_iff_injective _).2 (curriedTensor_injective_ι po hinj₁ hinj₂) }⟩

/-- The other two-variable adjunction on `Type`, `- × X ⊣ (X → -)`: it is obtained from the
product-exponential adjunction by transport along the symmetry `X × - ≅ - × X`. -/
noncomputable def flipTensorAdjunction₂ :
    (curriedTensor Type).flip ⊣₂ internalHom :=
  ParametrizedAdjunction.mk'
    (fun U => (ihom.adjunction U).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight U))
    (by
      intro U U' k S T g
      have hU := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction U)
        (BraidedCategory.tensorLeftIsoTensorRight U)
        (((curriedTensor Type).flip.map k).app S ≫ g)
      have hU' := Adjunction.homEquiv_ofNatIsoLeft_apply (ihom.adjunction U')
        (BraidedCategory.tensorLeftIsoTensorRight U') g
      refine hU.trans (Eq.trans ?_ (congrArg (· ≫ (pre k).app T) hU').symm)
      rewrite [homEquiv_apply_eq, homEquiv_apply_eq]
      rewrite [curry_pre_app]
      congr 1)

/-- Test (Riehl–Verity, Lemma C.2.13, with `M = Set`): on `Type` with the weak factorization
system (injections, surjections), the two-variable adjunction `(×, (-)^(-), (-)^(-))` given by
products and exponentials is a Leibniz two-variable adjunction.
Catches: a pushout-product required to lie in `R₃` (surjections) where `L₃` (injections) is meant.
Catalogue: ht-def-leibniz-two-variable-adjunction. -/
theorem nonempty_isLeibniz :
    Nonempty (ParametrizedAdjunction.IsLeibniz (internalHomAdjunction₂ (C := Type))
      flipTensorAdjunction₂
      (monomorphisms Type) (epimorphisms Type)
      (monomorphisms Type) (epimorphisms Type)
      (monomorphisms Type) (epimorphisms Type)) := by
  have hwfs := isWeakFactorizationSystem_monomorphisms_epimorphisms
  obtain ⟨hprod⟩ := nonempty_isLeftLeibniz
  exact ⟨⟨hwfs, hwfs, hwfs, hprod⟩⟩

/-- The Leibniz exponential of an injection and a surjection is a surjection. That is,
`(X, Y) ↦ (X → Y)`, as a functor `Typeᵒᵖ × Type → Type`, is a right Leibniz bifunctor for the
weak factorization system (injections, surjections).
Catalogue: ht-def-leibniz-bifunctor. -/
theorem nonempty_isRightLeibniz :
    Nonempty (Functor.IsRightLeibniz (internalHom (C := Type)) (monomorphisms Type)
      (epimorphisms Type) (epimorphisms Type)) := by
  obtain ⟨hprod⟩ := nonempty_isLeftLeibniz
  obtain ⟨hadj⟩ := nonempty_isLeibniz
  exact ⟨{
    preservesLimits_obj := fun S => inferInstanceAs (PreservesLimits (ihom (unop S)))
    preservesLimits_flip_obj := fun T => ⟨fun {I} _ => by
      have hcolim := hprod.preservesColimits_flip_obj
      refine ParametrizedAdjunction.preservesLimitsOfShape_flip_obj
        (internalHomAdjunction₂ (C := Type)) I T⟩
    mem_π := fun pb hj hq => IsLeibniz.mem_π_cotensor hadj pb hj hq }⟩

/-- `Type`, with its cartesian product and the (−1)-truncated model structure, is a
cartesian closed model category.
Catches: triviality of the pushout-product demanded only when both factors are trivial.
Catalogue: ht-def-cartesian-closed-model-category. -/
theorem trunc_isCartesianClosedModelCategory :
    IsCartesianClosedModelCategory Type where
  cofibration_ι po h₁ h₂ := by
    rw [cofibration_iff, trunc_cofibrations_iff] at h₁ h₂ ⊢
    exact curriedTensor_injective_ι po h₁ h₂
  weakEquivalence_ι {S₁ T₁ S₂ T₂ j₁ j₂} po _ _ htriv := by
    rw [weakEquivalence_iff]
    refine (trunc_weakEquivalences_iff _).2 ?_
    refine ⟨fun ⟨z⟩ => ⟨po.ι z⟩, fun ⟨t⟩ => ?_⟩
    obtain ⟨t₁, t₂⟩ : T₁ × T₂ := t
    rcases htriv with hj | hj <;> rw [weakEquivalence_iff, trunc_weakEquivalences_iff] at hj
    · obtain ⟨s₁⟩ := hj.2 ⟨t₁⟩
      exact ⟨po.inr ((s₁, t₂) : S₁ × T₂)⟩
    · obtain ⟨s₂⟩ := hj.2 ⟨t₂⟩
      exact ⟨po.inl ((t₁, s₂) : T₁ × S₂)⟩
  weakEquivalence_unit {R S} r _ hr _ := by
    have hne := (trunc_weakEquivalences_iff r).1 ((weakEquivalence_iff r).1 hr)
    obtain ⟨c⟩ := hne.2 ⟨PUnit.unit⟩
    rw [weakEquivalence_iff]
    refine (trunc_weakEquivalences_iff _).2 ?_
    exact ⟨fun ⟨z⟩ => ⟨(r ▷ S ≫ (λ_ S).hom) z⟩, fun ⟨s⟩ => ⟨((c, s) : R × S)⟩⟩

attribute [local instance]
  trunc_isCartesianClosedModelCategory

/-- A cartesian closed model category is a `V`-model category over itself. Here this is
checked for the (−1)-truncated model structure on `Type`: the action is `×`, and the internal hom
is both the cotensor and the enriched hom.
Catalogue: ht-def-enriched-model-category. -/
theorem nonempty_enrichedModelCategory :
    Nonempty (EnrichedModelCategory Type Type) :=
  ⟨{ cotensor := internalHom
     hom := internalHom
     cotensorAdj := internalHomAdjunction₂ (C := Type)
     homAdj := flipTensorAdjunction₂
     cofibration_ι := fun po => IsCartesianClosedModelCategory.cofibration_ι (V := Type) po
     weakEquivalence_ι := fun po =>
       IsCartesianClosedModelCategory.weakEquivalence_ι (V := Type) po
     weakEquivalence_unit := fun q =>
       IsCartesianClosedModelCategory.weakEquivalence_unit (V := Type) q }⟩

/-- Inhabitant: `Bool × - ⊣ (Bool → -)`, as an adjunction of weak factorization systems from
(injections, surjections) on `Type` to itself.
Catalogue: ht-def-adjunction-of-weak-factorization-systems. -/
theorem wfsAdjunction_tensorProduct : Adjunction.IsWeakFactorizationSystemAdjunction
    (Types.tensorProductAdjunction Bool)
    (monomorphisms Type) (epimorphisms Type)
    (monomorphisms Type) (epimorphisms Type) :=
  nonempty_wfsAdjunction.elim id

/-- Inhabitant: for the class of injections, the cartesian product of `Type` is a left Leibniz
bifunctor.
Catalogue: ht-def-leibniz-bifunctor. -/
theorem curriedTensor_isLeftLeibniz :
    Functor.IsLeftLeibniz (curriedTensor Type) (monomorphisms Type) (monomorphisms Type)
      (monomorphisms Type) :=
  nonempty_isLeftLeibniz.elim id

/-- Inhabitant: for the classes (injections, surjections, surjections), the exponential
`(X, Y) ↦ (X → Y)` of `Type` is a right Leibniz bifunctor.
Catalogue: ht-def-leibniz-bifunctor. -/
theorem internalHom_isRightLeibniz :
    Functor.IsRightLeibniz (internalHom (C := Type)) (monomorphisms Type) (epimorphisms Type)
      (epimorphisms Type) :=
  nonempty_isRightLeibniz.elim id

/-- Inhabitant: on `Type`, the two-variable adjunction formed by products and exponentials is a
Leibniz two-variable adjunction with respect to the weak factorization system of injections and
surjections.
Catalogue: ht-def-leibniz-two-variable-adjunction. -/
theorem internalHomAdjunction₂_isLeibniz :
    (internalHomAdjunction₂ (C := Type)).IsLeibniz flipTensorAdjunction₂
      (monomorphisms Type) (epimorphisms Type)
      (monomorphisms Type) (epimorphisms Type)
      (monomorphisms Type) (epimorphisms Type) :=
  Nonempty.elim nonempty_isLeibniz fun w => w

/-- Inhabitant: `Type` with its (−1)-truncated model structure, viewed as a model category enriched
over itself. It acts on itself by the cartesian product, and the internal hom serves both as
cotensor and as hom.
Catalogue: ht-def-enriched-model-category. -/
noncomputable def truncEnrichedModelCategory :
    EnrichedModelCategory Type Type :=
  { cotensor := internalHom
    hom := internalHom
    cotensorAdj := internalHomAdjunction₂ (C := Type)
    homAdj := flipTensorAdjunction₂
    cofibration_ι := fun po => IsCartesianClosedModelCategory.cofibration_ι (V := Type) po
    weakEquivalence_ι := fun po =>
      IsCartesianClosedModelCategory.weakEquivalence_ι (V := Type) po
    weakEquivalence_unit := fun q =>
      IsCartesianClosedModelCategory.weakEquivalence_unit (V := Type) q }

end TruncatedInhabitants

/-- Agreement (Riehl–Verity, Definition C.1.1(v)): giving a good path object of `X`, as Mathlib
defines it, amounts to factoring the diagonal as `X ⥲ W ↠ X × X`, a weak equivalence and then a
fibration.
Catalogue: ht-con-path-object-2. -/
theorem exists_pathObject_isGood_iff
    {E : Type u} [Category.{v} E] [CategoryWithWeakEquivalences E]
    [CategoryWithFibrations E] (X : E) [HasBinaryProduct X X] :
    (∃ Q : PathObject X, Q.IsGood) ↔
      ∃ (W : E) (j : X ⟶ W) (q : W ⟶ X ⨯ X),
        j ≫ q = prod.lift (𝟙 X) (𝟙 X) ∧
          WeakEquivalence j ∧ Fibration q := by
  constructor
  · rintro ⟨Q, hQ⟩
    have diagonal : Q.ι ≫ Q.p = prod.lift (𝟙 X) (𝟙 X) := by
      ext <;> simp [PrepathObject.p]
    exact ⟨Q.P, Q.ι, Q.p, diagonal, Q.weakEquivalence_ι, hQ.fibration_p⟩
  · rintro ⟨W, j, q, hjq, hj, hq⟩
    have hpair : prod.lift (q ≫ prod.fst) (q ≫ prod.snd) = q :=
      calc
        prod.lift (q ≫ prod.fst) (q ≫ prod.snd)
            = q ≫ prod.lift prod.fst prod.snd := by rw [← prod.comp_lift]
        _ = q := by rw [prod.lift_fst_snd, Category.comp_id]
    have hfst : j ≫ q ≫ prod.fst = 𝟙 X := by
      rw [← Category.assoc, hjq, prod.lift_fst]
    have hsnd : j ≫ q ≫ prod.snd = 𝟙 X := by
      rw [← Category.assoc, hjq, prod.lift_snd]
    refine ⟨{ P := W
              ι := j
              p₀ := q ≫ prod.fst
              p₁ := q ≫ prod.snd
              ι_p₀ := hfst
              ι_p₁ := hsnd
              weakEquivalence_ι := hj }, ⟨?_⟩⟩
    simpa [PrepathObject.p, hpair] using hq

open Pseudofunctor.StrongTrans Pseudofunctor in
/-- Agreement: under Mathlib's 2-Yoneda pseudofunctor, an object `s` goes to the representable
`𝒞(−, s)`, with the hom-category `r ⟶ s` as its value at `r`; a 1-cell `k : s ⟶ t` goes to the
transformation that postcomposes with `k`, that is `e ↦ e ≫ k`.
Catalogue: ht-con-yoneda-embedding-3. -/
theorem bicategory_yoneda_obj_map
    {K : Type u} [Bicategory.{v, v} K] {s t : K}
    (k : s ⟶ t) (r : K) (e : r ⟶ s) :
    ((Bicategory.yoneda (B := K)).obj s).obj (op r) = Cat.of (r ⟶ s) ∧
      (((Bicategory.yoneda (B := K)).map k).app (op r)).toFunctor.obj e =
        e ≫ k :=
  And.intro rfl rfl

/-- Agreement (Riehl, Definition 11.2.1): a pair `(𝓛, 𝓡)` is a weak factorization system precisely
when (i) each map can be written as a map of `𝓛` followed by a map of `𝓡`, (ii) `𝓛 ⧄ 𝓡`, and
(iii) each class determines the other: `𝓛 = ⧄𝓡` and `𝓡 = 𝓛⧄`.
Catalogue: ht-def-weak-factorization-system. -/
theorem isWeakFactorizationSystem_iff_factorization_lifting
    {E : Type u} [Category.{v} E] (𝓛 𝓡 : MorphismProperty E) :
    IsWeakFactorizationSystem 𝓛 𝓡 ↔
      (∀ {S T : E} (k : S ⟶ T), Nonempty (MapFactorizationData 𝓛 𝓡 k)) ∧
      (∀ {S T U V : E} (j : S ⟶ T) (q : U ⟶ V),
        𝓛 j → 𝓡 q → HasLiftingProperty j q) ∧
      𝓛 = 𝓡.llp ∧ 𝓡 = 𝓛.rlp := by
  constructor
  · intro hwfs
    refine ⟨fun k => hwfs.hasFactorization.nonempty_mapFactorizationData k,
      fun j q hj hq => ?_, hwfs.llp.symm, hwfs.rlp.symm⟩
    have hleft : 𝓡.llp j := by
      rw [hwfs.llp]
      exact hj
    exact hleft q hq
  · rintro ⟨hfac, -, hleft, hright⟩
    exact ⟨hright.symm, hleft.symm, ⟨hfac⟩⟩

end FibrantObjectsSanity
end CategoryTheory
