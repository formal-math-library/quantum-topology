import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.CoAdmissible
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Types.Basic

universe v u

open CategoryTheory Limits Opposite Bicategory CategoryTheory.Prod

namespace CategoryTheory.CoAdmissibleSanity

/-- `Type` with all maps vertical, horizontal and admissible. -/
abbrev typeTriple : AdmissibleTriple (Type) where
  vert := ⊤
  horiz := ⊤
  adm := ⊤
  adm_le_vert := le_rfl
  adm_le_horiz := le_rfl

/-- `Type` with all maps vertical and horizontal, and the isomorphisms admissible. -/
abbrev typeIsoTriple : AdmissibleTriple (Type) where
  vert := ⊤
  horiz := ⊤
  adm := MorphismProperty.isomorphisms _
  adm_le_vert := le_top
  adm_le_horiz := le_top

/-- The inclusion `Fin 2 → LocallyDiscrete (Fin 2)` on all maps. -/
def finIncl : LocallyDiscrete (WideSubcategory (⊤ : MorphismProperty (Fin 2))) ⥤ᵖ
    LocallyDiscrete (Fin 2) :=
  (wideSubcategoryInclusion ⊤).toPseudofunctor

theorem loc_eq {a b : LocallyDiscrete (Fin 2)} (f g : a ⟶ b) : f = g := by
  cases f; cases g; congr 1; exact Subsingleton.elim _ _

/-- The map `Bool → Unit` is not injective. -/
theorem bool_unit_not_injective : ¬ Function.Injective (fun _ : Bool => ()) :=
  fun h => absurd (h (a₁ := true) (a₂ := false) rfl) (by decide)

/-- In a locally discrete bicategory every square satisfies the Beck–Chevalley condition. -/
theorem isBeckChevalley_of_locallyDiscrete {D : Type*} [Category D]
    {a b c d : LocallyDiscrete D} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b} {l₂ : c ⟶ d}
    (θ : g ≫ l₂ ⟶ l₁ ≫ h) : IsBeckChevalley θ :=
  fun _ _ adj₁ adj₂ =>
    ⟨⟨eqToHom (LocallyDiscrete.eq_of_hom (Bicategory.mateEquiv adj₁ adj₂ θ)).symm,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The inclusion of `Fin 2` into `LocallyDiscrete (Fin 2)` satisfies the left Beck–Chevalley
condition with respect to the class of isomorphisms. -/
theorem isLeftBeckChevalley_isomorphisms :
    finIncl.IsLeftBeckChevalley (MorphismProperty.isomorphisms (Fin 2)) le_top where
  isLeftAdjoint {X Y} α hα := by
    have : IsIso α := hα
    exact IsLeftAdjoint.mk (g := (inv α).toLoc) ⟨eqToHom (loc_eq _ _), eqToHom (loc_eq _ _),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  isBeckChevalley _ _ _ _ _ := isBeckChevalley_of_locallyDiscrete _

/-- Direct image of subsets, `X ↦ Set X` and `f ↦ f ''`, a functor to `Cat`. -/
def imageFunctor : WideSubcategory (⊤ : MorphismProperty (Type)) ⥤ Cat.{0, 0} where
  obj X := Cat.of (Set X.obj)
  map f := (Set.monotone_image (f := ⇑f.1)).functor.toCatHom
  map_id X := by
    ext : 1
    refine CategoryTheory.Functor.ext (fun S => ?_) (fun _ _ _ => rfl)
    change Set.image _ S = S
    exact Set.image_id S
  map_comp f g := by
    ext : 1
    refine CategoryTheory.Functor.ext (fun S => ?_) (fun _ _ _ => rfl)
    exact Set.image_comp (⇑(ConcreteCategory.hom g.hom)) (⇑(ConcreteCategory.hom f.hom)) S

/-- Direct image of subsets as a pseudofunctor `Type → Cat`. -/
def imagePseudofunctor :
    LocallyDiscrete (WideSubcategory (⊤ : MorphismProperty (Type))) ⥤ᵖ Cat.{0, 0} :=
  imageFunctor.toPseudofunctor'

/-- Two 2-morphisms into the poset `Set X` are equal. -/
theorem hom₂_eq {C : Cat.{0, 0}} {X : Type} {F G : C ⟶ Cat.of (Set X)} (η θ : F ⟶ G) :
    η = θ := by
  cases η; cases θ; congr 1; ext; exact ULift.ext _ _ (Subsingleton.elim _ _)

theorem sub_of_hom {X : Type} {s t : Set X} (f : s ⟶ t) : s ⊆ t := leOfHom f

/-- A morphism of subsets from an inclusion. -/
def homOfSub {X : Type} {s t : Set X} (h : s ⊆ t) : s ⟶ t := homOfLE h

/-- An object of `Cat.of (Set X)` as a subset. -/
def toSet {X : Type} (s : Cat.of (Set X)) : Set X := s

/-- A 2-morphism into `Set X` is invertible as soon as its components are reversible. -/
theorem isIso_of_subset {C : Cat.{0, 0}} {X : Type} {F G : C ⟶ Cat.of (Set X)} (η : F ⟶ G)
    (h : ∀ c, toSet (G.toFunctor.obj c) ⊆ toSet (F.toFunctor.obj c)) : IsIso η :=
  ⟨⟨Cat.Hom₂.ofNatTrans { app := fun c => homOfSub (h c), naturality := fun _ _ _ => rfl },
    hom₂_eq _ _, hom₂_eq _ _⟩⟩

/-- Direct image of subsets satisfies the left Beck–Chevalley condition with respect to all maps
of `Type`: `f ''` has the right adjoint `f ⁻¹'`, and for a pullback square the mate
`β₁ '' (α₀ ⁻¹' T) ⊆ α₁ ⁻¹' (β₀ '' T)` is an equality (for every choice of right adjoints). -/
theorem image_isLeftBeckChevalley :
    imagePseudofunctor.IsLeftBeckChevalley (⊤ : MorphismProperty (Type)) le_rfl where
  isLeftAdjoint α _ :=
    Bicategory.IsLeftAdjoint.mk (show GaloisConnection (Set.image ⇑α) (Set.preimage ⇑α) from
      fun _ _ => Set.image_subset_iff).adjunction.toCat
  isBeckChevalley {X₀₁ X₀₀ X₁₁ X₁₀ α₀ β₁ β₀ α₁} h _ _ _ _ r₁ r₂ adj₁ adj₂ :=
    isIso_of_subset (X := X₁₁) _ fun T => by
      intro y hy
      have hc := sub_of_hom (X := X₁₀) ((Adjunction.ofCat adj₂).counit.app
        ((imagePseudofunctor.map (MorphismProperty.locHom ⊤ β₀ trivial)).toFunctor.obj T))
      obtain ⟨t, ht, hty⟩ := hc (Set.mem_image_of_mem (⇑α₁) hy)
      obtain ⟨p, hp₀, hp₁⟩ := Types.exists_of_isPullback h t y hty
      refine ⟨p, ?_, hp₁⟩
      have h1 := sub_of_hom (X := X₀₁) ((Adjunction.ofCat adj₁).unit.app ({p} : Set X₀₁)) rfl
      exact sub_of_hom (X := X₀₁) (r₁.toFunctor.map (homOfSub (X := X₀₀) (by
        rintro _ ⟨_, rfl, rfl⟩
        rw [hp₀]
        exact ht))) h1

/-- The same inclusion fails it with respect to all maps: `0 ⟶ 1` has no right adjoint. -/
theorem not_isLeftBeckChevalley_top : ¬ finIncl.IsLeftBeckChevalley ⊤ le_rfl := fun h => by
  obtain ⟨⟨r, _⟩⟩ := (h.isLeftAdjoint (X := (0 : Fin 2)) (Y := 1) (homOfLE (by decide))
    trivial).nonempty
  have : (1 : Fin 2) ≤ 0 := leOfHom r.as
  exact absurd this (by decide)

/-- The monomorphisms of `Type` as a co-admissible class for `typeTriple` (all maps admissible). -/
def monoClass : CoAdmissibleClass typeTriple where
  coAdm := MorphismProperty.monomorphisms _
  coAdm_le_horiz := le_top
  mono_of_adm_of_coAdm := inf_le_right

/-- In `Type` (all maps admissible), the monomorphisms form a co-admissible class. -/
theorem coAdmissibleClass_type_monomorphisms :
    ∃ K : CoAdmissibleClass typeTriple, K.coAdm = MorphismProperty.monomorphisms _ :=
  ⟨monoClass, rfl⟩

/-- In `Type` (all maps admissible), all maps do not form a co-admissible class: `Bool → Unit` is
admissible and co-admissible but not a monomorphism. -/
theorem not_coAdmissibleClass_type_top : ¬ ∃ K : CoAdmissibleClass typeTriple, K.coAdm = ⊤ := by
  rintro ⟨K, hK⟩
  have h := K.mono_of_adm_of_coAdm (TypeCat.ofHom fun _ : Bool => ())
    (show (typeTriple.adm ⊓ K.coAdm) (TypeCat.ofHom fun _ : Bool => ()) from
      ⟨trivial, by rw [hK]; trivial⟩)
  exact bool_unit_not_injective ((mono_iff_injective _).1 h)

/-- A map in `adm ∩ co-adm` has the Cartesian square with both legs the identity. -/
theorem isPullback_id_of_adm_of_coAdm {C : Type u} [Category.{v} C] {T : AdmissibleTriple C}
    (K : CoAdmissibleClass T) {X Y : C} (δ : X ⟶ Y) (h₁ : T.adm δ) (h₂ : K.coAdm δ) :
    IsPullback (𝟙 X) (𝟙 X) δ δ :=
  have : Mono δ := K.mono_of_adm_of_coAdm δ ⟨h₁, h₂⟩
  IsKernelPair.id_of_mono δ

section Factor

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} (K : CoAdmissibleClass T)
  {X Y : C} (α : X ⟶ Y)

/-- Every morphism of `Factor(α)` is admissible (2-out-of-3 for `adm`). -/
theorem factor_hom_adm {d e : K.Factor α} (β : d ⟶ e) : T.adm β.hom.h :=
  MorphismProperty.HasOfPostcompProperty.of_postcomp (W := T.adm) (W' := T.adm) _ _
    e.property.2 (by rw [β.hom.h_π]; exact d.property.2)

/-- `Factor(α)` is empty unless `α` is horizontal. -/
theorem horiz_of_factor (d : K.Factor α) : T.horiz α := by
  rw [← d.obj.ι_π]
  exact T.horiz.comp_mem _ _ (K.coAdm_le_horiz _ d.property.1) (T.adm_le_horiz _ d.property.2)

/-- An admissible `α` factors as `𝟙` followed by `α`; a co-admissible one as `α` followed by `𝟙`. -/
theorem factor_of_adm_of_coAdm :
    (T.adm α → ∃ d : K.Factor α, d.obj.mid = X) ∧ (K.coAdm α → ∃ d : K.Factor α, d.obj.mid = Y) :=
  ⟨fun h => ⟨⟨Factorisation.initial, K.coAdm.id_mem X, h⟩, rfl⟩,
    fun h => ⟨⟨Factorisation.terminal, h, T.adm.id_mem Y⟩, rfl⟩⟩

end Factor

/-- The correspondences indexing `Φ^adm_{vert;adm}` have admissible horizontal legs: in `Type` with
`adm = isomorphisms`, `Bool → Unit` is horizontal but not a leg of `Corr(C)^adm_{vert;adm}`. -/
theorem not_admClasses_horiz :
    ¬ typeIsoTriple.admClasses.horiz (TypeCat.ofHom fun _ : Bool => ()) := fun h => by
  have : IsIso (TypeCat.ofHom fun _ : Bool => ()) := h
  exact bool_unit_not_injective ((isIso_iff_bijective _).1 this).1

/-- `Φ*_{co-adm}` sends an identity to `Φ` of the identity correspondence. -/
theorem starCoAdm_map_id {C : Type u} [Category.{v} C] {T : AdmissibleTriple C}
    (K : CoAdmissibleClass T) {S : Type*} [Bicategory S]
    (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S) (X : C) :
    (K.starCoAdm Φ).map (MorphismProperty.locHomOp K.coAdm (𝟙 X) (K.coAdm.id_mem X)) =
      Φ.map (𝟙 (⟨X⟩ : Corr K.coAdmTriple.toCorrespondenceClasses)) :=
  rfl

/-- `Φ!_adm` of a reversed admissible `γ : X → Y` is `Ψ` of the span `Y ←γ− X = X`: the
admissible map is the left (horizontal) leg, the identity the right (vertical) one. -/
theorem shriekAdm_map {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} {S : Type*}
    [Bicategory S] (Ψ : Corr T.admClasses ⥤ᵖ S) {X Y : C} (γ : X ⟶ Y) (h : T.adm γ) :
    (T.shriekAdm Ψ).map (MorphismProperty.locHomOp T.admClasses.horiz γ h) =
      Ψ.map (⟨⟨X, γ, 𝟙 X, h, T.vert.id_mem X⟩⟩ : (⟨Y⟩ : Corr T.admClasses) ⟶ ⟨X⟩) :=
  rfl

/-- `Φ*_{co-adm}` of a reversed co-admissible `ε : X → Y` is `Φ` of the span `Y ←ε− X = X`. -/
theorem starCoAdm_map {C : Type u} [Category.{v} C] {T : AdmissibleTriple C}
    (K : CoAdmissibleClass T) {S : Type*} [Bicategory S]
    (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S) {X Y : C} (ε : X ⟶ Y)
    (h : K.coAdm ε) :
    (K.starCoAdm Φ).map (MorphismProperty.locHomOp K.coAdm ε h) =
      Φ.map (⟨⟨X, ε, 𝟙 X, h, T.vert.id_mem X⟩⟩ :
        (⟨Y⟩ : Corr K.coAdmTriple.toCorrespondenceClasses) ⟶ ⟨X⟩) :=
  rfl

/-- The 2-cell `Φ*(ε₀) ≫ Φ(γ₁) ⟶ Φ(γ₀) ≫ Φ*(ε₁)` of a Cartesian square is always invertible;
the base-change condition concerns its mate, not the 2-cell itself. -/
theorem isIso_baseChangeTwoCell {C : Type u} [Category.{v} C] {T : AdmissibleTriple C}
    (K : CoAdmissibleClass T) {S : Type*} [Bicategory S]
    (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S) {X₀₁ X₀₀ X₁₁ X₁₀ : C}
    {ε₀ : X₀₁ ⟶ X₀₀} {γ₁ : X₀₁ ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀}
    (h : IsPullback ε₀ γ₁ γ₀ ε₁) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀)
    (hγ₁ : T.vert γ₁) : IsIso (K.baseChangeTwoCell Φ h hε₀ hε₁ hγ₀ hγ₁) := by
  unfold CoAdmissibleClass.baseChangeTwoCell
  dsimp only
  exact IsIso.comp_isIso' (Iso.isIso_inv _)
    (IsIso.comp_isIso' (Iso.isIso_hom (Φ.map₂Iso _)) (Iso.isIso_hom _))

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- Every `Φ^isom_{vert;co-adm}` into a locally discrete bicategory satisfies the condition. -/
theorem baseChangeCondition_locallyDiscrete {C : Type u} [Category.{v} C]
    {T : AdmissibleTriple C} (K : CoAdmissibleClass T) {D : Type*} [Category D]
    (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ LocallyDiscrete D) :
    K.BaseChangeCondition Φ :=
  fun _ _ _ _ _ _ _ _ h hε₀ hε₁ _ _ => by
    first
    | exact isBeckChevalley_of_locallyDiscrete _
    | exact isIso_baseChangeTwoCell K Φ h hε₀ hε₁ _ _

/-- A 2-morphism into `Set X` from pointwise inclusions. -/
def hom₂OfSub {C : Cat.{0, 0}} {X : Type} {F G : C ⟶ Cat.of (Set X)}
    (h : ∀ c, toSet (F.toFunctor.obj c) ⊆ toSet (G.toFunctor.obj c)) : F ⟶ G :=
  Cat.Hom₂.ofNatTrans { app := fun c => homOfSub (h c), naturality := fun _ _ _ => rfl }

/-- An invertible 2-morphism into `Set X` from pointwise equalities. -/
def isoOfSub {C : Cat.{0, 0}} {X : Type} {F G : C ⟶ Cat.of (Set X)}
    (h : ∀ c, toSet (F.toFunctor.obj c) = toSet (G.toFunctor.obj c)) : F ≅ G where
  hom := hom₂OfSub fun c => (h c).le
  inv := hom₂OfSub fun c => (h c).ge
  hom_inv_id := hom₂_eq _ _
  inv_hom_id := hom₂_eq _ _

/-- `S ↦ r '' (l ⁻¹' S)` for a correspondence `X ←l− Z −r→ Y` of `Type` with `l` a monomorphism. -/
def subsetMap {X Y : Corr monoClass.coAdmTriple.toCorrespondenceClasses} (s : X ⟶ Y) :
    Cat.of (Set X.obj) ⟶ Cat.of (Set Y.obj) :=
  (show Monotone fun S : Set X.obj => ⇑s.of.r '' (⇑s.of.l ⁻¹' S) from
    fun _ _ h => Set.image_mono (Set.preimage_mono h)).functor.toCatHom

/-- The subset model `Corr(Type; vert = ⊤, co-adm = monomorphisms) ⥤ᵖ Cat`: `X ↦ Set X` and
`(X ←l− Z −r→ Y) ↦ (S ↦ r '' (l ⁻¹' S))`. Its 2-morphisms are inclusions, not all invertible;
`mapComp` is the base change of images along the pullback of the inner legs, and every coherence
law holds because two 2-morphisms into a poset are equal. -/
noncomputable def subsetPseudofunctor :
    Corr monoClass.coAdmTriple.toCorrespondenceClasses ⥤ᵖ Cat.{0, 0} where
  obj X := Cat.of (Set X.obj)
  map s := subsetMap s
  map₂ {_ _ s t} η := hom₂OfSub fun S => by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(CoreHom.iso η).hom.hom z, ?_, ?_⟩
    · have e := ConcreteCategory.congr_hom (CoreHom.iso η).hom.hom_l z
      rw [ConcreteCategory.comp_apply] at e
      show _ ∈ toSet S
      rw [e]
      exact hz
    · have e := ConcreteCategory.congr_hom (CoreHom.iso η).hom.hom_r z
      rwa [ConcreteCategory.comp_apply] at e
  map₂_id := by intros; exact hom₂_eq _ _
  map₂_comp := by intros; exact hom₂_eq _ _
  mapId X := isoOfSub fun S => Set.image_id S
  mapComp s t := isoOfSub fun S => by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨pullback.snd s.of.r t.of.l p, ⟨pullback.fst s.of.r t.of.l p, hp, ?_⟩, rfl⟩
      exact ConcreteCategory.congr_hom (pullback.condition (f := s.of.r) (g := t.of.l)) p
    · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
      obtain ⟨p, hp₁, hp₂⟩ := Types.exists_of_isPullback (IsPullback.of_hasPullback s.of.r t.of.l)
        x y hxy
      refine ⟨p, ?_, ?_⟩
      · show s.of.l (pullback.fst s.of.r t.of.l p) ∈ toSet S
        rw [hp₁]; exact hx
      · change t.of.r (pullback.snd s.of.r t.of.l p) = _
        rw [hp₂]
  map₂_whisker_left := by intros; exact hom₂_eq _ _
  map₂_whisker_right := by intros; exact hom₂_eq _ _
  map₂_associator := by intros; exact hom₂_eq _ _
  map₂_left_unitor := by intros; exact hom₂_eq _ _
  map₂_right_unitor := by intros; exact hom₂_eq _ _

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- The subset model, a target with non-invertible 2-morphisms, satisfies the base-change
condition: for a Cartesian square with `ε₀, ε₁` monomorphisms and right adjoints `rᵢ` of
`γᵢ ''` (necessarily `γᵢ ⁻¹'`), the mate `ε₀ ⁻¹' (r₀ T) ⊆ r₁ (ε₁ ⁻¹' T)` is an inclusion that is an
equality, the reverse inclusion coming from the unit of `γ₀ '' ⊣ r₀`, the counit of `γ₁ '' ⊣ r₁`
and `ε₀ ≫ γ₀ = γ₁ ≫ ε₁`. -/
theorem baseChangeCondition_subset : monoClass.BaseChangeCondition subsetPseudofunctor :=
  fun X₀₁ X₀₀ X₁₁ X₁₀ ε₀ γ₁ γ₀ ε₁ h hε₀ hε₁ _ _ => by
    first
    | exact fun r₁ r₂ adj₁ adj₂ => isIso_of_subset (X := X₀₁) _ fun T => by
        intro p hp
        obtain ⟨b, hb, hbp⟩ := sub_of_hom (X := X₁₁) ((Adjunction.ofCat adj₂).counit.app
          (((monoClass.starCoAdm subsetPseudofunctor).map
            (MorphismProperty.locHomOp _ ε₁ hε₁)).toFunctor.obj T)) ⟨p, hp, rfl⟩
        change b = γ₁ p at hbp
        have hw := ConcreteCategory.congr_hom h.w p
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← hbp] at hw
        refine ⟨p, ?_, rfl⟩
        have h1 := sub_of_hom (X := X₀₀) ((Adjunction.ofCat adj₁).unit.app ({ε₀ p} : Set X₀₀)) rfl
        exact sub_of_hom (X := X₀₀) (r₁.toFunctor.map (homOfSub (X := X₁₀) (by
          rintro _ ⟨x, hx, rfl⟩
          change x = ε₀ p at hx
          change γ₀ x ∈ toSet T
          rw [hx, hw]
          exact hb))) h1
    | exact isIso_baseChangeTwoCell monoClass subsetPseudofunctor h hε₀ hε₁ _ _

/-- `Fin 2` with all maps vertical, horizontal and admissible. -/
abbrev finTriple : AdmissibleTriple (Fin 2) where
  vert := ⊤
  horiz := ⊤
  adm := ⊤
  adm_le_vert := le_rfl
  adm_le_horiz := le_rfl

/-- All maps of `Fin 2` (all monomorphisms, `Fin 2` being thin) as a co-admissible class. -/
def finClass : CoAdmissibleClass finTriple where
  coAdm := ⊤
  coAdm_le_horiz := le_rfl
  mono_of_adm_of_coAdm _ _ _ _ := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

/-- The value of the `Fin 2` model at `X`: `Fin 3` at `1`, the subposet `{0, 2} ≅ Fin 2` at `0`. -/
abbrev finObj (X : Fin 2) := {y : Fin 3 // y ≠ 1 ∨ X = 1}

/-- `y ↦ y`, except `1 ↦ 2` when the apex `Z` is `0`. -/
def finRound (Z : Fin 2) (y : Fin 3) : Fin 3 := if Z = 0 ∧ y = 1 then 2 else y

theorem finRound_mem : ∀ {Z Y : Fin 2}, Z ≤ Y → ∀ y : Fin 3, finRound Z y ≠ 1 ∨ Y = 1 := by
  unfold finRound; decide

theorem finRound_mono : ∀ (Z : Fin 2) (a b : Fin 3), a ≤ b → finRound Z a ≤ finRound Z b := by
  unfold finRound; decide

theorem finRound_self : ∀ (X : Fin 2) (y : Fin 3), y ≠ 1 ∨ X = 1 → finRound X y = y := by
  unfold finRound; decide

theorem finRound_comp : ∀ Z W P : Fin 2, P ≤ Z → P ≤ W → min Z W ≤ P → ∀ y : Fin 3,
    finRound W (finRound Z y) = finRound P y := by
  unfold finRound; decide

/-- Two 2-morphisms into a poset are equal. -/
theorem hom₂_eq_preorder {C : Cat.{0, 0}} {P : Type} [Preorder P] {F G : C ⟶ Cat.of P}
    (η θ : F ⟶ G) : η = θ := by
  cases η; cases θ; congr 1; ext; exact ULift.ext _ _ (Subsingleton.elim _ _)

/-- An object of `Cat.of P` as an element of `P`. -/
def asElem {P : Type} [Preorder P] (x : Cat.of P) : P := x

/-- A 2-morphism into a poset from pointwise inequalities. -/
def hom₂OfLE {C : Cat.{0, 0}} {P : Type} [Preorder P] {F G : C ⟶ Cat.of P}
    (h : ∀ c, asElem (F.toFunctor.obj c) ≤ asElem (G.toFunctor.obj c)) : F ⟶ G :=
  Cat.Hom₂.ofNatTrans { app := fun c => homOfLE (X := P) (h c), naturality := fun _ _ _ => rfl }

/-- An invertible 2-morphism into a poset from pointwise equalities. -/
def isoOfEq {C : Cat.{0, 0}} {P : Type} [Preorder P] {F G : C ⟶ Cat.of P}
    (h : ∀ c, asElem (F.toFunctor.obj c) = asElem (G.toFunctor.obj c)) : F ≅ G where
  hom := hom₂OfLE fun c => (h c).le
  inv := hom₂OfLE fun c => (h c).ge
  hom_inv_id := hom₂_eq_preorder _ _
  inv_hom_id := hom₂_eq_preorder _ _

/-- The functor `finObj X → finObj Y`, `y ↦ finRound Z y`, of a span `X ← Z → Y`. -/
def finFunctor (Z X Y : Fin 2) (h : Z ≤ Y) : Cat.of (finObj X) ⟶ Cat.of (finObj Y) :=
  (show Monotone fun y : finObj X => (⟨finRound Z y.1, finRound_mem h _⟩ : finObj Y) from
    fun _ _ hab => finRound_mono Z _ _ hab).functor.toCatHom

/-- The apex of a composite of spans in `Fin 2` is the minimum of the apexes. -/
theorem finSpan_comp_apex {X Y V : Fin 2} (s : Span (⊤ : MorphismProperty (Fin 2)) ⊤ X Y)
    (t : Span (⊤ : MorphismProperty (Fin 2)) ⊤ Y V) :
    (s.comp t).apex ≤ s.apex ∧ (s.comp t).apex ≤ t.apex ∧ min s.apex t.apex ≤ (s.comp t).apex :=
  ⟨leOfHom (pullback.fst s.r t.l), leOfHom (pullback.snd s.r t.l),
    leOfHom (pullback.lift (homOfLE (min_le_left _ _)) (homOfLE (min_le_right _ _))
      (Subsingleton.elim _ _))⟩

/-- The model `Corr(Fin 2; ⊤, ⊤) ⥤ᵖ Cat` of the base-change statement: `0 ↦ {0, 2}`,
`1 ↦ Fin 3`, and a span `X ← Z → Y` goes to `finRound Z`. So `Φ(0 ←0→ 1) = L` is the inclusion
`{0, 2} ⊆ Fin 3`, `Φ(1 ←0→ 0) = E` is `0 ↦ 0, 1 ↦ 2, 2 ↦ 2`, `E ∘ L = id`, and the spans with
apex `1` go to identities. Composites agree on the nose (the apex of a composite is the minimum),
and every coherence law holds because two 2-morphisms into a poset are equal. -/
noncomputable def finPseudofunctor :
    Corr finClass.coAdmTriple.toCorrespondenceClasses ⥤ᵖ Cat.{0, 0} where
  obj X := Cat.of (finObj X.obj)
  map s := finFunctor s.of.apex _ _ (leOfHom s.of.r)
  map₂ {_ _ s t} η := hom₂OfLE fun c => by
    have e : s.of.apex = t.of.apex :=
      le_antisymm (leOfHom (CoreHom.iso η).hom.hom) (leOfHom (CoreHom.iso η).inv.hom)
    show finRound s.of.apex c.1 ≤ finRound t.of.apex c.1
    rw [e]
  map₂_id := by intros; exact hom₂_eq_preorder _ _
  map₂_comp := by intros; exact hom₂_eq_preorder _ _
  mapId X := isoOfEq fun c => Subtype.ext (finRound_self X.obj c.1 c.2)
  mapComp s t := isoOfEq fun c => Subtype.ext (by
    obtain ⟨h₁, h₂, h₃⟩ := finSpan_comp_apex s.of t.of
    exact (finRound_comp _ _ _ h₁ h₂ h₃ c.1).symm)
  map₂_whisker_left := by intros; exact hom₂_eq_preorder _ _
  map₂_whisker_right := by intros; exact hom₂_eq_preorder _ _
  map₂_associator := by intros; exact hom₂_eq_preorder _ _
  map₂_left_unitor := by intros; exact hom₂_eq_preorder _ _
  map₂_right_unitor := by intros; exact hom₂_eq_preorder _ _

/-- The right adjoint `R` of `L = Φ(0 ⟶ 1)`: `0, 1 ↦ 0` and `2 ↦ 2`. -/
def finR : finObj 1 → finObj 0 := fun y => ⟨if y.1 = 2 then 2 else 0, by split_ifs <;> decide⟩

theorem finGC_L : GaloisConnection (fun y : finObj 0 => (⟨finRound 0 y.1,
    finRound_mem (Z := 0) (Y := 1) (by decide) _⟩ : finObj 1)) finR := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  change finRound 0 a ≤ b ↔ a ≤ (if b = 2 then 2 else 0)
  revert a b; unfold finRound; decide

theorem finGC_id : GaloisConnection
    (fun y : finObj 0 => (⟨finRound 0 y.1, finRound_mem (Z := 0) (Y := 0) le_rfl _⟩ : finObj 0))
    (fun y : finObj 0 => (⟨finRound 0 y.1, finRound_mem (Z := 0) (Y := 0) le_rfl _⟩ : finObj 0))
    := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  change finRound 0 a ≤ b ↔ a ≤ finRound 0 b
  revert a b; unfold finRound; decide

/-- Negative test: the `Fin 2` model fails the base-change condition. On the Cartesian square
`ε₀ = γ₁ = 𝟙 0`, `γ₀ = ε₁ = (0 ⟶ 1)`, `Φ(γ₀) = L` has the right adjoint `R`, `Φ(γ₁)` and
`Φ*(ε₀)` are the identity of `{0, 2}` and `Φ*(ε₁) = E`. The mate is a 2-morphism `R ⟶ E`, whose
component at `1` is `0 ≤ 2`; it has no inverse. -/
theorem not_baseChangeCondition_fin : ¬ finClass.BaseChangeCondition finPseudofunctor := by
  intro H
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have : Mono (homOfLE h01) := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  have hsq := IsKernelPair.id_of_mono (homOfLE h01)
  have h := H hsq trivial trivial trivial trivial _ _ finGC_L.adjunction.toCat
    finGC_id.adjunction.toCat
  obtain ⟨g, -, -⟩ := h.out
  have e : (2 : Fin 3) ≤ 0 :=
    leOfHom (X := finObj 0) (g.toNatTrans.app (⟨1, Or.inr rfl⟩ : finObj 1))
  exact absurd e (by decide)

section Diagrams

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} (K : CoAdmissibleClass T)

/-- The defect of Cartesianness of a Cartesian square is an isomorphism. -/
theorem defectIn_isomorphisms {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : CommSq fst snd f g) (hf : T.vert f) (hg : T.horiz g)
    (h : IsPullback fst snd f g) : T.DefectIn (MorphismProperty.isomorphisms C) sq hf hg := by
  unfold CorrespondenceClasses.DefectIn
  have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert) hg hf
  have := hasPullback_symmetry g f
  have e : CommSq.defect sq = h.isoPullback.hom :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
      ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
  change IsIso (CommSq.defect sq)
  rw [e]
  infer_instance

/-- A constant diagram is a factorization diagram. -/
theorem isFactorDiagram_const (m n : ℕ) (X : C) :
    K.IsFactorDiagram ((Functor.const (Fin (m + 1) × FactorShape n)).obj X) where
  vert_mem _ _ := T.vert.id_mem X
  coAdm_mem _ _ _ := K.coAdm.id_mem X
  adm_mem _ _ _ := T.adm.id_mem X
  defect_mem _ _ _ _ _ _ _ _ _ _ := by
    apply (fun _ _ f (_ : IsIso f) => ⟨T.adm.of_isIso f, K.coAdm.of_isIso f⟩ :
      MorphismProperty.isomorphisms C ≤ T.adm ⊓ K.coAdm)
    exact defectIn_isomorphisms (T := T) _ (T.vert.id_mem X) (T.horiz.id_mem X) IsPullback.of_id_fst

/-- The vertex `(1, 1)` of `FactorShape 1`. -/
def p₁₁ : FactorShape 1 := ⟨(op 1, op 1), le_rfl⟩

/-- The vertex `(0, 1)` of `FactorShape 1`. -/
def p₀₁ : FactorShape 1 := ⟨(op 0, op 1), by decide⟩

/-- The vertex `(0, 0)` of `FactorShape 1`. -/
def p₀₀ : FactorShape 1 := ⟨(op 0, op 0), le_rfl⟩

/-- The edge `(1, 1) → (0, 1)` (in `j`). -/
def e₁ : p₁₁ ⟶ p₀₁ := ObjectProperty.homMk ((homOfLE (by decide : (0 : Fin 2) ≤ 1)).op ×ₘ 𝟙 _)

/-- The edge `(0, 1) → (0, 0)` (in `k`). -/
def e₂ : p₀₁ ⟶ p₀₀ := ObjectProperty.homMk (𝟙 _ ×ₘ (homOfLE (by decide : (0 : Fin 2) ≤ 1)).op)

/-- The diagonal step `c_{i,1,1} → c_{i,0,1} → c_{i,0,0}` of a factorization diagram is an object
of `Factor(α)` for its composite `α`. -/
theorem IsFactorDiagram.factor {m : ℕ} {c : Fin (m + 1) × FactorShape 1 ⥤ C}
    (hc : K.IsFactorDiagram c) (i : Fin (m + 1)) :
    ∃ d : K.Factor (c.map (𝟙 i ×ₘ e₁) ≫ c.map (𝟙 i ×ₘ e₂)), d.obj.mid = c.obj (i, p₀₁) :=
  ⟨⟨⟨c.obj (i, p₀₁), c.map (𝟙 i ×ₘ e₁), c.map (𝟙 i ×ₘ e₂), rfl⟩, hc.coAdm_mem _ rfl rfl,
    hc.adm_mem _ rfl rfl⟩, rfl⟩

/-- A 1-morphism of `Factor_{m,n}(C)` restricts along the diagonal to an isomorphism. -/
theorem factorDiagram_isIso_diag {m n : ℕ} {X Y : K.FactorDiagram m n} (f : X ⟶ Y) :
    IsIso (Functor.whiskerLeft ((𝟭 _).prod (FactorShape.diag n)) f.hom.hom) :=
  have : ∀ x, IsIso ((Functor.whiskerLeft ((𝟭 _).prod (FactorShape.diag n)) f.hom.hom).app x) :=
    f.hom.property.2
  NatIso.isIso_of_isIso_app _

/-- GR's condition (4) is automatic when the maps in `i` are admissible: the defect `δ` of an
`i`–`j` square satisfies `δ ≫ pr₂ = c.map b ∈ adm` with `pr₂` a base change of an admissible map,
and `δ ≫ pr₁ = c.map a ∈ co-adm` with `pr₁` a base change of a co-admissible map. -/
theorem isFactorDiagram_of_adm {m n : ℕ} (c : Fin (m + 1) × FactorShape n ⥤ C)
    (hi : ∀ {x y : Fin (m + 1) × FactorShape n} (a : x ⟶ y), x.2 = y.2 → T.adm (c.map a))
    (hj : ∀ {x y : Fin (m + 1) × FactorShape n} (a : x ⟶ y), x.1 = y.1 →
      x.2.obj.2 = y.2.obj.2 → K.coAdm (c.map a))
    (hk : ∀ {x y : Fin (m + 1) × FactorShape n} (a : x ⟶ y), x.1 = y.1 →
      x.2.obj.1 = y.2.obj.1 → T.adm (c.map a)) :
    K.IsFactorDiagram c where
  vert_mem a h := T.adm_le_vert _ (hi a h)
  coAdm_mem := hj
  adm_mem := hk
  defect_mem {x y z t} a b b' a' ha₁ ha₂ hb' hx₁ hx₂ w := by
    unfold CorrespondenceClasses.DefectIn
    have hb'v : T.adm (c.map b') := hi b' hb'
    have ha'c : K.coAdm (c.map a') := hj a' ha₁ ha₂
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
      (K.coAdm_le_horiz _ ha'c) (T.adm_le_vert _ hb'v)
    have := hasPullback_symmetry (c.map a') (c.map b')
    have : T.adm.IsStableUnderBaseChangeAlong (c.map a') :=
      T.adm_isStableUnderBaseChangeAgainst_horiz.isStableUnderBaseChangeAlong _
        (K.coAdm_le_horiz _ ha'c)
    have : K.coAdm.IsStableUnderBaseChangeAlong (c.map b') :=
      K.coAdm_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _ (T.adm_le_vert _ hb'v)
    have hk' : x.2.obj.2 = y.2.obj.2 := by rw [hx₂, ha₂, hb']
    have := K.coAdm_hasOfPostcompProperty
    exact ⟨T.adm.of_postcomp (W' := T.adm) _ (pullback.snd (c.map b') (c.map a'))
        (MorphismProperty.pullback_snd _ _ hb'v)
        (by rw [CommSq.defect, pullback.lift_snd]; exact hi b hx₂),
      K.coAdm.of_postcomp (W' := K.coAdm) _ (pullback.fst (c.map b') (c.map a'))
        (MorphismProperty.pullback_fst _ _ ha'c)
        (by rw [CommSq.defect, pullback.lift_fst]; exact hj a hx₁ hk')⟩

/-- Each horizontal map of the grid `toDefGrid X` (the diagonal restriction of `X`) is the
composite of the co-admissible and the admissible step of `X`, so it has an object of `Factor`
through `c_{i,0,1}`. -/
theorem toDefGrid_horiz_factor {m : ℕ} (X : K.FactorDiagram m 1) (i : Fin (m + 1)) :
    ∃ d : K.Factor (((CoAdmissibleClass.FactorDiagram.toDefGrid K m 1).obj X).of.obj.map
      (𝟙 i ×ₘ (homOfLE (by decide : (0 : Fin 2) ≤ 1)).op)), d.obj.mid = X.obj.obj.obj (i, p₀₁) := by
  have e : ((CoAdmissibleClass.FactorDiagram.toDefGrid K m 1).obj X).of.obj.map
      (𝟙 i ×ₘ (homOfLE (by decide : (0 : Fin 2) ≤ 1)).op) =
      X.obj.obj.map (𝟙 i ×ₘ e₁) ≫ X.obj.obj.map (𝟙 i ×ₘ e₂) := by
    rw [← Functor.map_comp]
    exact congrArg X.obj.obj.map (Prod.hom_ext (Category.id_comp _).symm
      (ObjectProperty.hom_ext _ (Prod.hom_ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))))
  rw [e]
  exact IsFactorDiagram.factor K X.property i

/-- A constant diagram satisfies `IsDefGridVert`, i.e. it is an object of the `(m, n)` grid
category of `C` defined by that predicate. -/
theorem isDefGridVert_const (m n : ℕ) (X : C) :
    K.IsDefGridVert ((Functor.const ((Fin (m + 1))ᵒᵖ × (Fin (n + 1))ᵒᵖ)).obj X) :=
  ⟨fun _ _ => T.adm.id_mem X, fun _ _ => K.coAdm.id_mem X⟩

end Diagrams

/-- In `Type` with `adm = isomorphisms`, all maps form a co-admissible class. -/
def typeTopClass : CoAdmissibleClass typeIsoTriple where
  coAdm := ⊤
  coAdm_le_horiz := le_rfl
  mono_of_adm_of_coAdm _ _ f hf := by
    have : IsIso f := hf.1
    exact (inferInstance : Mono f)

/-- The constant factorization diagram at a point, `m = n = 0`, for `typeTopClass`: a degenerate
instance of `IsFactorDiagram`. -/
theorem isFactorDiagram_punit :
    typeTopClass.IsFactorDiagram ((Functor.const (Fin (0 + 1) × FactorShape 0)).obj PUnit) :=
  isFactorDiagram_const typeTopClass 0 0 PUnit

/-- The functor `([1]ᵒᵖ × [1]ᵒᵖ)_{≥dgnl} → [1]`, `(j, k) ↦ 1 - j`: it sends the map in `j` to
`0 ⟶ 1` and the maps in `k` to identities. -/
def jShape : FactorShape 1 ⥤ Fin 2 where
  obj x := x.obj.1.unop.rev
  map a := homOfLE (Fin.rev_le_rev.2 (leOfHom a.hom.1.unop))

/-- A map of `Fin (m + 1) × FactorShape 1` whose image under `jShape` is between equal objects is
sent to an isomorphism by any functor through `Prod.snd ⋙ jShape`. -/
theorem isIso_map_jShape {D : Type*} [Category D] {m : ℕ} (F : Fin 2 ⥤ D)
    {x y : Fin (m + 1) × FactorShape 1} (a : x ⟶ y) (h : x.2.obj.1 = y.2.obj.1) :
    IsIso ((Prod.snd _ _ ⋙ jShape ⋙ F).map a) := by
  have e : jShape.obj x.2 = jShape.obj y.2 := congrArg (fun j => (Opposite.unop j).rev) h
  change IsIso (F.map (jShape.map a.2))
  rw [show jShape.map a.2 = eqToHom e from Subsingleton.elim _ _, eqToHom_map]
  infer_instance

/-- GR's factorization diagram on `[0] × ([1]ᵒᵖ × [1]ᵒᵖ)_{≥dgnl}` with co-admissible step
`Bool → Unit` and admissible step `𝟙 Unit`, for `typeTopClass`. -/
def grDiag : Fin (0 + 1) × FactorShape 1 ⥤ Type :=
  Prod.snd _ _ ⋙ jShape ⋙ ComposableArrows.mk₁ (TypeCat.ofHom fun _ : Bool => ())

/-- A GR factorization diagram whose co-admissible step `Bool → Unit` is not a monomorphism is an
`IsFactorDiagram` (GR's (1)–(4) hold; `m = 0` leaves only degenerate `i`–`j` squares). -/
theorem isFactorDiagram_grDiag : typeTopClass.IsFactorDiagram grDiag :=
  isFactorDiagram_of_adm typeTopClass grDiag
    (fun a h => isIso_map_jShape _ a (congrArg (fun x => x.obj.1) h))
    (fun _ _ _ => trivial)
    (fun a _ h => isIso_map_jShape _ a h)

/-- Negative test: not every map of a factorization diagram lies in `adm ∩ co-adm`; the
co-admissible step of `grDiag` is `Bool → Unit`, which is not an isomorphism. -/
theorem not_isFactorDiagram_map_mem :
    ¬ ∀ (c : Fin (0 + 1) × FactorShape 1 ⥤ Type), typeTopClass.IsFactorDiagram c →
      ∀ {x y : Fin (0 + 1) × FactorShape 1} (b : x ⟶ y),
        (typeIsoTriple.adm ⊓ typeTopClass.coAdm) (c.map b) := fun h => by
  have hi : IsIso (TypeCat.ofHom fun _ : Bool => ()) :=
    (h grDiag isFactorDiagram_grDiag (𝟙 (0 : Fin (0 + 1)) ×ₘ e₁)).1
  exact bool_unit_not_injective ((isIso_iff_bijective _).1 hi).1

/-- The diagram `Bool → Unit` on `[0]ᵒᵖ × [1]ᵒᵖ`, varying in `j`. -/
def boolUnitDiagram : (Fin 1)ᵒᵖ × (Fin 2)ᵒᵖ ⥤ Type :=
  Prod.snd _ _ ⋙ (ComposableArrows.mk₁ (Quiver.Hom.op (TypeCat.ofHom fun _ : Bool => ()))).leftOp

/-- The map of `boolUnitDiagram` in the `j` direction is not admissible, so the diagram does not
satisfy `IsDefGridVert` (for the `(0, 1)` grid category). -/
theorem not_isDefGridVert_boolUnit : ¬ typeTopClass.IsDefGridVert boolUnitDiagram := fun h => by
  have hi : IsIso (boolUnitDiagram.map ((𝟙 (op (0 : Fin 1))) ×ₘ
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)).op)) := h.adm_mem _ rfl
  have hb := ((isIso_iff_bijective _).1 hi).1
  exact absurd (show (true : Bool) = false from
    hb (a₁ := true) (a₂ := false) (Subsingleton.elim (α := Unit) _ _)) (by decide)

/-- In `Type` with `adm = isomorphisms`, the map of constant diagrams `Bool → Unit` is a generating
1-morphism of the `(0, 0)` grid category (`defGridVertHom`): its components are vertical but not
admissible, and its squares are Cartesian. -/
theorem defGridVertHom_const_boolUnit :
    typeTopClass.defGridVertHom 0 0 ((Functor.const _).map (TypeCat.ofHom fun _ : Bool => ())) :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => by
    apply (fun _ _ f (_ : IsIso f) =>
        ⟨typeIsoTriple.adm.of_isIso f, typeTopClass.coAdm.of_isIso f⟩ :
      MorphismProperty.isomorphisms (Type) ≤ typeIsoTriple.adm ⊓ typeTopClass.coAdm)
    exact defectIn_isomorphisms (T := typeIsoTriple) _ trivial trivial IsPullback.of_id_fst⟩

end CategoryTheory.CoAdmissibleSanity
