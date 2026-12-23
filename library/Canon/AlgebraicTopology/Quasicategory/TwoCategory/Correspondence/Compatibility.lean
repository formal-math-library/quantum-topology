import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic

universe v u w w' w'' u₁ v₁ w₁

open CategoryTheory Limits Opposite Bicategory Pseudofunctor Pseudofunctor.StrongTrans

namespace ComplementaryLemmas

section KanExtension

variable {B B' : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.{w₁, v₁} B'] {S : Type w}
  [Bicategory.{w', w''} S]

/-- `α ↦ α|_F ∘ η : Nat(Ψ, Ψ') → Nat(Φ, Ψ' ∘ F)`, for `η : Φ → Ψ ∘ F`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.6.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
@[simps]
def precompUnit {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ S} {Ψ : B' ⥤ᵖ S} (η : Φ ⟶ F.comp Ψ)
    (Ψ' : B' ⥤ᵖ S) : (Ψ ⟶ Ψ') ⥤ (Φ ⟶ F.comp Ψ') where
  obj α := η ≫ α.precomp F
  map Γ := StrongTrans.whiskerLeft η ⟨Γ.as.precomp F⟩
  map_id _ := by ext; exact whiskerLeft_id _ _
  map_comp _ _ := by ext; exact whiskerLeft_comp _ _ _

/-- `(Ψ, η : Φ → Ψ ∘ F)` is a *left Kan extension* of `Φ` along `F`: for every `Ψ'` the map of
spaces `Maps(Ψ, Ψ') → Maps(Φ, Ψ' ∘ F)`, `α ↦ α|_F ∘ η`, is an equivalence (on cores). This is the
mirror image of `Pseudofunctor.IsRightKanExtension`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.6.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
def IsLeftKanExtension {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ S} {Ψ : B' ⥤ᵖ S} (η : Φ ⟶ F.comp Ψ) : Prop :=
  ∀ Ψ' : B' ⥤ᵖ S, (precompUnit η Ψ').core.IsEquivalence

end KanExtension

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {S : Type w} [Bicategory.{w', w''} S]

/-- The functor `F_Q : C_P → D_Q` of a functor `F : C → D` that maps the class `P` into `Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
def wideMap {P : MorphismProperty C} {Q : MorphismProperty D} [P.IsMultiplicative]
    [Q.IsMultiplicative] (F : C ⥤ D) (h : P ≤ Q.inverseImage F) :
    WideSubcategory P ⥤ WideSubcategory Q where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨F.map f.1, h _ f.2⟩
  map_id _ := WideSubcategory.hom_ext _ (F.map_id _)
  map_comp _ _ := WideSubcategory.hom_ext _ (F.map_comp _ _)

section Restriction

variable {P P' : MorphismProperty C} {Q Q' : MorphismProperty D} [P.IsMultiplicative]
  [Q.IsMultiplicative] [P'.IsMultiplicative] [Q'.IsMultiplicative] {F : C ⥤ D}

set_option backward.isDefEq.respectTransparency false in
/-- The restriction `Φ|_{C_{P'}} → Ψ|_{D_{Q'}} ∘ F` of a natural transformation
`Φ → Ψ ∘ F` of functors on `C_P`, for `P' ≤ P` and `Q' ≤ Q`; it has the same components.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.6.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
def restrictUnit {h : P ≤ Q.inverseImage F} (h' : P' ≤ Q'.inverseImage F) (hP : P' ≤ P)
    (hQ : Q' ≤ Q) {Φ : LocallyDiscrete (WideSubcategory P) ⥤ᵖ S}
    {Ψ : LocallyDiscrete (WideSubcategory Q) ⥤ᵖ S}
    (η : Φ ⟶ (wideMap F h).toPseudofunctor.comp Ψ) :
    (wideMap (𝟭 C) hP).toPseudofunctor.comp Φ ⟶
      (wideMap F h').toPseudofunctor.comp ((wideMap (𝟭 D) hQ).toPseudofunctor.comp Ψ) where
  app a := η.app ((wideMap (𝟭 C) hP).toPseudofunctor.obj a)
  naturality f := η.naturality ((wideMap (𝟭 C) hP).toPseudofunctor.map f)
  naturality_naturality θ := η.naturality_naturality ((wideMap (𝟭 C) hP).toPseudofunctor.map₂ θ)
  naturality_id a := by
    refine Eq.trans ?_ ((η.precomp (wideMap (𝟭 C) hP).toPseudofunctor).naturality_id a)
    refine congrArg (fun z => _ ≫ _ ◁ z) ?_
    change Ψ.map₂ _ ≫ Ψ.map₂ _ ≫ _ = Ψ.map₂ _ ≫ Ψ.map₂ _ ≫ _
    rw [← Ψ.map₂_comp_assoc, ← Ψ.map₂_comp_assoc]
    exact congrArg (fun z => Ψ.map₂ z ≫ _) (Subsingleton.elim _ _)
  naturality_comp f g := by
    refine Eq.trans ?_ ((η.precomp (wideMap (𝟭 C) hP).toPseudofunctor).naturality_comp f g)
    refine congrArg (fun z => _ ≫ _ ◁ z) ?_
    change Ψ.map₂ _ ≫ Ψ.map₂ _ ≫ _ = Ψ.map₂ _ ≫ Ψ.map₂ _ ≫ _
    rw [← Ψ.map₂_comp_assoc, ← Ψ.map₂_comp_assoc]
    exact congrArg (fun z => Ψ.map₂ z ≫ _) (Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction `Ψ|_{D_{Q'}} ∘ F → Φ|_{C_{P'}}` of a natural transformation `Ψ ∘ F → Φ` of
functors on `(C_P)^op`, for `P' ≤ P` and `Q' ≤ Q`; it has the same components.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.6.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
def restrictCounit {h : P ≤ Q.inverseImage F} (h' : P' ≤ Q'.inverseImage F) (hP : P' ≤ P)
    (hQ : Q' ≤ Q) {Φ : LocallyDiscrete (WideSubcategory P)ᵒᵖ ⥤ᵖ S}
    {Ψ : LocallyDiscrete (WideSubcategory Q)ᵒᵖ ⥤ᵖ S}
    (ε : (wideMap F h).op.toPseudofunctor.comp Ψ ⟶ Φ) :
    (wideMap F h').op.toPseudofunctor.comp ((wideMap (𝟭 D) hQ).op.toPseudofunctor.comp Ψ) ⟶
      (wideMap (𝟭 C) hP).op.toPseudofunctor.comp Φ where
  app a := ε.app ((wideMap (𝟭 C) hP).op.toPseudofunctor.obj a)
  naturality f := ε.naturality ((wideMap (𝟭 C) hP).op.toPseudofunctor.map f)
  naturality_naturality θ :=
    ε.naturality_naturality ((wideMap (𝟭 C) hP).op.toPseudofunctor.map₂ θ)
  naturality_id a := by
    refine ((ε.precomp (wideMap (𝟭 C) hP).op.toPseudofunctor).naturality_id a).trans ?_
    refine congrArg (fun z => z ▷ _ ≫ _) ?_
    change Ψ.map₂ _ ≫ Ψ.map₂ _ ≫ _ = Ψ.map₂ _ ≫ Ψ.map₂ _ ≫ _
    rw [← Ψ.map₂_comp_assoc, ← Ψ.map₂_comp_assoc]
    exact congrArg (fun z => Ψ.map₂ z ≫ _) (Subsingleton.elim _ _)
  naturality_comp f g := by
    refine ((ε.precomp (wideMap (𝟭 C) hP).op.toPseudofunctor).naturality_comp f g).trans ?_
    refine congrArg (fun z => z ▷ _ ≫ _) ?_
    change Ψ.map₂ _ ≫ Ψ.map₂ _ ≫ _ = Ψ.map₂ _ ≫ Ψ.map₂ _ ≫ _
    rw [← Ψ.map₂_comp_assoc, ← Ψ.map₂_comp_assoc]
    exact congrArg (fun z => Ψ.map₂ z ≫ _) (Subsingleton.elim _ _)

end Restriction

variable {T : AdmissibleTriple C} {T' : AdmissibleTriple D} {F : C ⥤ D}

/-- `(D_adm)_{/d} ×_{D_adm} C_adm`: the objects `c` of `C` with a map `F c → d` in `adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.7.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
abbrev AdmOver (h : T.adm ≤ T'.adm.inverseImage F) (d : D) :=
  CostructuredArrow (wideMap F h) (⟨d⟩ : WideSubcategory T'.adm)

/-- The map `F c → d` of an object of `AdmOver h d`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.7.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
def AdmOver.arrow {h : T.adm ≤ T'.adm.inverseImage F} {d : D} (x : AdmOver h d) :
    F.obj x.left.obj ⟶ d :=
  x.hom.1

variable [HasPullbacks D]

/-- The functor `(c, F c → d) ↦ d' ×_d F c` to `D_adm` of a map `g : d' → d` along which `adm` is
stable under base change.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.7.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
noncomputable def admOverPullback (h : T.adm ≤ T'.adm.inverseImage F) {d' d : D} (g : d' ⟶ d)
    [T'.adm.IsStableUnderBaseChangeAlong g] : AdmOver h d ⥤ WideSubcategory T'.adm where
  obj x := ⟨pullback g x.arrow⟩
  map {x y} φ :=
    have w : F.map φ.left.1 ≫ y.arrow = x.arrow :=
      congrArg InducedWideCategory.Hom.hom (CostructuredArrow.w φ)
    ⟨pullback.lift (pullback.fst g x.arrow) (pullback.snd g x.arrow ≫ F.map φ.left.1)
        (by rw [Category.assoc, w, pullback.condition]),
      T'.adm.of_postcomp (W' := T'.adm) _ (pullback.fst g y.arrow)
        (MorphismProperty.pullback_fst _ _ y.hom.2) (by
          rw [pullback.lift_fst]
          exact MorphismProperty.pullback_fst _ _ x.hom.2)⟩
  map_id x := WideSubcategory.hom_ext _ (pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
    ((pullback.lift_snd _ _ _).trans ((congrArg _ (F.map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))))
  map_comp {x y z} φ ψ := WideSubcategory.hom_ext _ (pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans (by
      erw [Category.assoc, pullback.lift_fst, pullback.lift_fst]))
    ((pullback.lift_snd _ _ _).trans (by
      erw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        ← F.map_comp]
      rfl)))

/-- The functor `admOverPullback` with the cocone of the projections `d' ×_d F c → d'`, as a functor
on `AdmOver h d` with a terminal object added, whose value is `d'`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.7.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
noncomputable def admOverCocone (h : T.adm ≤ T'.adm.inverseImage F) {d' d : D} (g : d' ⟶ d)
    [T'.adm.IsStableUnderBaseChangeAlong g] :
    WithTerminal (AdmOver h d) ⥤ WideSubcategory T'.adm :=
  WithTerminal.lift (Z := ⟨d'⟩) (admOverPullback h g)
    (fun x => ⟨pullback.fst g x.arrow, MorphismProperty.pullback_fst _ _ x.hom.2⟩)
    (fun _ _ _ => WideSubcategory.hom_ext _ (pullback.lift_fst _ _ _))

end ComplementaryLemmas

namespace CategoryTheory

open ComplementaryLemmas

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [HasPullbacks D] {S : Type w}
  [Bicategory.{w', w''} S] {T : AdmissibleTriple C} {T' : AdmissibleTriple D}

/-- GR's conditions (1)–(4) of §1.1.6 and (∗) of §1.1.7 on a functor `Φ` out of `Corr(C)` and a
functor `F : C → D` that preserves the classes `vert`, `horiz` and `adm`. `(ΨVert, η)` is a left Kan
extension of `Φ|_{C_vert}` along `F_vert`, and `(ΨHorizShriek, ε)` is a right Kan extension of
`Φ^! = Φ|_{(C_horiz)^op}` along `(F_horiz)^op`. The conditions are:
(1) `Ψ_vert` is left Beck–Chevalley for `adm ⊆ vert`;
(2) `Ψ_adm → Ψ_vert|_{D_adm}` is an isomorphism, that is: `Ψ_vert|_{D_adm}` is itself a left Kan
extension of `Φ|_{C_adm}` along `F_adm`;
(3) `Ψ^!_horiz` is right Beck–Chevalley for `adm ⊆ horiz`: `Ψ^!(α)` is a right adjoint for
`α ∈ adm`, and the inverse mate of each Cartesian square is invertible;
(4) `Ψ^!_horiz|_{(D_adm)^op} → Ψ^!_adm` is an isomorphism, that is: `Ψ^!_horiz|_{(D_adm)^op}` is
itself a right Kan extension of `Φ^!|_{(C_adm)^op}` along `(F_adm)^op`;
(∗) for `g : d' → d` the maps `Ψ_adm(d' ×_d F c) → Ψ_adm(d')` exhibit `Ψ_adm(d')` as the colimit
over the `c ∈ C` with a map `F c → d` in `adm`.
`C` and `D` are ordinary categories and `S` is an ordinary bicategory. `Φ` is given on the
(2,1)-category `Corr(C)` only, since no condition involves the admissible 2-morphisms. GR state (∗)
for all `g`; here `g` is a map along which `adm` is stable under base change (all vertical and all
horizontal ones are), since the maps in (∗) have to lie in `adm`. GR's standing assumptions on `F`
(§1.1.1–1.1.3: full faithfulness, '2 out of 3', and a map `F c → d` in `adm` for every `d`) are not
part of this notion.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.6-1.1.7.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
structure BivariantExtensionCompatibility (F : C ⥤ D)
    (hF : T.Preserves T'.toCorrespondenceClasses F) (hadm : T.adm ≤ T'.adm.inverseImage F)
    (Φ : Corr T.toCorrespondenceClasses ⥤ᵖ S)
    {ΨVert : LocallyDiscrete (WideSubcategory T'.vert) ⥤ᵖ S}
    {ΨHorizShriek : LocallyDiscrete (WideSubcategory T'.horiz)ᵒᵖ ⥤ᵖ S}
    (η : Corr.restrictVert Φ ⟶
      (wideMap (P := T.vert) F fun _ _ _ => hF.map_vert).toPseudofunctor.comp ΨVert)
    (ε : (wideMap (P := T.horiz) F fun _ _ _ => hF.map_horiz).op.toPseudofunctor.comp
      ΨHorizShriek ⟶ Corr.restrictShriek Φ) : Prop where
  isLeftKanExtension : IsLeftKanExtension η
  isRightKanExtension : IsRightKanExtension ε
  isLeftBeckChevalley : ΨVert.IsLeftBeckChevalley T'.adm T'.adm_le_vert
  isLeftKanExtension_adm : IsLeftKanExtension (restrictUnit hadm T.adm_le_vert T'.adm_le_vert η)
  isRightAdjoint {X Y : D} (α : X ⟶ Y) (hα : T'.adm α) :
    IsRightAdjoint (ΨHorizShriek.map (T'.horiz.locHomOp α (T'.adm_le_horiz _ hα)))
  isBeckChevalley_shriek {X₀₁ X₀₀ X₁₁ X₁₀ : D} {α₀ : X₀₁ ⟶ X₀₀} {β₁ : X₀₁ ⟶ X₁₁}
    {β₀ : X₀₀ ⟶ X₁₀} {α₁ : X₁₁ ⟶ X₁₀} (h : IsPullback α₀ β₁ β₀ α₁) (hα₀ : T'.adm α₀)
    (hα₁ : T'.adm α₁) (hβ₀ : T'.horiz β₀) (hβ₁ : T'.horiz β₁) {l₀ l₁}
    (adj₀ : l₀ ⊣ ΨHorizShriek.map (T'.horiz.locHomOp α₀ (T'.adm_le_horiz _ hα₀)))
    (adj₁ : l₁ ⊣ ΨHorizShriek.map (T'.horiz.locHomOp α₁ (T'.adm_le_horiz _ hα₁))) :
    IsIso ((Bicategory.mateEquiv adj₁ adj₀).symm (ΨHorizShriek.isoMapOfCommSq
      (CommSq.toLoc ⟨Quiver.Hom.unop_inj (WideSubcategory.hom_ext _ h.w.symm)⟩ :
        CommSq (T'.horiz.locHomOp α₁ _) (T'.horiz.locHomOp β₀ hβ₀) (T'.horiz.locHomOp β₁ hβ₁)
          (T'.horiz.locHomOp α₀ _))).hom)
  isRightKanExtension_adm :
    IsRightKanExtension (restrictCounit hadm T.adm_le_horiz T'.adm_le_horiz ε)
  isColimit {d' d : D} (g : d' ⟶ d) [T'.adm.IsStableUnderBaseChangeAlong g] :
    IsLeftKanExtension (𝟙 (WithTerminal.incl.toPseudofunctor.comp
      ((admOverCocone hadm g).toPseudofunctor.comp
        ((wideMap (𝟭 D) T'.adm_le_vert).toPseudofunctor.comp ΨVert))))

end CategoryTheory
