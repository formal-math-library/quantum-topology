import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.GridMaps
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.Category.Factorisation

universe v u w w' w''

open CategoryTheory Limits Opposite Bicategory CategoryTheory.Prod

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {S : Type w} [Bicategory.{w', w''} S]

/-- A square `θ : g ≫ l₂ ⟶ l₁ ≫ h` satisfies the Beck–Chevalley condition if its mate
`r₁ ≫ g ⟶ h ≫ r₂` is an isomorphism for all adjunctions `l₁ ⊣ r₁` and `l₂ ⊣ r₂`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, Definition 3.1.2.
Catalogue: ht-def-beck-chevalley-condition-2. -/
def Bicategory.IsBeckChevalley {a b c d : S} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b}
    {l₂ : c ⟶ d} (θ : g ≫ l₂ ⟶ l₁ ≫ h) : Prop :=
  ∀ (r₁ : b ⟶ a) (r₂ : d ⟶ c) (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂), IsIso (mateEquiv adj₁ adj₂ θ)

/-- The 1-morphism of `LocallyDiscrete (WideSubcategory W)` given by a map `f` in `W`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, Definition 3.1.2.
Catalogue: ht-def-beck-chevalley-condition-2. -/
abbrev MorphismProperty.locHom (W : MorphismProperty C) [W.IsMultiplicative] {X Y : C}
    (f : X ⟶ Y) (hf : W f) :
    LocallyDiscrete.mk (⟨X⟩ : WideSubcategory W) ⟶ LocallyDiscrete.mk ⟨Y⟩ :=
  Quiver.Hom.toLoc ⟨f, hf⟩

/-- The 1-morphism of `LocallyDiscrete (WideSubcategory W)ᵒᵖ` given by a map `f` in `W`, reversed.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.2.1, unnumbered.
Catalogue: ht-not-notation-co-adm-adm-for-the-restrictions-of-a-correspondence. -/
abbrev MorphismProperty.locHomOp (W : MorphismProperty C) [W.IsMultiplicative] {X Y : C}
    (f : X ⟶ Y) (hf : W f) :
    LocallyDiscrete.mk (Opposite.op (⟨Y⟩ : WideSubcategory W)) ⟶
      LocallyDiscrete.mk (Opposite.op ⟨X⟩) :=
  Quiver.Hom.toLoc (Quiver.Hom.op (⟨f, hf⟩ : (⟨X⟩ : WideSubcategory W) ⟶ ⟨Y⟩))

/-- The left Beck–Chevalley condition on `Φ : C_W → S` with respect to `P ⊆ W` (GR: `W = vert`,
`P = horiz`): every `Φ(α)`, `α ∈ P`, is a left adjoint, with right adjoint `Φ^!(α)`, and for
every commutative square as in the source with `α₀, α₁ ∈ P`, `β₀, β₁ ∈ W` the 2-morphism
`Φ(β₁) ∘ Φ^!(α₀) → Φ^!(α₁) ∘ Φ(β₀)`, the mate of `Φ(α₁) ∘ Φ(β₁) ≃ Φ(β₀) ∘ Φ(α₀)`, is an
isomorphism.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, Definition 3.1.2.
Catalogue: ht-def-beck-chevalley-condition-2. -/
structure Pseudofunctor.IsLeftBeckChevalley {W : MorphismProperty C} [W.IsMultiplicative]
    (P : MorphismProperty C) (hP : P ≤ W) (Φ : LocallyDiscrete (WideSubcategory W) ⥤ᵖ S) :
    Prop where
  isLeftAdjoint {X Y : C} (α : X ⟶ Y) (hα : P α) : IsLeftAdjoint (Φ.map (W.locHom α (hP _ hα)))
  isBeckChevalley {X₀₁ X₀₀ X₁₁ X₁₀ : C} {α₀ : X₀₁ ⟶ X₀₀} {β₁ : X₀₁ ⟶ X₁₁} {β₀ : X₀₀ ⟶ X₁₀}
    {α₁ : X₁₁ ⟶ X₁₀} (h : IsPullback α₀ β₁ β₀ α₁) (hα₀ : P α₀) (hα₁ : P α₁) (hβ₀ : W β₀)
    (hβ₁ : W β₁) : IsBeckChevalley (Φ.isoMapOfCommSq (t := W.locHom β₁ hβ₁)
      (l := W.locHom α₀ (hP _ hα₀)) (r := W.locHom α₁ (hP _ hα₁)) (b := W.locHom β₀ hβ₀)
      (CommSq.toLoc ⟨WideSubcategory.hom_ext W h.w.symm⟩)).hom

/-- The defect of Cartesianness of a commutative square with vertical right leg `f` and
horizontal bottom leg `g` lies in `Q`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.1, unnumbered.
Catalogue: ht-def-bi-simplicial-category-of-admissible-co-admissible-grids-def. -/
def CorrespondenceClasses.DefectIn (K : CorrespondenceClasses C) (Q : MorphismProperty C)
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : CommSq fst snd f g)
    (hf : K.vert f) (hg : K.horiz g) : Prop :=
  haveI := hasPullback_ofHasPullbacksAgainst (P := K.horiz) (P' := K.vert) hg hf
  haveI := hasPullback_symmetry g f
  Q (CommSq.defect sq)

/-- A co-admissible class `co-adm ⊆ horiz` for `(vert, horiz, adm)`: `(vert, co-adm, isom)`
satisfies the axioms of §1.1.1, `horiz` and `co-adm` have the 2-out-of-3 property (if `β₁` and
`β₁ ∘ β₂` lie in the class, so does `β₂`), and every map in `adm ∩ co-adm` is a monomorphism.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.1.1-5.1.2, unnumbered.
Catalogue: ht-def-co-admissible-class-co-adm-compatible-with-adm. -/
structure CoAdmissibleClass (T : AdmissibleTriple C) where
  /-- The co-admissible maps `co-adm`. -/
  coAdm : MorphismProperty C
  /-- Co-admissible maps are horizontal. -/
  coAdm_le_horiz : coAdm ≤ T.horiz
  /-- Co-admissible maps contain the identities and are closed under composition. -/
  [coAdm_isMultiplicative : coAdm.IsMultiplicative]
  /-- Co-admissible maps are closed under isomorphism. -/
  [coAdm_respectsIso : coAdm.RespectsIso]
  /-- The base change of a co-admissible map along a vertical map is co-admissible. -/
  [coAdm_isStableUnderBaseChangeAgainst : coAdm.IsStableUnderBaseChangeAgainst T.vert]
  /-- 2-out-of-3 for `horiz`. -/
  [horiz_hasOfPostcompProperty : T.horiz.HasOfPostcompProperty T.horiz]
  /-- 2-out-of-3 for `co-adm`. -/
  [coAdm_hasOfPostcompProperty : coAdm.HasOfPostcompProperty coAdm]
  /-- Maps both admissible and co-admissible are monomorphisms. -/
  mono_of_adm_of_coAdm : T.adm ⊓ coAdm ≤ MorphismProperty.monomorphisms C

attribute [instance] CoAdmissibleClass.coAdm_isMultiplicative CoAdmissibleClass.coAdm_respectsIso
  CoAdmissibleClass.coAdm_isStableUnderBaseChangeAgainst

/-- The classes `(vert, adm)`, indexing `Corr(C)^adm_{vert;adm}`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.2.1, unnumbered.
Catalogue: ht-not-notation-co-adm-adm-for-the-restrictions-of-a-correspondence. -/
def AdmissibleTriple.admClasses (T : AdmissibleTriple C) : CorrespondenceClasses C where
  vert := T.vert
  horiz := T.adm
  horiz_hasPullbacksAgainst := ⟨fun _ _ _ hf => ⟨fun _ hg =>
    hasPullback_ofHasPullbacksAgainst (P := T.horiz) (T.adm_le_horiz _ hg) hf⟩⟩
  vert_isStableUnderBaseChangeAgainst := ⟨fun _ _ f hf =>
    T.vert_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong f (T.adm_le_horiz _ hf)⟩

/-- `Φ!_adm := Φ^adm_{vert;adm}|_{(C_adm)^op}`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.2.1, unnumbered.
Catalogue: ht-not-notation-co-adm-adm-for-the-restrictions-of-a-correspondence. -/
noncomputable def AdmissibleTriple.shriekAdm {T : AdmissibleTriple C}
    (Ψ : Corr T.admClasses ⥤ᵖ S) : LocallyDiscrete (WideSubcategory T.admClasses.horiz)ᵒᵖ ⥤ᵖ S :=
  (Corr.horizFunctor T.admClasses.horiz le_rfl).comp Ψ

namespace CoAdmissibleClass

variable {T : AdmissibleTriple C} (K : CoAdmissibleClass T)

/-- The admissible triple `(vert, co-adm, isom)`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.1.1-5.1.2, unnumbered.
Catalogue: ht-def-co-admissible-class-co-adm-compatible-with-adm. -/
def coAdmTriple : AdmissibleTriple C where
  vert := T.vert
  horiz := K.coAdm
  horiz_hasPullbacksAgainst := ⟨fun _ _ _ hf => ⟨fun _ hg =>
    hasPullback_ofHasPullbacksAgainst (P := T.horiz) (K.coAdm_le_horiz _ hg) hf⟩⟩
  vert_isStableUnderBaseChangeAgainst := ⟨fun _ _ f hf =>
    T.vert_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong f (K.coAdm_le_horiz _ hf)⟩
  adm := MorphismProperty.isomorphisms C
  adm_le_vert _ _ f (_ : IsIso f) := T.vert.of_isIso f
  adm_le_horiz _ _ f (_ : IsIso f) := K.coAdm.of_isIso f

/-- `Φ*_{co-adm}`: the restriction of `Φ` to the opposite of the wide subcategory of
co-admissible maps (and `Φ` is `Corr.restrictVert`).
It is `Corr.restrictShriek` for the admissible triple `(vert, co-adm, isom)` (`coAdmTriple`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.2.1, unnumbered.
Catalogue: ht-not-notation-co-adm-adm-for-the-restrictions-of-a-correspondence. -/
noncomputable def starCoAdm (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S) :
    LocallyDiscrete (WideSubcategory K.coAdm)ᵒᵖ ⥤ᵖ S :=
  Corr.restrictShriek (T := K.coAdmTriple) Φ

/-- The isomorphism `Φ(γ₁) ∘ Φ*(ε₀) ≃ Φ*(ε₁) ∘ Φ(γ₀)` of a Cartesian square
`IsPullback ε₀ γ₁ γ₀ ε₁`: both sides are `Φ` of the correspondence `X₀₀ ← X₀₁ → X₁₁`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.2.2, unnumbered.
Catalogue: ht-def-base-change-condition-on-isom-vert-co-adm-for-cartesian-co-a. -/
noncomputable def baseChangeTwoCell (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S)
    {X₀₁ X₀₀ X₁₁ X₁₀ : C} {ε₀ : X₀₁ ⟶ X₀₀} {γ₁ : X₀₁ ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀}
    {ε₁ : X₁₁ ⟶ X₁₀} (h : IsPullback ε₀ γ₁ γ₀ ε₁) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁)
    (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) :
    (K.starCoAdm Φ).map (MorphismProperty.locHomOp K.coAdm ε₀ hε₀) ≫ (Corr.restrictVert Φ).map
        (T.vert.locHom γ₁ hγ₁) ⟶
      (Corr.restrictVert Φ).map (T.vert.locHom γ₀ hγ₀) ≫ (K.starCoAdm Φ).map
        (MorphismProperty.locHomOp K.coAdm ε₁ hε₁) :=
  let H := Corr.horizFunctor (K := K.coAdmTriple.toCorrespondenceClasses) K.coAdm le_rfl
  let V := Corr.vertFunctor (K := K.coAdmTriple.toCorrespondenceClasses) T.vert le_rfl
  let e₀ := H.map (MorphismProperty.locHomOp K.coAdm ε₀ hε₀)
  let e₁ := H.map (MorphismProperty.locHomOp K.coAdm ε₁ hε₁)
  let g₀ := V.map (T.vert.locHom γ₀ hγ₀)
  let g₁ := V.map (T.vert.locHom γ₁ hγ₁)
  (Φ.mapComp e₀ g₁).inv ≫
    Φ.map₂ (Core.isoMk (x := e₀ ≫ g₁) (y := g₀ ≫ e₁)
      (Corr.compIsoOfIsPullback (s := e₀.of) (t := g₁.of) ⟨X₀₁, ε₀, γ₁, hε₀, hγ₁⟩
        (IsPullback.of_id_fst (f := 𝟙 X₀₁))
        (Category.id_comp _) (Category.id_comp _) ≪≫
      (Corr.compIsoOfIsPullback (s := g₀.of) (t := e₁.of) ⟨X₀₁, ε₀, γ₁, hε₀, hγ₁⟩ h
        (Category.comp_id _)
        (Category.comp_id _)).symm)).hom ≫
    (Φ.mapComp g₀ e₁).hom

/-- The base-change condition of §5.2.2 on `Φ^isom_{vert;co-adm}`: for every Cartesian square
with co-admissible horizontal legs `ε₀, ε₁` and admissible vertical legs `γ₀, γ₁`, the 2-morphism
`Φ*(ε₀) ∘ Φ!(γ₀) → Φ!(γ₁) ∘ Φ*(ε₁)` (the mate of `baseChangeTwoCell` along right adjoints
`Φ(γᵢ) ⊣ Φ!(γᵢ)`) is an isomorphism.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.2.2, unnumbered.
Catalogue: ht-def-base-change-condition-on-isom-vert-co-adm-for-cartesian-co-a. -/
def BaseChangeCondition (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S) : Prop :=
  ∀ ⦃X₀₁ X₀₀ X₁₁ X₁₀ : C⦄ ⦃ε₀ : X₀₁ ⟶ X₀₀⦄ ⦃γ₁ : X₀₁ ⟶ X₁₁⦄ ⦃γ₀ : X₀₀ ⟶ X₁₀⦄
    ⦃ε₁ : X₁₁ ⟶ X₁₀⦄ (h : IsPullback ε₀ γ₁ γ₀ ε₁) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁)
    (hγ₀ : T.adm γ₀) (hγ₁ : T.adm γ₁),
    IsBeckChevalley (K.baseChangeTwoCell Φ h hε₀ hε₁ (T.adm_le_vert _ hγ₀) (T.adm_le_vert _ hγ₁))

/-- `Factor(α)`: factorizations `α = ε ≫ γ` with `ε ∈ co-adm` and `γ ∈ adm`; a morphism is a map
of midpoints under the source and over the target.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.1.4, unnumbered.
Catalogue: ht-con-factorization-category-factor-of-a-horiz-morphism-through-co. -/
abbrev Factor {X Y : C} (α : X ⟶ Y) :=
  ObjectProperty.FullSubcategory fun d : Factorisation α => K.coAdm d.ι ∧ T.adm d.π

end CoAdmissibleClass

/-- The shape `([n]ᵒᵖ × [n]ᵒᵖ)_{≥dgnl}`: the pairs `(j, k)` with `j ≤ k`, so that the diagonal
step `(j, j) → (j-1, j) → (j-1, j-1)` is a co-admissible map followed by an admissible one.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
abbrev FactorShape (n : ℕ) :=
  ObjectProperty.FullSubcategory fun x : (Fin (n + 1))ᵒᵖ × (Fin (n + 1))ᵒᵖ => x.1.unop ≤ x.2.unop

namespace FactorShape

/-- The diagonal embedding `[n]ᵒᵖ → ([n]ᵒᵖ × [n]ᵒᵖ)_{≥dgnl}`, `j ↦ (j, j)`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
def diag (n : ℕ) : (Fin (n + 1))ᵒᵖ ⥤ FactorShape n :=
  ObjectProperty.lift _ ((𝟭 _).prod' (𝟭 _)) fun _ => le_rfl

/-- The functor `(j, k) ↦ (θ j, θ k)` induced by `θ : [m] → [n]`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
def map {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) : FactorShape m ⥤ FactorShape n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ θ.monotone.functor.op.prod θ.monotone.functor.op)
    fun x => θ.monotone x.property

end FactorShape

namespace CoAdmissibleClass

variable {T : AdmissibleTriple C} (K : CoAdmissibleClass T)

/-- The objects of `Factor_{m,n}(C)`: diagrams `c_{i,j,k}` whose maps in `i` are in `vert`, in `j`
(`k` fixed) in `co-adm`, in `k` (`j` fixed) in `adm`, and whose squares between the `i`- and the
`j`-direction (GR's condition (4): the square `c_{i,j,k} → c_{i,j',k}` over
`c_{i',j,k} → c_{i',j',k}`, a map in `j` against a map in `i`) have defect of Cartesianness in
`adm ∩ co-adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
structure IsFactorDiagram {m n : ℕ} (c : Fin (m + 1) × FactorShape n ⥤ C) : Prop where
  vert_mem {x y : Fin (m + 1) × FactorShape n} (a : x ⟶ y) (h : x.2 = y.2) : T.vert (c.map a)
  coAdm_mem {x y : Fin (m + 1) × FactorShape n} (a : x ⟶ y) (h₁ : x.1 = y.1)
    (h₂ : x.2.obj.2 = y.2.obj.2) : K.coAdm (c.map a)
  adm_mem {x y : Fin (m + 1) × FactorShape n} (a : x ⟶ y) (h₁ : x.1 = y.1)
    (h₂ : x.2.obj.1 = y.2.obj.1) : T.adm (c.map a)
  defect_mem {x y z t : Fin (m + 1) × FactorShape n} (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t)
    (a' : z ⟶ t) (ha₁ : z.1 = t.1) (ha₂ : z.2.obj.2 = t.2.obj.2) (hb' : y.2 = t.2)
    (hx₁ : x.1 = y.1) (hx₂ : x.2 = z.2) (w : a ≫ b' = b ≫ a') :
    T.DefectIn (T.adm ⊓ K.coAdm) (c.map_commSq ⟨w⟩) (vert_mem b' hb')
      (K.coAdm_le_horiz _ (coAdm_mem a' ha₁ ha₂))

/-- The 1-morphisms of `Factor_{m,n}(C)`: components in `adm`, invertible where `j = k`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
abbrev _root_.CategoryTheory.AdmissibleTriple.factorHom (T : AdmissibleTriple C) (m n : ℕ) :
    MorphismProperty (Fin (m + 1) × FactorShape n ⥤ C) :=
  T.adm.functorCategory _ ⊓ ((MorphismProperty.isomorphisms C).functorCategory _).inverseImage
    ((Functor.whiskeringLeft _ _ C).obj ((𝟭 _).prod (FactorShape.diag n)))

/-- `Factor_{m,n}(C)`, the 1-full subcategory of `Maps([m] × ([n]ᵒᵖ × [n]ᵒᵖ)_{≥dgnl}, C)` on the
factorization diagrams with the 1-morphisms of `factorHom`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
abbrev FactorDiagram (m n : ℕ) := OneFullSubcategory (T.factorHom m n) fun c => K.IsFactorDiagram c

/-- Restriction of `Factor_{m,n}` along `(θ, θ') : ([m'] → [m]) × ([n'] → [n])`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
def FactorDiagram.restrict {m m' n n' : ℕ} (θ : Fin (m' + 1) →o Fin (m + 1))
    (θ' : Fin (n' + 1) →o Fin (n + 1)) : K.FactorDiagram m n ⥤ K.FactorDiagram m' n' where
  obj X := ⟨⟨θ.monotone.functor.prod (FactorShape.map θ') ⋙ X.obj.obj⟩,
    { vert_mem := fun a h => X.property.vert_mem _ (congrArg (FactorShape.map θ').obj h)
      coAdm_mem := fun a h₁ h₂ => X.property.coAdm_mem _ (congrArg θ h₁)
        (congrArg (fun k : (Fin (n' + 1))ᵒᵖ => op (θ' k.unop)) h₂)
      adm_mem := fun a h₁ h₂ => X.property.adm_mem _ (congrArg θ h₁)
        (congrArg (fun k : (Fin (n' + 1))ᵒᵖ => op (θ' k.unop)) h₂)
      defect_mem := fun a b b' a' ha₁ ha₂ hb' hx₁ hx₂ w => X.property.defect_mem _ _ _ _
        (congrArg θ ha₁) (congrArg (fun k : (Fin (n' + 1))ᵒᵖ => op (θ' k.unop)) ha₂)
        (congrArg (FactorShape.map θ').obj hb') (congrArg θ hx₁)
        (congrArg (FactorShape.map θ').obj hx₂) (by simp only [← Functor.map_comp, w]) }⟩
  map α := ObjectProperty.homMk ⟨Functor.whiskerLeft _ α.hom.hom,
    ⟨fun _ => α.hom.property.1 _, fun x => α.hom.property.2 (θ x.1, op (θ' x.2.unop))⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bisimplicial category `Factor_{●,●}(C)`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
def factorDiagramBisimplicial : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Cat.{v, max u v} where
  obj x := Cat.of (K.FactorDiagram x.1.unop.len x.2.unop.len)
  map θ := (FactorDiagram.restrict K θ.1.unop.toOrderHom θ.2.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

section DefinitionObligations

/-- Obligation of `CoAdmissibleClass.FactorDiagram.toDefGrid`. Pasting of defects: the defect of a
square whose top and bottom factor as a co-admissible map followed by an admissible one is
admissible when the defect of its left half is.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.3, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
private theorem adm_defect_paste {A B D A' B' D' : C} {t : A ⟶ D} {a : A ⟶ A'} {d : D ⟶ D'}
    {t' : A' ⟶ D'} (sq : CommSq t a d t') {u : A ⟶ B} {v : B ⟶ D} {b : B ⟶ B'} {u' : A' ⟶ B'}
    {v' : B' ⟶ D'} (ht : t = u ≫ v) (ht' : t' = u' ≫ v') (sq₁ : CommSq u a b u')
    (sq₂ : CommSq v b d v') (hd : T.vert d) (hu' : K.coAdm u') (hv : T.adm v)
    (hv' : T.adm v') [HasPullback b u'] [HasPullback d v'] [HasPullback d t']
    (h₁ : T.adm (CommSq.defect sq₁)) : T.adm (CommSq.defect sq) := by
  subst ht ht'
  have : T.adm.IsStableUnderBaseChangeAlong d :=
    T.adm_isStableUnderBaseChangeAgainst_vert.isStableUnderBaseChangeAlong d hd
  have : T.vert.IsStableUnderBaseChangeAlong v' :=
    T.vert_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong v' (T.adm_le_horiz _ hv')
  have hδ₁ : CommSq.defect sq₂ ≫ pullback.fst d v' = v := pullback.lift_fst _ _ _
  have hδ₂ : CommSq.defect sq₂ ≫ pullback.snd d v' = b := pullback.lift_snd _ _ _
  have h₂ : T.adm (CommSq.defect sq₂) :=
    T.adm.of_postcomp (W' := T.adm) _ (pullback.fst d v')
      (MorphismProperty.pullback_fst d v' hv') (by rw [hδ₁]; exact hv)
  let q : pullback d (u' ≫ v') ⟶ pullback d v' := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ u') (by rw [pullback.condition, Category.assoc])
  let m : pullback b u' ⟶ pullback d (u' ≫ v') := pullback.lift (pullback.fst _ _ ≫ v)
    (pullback.snd _ _) (by rw [Category.assoc, sq₂.w, ← Category.assoc, pullback.condition,
      Category.assoc])
  have hq₁ : q ≫ pullback.fst d v' = pullback.fst d (u' ≫ v') := pullback.lift_fst _ _ _
  have hq₂ : q ≫ pullback.snd d v' = pullback.snd d (u' ≫ v') ≫ u' := pullback.lift_snd _ _ _
  have hm₁ : m ≫ pullback.fst d (u' ≫ v') = pullback.fst b u' ≫ v := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd d (u' ≫ v') = pullback.snd b u' := pullback.lift_snd _ _ _
  have hbot : IsPullback q (pullback.snd d (u' ≫ v')) (pullback.snd d v') u' :=
    IsPullback.of_right (h₁₂ := pullback.fst d v') (h₂₂ := v') (v₁₃ := d)
      (by rw [hq₁]; exact IsPullback.of_hasPullback d (u' ≫ v')) hq₂
      (IsPullback.of_hasPullback d v')
  have hq : K.coAdm q :=
    (K.coAdm_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _
      (MorphismProperty.pullback_snd d v' hd)).of_isPullback hbot.flip hu'
  have htop : IsPullback (pullback.fst b u') m (CommSq.defect sq₂) q :=
    IsPullback.of_bot (v₂₁ := pullback.snd d (u' ≫ v')) (v₂₂ := pullback.snd d v') (h₃₁ := u')
      (by rw [hm₂, hδ₂]; exact IsPullback.of_hasPullback b u')
      (by
        apply pullback.hom_ext
        · rw [Category.assoc, hδ₁, Category.assoc, hq₁, hm₁]
        · rw [Category.assoc, hδ₂, Category.assoc, hq₂, ← Category.assoc, hm₂,
            pullback.condition])
      hbot
  have hm : T.adm m :=
    (T.adm_isStableUnderBaseChangeAgainst_horiz.isStableUnderBaseChangeAlong q
      (K.coAdm_le_horiz _ hq)).of_isPullback htop h₂
  have e : CommSq.defect sq = CommSq.defect sq₁ ≫ m := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, ← Category.assoc]
      exact (pullback.lift_fst _ _ _).trans
        (by rw [show CommSq.defect sq₁ ≫ pullback.fst b u' = u from pullback.lift_fst _ _ _])
    · rw [Category.assoc, hm₂]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  rw [e]
  exact T.adm.comp_mem _ _ h₁ hm

/-- Obligation of `CoAdmissibleClass.FactorDiagram.toDefGrid`. The edges `(k, k) → (j, k) → (j, j)`
of `([n]ᵒᵖ × [n]ᵒᵖ)_{≥dgnl}` for `j ≤ k`: the diagonal step from `(k, k)` to `(j, j)` is a map in
`j` followed by a map in `k`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.3, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
private theorem diag_map_eq {n : ℕ} {j k : Fin (n + 1)} (g : j ⟶ k) :
    ∃ (s₁ : (FactorShape.diag n).obj (op k) ⟶ ⟨(op j, op k), leOfHom g⟩)
      (s₂ : (⟨(op j, op k), leOfHom g⟩ : FactorShape n) ⟶ (FactorShape.diag n).obj (op j)),
      (FactorShape.diag n).map g.op = s₁ ≫ s₂ ∧ s₁.hom.2 = 𝟙 _ ∧ s₂.hom.1 = 𝟙 _ :=
  ⟨ObjectProperty.homMk (g.op ×ₘ 𝟙 _), ObjectProperty.homMk (𝟙 _ ×ₘ g.op),
    ObjectProperty.hom_ext _ (Prod.hom_ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))), rfl, rfl⟩

/-- Obligation of `CoAdmissibleClass.FactorDiagram.toDefGrid`. The diagonal step of a diagram on
`[m] × ([n]ᵒᵖ × [n]ᵒᵖ)_{≥dgnl}` is the composite of its map in `j` and its map in `k`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.3, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
private theorem diag_split {m n : ℕ} (c : Fin (m + 1) × FactorShape n ⥤ C) {i : Fin (m + 1)}
    {x y z : FactorShape n} {g : x ⟶ z} {s₁ : x ⟶ y} {s₂ : y ⟶ z} (e : g = s₁ ≫ s₂) :
    c.map (𝟙 i ×ₘ g) = c.map (𝟙 i ×ₘ s₁) ≫ c.map (𝟙 i ×ₘ s₂) := by
  rw [← c.map_comp, e]
  exact congrArg c.map (Prod.hom_ext (Category.id_comp _).symm rfl)

/-- Obligation of `CoAdmissibleClass.FactorDiagram.toDefGrid`. The restriction of a factorization
diagram along the diagonal is a grid with defect in `adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.3, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
private theorem isGridWithDefect_diag {m n : ℕ} {c : Fin (m + 1) × FactorShape n ⥤ C}
    (hc : K.IsFactorDiagram c) : T.IsGridWithDefect ((𝟭 _).prod (FactorShape.diag n) ⋙ c) where
  vert_mem _ _ := hc.vert_mem _ rfl
  horiz_mem i {j k} g := by
    obtain ⟨s₁, s₂, e, -, -⟩ := diag_map_eq g
    change T.horiz (c.map (𝟙 i ×ₘ (FactorShape.diag n).map g.op))
    rw [diag_split c e]
    exact T.horiz.comp_mem _ _ (K.coAdm_le_horiz _ (hc.coAdm_mem _ rfl rfl))
      (T.adm_le_horiz _ (hc.adm_mem _ rfl rfl))
  adm_defect {i₀ i₁ j k} f g := by
    obtain ⟨s₁, s₂, e, -, -⟩ := diag_map_eq g
    have hu' : K.coAdm (c.map (𝟙 i₁ ×ₘ s₁)) := hc.coAdm_mem _ rfl rfl
    have hd : T.vert (c.map (f ×ₘ 𝟙 ((FactorShape.diag n).obj (op j)))) := hc.vert_mem _ rfl
    have hv' : T.adm (c.map (𝟙 i₁ ×ₘ s₂)) := hc.adm_mem _ rfl rfl
    have w₁ : (𝟙 i₀ ×ₘ s₁) ≫ (f ×ₘ 𝟙 _) = (f ×ₘ 𝟙 _) ≫ (𝟙 i₁ ×ₘ s₁) := by
      simp only [prod_comp, Category.id_comp, Category.comp_id]
    have h₁ := (hc.defect_mem (𝟙 i₀ ×ₘ s₁) (f ×ₘ 𝟙 _) (f ×ₘ 𝟙 _) (𝟙 i₁ ×ₘ s₁) rfl rfl rfl rfl rfl
      w₁).1
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
      (T.adm_le_horiz _ hv') hd
    have := hasPullback_symmetry (c.map (𝟙 i₁ ×ₘ s₂)) (c.map (f ×ₘ 𝟙 _))
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
      (K.coAdm_le_horiz _ hu')
      (hc.vert_mem (f ×ₘ 𝟙 (⟨(op j, op k), leOfHom g⟩ : FactorShape n)) rfl)
    have := hasPullback_symmetry (c.map (𝟙 i₁ ×ₘ s₁)) (c.map (f ×ₘ 𝟙 _))
    have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
      (T.horiz.comp_mem _ _ (K.coAdm_le_horiz _ hu') (T.adm_le_horiz _ hv')) hd
    have := hasPullback_symmetry (c.map (𝟙 i₁ ×ₘ s₁) ≫ c.map (𝟙 i₁ ×ₘ s₂)) (c.map (f ×ₘ 𝟙 _))
    rw [← diag_split c e] at this
    exact adm_defect_paste K _ (diag_split c e) (diag_split c e)
      (c.map_commSq ⟨w₁⟩)
      (c.map_commSq ⟨by simp only [prod_comp, Category.id_comp, Category.comp_id]⟩)
      hd hu' (hc.adm_mem _ rfl rfl) hv' h₁

end DefinitionObligations

/-- The forgetful functor `Factor_{m,n}(C) → defGrid_{m,n}(C)^adm_{vert;horiz}` of GR (5.7)/(5.9),
restriction along the diagonal `[m] × [n]ᵒᵖ → [m] × ([n]ᵒᵖ × [n]ᵒᵖ)_{≥dgnl}`; 1-morphisms of
`Factor_{m,n}(C)` are invertible on the diagonal, so they land in the groupoid of grids.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.3, unnumbered.
Catalogue: ht-con-bi-simplicial-category-of-factorizations-factor-m-n-c. -/
noncomputable def FactorDiagram.toDefGrid (m n : ℕ) :
    K.FactorDiagram m n ⥤ T.GridWithDefect (Fin (m + 1)) (Fin (n + 1)) where
  obj X := ⟨⟨(𝟭 _).prod (FactorShape.diag n) ⋙ X.obj.obj, K.isGridWithDefect_diag X.property⟩⟩
  map f :=
    have : ∀ x, IsIso ((Functor.whiskerLeft ((𝟭 _).prod (FactorShape.diag n)) f.hom.hom).app x) :=
      f.hom.property.2
    have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft ((𝟭 _).prod (FactorShape.diag n))
      f.hom.hom)
    ⟨ObjectProperty.isoMk _ (asIso (Functor.whiskerLeft _ f.hom.hom))⟩
  map_id _ := Core.hom_ext rfl
  map_comp _ _ := Core.hom_ext rfl

/-- The objects of the category `DefGridVert m n` of admissible/co-admissible grids: diagrams
`c_{i,j}` on `[m]ᵒᵖ × [n]ᵒᵖ` whose maps in `j` are in `adm` and whose maps in `i` are in `co-adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.1, unnumbered.
Catalogue: ht-def-bi-simplicial-category-of-admissible-co-admissible-grids-def. -/
structure IsDefGridVert {m n : ℕ} (c : (Fin (m + 1))ᵒᵖ × (Fin (n + 1))ᵒᵖ ⥤ C) : Prop where
  adm_mem {x y : (Fin (m + 1))ᵒᵖ × (Fin (n + 1))ᵒᵖ} (a : x ⟶ y) (h : x.1 = y.1) : T.adm (c.map a)
  coAdm_mem {x y : (Fin (m + 1))ᵒᵖ × (Fin (n + 1))ᵒᵖ} (a : x ⟶ y) (h : x.2 = y.2) :
    K.coAdm (c.map a)

/-- The generating 1-morphisms of the grid category `DefGridVert m n`: components in `vert`, and
for `j` fixed the square `c_{i,j} → c_{i',j}` over `c'_{i,j} → c'_{i',j}` has defect in
`adm ∩ co-adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.1, unnumbered.
Catalogue: ht-def-bi-simplicial-category-of-admissible-co-admissible-grids-def. -/
def defGridVertHom (m n : ℕ) : MorphismProperty ((Fin (m + 1))ᵒᵖ × (Fin (n + 1))ᵒᵖ ⥤ C) :=
  fun _ c' α => ∃ hv : ∀ x, T.vert (α.app x), ∀ ⦃x y⦄ (a : x ⟶ y) (_ : x.2 = y.2)
    (hg : K.coAdm (c'.map a)), T.DefectIn (T.adm ⊓ K.coAdm) ⟨α.naturality a⟩ (hv y)
      (K.coAdm_le_horiz _ hg)

/-- The grid category on `[m]ᵒᵖ × [n]ᵒᵖ`, with decorations `^{adm∩co-adm}_{co-adm,adm}`: the
1-full subcategory of `Maps([m]ᵒᵖ × [n]ᵒᵖ, C)` on `IsDefGridVert`, 1-morphisms generated by
`defGridVertHom`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.1, unnumbered.
Catalogue: ht-def-bi-simplicial-category-of-admissible-co-admissible-grids-def. -/
abbrev DefGridVert (m n : ℕ) :=
  OneFullSubcategory (K.defGridVertHom m n).multiplicativeClosure fun c => K.IsDefGridVert c

/-- Restriction of the grid category `DefGridVert m n` along
`(θ, θ') : ([m'] → [m]) × ([n'] → [n])`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.1, unnumbered.
Catalogue: ht-def-bi-simplicial-category-of-admissible-co-admissible-grids-def. -/
def DefGridVert.restrict {m m' n n' : ℕ} (θ : Fin (m' + 1) →o Fin (m + 1))
    (θ' : Fin (n' + 1) →o Fin (n + 1)) : K.DefGridVert m n ⥤ K.DefGridVert m' n' where
  obj X := ⟨⟨θ.monotone.functor.op.prod θ'.monotone.functor.op ⋙ X.obj.obj⟩,
    ⟨fun _ h => X.property.adm_mem _ (congrArg (fun i : (Fin (m' + 1))ᵒᵖ => op (θ i.unop)) h),
      fun _ h => X.property.coAdm_mem _ (congrArg (fun j : (Fin (n' + 1))ᵒᵖ => op (θ' j.unop)) h)⟩⟩
  map α := ObjectProperty.homMk ⟨Functor.whiskerLeft _ α.hom.hom,
    (MorphismProperty.multiplicativeClosure_le_iff _
      (((K.defGridVertHom m' n').multiplicativeClosure).inverseImage ((Functor.whiskeringLeft _ _
        C).obj (θ.monotone.functor.op.prod θ'.monotone.functor.op)))).2
      (fun _ _ _ ⟨hv, hd⟩ => .of _ ⟨fun _ => hv _, fun _ _ _ h hg =>
        hd _ (congrArg (fun j : (Fin (n' + 1))ᵒᵖ => op (θ' j.unop)) h) hg⟩) _ α.hom.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bisimplicial category `defGridvert(C)^{adm∩co-adm}_{co-adm,adm}`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.1, unnumbered.
Catalogue: ht-def-bi-simplicial-category-of-admissible-co-admissible-grids-def. -/
def defGridVertBisimplicial : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Cat.{v, max u v} where
  obj x := Cat.of (K.DefGridVert x.1.unop.len x.2.unop.len)
  map θ := (DefGridVert.restrict K θ.1.unop.toOrderHom θ.2.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end CoAdmissibleClass

end CategoryTheory
