import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Cluster
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

universe w₀ v u w w' w''

open CategoryTheory Limits Opposite Bicategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {S : Type w} [Bicategory.{w', w''} S]

/-- `f ↦ (u ▷ f : i₀ ≫ f ⟶ i₁ ≫ f)`, the functor `Maps(t, s') → Maps([1], Maps(s, s'))` of a
2-morphism `u : i₀ ⟶ i₁` of 1-morphisms `s ⟶ t`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.5.
Catalogue: ht-def-conditions-on-the-target-2-category-s-for-the-bivariant-exte. -/
def Bicategory.precompArrow {s t : S} {i₀ i₁ : s ⟶ t} (u : i₀ ⟶ i₁) (s' : S) :
    (t ⟶ s') ⥤ Arrow (s ⟶ s') where
  obj f := Arrow.mk (u ▷ f)
  map η := Arrow.homMk (i₀ ◁ η) (i₁ ◁ η) (whisker_exchange u η)

/-- `f ↦ (f ◁ u : f ≫ p₀ ⟶ f ≫ p₁)`, the functor `Maps(s', t) → Maps([1], Maps(s', s))` of a
2-morphism `u : p₀ ⟶ p₁` of 1-morphisms `t ⟶ s`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.5.
Catalogue: ht-def-conditions-on-the-target-2-category-s-for-the-bivariant-exte. -/
def Bicategory.postcompArrow (s' : S) {s t : S} {p₀ p₁ : t ⟶ s} (u : p₀ ⟶ p₁) :
    (s' ⟶ t) ⥤ Arrow (s' ⟶ s) where
  obj f := Arrow.mk (f ◁ u)
  map η := Arrow.homMk (η ▷ p₀) (η ▷ p₁) (whisker_exchange η u).symm

variable (S) in
/-- GR's conditions (1)–(3), (5), (6) on a target, with `w₀` the universe of their index sets for
colimits (below that of the 1-morphisms in their examples): hom-categories `w₀`-presentable and
pointed, pre- and postcomposition preserve `w₀`-small colimits, `S_{1-Cat}` has a zero object
(contractible hom-groupoids to and from it), and every `s` has a tensor `[1] ⊗ s` and a cotensor
`s^[1]`, represented by a universal arrow inducing an equivalence of cores
`Maps(t, s') ≃ Maps([1], Maps(s, s'))`. `S` is an ordinary bicategory instead of an (∞,2)-category.
Condition (4), presentability of `S_{1-Cat}`, needs presentable (2,1)-categories and is not imposed.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.5.
Catalogue: ht-def-conditions-on-the-target-2-category-s-for-the-bivariant-exte. -/
structure Bicategory.IsBivariantExtensionTarget : Prop where
  isLocallyPresentable_hom (a b : S) : IsLocallyPresentable.{w₀} (a ⟶ b)
  hasZeroObject_hom (a b : S) : HasZeroObject (a ⟶ b)
  preservesColimits_precomp {a' a : S} (b : S) (α : a' ⟶ a) :
    PreservesColimitsOfSize.{w₀, w₀} (precomp b α)
  preservesColimits_postcomp (a : S) {b b' : S} (β : b ⟶ b') :
    PreservesColimitsOfSize.{w₀, w₀} (postcomp a β)
  exists_zero : ∃ z : S, ∀ s : S,
    (Nonempty (z ⟶ s) ∧ ∀ f g : z ⟶ s, Nonempty (Unique (f ≅ g))) ∧
      (Nonempty (s ⟶ z) ∧ ∀ f g : s ⟶ z, Nonempty (Unique (f ≅ g)))
  exists_tensor (s : S) : ∃ (t : S) (i₀ i₁ : s ⟶ t) (u : i₀ ⟶ i₁), ∀ s' : S,
    (precompArrow u s').core.IsEquivalence
  exists_cotensor (s : S) : ∃ (t : S) (p₀ p₁ : t ⟶ s) (u : p₀ ⟶ p₁), ∀ s' : S,
    (postcompArrow s' u).core.IsEquivalence

variable (S) in
/-- A bivariant assignment with base change: `Φ : C_V → S`, `Φ^! : (C_H)ᵒᵖ → S`, equivalences
`Φ(c) ≃ Φ^!(c)`, and for every Cartesian square `IsPullback α₀ β₁ β₀ α₁` (`αᵢ ∈ H`, `βᵢ ∈ V`) an
isomorphism `Φ(β₁) ∘ Φ^!(α₀) ≃ Φ^!(α₁) ∘ Φ(β₀)`, transported along the equivalences; no adjunction
between `Φ` and `Φ^!` is assumed. GR's case is `V = H = ⊤`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §0.1.1, unnumbered.
Catalogue: ht-def-bivariant-assignment-with-base-change-isomorphisms-not-assum. -/
structure BivariantAssignment (V H : MorphismProperty C) [V.IsMultiplicative]
    [H.IsMultiplicative] where
  /-- The covariant functor `Φ : C_V → S`. -/
  covariant : LocallyDiscrete (WideSubcategory V) ⥤ᵖ S
  /-- The contravariant functor `Φ^! : (C_H)ᵒᵖ → S`. -/
  shriek : LocallyDiscrete (WideSubcategory H)ᵒᵖ ⥤ᵖ S
  /-- The identification `Φ(c) ≃ Φ^!(c)`. -/
  objEquiv (c : C) : Bicategory.Equivalence (covariant.obj (.mk ⟨c⟩)) (shriek.obj (.mk (op ⟨c⟩)))
  /-- The base-change isomorphism of a Cartesian square. -/
  baseChange {X₀₁ X₀₀ X₁₁ X₁₀ : C} {α₀ : X₀₁ ⟶ X₀₀} {β₁ : X₀₁ ⟶ X₁₁} {β₀ : X₀₀ ⟶ X₁₀}
    {α₁ : X₁₁ ⟶ X₁₀} (h : IsPullback α₀ β₁ β₀ α₁) (hα₀ : H α₀) (hα₁ : H α₁) (hβ₀ : V β₀)
    (hβ₁ : V β₁) :
    shriek.map (H.locHomOp α₀ hα₀) ≫ (objEquiv X₀₁).inv ≫ covariant.map (V.locHom β₁ hβ₁) ≅
      (objEquiv X₀₀).inv ≫ covariant.map (V.locHom β₀ hβ₀) ≫ (objEquiv X₁₀).hom ≫
        shriek.map (H.locHomOp α₁ hα₁) ≫ (objEquiv X₁₁).inv

namespace CoAdmissibleClass

variable {T : AdmissibleTriple C} (K : CoAdmissibleClass T)
  (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S)

/-- For `δ ∈ adm ∩ co-adm` (a monomorphism), `id ≃ Φ*(δ) ∘ Φ(δ)`: `Φ` of the isomorphism from
`X ← X ×_Y X → X` (the composite of `X ← X → Y` and `Y ← X → X`) to the identity correspondence.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, Remark 5.5.5.
Catalogue: ht-con-canonical-isomorphism-of-the-two-pullback-functors-on-adm-co. -/
noncomputable def pullbackUnitIso {X Y : C} (δ : X ⟶ Y) (hδ : (T.adm ⊓ K.coAdm) δ) :
    𝟙 _ ≅ (Corr.restrictVert Φ).map (T.vert.locHom δ (T.adm_le_vert _ hδ.1)) ≫
      (K.starCoAdm Φ).map (K.coAdm.locHomOp δ hδ.2) :=
  haveI : Mono δ := K.mono_of_adm_of_coAdm _ hδ
  let V := (Corr.vertFunctor (K := K.coAdmTriple.toCorrespondenceClasses) T.vert le_rfl).map
    (T.vert.locHom δ (T.adm_le_vert _ hδ.1))
  let H := (Corr.horizFunctor (K := K.coAdmTriple.toCorrespondenceClasses) K.coAdm le_rfl).map
    (K.coAdm.locHomOp δ hδ.2)
  (Φ.mapId _).symm ≪≫ Φ.map₂Iso (Core.isoMk (x := V ≫ H) (y := 𝟙 (⟨X⟩ : Corr _))
    (Corr.compIsoOfIsPullback (s := V.of) (t := H.of) (Span.id X) (IsKernelPair.id_of_mono δ)
      (Category.id_comp _) (Category.id_comp _))).symm ≪≫ Φ.mapComp V H

/-- The comparison `Φ^!_adm(δ) → Φ*_{co-adm}(δ)` for `δ ∈ adm ∩ co-adm`, `Φ^!_adm(δ)` a right
adjoint `r` of `Φ(δ)`: the transpose `r → r ∘ Φ*(δ) ∘ Φ(δ) → Φ*(δ)` of the unit `pullbackUnitIso`
under the counit of `Φ(δ) ⊣ r`. GR's canonical isomorphism is this map.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, Remark 5.5.5.
Catalogue: ht-con-canonical-isomorphism-of-the-two-pullback-functors-on-adm-co. -/
noncomputable def shriekToStar {X Y : C} (δ : X ⟶ Y) (hδ : (T.adm ⊓ K.coAdm) δ) {r}
    (adj : (Corr.restrictVert Φ).map (T.vert.locHom δ (T.adm_le_vert _ hδ.1)) ⊣ r) :
    r ⟶ (K.starCoAdm Φ).map (K.coAdm.locHomOp δ hδ.2) :=
  (ρ_ r).inv ≫ r ◁ (K.pullbackUnitIso Φ δ hδ).hom ≫ (α_ _ _ _).inv ≫ adj.counit ▷ _ ≫
    (λ_ _).hom

/-- The extension `Φ^{adm∩co-adm}_{vert;co-adm}` of `Φ^{isom}_{vert;co-adm}`, encoded by its values
on the generating admissible 2-morphisms: for each `δ ∈ adm ∩ co-adm`, an adjunction
`Φ(δ) ⊣ Φ*(δ)` whose unit is `pullbackUnitIso` (its counit is the image of `δ`, `map₂`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.3.2, Step A.
Catalogue: ht-con-extension-of-isom-vert-co-adm-to-adm-co-adm-vert-co-adm. -/
structure AdmExtension where
  /-- The adjunction `Φ(δ) ⊣ Φ*(δ)`. -/
  adj {X Y : C} (δ : X ⟶ Y) (hδ : (T.adm ⊓ K.coAdm) δ) :
    (Corr.restrictVert Φ).map (T.vert.locHom δ (T.adm_le_vert _ hδ.1)) ⊣
      (K.starCoAdm Φ).map (K.coAdm.locHomOp δ hδ.2)
  unit_eq {X Y : C} (δ : X ⟶ Y) (hδ : (T.adm ⊓ K.coAdm) δ) :
    (adj δ hδ).unit = (K.pullbackUnitIso Φ δ hδ).hom

/-- The value of the extension on the admissible 2-morphism `δ : (Y ←δ X →δ Y) ⇒ id_Y`:
`Φ(Y ← X → Y) ≃ Φ(δ) ∘ Φ*(δ) → id` by the counit.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.3.2, Step A.
Catalogue: ht-con-extension-of-isom-vert-co-adm-to-adm-co-adm-vert-co-adm. -/
noncomputable def AdmExtension.map₂ (E : K.AdmExtension Φ) {X Y : C} (δ : X ⟶ Y)
    (hδ : (T.adm ⊓ K.coAdm) δ) :
    Φ.map (⟨⟨X, δ, δ, hδ.2, T.adm_le_vert _ hδ.1⟩⟩ :
      (⟨Y⟩ : Corr K.coAdmTriple.toCorrespondenceClasses) ⟶ ⟨Y⟩) ⟶ 𝟙 _ :=
  let V := (Corr.vertFunctor (K := K.coAdmTriple.toCorrespondenceClasses) T.vert le_rfl).map
    (T.vert.locHom δ (T.adm_le_vert _ hδ.1))
  let H := (Corr.horizFunctor (K := K.coAdmTriple.toCorrespondenceClasses) K.coAdm le_rfl).map
    (K.coAdm.locHomOp δ hδ.2)
  Φ.map₂ (Core.isoMk (x := H ≫ V) (y := ⟨⟨X, δ, δ, hδ.2, T.adm_le_vert _ hδ.1⟩⟩)
    (Corr.compIsoOfIsPullback (s := H.of) (t := V.of) _ (IsPullback.of_id_fst (f := 𝟙 X))
      (Category.id_comp _) (Category.id_comp _))).inv ≫ (Φ.mapComp H V).hom ≫
    (E.adj δ hδ).counit

/-- The index category `[l]ᵒᵖ × [m] × [n]ᵒᵖ` of the diagrams `c` of §5.5.1.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.5.1, unnumbered ('We claim...').
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
abbrev TriShape (l m n : ℕ) := (Fin (l + 1))ᵒᵖ × Fin (m + 1) × (Fin (n + 1))ᵒᵖ

/-- GR's conditions (1)–(6) on `c : [l]ᵒᵖ × [m] × [n]ᵒᵖ → C`: maps in `n` in `co-adm`, in `m` in
`vert`, in `l` in `adm`; `m`–`l` squares Cartesian; `n`–`l` and `m`–`n` squares with defect in
`adm ∩ co-adm` (imposed on all, not only adjacent, morphisms).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.5.1, unnumbered ('We claim...').
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
structure IsTriDiagram {l m n : ℕ} (c : TriShape l m n ⥤ C) : Prop where
  coAdm_mem {x y : TriShape l m n} (a : x ⟶ y) (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) :
    K.coAdm (c.map a)
  vert_mem {x y : TriShape l m n} (a : x ⟶ y) (h₁ : x.1 = y.1) (h₃ : x.2.2 = y.2.2) :
    T.vert (c.map a)
  adm_mem {x y : TriShape l m n} (a : x ⟶ y) (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2 = y.2.2) :
    T.adm (c.map a)
  isPullback {x y z t : TriShape l m n} (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t) (a' : z ⟶ t)
    (ha : x.1 = y.1 ∧ x.2.2 = y.2.2) (hb : x.2 = z.2) (hb' : y.2 = t.2)
    (ha' : z.1 = t.1 ∧ z.2.2 = t.2.2) (w : a ≫ b' = b ≫ a') :
    IsPullback (c.map a) (c.map b) (c.map b') (c.map a')
  defect_nl {x y z t : TriShape l m n} (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t) (a' : z ⟶ t)
    (ha : x.1 = y.1 ∧ x.2.1 = y.2.1) (hb : x.2 = z.2) (hb' : y.2 = t.2)
    (ha' : z.1 = t.1 ∧ z.2.1 = t.2.1) (w : a ≫ b' = b ≫ a') :
    T.DefectIn (T.adm ⊓ K.coAdm) (c.map_commSq ⟨w⟩)
      (T.adm_le_vert _ (adm_mem b' (Prod.ext_iff.1 hb').1 (Prod.ext_iff.1 hb').2))
      (K.coAdm_le_horiz _ (coAdm_mem a' ha'.1 ha'.2))
  defect_mn {x y z t : TriShape l m n} (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t) (a' : z ⟶ t)
    (ha : x.1 = y.1 ∧ x.2.1 = y.2.1) (hb : x.1 = z.1 ∧ x.2.2 = z.2.2)
    (hb' : y.1 = t.1 ∧ y.2.2 = t.2.2) (ha' : z.1 = t.1 ∧ z.2.1 = t.2.1) (w : a ≫ b' = b ≫ a') :
    T.DefectIn (T.adm ⊓ K.coAdm) (c.map_commSq ⟨w⟩) (vert_mem b' hb'.1 hb'.2)
      (K.coAdm_le_horiz _ (coAdm_mem a' ha'.1 ha'.2))

variable {K Φ}

/-- The 2-morphism `Φ(γ₁) ∘ Φ*(ε₀) → Φ*(ε₁) ∘ Φ(γ₀)` that the extension `E` attaches to the
commutative square of `ε₀ = p ∘ δ`, `γ₁ = q ∘ δ`, `γ₀`, `ε₁` with fibre product `X₀₀ ←p P →q X₁₁`
and defect of Cartesianness `δ ∈ adm ∩ co-adm`:
`Φ(γ₁) ∘ Φ*(ε₀) ≃ Φ(q) ∘ Φ(δ) ∘ Φ*(δ) ∘ Φ*(p) → Φ(q) ∘ Φ*(p) ≃ Φ*(ε₁) ∘ Φ(γ₀)`, by the counit of
`Φ(δ) ⊣ Φ*(δ)` and base change.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.5.2 and (5.16).
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
noncomputable def AdmExtension.squareCell (E : K.AdmExtension Φ) {X X₀₀ X₁₁ X₁₀ P : C}
    {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀} {p : P ⟶ X₀₀} {q : P ⟶ X₁₁}
    (h : IsPullback p q γ₀ ε₁) (δ : X ⟶ P) (h₁ : δ ≫ p = ε₀) (h₂ : δ ≫ q = γ₁)
    (hδ : (T.adm ⊓ K.coAdm) δ) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀)
    (hγ₁ : T.vert γ₁) :
    (K.starCoAdm Φ).map (K.coAdm.locHomOp ε₀ hε₀) ≫
        (Corr.restrictVert Φ).map (T.vert.locHom γ₁ hγ₁) ⟶
      (Corr.restrictVert Φ).map (T.vert.locHom γ₀ hγ₀) ≫
        (K.starCoAdm Φ).map (K.coAdm.locHomOp ε₁ hε₁) :=
  have hp : K.coAdm p :=
    (K.coAdm_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _ hγ₀).of_isPullback
      h.flip hε₁
  have hq : T.vert q :=
    (T.vert_isStableUnderBaseChangeAgainst.isStableUnderBaseChangeAlong _
      (K.coAdm_le_horiz _ hε₁)).of_isPullback h hγ₀
  ((K.starCoAdm Φ).mapComp' (K.coAdm.locHomOp p hp) (K.coAdm.locHomOp δ hδ.2)
      (K.coAdm.locHomOp ε₀ hε₀) (by subst h₁; rfl)).hom ▷ _ ≫
    _ ◁ ((Corr.restrictVert Φ).mapComp' (T.vert.locHom δ (T.adm_le_vert _ hδ.1))
      (T.vert.locHom q hq) (T.vert.locHom γ₁ hγ₁) (by subst h₂; rfl)).hom ≫
    (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (E.adj δ hδ).counit ▷ _ ≫ (λ_ _).hom) ≫
    K.baseChangeTwoCell Φ h hp hε₁ hγ₀ hq

/-- `AdmExtension.squareCell` for the chosen fibre product of a commutative square.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.5.2 and (5.16).
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
noncomputable def AdmExtension.defectCell (E : K.AdmExtension Φ) {X X₀₀ X₁₁ X₁₀ : C}
    {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀} (sq : CommSq ε₀ γ₁ γ₀ ε₁)
    (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁)
    (hδ : T.DefectIn (T.adm ⊓ K.coAdm) sq hγ₀ (K.coAdm_le_horiz _ hε₁)) :
    (K.starCoAdm Φ).map (K.coAdm.locHomOp ε₀ hε₀) ≫
        (Corr.restrictVert Φ).map (T.vert.locHom γ₁ hγ₁) ⟶
      (Corr.restrictVert Φ).map (T.vert.locHom γ₀ hγ₀) ≫
        (K.starCoAdm Φ).map (K.coAdm.locHomOp ε₁ hε₁) :=
  haveI := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
    (K.coAdm_le_horiz _ hε₁) hγ₀
  haveI := hasPullback_symmetry ε₁ γ₀
  E.squareCell (IsPullback.of_hasPullback γ₀ ε₁) (CommSq.defect sq) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) hδ hε₀ hε₁ hγ₀ hγ₁

/-- The functor `s : [m] ⊛ [n] ⊛ [l] → S` of a diagram `c`. It is determined by `c`, `Φ` and the
extension `E` up to the choice of right adjoints `Φ!` of `Φ` along `l`, which is what the structure
holds: `s = Φ(c)` on objects, `Φ`, `Φ*` and `Φ!` on the maps in `m`, `n` and `l`, and on the squares
the 2-cells `cellMN`, `cellNL` and `cellML`, from the later-direction-first to the
earlier-direction-first composite; those of the `n`–`l` squares are invertible (GR's (5)).
The 2-category `[m] ⊛ [n] ⊛ [l]` itself is not formed.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.5.1, unnumbered ('We claim...').
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
structure TriDiagramFunctor (E : K.AdmExtension Φ) {l m n : ℕ} (c : TriShape l m n ⥤ C)
    (hc : K.IsTriDiagram c) where
  /-- `Φ!_adm` along a map in `l`. -/
  shriek {x y : TriShape l m n} (a : x ⟶ y) (h : x.2 = y.2) : Φ.obj ⟨c.obj y⟩ ⟶ Φ.obj ⟨c.obj x⟩
  adj {x y : TriShape l m n} (a : x ⟶ y) (h : x.2 = y.2) :
    (Corr.restrictVert Φ).map (T.vert.locHom (c.map a)
      (T.adm_le_vert _ (hc.adm_mem a (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2))) ⊣ shriek a h
  isIso_mate {x y z t : TriShape l m n} (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t) (a' : z ⟶ t)
    (ha : x.1 = y.1 ∧ x.2.1 = y.2.1) (hb : x.2 = z.2) (hb' : y.2 = t.2)
    (ha' : z.1 = t.1 ∧ z.2.1 = t.2.1) (w : a ≫ b' = b ≫ a') :
    IsIso (Bicategory.mateEquiv (adj b' hb') (adj b hb) (E.defectCell (c.map_commSq ⟨w⟩)
      (hc.coAdm_mem a ha.1 ha.2) (hc.coAdm_mem a' ha'.1 ha'.2) _ _
      (hc.defect_nl a b b' a' ha hb hb' ha' w)))

namespace TriDiagramFunctor

variable {E : K.AdmExtension Φ} {l m n : ℕ} {c : TriShape l m n ⥤ C} {hc : K.IsTriDiagram c}
  {x y z t : TriShape l m n}

/-- The 2-cell `Φ(a) ∘ Φ*(b) → Φ*(b') ∘ Φ(a')` of an `m`–`n` square: the one that the extension `E`
attaches to a square with defect in `adm ∩ co-adm`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.5.1, unnumbered ('We claim...').
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
noncomputable def cellMN (_ : TriDiagramFunctor E c hc) (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t)
    (a' : z ⟶ t) (ha : x.1 = y.1 ∧ x.2.2 = y.2.2) (hb : x.1 = z.1 ∧ x.2.1 = z.2.1)
    (hb' : y.1 = t.1 ∧ y.2.1 = t.2.1) (ha' : z.1 = t.1 ∧ z.2.2 = t.2.2) (w : a ≫ b' = b ≫ a') :
    (K.starCoAdm Φ).map (K.coAdm.locHomOp _ (hc.coAdm_mem b hb.1 hb.2)) ≫
        (Corr.restrictVert Φ).map (T.vert.locHom _ (hc.vert_mem a ha.1 ha.2)) ⟶
      (Corr.restrictVert Φ).map (T.vert.locHom _ (hc.vert_mem a' ha'.1 ha'.2)) ≫
        (K.starCoAdm Φ).map (K.coAdm.locHomOp _ (hc.coAdm_mem b' hb'.1 hb'.2)) :=
  E.defectCell (c.map_commSq ⟨w.symm⟩) _ _ _ _ (hc.defect_mn b a a' b' hb ha ha' hb' w.symm)

/-- The 2-cell `Φ*(a) ∘ Φ!(b') → Φ!(b) ∘ Φ*(a')` of an `n`–`l` square: the mate of the one that the
extension `E` attaches to the square, along `Φ(b') ⊣ Φ!(b')` and `Φ(b) ⊣ Φ!(b)` (GR's (5.16)).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.5.1, unnumbered ('We claim...').
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
noncomputable def cellNL (F : TriDiagramFunctor E c hc) (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t)
    (a' : z ⟶ t) (ha : x.1 = y.1 ∧ x.2.1 = y.2.1) (hb : x.2 = z.2) (hb' : y.2 = t.2)
    (ha' : z.1 = t.1 ∧ z.2.1 = t.2.1) (w : a ≫ b' = b ≫ a') :
    F.shriek b' hb' ≫ (K.starCoAdm Φ).map (K.coAdm.locHomOp _ (hc.coAdm_mem a ha.1 ha.2)) ⟶
      (K.starCoAdm Φ).map (K.coAdm.locHomOp _ (hc.coAdm_mem a' ha'.1 ha'.2)) ≫ F.shriek b hb :=
  Bicategory.mateEquiv (F.adj b' hb') (F.adj b hb) (E.defectCell (c.map_commSq ⟨w⟩) _ _ _ _
    (hc.defect_nl a b b' a' ha hb hb' ha' w))

/-- The 2-cell `Φ(a) ∘ Φ!(b) → Φ!(b') ∘ Φ(a')` of an `m`–`l` square: the mate of
`Φ(b') ∘ Φ(a) ≃ Φ(a') ∘ Φ(b)` along `Φ(b) ⊣ Φ!(b)`, `Φ(b') ⊣ Φ!(b')`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.5.1, unnumbered ('We claim...').
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
noncomputable def cellML (F : TriDiagramFunctor E c hc) (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t)
    (a' : z ⟶ t) (ha : x.1 = y.1 ∧ x.2.2 = y.2.2) (hb : x.2 = z.2) (hb' : y.2 = t.2)
    (ha' : z.1 = t.1 ∧ z.2.2 = t.2.2) (w : a ≫ b' = b ≫ a') :
    F.shriek b hb ≫ (Corr.restrictVert Φ).map (T.vert.locHom _ (hc.vert_mem a ha.1 ha.2)) ⟶
      (Corr.restrictVert Φ).map (T.vert.locHom _ (hc.vert_mem a' ha'.1 ha'.2)) ≫ F.shriek b' hb' :=
  Bicategory.mateEquiv (F.adj b hb) (F.adj b' hb') ((Corr.restrictVert Φ).isoMapOfCommSq
    (t := T.vert.locHom _ (hc.vert_mem a ha.1 ha.2))
    (l := T.vert.locHom _
      (T.adm_le_vert _ (hc.adm_mem b (Prod.ext_iff.1 hb).1 (Prod.ext_iff.1 hb).2)))
    (r := T.vert.locHom _
      (T.adm_le_vert _ (hc.adm_mem b' (Prod.ext_iff.1 hb').1 (Prod.ext_iff.1 hb').2)))
    (b := T.vert.locHom _ (hc.vert_mem a' ha'.1 ha'.2))
    (CommSq.toLoc ⟨WideSubcategory.hom_ext _ (by
      show c.map a ≫ c.map b' = c.map b ≫ c.map a'
      rw [← c.map_comp, w, c.map_comp])⟩)).hom

end TriDiagramFunctor

end CoAdmissibleClass

end CategoryTheory
