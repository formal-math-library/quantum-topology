import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
import Canon.Lemmas.ComplementaryLemmas.BivariantExtension.MoritaTarget
import Canon.Lemmas.ComplementaryLemmas.BivariantExtension.Thin
import Canon.Lemmas.ComplementaryLemmas.PowersetExtension.Injections
import Canon.Lemmas.ComplementaryLemmas.TriDiagram.Existence

universe v u w

open CategoryTheory Limits Opposite Bicategory

namespace CategoryTheory.ExtensionSanity

theorem loc_eq {a b : LocallyDiscrete (Fin 2)} (f g : a ⟶ b) : f = g := by
  cases f; cases g; congr 1; exact Subsingleton.elim _ _

theorem loc₂_eq {a b : LocallyDiscrete (Fin 2)} {f g : a ⟶ b} (η θ : f ⟶ g) : η = θ := by
  rcases η with ⟨⟨⟩⟩; rcases θ with ⟨⟨⟩⟩; rfl

theorem loc_le {a b : LocallyDiscrete (Fin 2)} (f : a ⟶ b) : a.as ≤ b.as := leOfHom f.as

/-- The defect of Cartesianness of a Cartesian square is an isomorphism. -/
theorem defectIn_isomorphisms {C : Type u} [Category.{v} C] {T : AdmissibleTriple C}
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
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

/-- `LocallyDiscrete (Fin 2)` is not a target: the hom-category `1 ⟶ 0` is empty, not pointed.
Catalogue: ht-def-conditions-on-the-target-2-category-s-for-the-bivariant-exte. -/
theorem not_isBivariantExtensionTarget_fin :
    ¬ IsBivariantExtensionTarget (LocallyDiscrete (Fin 2)) := fun h => by
  obtain ⟨z, -⟩ := (h.hasZeroObject_hom (.mk 1) (.mk 0)).zero
  exact absurd (leOfHom z.as) (by decide)

/-- In a bivariant extension target every hom-category `Maps_S(s, s')` has a zero object: there is
a 1-morphism `a ⟶ b` that is both initial and terminal.
Catalogue: ht-def-conditions-on-the-target-2-category-s-for-the-bivariant-exte. -/
theorem IsBivariantExtensionTarget.exists_initial_terminal {S : Type*} [Bicategory S]
    (h : IsBivariantExtensionTarget S) (a b : S) :
    ∃ z : a ⟶ b, Nonempty (IsInitial z) ∧ Nonempty (IsTerminal z) := by
  obtain ⟨z, hz⟩ := (h.hasZeroObject_hom a b).zero
  exact ⟨z, ⟨hz.isInitial⟩, ⟨hz.isTerminal⟩⟩

/-- Why the universe `w₀` of the colimits is a parameter: with `w₀` the universe `w''` of the
1-morphisms, every hom-category of a target is thin, by Freyd's argument.
Catalogue: ht-def-conditions-on-the-target-2-category-s-for-the-bivariant-exte. -/
theorem IsBivariantExtensionTarget.subsingleton_hom₂ {S : Type u} [Bicategory.{v, w} S]
    (h : IsBivariantExtensionTarget.{w} S) {a b : S} (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  haveI := h.isLocallyPresentable_hom a b
  ComplementaryLemmas.BivariantExtension.subsingleton_hom_of_isLocallyPresentable f g

/-- The Morita bicategory of `k`-algebras, bimodules and maps of bimodules is a target: bimodules
have all small colimits, `[1] ⊗ A` and `A^[1]` are the algebra of triangular matrices over `A`.
Catalogue: ht-def-conditions-on-the-target-2-category-s-for-the-bivariant-exte. -/
theorem isBivariantExtensionTarget_alg2 (k : Type u) [CommRing k] :
    IsBivariantExtensionTarget.{u} (Morita.Alg2.{u} k) where
  isLocallyPresentable_hom A B :=
    (ComplementaryLemmas.BivariantExtension.bivariantExtensionTarget_alg2.1 A B).1
  hasZeroObject_hom A B := (ComplementaryLemmas.BivariantExtension.bivariantExtensionTarget_alg2.1 A B).2
  preservesColimits_precomp :=
    ComplementaryLemmas.BivariantExtension.bivariantExtensionTarget_alg2.2.1
  preservesColimits_postcomp :=
    ComplementaryLemmas.BivariantExtension.bivariantExtensionTarget_alg2.2.2
  exists_zero := ComplementaryLemmas.BivariantExtension.exists_zero_alg2 k
  exists_tensor := ComplementaryLemmas.BivariantExtension.exists_tensor_alg2
  exists_cotensor := ComplementaryLemmas.BivariantExtension.exists_cotensor_alg2

/-- The restrictions `Φ`, `Φ*` of a pseudofunctor out of `Corr(C)_{vert;co-adm}`, with the
identity identifications and the base-change isomorphisms of Cartesian squares, form a bivariant
assignment for `(vert, co-adm)`.
Catalogue: ht-def-bivariant-assignment-with-base-change-isomorphisms-not-assum. -/
theorem nonempty_bivariantAssignment_corr {C : Type u} [Category.{v} C] {T : AdmissibleTriple C}
    (K : CoAdmissibleClass T) {S : Type*} [Bicategory S]
    (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S) :
    Nonempty (BivariantAssignment S T.vert K.coAdm) :=
  ⟨{ covariant := Corr.restrictVert (T := K.coAdmTriple) Φ
     shriek := K.starCoAdm Φ
     objEquiv := fun c => Bicategory.Equivalence.id _
     baseChange := fun h hα₀ hα₁ hβ₀ hβ₁ =>
       haveI : IsIso (K.baseChangeTwoCell Φ h hα₀ hα₁ hβ₀ hβ₁) := by
         unfold CoAdmissibleClass.baseChangeTwoCell
         dsimp only
         exact IsIso.comp_isIso' (Iso.isIso_inv _)
           (IsIso.comp_isIso' (Iso.isIso_hom (Φ.map₂Iso _)) (Iso.isIso_hom _))
       whiskerLeftIso _ (λ_ _) ≪≫ asIso (K.baseChangeTwoCell Φ h hα₀ hα₁ hβ₀ hβ₁) ≪≫
         (λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)).symm }⟩

/-- A bivariant assignment on `Fin 2` (all maps) into `LocallyDiscrete (Fin 2)` has
`Φ(0) = Φ(1)`: `Φ(0) ≤ Φ(1)` by covariance, `Φ(1) ≃ Φ^!(1) ≤ Φ^!(0) ≃ Φ(0)` by contravariance.
Catalogue: ht-def-bivariant-assignment-with-base-change-isomorphisms-not-assum. -/
theorem bivariantAssignment_fin_obj_eq
    (B : BivariantAssignment (LocallyDiscrete (Fin 2)) (⊤ : MorphismProperty (Fin 2)) ⊤) :
    B.covariant.obj (.mk ⟨0⟩) = B.covariant.obj (.mk ⟨1⟩) := by
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have h₁ := loc_le (B.covariant.map ((⊤ : MorphismProperty (Fin 2)).locHom (homOfLE h01) trivial))
  have h₂ := loc_le (B.shriek.map ((⊤ : MorphismProperty (Fin 2)).locHomOp (homOfLE h01) trivial))
  exact congrArg LocallyDiscrete.mk (le_antisymm h₁
    ((loc_le (B.objEquiv 1).hom).trans (h₂.trans (loc_le (B.objEquiv 0).inv))))

section Comparison

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} (K : CoAdmissibleClass T)
  {S : Type*} [Bicategory S] (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S)

/-- If `Φ^!_adm(δ)` is taken to be `Φ*(δ)` with the adjunction whose unit is `pullbackUnitIso`,
the comparison `Φ^!_adm(δ) → Φ*(δ)` is the identity (GR's characterisation of the isomorphism).
Catalogue: ht-con-canonical-isomorphism-of-the-two-pullback-functors-on-adm-co. -/
theorem shriekToStar_eq_id {X Y : C} (δ : X ⟶ Y) (hδ : (T.adm ⊓ K.coAdm) δ)
    (adj : (Corr.restrictVert Φ).map (T.vert.locHom δ (T.adm_le_vert _ hδ.1)) ⊣
      (K.starCoAdm Φ).map (K.coAdm.locHomOp δ hδ.2))
    (h : adj.unit = (K.pullbackUnitIso Φ δ hδ).hom) :
    K.shriekToStar Φ δ hδ adj = 𝟙 _ := by
  unfold CoAdmissibleClass.shriekToStar
  rw [← h]
  have key : (ρ_ _).inv ≫ rightZigzag adj.unit adj.counit ≫ (λ_ _).hom = 𝟙 _ := by
    rw [adj.right_triangle]; bicategory
  refine Eq.trans ?_ key
  bicategory

/-- For an extension to `adm ∩ co-adm`, the comparison of its adjunction `Φ(δ) ⊣ Φ*(δ)` with
`Φ*(δ)` is the identity: the extension's `Φ^!_adm(δ)` is `Φ*(δ)` (Remark 5.5.5).
Catalogue: ht-con-extension-of-isom-vert-co-adm-to-adm-co-adm-vert-co-adm. -/
theorem AdmExtension.shriekToStar_adj (E : K.AdmExtension Φ) {X Y : C} (δ : X ⟶ Y)
    (hδ : (T.adm ⊓ K.coAdm) δ) : K.shriekToStar Φ δ hδ (E.adj δ hδ) = 𝟙 _ :=
  shriekToStar_eq_id K Φ δ hδ _ (E.unit_eq δ hδ)

/-- Into the poset `LocallyDiscrete (Fin 2)` (unique 2-morphisms) every `Φ` extends to
`adm ∩ co-adm`, with unit `pullbackUnitIso`.
Catalogue: ht-con-extension-of-isom-vert-co-adm-to-adm-co-adm-vert-co-adm. -/
theorem nonempty_admExtension_fin
    (Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ LocallyDiscrete (Fin 2)) :
    Nonempty (K.AdmExtension Φ) :=
  ⟨{ adj := fun δ hδ =>
      { unit := (K.pullbackUnitIso Φ δ hδ).hom
        counit := eqToHom (loc_eq _ _)
        left_triangle := loc₂_eq _ _
        right_triangle := loc₂_eq _ _ }
     unit_eq := fun _ _ => rfl }⟩

end Comparison

section Diagrams

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} (K : CoAdmissibleClass T)

/-- A constant diagram satisfies GR's conditions (1)–(6).
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
theorem isTriDiagram_const (l m n : ℕ) (X : C) :
    K.IsTriDiagram ((Functor.const (CoAdmissibleClass.TriShape l m n)).obj X) where
  coAdm_mem _ _ _ := K.coAdm.id_mem X
  vert_mem _ _ _ := T.vert.id_mem X
  adm_mem _ _ _ := T.adm.id_mem X
  isPullback _ _ _ _ _ _ _ _ _ := IsPullback.of_id_fst
  defect_nl _ _ _ _ _ _ _ _ _ := by
    apply (fun _ _ f (_ : IsIso f) => ⟨T.adm.of_isIso f, K.coAdm.of_isIso f⟩ :
      MorphismProperty.isomorphisms C ≤ T.adm ⊓ K.coAdm)
    exact defectIn_isomorphisms (T := T) _ (T.vert.id_mem X) (T.horiz.id_mem X) IsPullback.of_id_fst
  defect_mn _ _ _ _ _ _ _ _ _ := by
    apply (fun _ _ f (_ : IsIso f) => ⟨T.adm.of_isIso f, K.coAdm.of_isIso f⟩ :
      MorphismProperty.isomorphisms C ≤ T.adm ⊓ K.coAdm)
    exact defectIn_isomorphisms (T := T) _ (T.vert.id_mem X) (T.horiz.id_mem X) IsPullback.of_id_fst

end Diagrams

section Cells

/-- The counit of an adjunction `l ⊣ r` is invertible if its unit is and `l` has a left inverse. -/
theorem isIso_counit {S : Type*} [Bicategory S] {a b : S} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r)
    [IsIso adj.unit] (l' : b ⟶ a) (i : l' ≫ l ≅ 𝟙 b) : IsIso adj.counit := by
  have h : IsIso (l ◁ adj.counit) := by
    have := adj.left_triangle
    rw [leftZigzag, bicategoricalComp] at this
    have h₁ : IsIso (adj.unit ▷ l ≫ (α_ _ _ _).hom ≫ l ◁ adj.counit) := by
      have e : adj.unit ▷ l ≫ (α_ _ _ _).hom ≫ l ◁ adj.counit = (λ_ l).hom ≫ (ρ_ l).inv := by
        rw [← this]; simp
      rw [e]; infer_instance
    have h₂ := IsIso.of_isIso_comp_left (adj.unit ▷ l) ((α_ _ _ _).hom ≫ l ◁ adj.counit)
    exact IsIso.of_isIso_comp_left (α_ _ _ _).hom (l ◁ adj.counit)
  have h₁ : IsIso ((l' ≫ l) ◁ adj.counit) := by
    rw [comp_whiskerLeft]; infer_instance
  have h₂ : IsIso (𝟙 b ◁ adj.counit) := by
    have e : 𝟙 b ◁ adj.counit = i.inv ▷ _ ≫ (l' ≫ l) ◁ adj.counit ≫ i.hom ▷ _ := by
      rw [whisker_exchange]; simp
    rw [e]; infer_instance
  have e : adj.counit = (λ_ _).inv ≫ 𝟙 b ◁ adj.counit ≫ (λ_ _).hom := by simp
  rw [e]; infer_instance

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} {K : CoAdmissibleClass T}
  {S : Type*} [Bicategory S] {Φ : Corr K.coAdmTriple.toCorrespondenceClasses ⥤ᵖ S}

theorem isIso_baseChangeTwoCell {X₀₁ X₀₀ X₁₁ X₁₀ : C} {ε₀ : X₀₁ ⟶ X₀₀} {γ₁ : X₀₁ ⟶ X₁₁}
    {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀} (h : IsPullback ε₀ γ₁ γ₀ ε₁) (hε₀ : K.coAdm ε₀)
    (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀) (hγ₁ : T.vert γ₁) :
    IsIso (K.baseChangeTwoCell Φ h hε₀ hε₁ hγ₀ hγ₁) := by
  unfold CoAdmissibleClass.baseChangeTwoCell
  dsimp only
  exact IsIso.comp_isIso' (Iso.isIso_inv _)
    (IsIso.comp_isIso' (Iso.isIso_hom (Φ.map₂Iso _)) (Iso.isIso_hom _))

/-- The 2-morphism of a square whose defect of Cartesianness is an isomorphism is invertible.
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
theorem AdmExtension.isIso_squareCell (E : K.AdmExtension Φ) {X X₀₀ X₁₁ X₁₀ P : C}
    {ε₀ : X ⟶ X₀₀} {γ₁ : X ⟶ X₁₁} {γ₀ : X₀₀ ⟶ X₁₀} {ε₁ : X₁₁ ⟶ X₁₀} {p : P ⟶ X₀₀} {q : P ⟶ X₁₁}
    (h : IsPullback p q γ₀ ε₁) (δ : X ⟶ P) [IsIso δ] (h₁ : δ ≫ p = ε₀) (h₂ : δ ≫ q = γ₁)
    (hδ : (T.adm ⊓ K.coAdm) δ) (hε₀ : K.coAdm ε₀) (hε₁ : K.coAdm ε₁) (hγ₀ : T.vert γ₀)
    (hγ₁ : T.vert γ₁) : IsIso (E.squareCell h δ h₁ h₂ hδ hε₀ hε₁ hγ₀ hγ₁) := by
  have : IsIso (E.adj δ hδ).unit := by
    rw [E.unit_eq]
    infer_instance
  have hi : T.vert (inv δ) := T.vert.of_isIso _
  have : IsIso (E.adj δ hδ).counit :=
    isIso_counit (E.adj δ hδ) ((Corr.restrictVert Φ).map (T.vert.locHom (inv δ) hi))
      (((Corr.restrictVert Φ).mapComp' (T.vert.locHom (inv δ) hi)
        (T.vert.locHom δ (T.adm_le_vert _ hδ.1)) (𝟙 _)
          (congrArg Quiver.Hom.toLoc (WideSubcategory.hom_ext _ (IsIso.inv_hom_id δ)))).symm ≪≫
        (Corr.restrictVert Φ).mapId _)
  have hb := isIso_baseChangeTwoCell (Φ := Φ) h
  unfold CoAdmissibleClass.AdmExtension.squareCell
  dsimp only
  exact IsIso.comp_isIso' (Iso.isIso_hom (whiskerRightIso _ _))
    (IsIso.comp_isIso' (Iso.isIso_hom (whiskerLeftIso _ _)) (IsIso.comp_isIso' (Iso.isIso_hom _)
      (IsIso.comp_isIso' (Iso.isIso_hom (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (asIso (E.adj δ hδ).counit) _ ≪≫ λ_ _))) (hb _ _ _ _))))

variable {E : K.AdmExtension Φ} {l m n : ℕ} {c : CoAdmissibleClass.TriShape l m n ⥤ C}
  {hc : K.IsTriDiagram c} {x y z t : CoAdmissibleClass.TriShape l m n}

/-- The 2-cell of `s` on an `m`–`n` square that `c` takes to a Cartesian square is invertible, in
particular on squares with two parallel identities.
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
theorem TriDiagramFunctor.isIso_cellMN (F : CoAdmissibleClass.TriDiagramFunctor E c hc) (a : x ⟶ y)
    (b : x ⟶ z) (b' : y ⟶ t) (a' : z ⟶ t) (ha : x.1 = y.1 ∧ x.2.2 = y.2.2)
    (hb : x.1 = z.1 ∧ x.2.1 = z.2.1) (hb' : y.1 = t.1 ∧ y.2.1 = t.2.1)
    (ha' : z.1 = t.1 ∧ z.2.2 = t.2.2) (w : a ≫ b' = b ≫ a')
    (h : IsPullback (c.map b) (c.map a) (c.map a') (c.map b')) :
    IsIso (F.cellMN a b b' a' ha hb hb' ha' w) := by
  have := hasPullback_ofHasPullbacksAgainst (P := T.horiz) (P' := T.vert)
    (K.coAdm_le_horiz _ (hc.coAdm_mem b' hb'.1 hb'.2)) (hc.vert_mem a' ha'.1 ha'.2)
  have := hasPullback_symmetry (c.map b') (c.map a')
  have : IsIso (CommSq.defect (c.map_commSq ⟨w.symm⟩)) :=
    defectIn_isomorphisms (T := T) (c.map_commSq ⟨w.symm⟩) (hc.vert_mem a' ha'.1 ha'.2)
      (K.coAdm_le_horiz _ (hc.coAdm_mem b' hb'.1 hb'.2)) h
  exact AdmExtension.isIso_squareCell E _ (CommSq.defect (c.map_commSq ⟨w.symm⟩))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) _ _ _ _ _

/-- The 2-cells of `s` on `n`–`l` squares are invertible (GR's property (5)).
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
theorem TriDiagramFunctor.isIso_cellNL (F : CoAdmissibleClass.TriDiagramFunctor E c hc) (a : x ⟶ y)
    (b : x ⟶ z) (b' : y ⟶ t) (a' : z ⟶ t) (ha : x.1 = y.1 ∧ x.2.1 = y.2.1)
    (hb : x.2 = z.2) (hb' : y.2 = t.2) (ha' : z.1 = t.1 ∧ z.2.1 = t.2.1) (w : a ≫ b' = b ≫ a') :
    IsIso (F.cellNL a b b' a' ha hb hb' ha' w) :=
  F.isIso_mate a b b' a' ha hb hb' ha' w

/-- GR's claim that a diagram `c` has a functor `s`, under the base-change condition on `Φ`, whose
values on admissible maps have right adjoints.
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
theorem nonempty_triDiagramFunctor (hΦ : K.BaseChangeCondition Φ)
    (hadj : ∀ {X Y : C} (f : X ⟶ Y) (hf : T.adm f),
      IsLeftAdjoint ((Corr.restrictVert Φ).map (T.vert.locHom f (T.adm_le_vert _ hf)))) :
    Nonempty (CoAdmissibleClass.TriDiagramFunctor E c hc) :=
  ComplementaryLemmas.TriDiagram.nonempty_triDiagramFunctor hΦ hadj E hc

end Cells

section Powersets

open ComplementaryLemmas.PowersetExtension

variable {l m n : ℕ} {c : CoAdmissibleClass.TriShape l m n ⥤ Type u}
  {hc : injections.IsTriDiagram c} {x y z t : CoAdmissibleClass.TriShape l m n}

/-- For the power sets, with direct images along all maps and inverse images along injections, every
diagram of sets has a functor `s`.
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
theorem nonempty_triDiagramFunctor_powersets :
    Nonempty (CoAdmissibleClass.TriDiagramFunctor powersetsExtension c hc) :=
  nonempty_triDiagramFunctor baseChangeCondition_powersets fun f _ => ⟨⟨_, vertAdjunction f⟩⟩

/-- For the power sets the 2-cell of `s` on an `m`–`n` square is invertible if and only if the
square is Cartesian.
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
theorem isIso_cellMN_powersets_iff
    (F : CoAdmissibleClass.TriDiagramFunctor powersetsExtension c hc) (a : x ⟶ y)
    (b : x ⟶ z) (b' : y ⟶ t) (a' : z ⟶ t) (ha : x.1 = y.1 ∧ x.2.2 = y.2.2)
    (hb : x.1 = z.1 ∧ x.2.1 = z.2.1) (hb' : y.1 = t.1 ∧ y.2.1 = t.2.1)
    (ha' : z.1 = t.1 ∧ z.2.2 = t.2.2) (w : a ≫ b' = b ≫ a') :
    IsIso (F.cellMN a b b' a' ha hb hb' ha' w) ↔
      IsPullback (c.map b) (c.map a) (c.map a') (c.map b') :=
  ⟨fun _ => isPullback_of_isIso (hc.coAdm_mem b hb.1 hb.2) (hc.coAdm_mem b' hb'.1 hb'.2)
    (by rw [← c.map_comp, ← w, c.map_comp]) (F.cellMN a b b' a' ha hb hb' ha' w),
    TriDiagramFunctor.isIso_cellMN F a b b' a' ha hb hb' ha' w⟩

/-- One point, except for the empty set at the initial corner of an `m`–`n` square. -/
def cornerDiagram : CoAdmissibleClass.TriShape 0 1 1 ⥤ Type u where
  obj x := ULift (PLift (x.2.1 = 1 ∨ x.2.2.unop = 0))
  map f := TypeCat.ofHom fun p => ⟨⟨p.down.down.imp
    (fun h => le_antisymm (Fin.le_last _) (h.ge.trans (leOfHom f.2.1)))
    fun h => le_antisymm ((leOfHom f.2.2.unop).trans h.le) (Fin.zero_le _)⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (x : CoAdmissibleClass.TriShape 0 1 1) : Subsingleton (cornerDiagram.{u}.obj x) :=
  inferInstanceAs (Subsingleton (ULift (PLift _)))

theorem isTriDiagram_cornerDiagram : injections.IsTriDiagram cornerDiagram.{u} where
  coAdm_mem _ _ _ := (mono_iff_injective _).2 (Function.injective_of_subsingleton _)
  vert_mem _ _ _ := trivial
  adm_mem _ _ _ := trivial
  isPullback a b b' a' ha hb hb' ha' w := by
    have h {x y : CoAdmissibleClass.TriShape 0 1 1} (f : x ⟶ y) (h : x.2 = y.2) :
        IsIso (cornerDiagram.{u}.map f) := by
      obtain rfl : x = y :=
        Prod.ext (congrArg op (Subsingleton.elim (α := Fin 1) x.1.unop y.1.unop)) h
      rw [show f = 𝟙 x from Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
        (Subsingleton.elim _ _))]
      infer_instance
    have := h b hb
    have := h b' hb'
    exact IsPullback.of_vert_isIso (cornerDiagram.map_commSq ⟨w⟩)
  defect_nl _ _ _ _ _ _ _ _ _ :=
    ⟨trivial, (mono_iff_injective _).2 (Function.injective_of_subsingleton _)⟩
  defect_mn _ _ _ _ _ _ _ _ _ :=
    ⟨trivial, (mono_iff_injective _).2 (Function.injective_of_subsingleton _)⟩

/-- The 2-cell of `s` on an `m`–`n` square need not be invertible.
Catalogue: ht-con-functor-s-attached-to-a-factorization-diagram-c-via-co-adm-a. -/
theorem not_isIso_cellMN_cornerDiagram (F : CoAdmissibleClass.TriDiagramFunctor powersetsExtension
    cornerDiagram.{u} isTriDiagram_cornerDiagram) :
    ¬ IsIso (F.cellMN (x := (op 0, 0, op 1)) (y := (op 0, 1, op 1)) (z := (op 0, 0, op 0))
      (t := (op 0, 1, op 0)) (𝟙 _, homOfLE (Fin.zero_le 1), 𝟙 _)
      (𝟙 _, 𝟙 _, (homOfLE (Fin.zero_le 1)).op) (𝟙 _, 𝟙 _, (homOfLE (Fin.zero_le 1)).op)
      (𝟙 _, homOfLE (Fin.zero_le 1), 𝟙 _) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl) := by
  rw [isIso_cellMN_powersets_iff, Types.isPullback_iff]
  rintro ⟨-, -, h⟩
  obtain ⟨x, -⟩ := h ⟨⟨.inr rfl⟩⟩ ⟨⟨.inl rfl⟩⟩ (Subsingleton.elim _ _)
  exact x.down.down.elim (by decide) (by decide)

end Powersets

end CategoryTheory.ExtensionSanity
