import Canon.AlgebraicGeometry.IndCoh.ShriekFunctoriality
import Canon.Lemmas.ComplementaryLemmas.Bicategory.InvertibleMates
import Canon.Lemmas.ComplementaryLemmas.Bicategory.StrictPasting
import Canon.Lemmas.ComplementaryLemmas.DerivedCategory.OriginOfLine
import Canon.Lemmas.ComplementaryLemmas.IndCoh.SchematicPushforward
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Category.Cat.Terminal
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.PEmpty
import Mathlib.Algebra.Category.ModuleCat.Colimits

universe w u₁ w₁ v u u' w'

open CategoryTheory Opposite Limits AlgebraicGeometry AlgebraicGeometry.IndCohData
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry.IndCohShriekSanity

/-- Isomorphic left adjoints have isomorphic right adjoints. -/
theorem rightAdjoint_iso {B : Type u₁} [Bicategory.{w₁, v} B] {a b : B} {L L' : a ⟶ b}
    [Bicategory.IsLeftAdjoint L] [Bicategory.IsLeftAdjoint L'] (e : L ≅ L') :
    Nonempty (Bicategory.rightAdjoint L' ≅ Bicategory.rightAdjoint L) :=
  ⟨asIso (Bicategory.conjugateEquiv (Bicategory.Adjunction.ofIsLeftAdjoint L')
    (Bicategory.Adjunction.ofIsLeftAdjoint L) e.hom)⟩

/-- Postcomposition with an identity is fully faithful. -/
theorem postcomp_id_full_faithful {B : Type u₁} [Bicategory.{w₁, v} B] (a b : B) :
    (Bicategory.postcomp a (𝟙 b)).Full ∧ (Bicategory.postcomp a (𝟙 b)).Faithful :=
  let e : 𝟭 (a ⟶ b) ≅ Bicategory.postcomp a (𝟙 b) :=
    NatIso.ofComponents (fun f => (ρ_ f).symm) (fun η => by
      simp only [Functor.id_map, Iso.symm_hom, Bicategory.postcomp_map,
        Bicategory.whiskerRight_id]
      exact (Iso.inv_hom_id_assoc _ _).symm)
  ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e⟩

section General

variable {𝒮 : Type u} [Category.{v} 𝒮] {B : Type u₁} [Bicategory.{w₁, w} B] {K : DGStructure B}
  (D : IndCohData 𝒮 B K)

/-- `f_* ⊣ f^{!,QCoh}`.
Catalogue: ht-def-exceptional-inverse-image-functor. -/
theorem qcohShriek_adjunction {X Y : 𝒮} (f : X ⟶ Y) [Bicategory.IsLeftAdjoint (D.push f)] :
    Nonempty (Bicategory.Adjunction (D.push f) (D.qcohShriek f)) :=
  ⟨Bicategory.Adjunction.ofIsLeftAdjoint _⟩

/-- `(id_X)^{!,QCoh} ≃ id`: the unit law of `f_*` passes to its right adjoint.
Catalogue: ht-def-exceptional-inverse-image-functor. -/
theorem qcohShriek_id (X : 𝒮) [Bicategory.IsLeftAdjoint (D.push (𝟙 X))] :
    Nonempty (D.qcohShriek (𝟙 X) ≅ 𝟙 (D.qcoh X)) :=
  ⟨(asIso (Bicategory.conjugateEquiv (Bicategory.Adjunction.id (D.qcoh X))
    (Bicategory.Adjunction.ofIsLeftAdjoint (D.push (𝟙 X))) (D.pushId X).hom)).symm⟩

/-- The composition law of `f_*` passes to its right adjoint:
`(g ∘ f)^{!,QCoh} ≃ f^{!,QCoh} ∘ g^{!,QCoh}`.
Catalogue: ht-def-exceptional-inverse-image-functor. -/
theorem qcohShriek_comp {X Y Z : 𝒮} (f : X ⟶ Y) (g : Y ⟶ Z) [Bicategory.IsLeftAdjoint (D.push f)]
    [Bicategory.IsLeftAdjoint (D.push g)] [Bicategory.IsLeftAdjoint (D.push (f ≫ g))] :
    Nonempty (D.qcohShriek (f ≫ g) ≅ D.qcohShriek g ≫ D.qcohShriek f) :=
  ⟨(asIso (Bicategory.conjugateEquiv ((Bicategory.Adjunction.ofIsLeftAdjoint (D.push f)).comp
    (Bicategory.Adjunction.ofIsLeftAdjoint (D.push g)))
    (Bicategory.Adjunction.ofIsLeftAdjoint (D.push (f ≫ g))) (D.pushComp f g).hom)).symm⟩

/-- `f_*^IndCoh` restricts on `Coh(X)` to `f_*|Coh` followed by `Coh(Y) ↪ IndCoh(Y)`.
Catalogue: ht-con-f-indcoh-via-ind-extension-of-f-on-coh. -/
theorem indCohPushOfCoh_restrict {X Y : 𝒮} {f : X ⟶ Y} (P : D.CohPushforward f) :
    Nonempty (D.cohYoneda X ≫ D.indCohPushOfCoh P ≅ P.functor ≫ D.cohYoneda Y) :=
  ⟨D.indExtIso _ _ _⟩

/-- `f_*|Coh` is unique up to isomorphism: `Coh(Y) ↪ QCoh(Y)` is fully faithful.
Catalogue: ht-con-f-indcoh-via-ind-extension-of-f-on-coh. -/
theorem cohPushforward_functor_iso {X Y : 𝒮} {f : X ⟶ Y} (P P' : D.CohPushforward f) :
    Nonempty (P.functor ≅ P'.functor) :=
  have := (D.full_cohIncl Y (D.coh X)).1
  have := (D.full_cohIncl Y (D.coh X)).2
  ⟨(Bicategory.postcomp _ (D.cohIncl Y)).preimageIso (P.iso ≪≫ P'.iso.symm)⟩

/-- `f_*^IndCoh` is a function of `f` up to isomorphism: any two ways `P`, `P'` of carrying `Coh`
into `Coh` along `f` give isomorphic ind-extensions.
Catalogue: ht-con-f-indcoh-via-ind-extension-of-f-on-coh. -/
theorem indCohPushOfCoh_iso {X Y : 𝒮} {f : X ⟶ Y} (P P' : D.CohPushforward f) :
    Nonempty (D.indCohPushOfCoh P ≅ D.indCohPushOfCoh P') :=
  let ⟨e⟩ := cohPushforward_functor_iso D P P'
  D.indExt_unique _ _ _ _ (D.isContinuous_indExt _ _ _)
    (D.indExtIso _ _ _ ≪≫ Bicategory.whiskerRightIso e _)

/-- `f_*^IndCoh ⊣ f^!` (for `f_*` preserving `Coh`).
Catalogue: ht-con-f-as-right-adjoint-of-f-indcoh. -/
theorem shriekOfCoh_adjunction {X Y : 𝒮} {f : X ⟶ Y} (P : D.CohPushforward f)
    [Bicategory.IsLeftAdjoint (D.indCohPushOfCoh P)] :
    Nonempty (Bicategory.Adjunction (D.indCohPushOfCoh P) (D.shriekOfCoh P)) :=
  ⟨Bicategory.Adjunction.ofIsLeftAdjoint _⟩

/-- `f^!` depends only on `f_*|Coh` up to isomorphism.
Catalogue: ht-con-f-as-right-adjoint-of-f-indcoh. -/
theorem shriekOfCoh_iso {X Y : 𝒮} {f : X ⟶ Y} (P P' : D.CohPushforward f)
    [Bicategory.IsLeftAdjoint (D.indCohPushOfCoh P)]
    [Bicategory.IsLeftAdjoint (D.indCohPushOfCoh P')] :
    Nonempty (D.shriekOfCoh P' ≅ D.shriekOfCoh P) :=
  let ⟨i⟩ := indCohPushOfCoh_iso D P P'
  rightAdjoint_iso i

/-- For proper `f`, `f_*^IndCoh` restricts on `Coh(X)` to the proper pushforward `Coh(X) → Coh(Y)`.
Catalogue: ht-con-indcoh-direct-image-functor. -/
theorem properIndCohPush_restrict {X Y : 𝒮} (f : X ⟶ Y) (hf : D.proper f) :
    Nonempty (D.cohYoneda X ≫ D.properIndCohPush f hf ≅ D.cohPush f hf ≫ D.cohYoneda Y) :=
  ⟨D.indExtIso _ _ _⟩

/-- For an open embedding `j`, `Ψ_Y ∘ j_*^IndCoh ≃ j_* ∘ Ψ_X` (GR Ch. 4, Prop. 2.1.2).
Catalogue: ht-con-indcoh-direct-image-functor. -/
theorem openPush_psi {X Y : 𝒮} (j : X ⟶ Y) (hj : D.isOpen j) :
    Nonempty (D.openPush j hj ≫ D.psi Y ≅ D.psi X ≫ D.push j) :=
  ⟨D.openPushIso j hj⟩

/-- For proper `f`, `f_*^IndCoh ⊣ f^!`.
Catalogue: ht-def-exceptional-inverse-image-functor-3. -/
theorem properShriek_adjunction {X Y : 𝒮} (f : X ⟶ Y) (hf : D.proper f)
    [Bicategory.IsLeftAdjoint (D.properIndCohPush f hf)] :
    Nonempty (Bicategory.Adjunction (D.properIndCohPush f hf) (D.properShriek f hf)) :=
  ⟨Bicategory.Adjunction.ofIsLeftAdjoint _⟩

/-- `Ψ_X` restricted to `Coh(X)` is the tautological embedding `Coh(X) ↪ QCoh(X)`.
Catalogue: ht-con-the-comparison-functor-z-indcoh-z-qcoh-z. -/
theorem psi_restrict (X : 𝒮) : Nonempty (D.cohYoneda X ≫ D.psi X ≅ D.cohIncl X) :=
  ⟨D.indExtIso _ _ _⟩

/-- `Ψ_X` is the only continuous functor `IndCoh(X) → QCoh(X)` restricting to `Coh(X) ↪ QCoh(X)`.
Catalogue: ht-con-the-comparison-functor-z-indcoh-z-qcoh-z. -/
theorem psi_unique (X : 𝒮) (G : D.indCoh X ⟶ D.qcoh X) (hG : K.IsContinuous G)
    (e : D.cohYoneda X ≫ G ≅ D.cohIncl X) : Nonempty (G ≅ D.psi X) :=
  D.indExt_unique _ _ _ G hG e

variable {pts : 𝒮 ⥤ AffineScheme.{w}ᵒᵖ ⥤ Type w} {Y : AffineScheme.{w}ᵒᵖ ⥤ Type w}
  {P : IndPresentation pts Y}

/-- The insertions are compatible along composites: `ins_k ∘ (f_{j,k})_* ∘ (f_{i,j})_* ≃ ins_i`.
Catalogue: ht-con-naive-pushforward-colimit-of-qcoh-on-an-ind-scheme. -/
theorem naiveQCohColimit_ins_comp (C : D.NaiveQCohColimit P) {i j k : P.I} (g : i ⟶ j)
    (h : j ⟶ k) : Nonempty (D.push (P.X.map g) ≫ D.push (P.X.map h) ≫ C.ins k ≅ C.ins i) :=
  ⟨Bicategory.whiskerLeftIso (D.push (P.X.map g)) (C.insIso h) ≪≫ C.insIso g⟩

end General

section PsiAgreement

variable {𝒮 : Type u} [Category.{v} 𝒮] {D : IndCohData 𝒮 SSet.QCat.{u'} DGStructure.qcat.{u', w'}}
  {P : IndCohTheory.{w', u'} 𝒮}

/-- Under a `PsiAgreement`, the transported `IndCohTheory.Ψ` restricts on `Coh(X)` to
`Coh(X) ↪ QCoh(X)` followed by the equivalence of the `QCoh(X)`.
Catalogue: ht-con-the-comparison-functor-z-indcoh-z-qcoh-z. -/
theorem psiAgreement_restrict (A : D.PsiAgreement P) (X : 𝒮) :
    Nonempty (D.cohYoneda X ≫ (A.indCohEquiv X).hom ≫ (ObjectProperty.homMk (P.Ψ X) :
      (⟨P.indCoh.obj (op X), P.quasicategory_indCoh X⟩ : SSet.QCat) ⟶
        ⟨P.qcoh.obj (op X), P.quasicategory_qcoh X⟩) ≅ D.cohIncl X ≫ (A.qcohEquiv X).hom) :=
  ⟨Bicategory.whiskerLeftIso (D.cohYoneda X) (A.psiIso X).symm ≪≫ (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (D.indExtIso _ _ _) _⟩

/-- Under a `PsiAgreement`, every continuous `G : IndCoh(X) → QCoh(X)` restricting to
`Coh(X) ↪ QCoh(X)` is, through the equivalences, the transported `IndCohTheory.Ψ`.
Catalogue: ht-con-the-comparison-functor-z-indcoh-z-qcoh-z. -/
theorem psiAgreement_unique (A : D.PsiAgreement P) (X : 𝒮) (G : D.indCoh X ⟶ D.qcoh X)
    (hG : DGStructure.qcat.{u', w'}.IsContinuous G) (e : D.cohYoneda X ≫ G ≅ D.cohIncl X) :
    Nonempty (G ≫ (A.qcohEquiv X).hom ≅ (A.indCohEquiv X).hom ≫ (ObjectProperty.homMk (P.Ψ X) :
      (⟨P.indCoh.obj (op X), P.quasicategory_indCoh X⟩ : SSet.QCat) ⟶
        ⟨P.qcoh.obj (op X), P.quasicategory_qcoh X⟩)) :=
  let ⟨i⟩ := psi_unique D X G hG e
  ⟨Bicategory.whiskerRightIso i _ ≪≫ A.psiIso X⟩

end PsiAgreement

/-- The base-change square of a schematic pushforward commutes: `g ∘ x' = y ∘ g'`.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem schematicIndCohPush_square {𝒮 : Type u} [Category.{v} 𝒮] {K : DGStructure Cat.{w₁, u₁}}
    {D : IndCohData 𝒮 Cat.{w₁, u₁} K} {Φ : D.ShriekPseudofunctor} {PF : D.SchemePushforward Φ}
    {𝒳 𝒴 : 𝒮ᵒᵖ ⥤ Type v} {g : 𝒳 ⟶ 𝒴} {hg : ComplementaryLemmas.IndCohData.IsFlat D g}
    (G : SchematicIndCohPush PF g hg) (S : 𝒮)
    (y : 𝒴.obj (op S)) :
    yonedaEquiv.symm (G.basePoint S y) ≫ g = yoneda.map (G.baseMap S y) ≫ yonedaEquiv.symm y :=
  (G.isPullback S y).w

section Schematic

variable {𝒮 : Type u} [Category.{v} 𝒮] {K : DGStructure Cat.{w₁, u₁}}
  {D : IndCohData 𝒮 Cat.{w₁, u₁} K} {Φ : D.ShriekPseudofunctor} {PF : D.SchemePushforward Φ}
  {𝒳 𝒴 : 𝒮ᵒᵖ ⥤ Type v} {g : 𝒳 ⟶ 𝒴} {hg : ComplementaryLemmas.IndCohData.IsFlat D g}

/-- Over a map `f : T → S` of points of `𝒴`, two Cartesian squares `T' = T ×_𝒴 𝒳`,
`S' = S ×_𝒴 𝒳` have a map `k : T' → S'` of base schemes over `f`, with Cartesian square in `𝒮`. -/
theorem exists_baseHom {T S T' S' : 𝒮} (f : T ⟶ S) {yT : 𝒴.obj (op T)} {y : 𝒴.obj (op S)}
    (hy : 𝒴.map f.op y = yT) (gT : T' ⟶ T) (g' : S' ⟶ S) {xT : 𝒳.obj (op T')}
    {x' : 𝒳.obj (op S')}
    (sqT : IsPullback (yonedaEquiv.symm xT) (yoneda.map gT) g (yonedaEquiv.symm yT))
    (sq : IsPullback (yonedaEquiv.symm x') (yoneda.map g') g (yonedaEquiv.symm y)) :
    ∃ k : T' ⟶ S', IsPullback k gT g' f ∧ 𝒳.map k.op x' = xT :=
  ComplementaryLemmas.SchematicPushforward.BaseSquare.exists_hom f hy ⟨_, gT, xT, sqT⟩ ⟨_, g', x', sq⟩

/-- Two squares with the same right edge `r`, through isomorphisms `b`, `b₂ ≫ β`. -/
theorem comm_of_isos {C C₁ C₂ : Type*} [Category C] [Category C₁] [Category C₂] (F₁ : C₁ ⥤ C)
    (F₂ : C₂ ⥤ C) {A A' P : C₁} {B B' Q : C₂} {Z : C} (a : A ⟶ P) (b : A' ≅ P)
    (n : F₁.obj A ⟶ F₂.obj B) (n' : F₁.obj A' ⟶ F₂.obj B') (a₂ : B ⟶ Q) (b₂ : B' ≅ Q)
    (r : F₁.obj P ⟶ Z) (β : F₂.obj Q ≅ Z) (e : F₁.map a ≫ r = n ≫ F₂.map a₂ ≫ β.hom)
    (e' : F₁.map b.hom ≫ r = n' ≫ F₂.map b₂.hom ≫ β.hom) :
    F₁.map (a ≫ b.inv) ≫ n' = n ≫ F₂.map (a₂ ≫ b₂.inv) := by
  rw [← cancel_mono (F₂.map b₂.hom ≫ β.hom)]
  simp only [Category.assoc, Functor.map_comp]
  rw [← e', Iso.map_inv_hom_id_assoc, e, Iso.map_inv_hom_id_assoc]

/-- The comparison `T.functor M → T'.functor M`, through (1.7) of `T` and of `T'` on the
Cartesian squares chosen by `T₀`. -/
noncomputable def schematicCompHom (T₀ T T' : SchematicIndCohPush PF g hg)
    (M : IndCohLimit Φ 𝒳) :
    T.functor.obj M ⟶ T'.functor.obj M where
  hom S y := (T.iso y _ _ (T₀.isPullback S y)).hom.app M ≫
    (T'.iso y _ _ (T₀.isPullback S y)).inv.app M
  comm := by
    intro U S₁ S₂ f₁ f₂ y₁ y₂ h
    obtain ⟨k₁, c₁, hk₁⟩ := exists_baseHom f₁ rfl (T₀.baseMap U (𝒴.map f₁.op y₁))
      (T₀.baseMap S₁ y₁) (T₀.isPullback U _) (T₀.isPullback S₁ y₁)
    obtain ⟨k₂, c₂, hk₂⟩ := exists_baseHom f₂ h.symm (T₀.baseMap U (𝒴.map f₁.op y₁))
      (T₀.baseMap S₂ y₂) (T₀.isPullback U _) (T₀.isPullback S₂ y₂)
    have e := T.iso_comm f₁ f₂ h _ _ (T₀.isPullback S₁ y₁) (T₀.isPullback S₂ y₂) _ k₁ k₂ c₁ c₂
      (hk₁.trans hk₂.symm) M
    have e' := T'.iso_comm f₁ f₂ h _ _ (T₀.isPullback S₁ y₁) (T₀.isPullback S₂ y₂) _ k₁ k₂ c₁
      c₂ (hk₁.trans hk₂.symm) M
    exact comm_of_isos (Φ.toPseudofunctor.map f₁.op.toLoc).toFunctor
      (Φ.toPseudofunctor.map f₂.op.toLoc).toFunctor _
      ((T'.iso y₁ _ _ (T₀.isPullback S₁ y₁)).app M) _ _ _
      ((T'.iso y₂ _ _ (T₀.isPullback S₂ y₂)).app M) _
      ((Cat.Hom.toNatIso (PF.baseChange c₂ (hg (T₀.isPullback S₂ y₂) c₂))).app _) e e'

/-- `(a ≫ b⁻¹) ≫ (b ≫ a⁻¹) = 𝟙` for isomorphisms `a`, `b` with a common target. -/
theorem comp_inv_comp {C : Type*} [Category C] {X Y Z : C} (a : X ≅ Y) (b : Z ≅ Y) :
    (a.hom ≫ b.inv) ≫ (b.hom ≫ a.inv) = 𝟙 X := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- (1.7) determines `g_*^IndCoh`: two schematic pushforwards along `g` (over the same IndCoh
pushforward on schemes `PF`) have isomorphic functors.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem schematicIndCohPush_unique (T T' : SchematicIndCohPush PF g hg) :
    Nonempty (T.functor ≅ T'.functor) :=
  ⟨NatIso.ofComponents (fun M =>
    { hom := schematicCompHom T T T' M
      inv := schematicCompHom T T' T M
      hom_inv_id := Pseudofunctor.PresheafLimit.Hom.ext (by
        funext S y
        exact comp_inv_comp ((T.iso y _ _ (T.isPullback S y)).app M)
          ((T'.iso y _ _ (T.isPullback S y)).app M))
      inv_hom_id := Pseudofunctor.PresheafLimit.Hom.ext (by
        funext S y
        exact comp_inv_comp ((T'.iso y _ _ (T.isPullback S y)).app M)
          ((T.iso y _ _ (T.isPullback S y)).app M)) })
    (fun {M M'} φ => Pseudofunctor.PresheafLimit.Hom.ext (by
      funext S y
      exact ((T.iso y _ _ (T.isPullback S y)) ≪≫
        (T'.iso y _ _ (T.isPullback S y)).symm).hom.naturality φ))⟩

end Schematic

section EmptyLimit

variable {𝒮 : Type u} [Category.{v} 𝒮] {K : DGStructure Cat.{w₁, u₁}}
  {D : IndCohData 𝒮 Cat.{w₁, u₁} K}

/-- The object of `IndCoh(X)` over a prestack `X` with no points. -/
def emptyLimitObj (Φ : D.ShriekPseudofunctor) (X : 𝒮ᵒᵖ ⥤ Type w)
    (hX : ∀ S, IsEmpty (X.obj S)) : IndCohLimit Φ X where
  obj _ y := (hX _).elim y
  hom _ _ _ _ _ y₁ _ _ := (hX _).elim y₁
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ y₁ := (hX _).elim y₁
  hom_self _ _ _ y := (hX _).elim y
  hom_comp _ _ _ _ _ _ _ y₁ := (hX _).elim y₁

/-- Over a prestack with no points, every object of `IndCoh(X)` is `emptyLimitObj`. -/
theorem emptyLimit_eq (Φ : D.ShriekPseudofunctor) (X : 𝒮ᵒᵖ ⥤ Type w)
    (hX : ∀ S, IsEmpty (X.obj S)) (M : IndCohLimit Φ X) : M = emptyLimitObj Φ X hX := by
  obtain ⟨o, h, _, _, _⟩ := M
  obtain rfl : o = (emptyLimitObj Φ X hX).obj := funext fun _ => funext fun y => (hX _).elim y
  obtain rfl : h = (emptyLimitObj Φ X hX).hom := by
    funext T S₁ S₂ f₁ f₂ y₁
    exact (hX _).elim y₁
  rfl

/-- The degenerate case: over a prestack `X` with no points (`X(S) = ∅` for every `S`),
`IndCoh(X) = lim_{Z → X} IndCoh(Z)` is the terminal category (the empty limit).
Catalogue: ht-con-indcoh-x-for-an-inf-scheme-as-a-limit-over-schemes-mapping-t. -/
theorem indCohLimit_isTerminal_of_isEmpty (Φ : D.ShriekPseudofunctor) (X : 𝒮ᵒᵖ ⥤ Type w)
    (hX : ∀ S, IsEmpty (X.obj S)) : Nonempty (IsTerminal (Cat.of (IndCohLimit Φ X))) :=
  haveI : Unique (IndCohLimit Φ X) :=
    ⟨⟨emptyLimitObj Φ X hX⟩, fun M => emptyLimit_eq Φ X hX M⟩
  haveI : IsDiscrete (IndCohLimit Φ X) :=
    { subsingleton _ _ := ⟨fun _ _ => Pseudofunctor.PresheafLimit.Hom.ext
        (funext fun _ => funext fun y => (hX _).elim y)⟩
      eq_of_hom _ := Subsingleton.elim _ _ }
  ⟨Cat.isTerminalOfUniqueOfIsDiscrete⟩

end EmptyLimit

section Colimits

theorem bool_hom_eq {x y : Bool} (f g : x ⟶ y) : f = g := Subsingleton.elim _ _

/-- A functor out of `Bool` with initial value at `false` and subsingleton hom-sets out of
its values preserves all small colimits. -/
theorem preservesColimits_of_bool {C : Type u₁} [Category.{w₁} C] (F : Bool ⥤ C)
    (h0 : IsInitial (F.obj false)) (hs : ∀ b Y, Subsingleton (F.obj b ⟶ Y)) :
    PreservesColimitsOfSize.{0, 0} F where
  preservesColimitsOfShape {J} _ := ⟨fun {K} => ⟨fun {s} hs' => ⟨by
    by_cases hpt : s.pt = false
    · exact ⟨fun t => eqToHom (congrArg F.obj hpt) ≫ h0.to t.pt,
        fun _ _ => (hs _ _).elim _ _, fun _ _ _ => (hs _ _).elim _ _⟩
    · have hpt' : s.pt = true := by simpa only [Bool.not_eq_false] using hpt
      have hex : ∃ j, K.obj j = true := by
        by_contra hno
        push Not at hno
        have hle := leOfHom (hs'.desc ⟨false,
          ⟨fun j => homOfLE (le_of_eq (Bool.eq_false_iff.2 (hno j))),
          fun _ _ _ => Subsingleton.elim _ _⟩⟩)
        rw [hpt'] at hle
        exact (show ¬ (true ≤ false) by decide) hle
      let j := hex.choose
      have hj : K.obj j = true := hex.choose_spec
      exact ⟨fun t => eqToHom (congrArg F.obj (hpt'.trans hj.symm)) ≫ t.ι.app j,
        fun _ _ => (hs _ _).elim _ _, fun _ _ _ => (hs _ _).elim _ _⟩⟩⟩⟩

/-- `false` is initial in `Bool`. -/
def boolInitial : IsInitial (false : Bool) :=
  IsInitial.ofUniqueHom (fun Y => homOfLE (Bool.false_le Y)) (fun _ _ => Subsingleton.elim _ _)

/-- A functor out of `Bool` preserving finite colimits has subsingleton hom-sets out of its
values (it preserves the coproduct `b ⊔ b = b`). -/
theorem subsingleton_of_exact {C : Type u₁} [Category.{w₁} C] (F : Bool ⥤ C)
    [PreservesFiniteColimits F] (b : Bool) (Y : C) : Subsingleton (F.obj b ⟶ Y) := ⟨fun f g => by
  let c : BinaryCofan b b := BinaryCofan.mk (𝟙 b) (𝟙 b)
  have hc : IsColimit c := BinaryCofan.IsColimit.mk _ (fun f _ => f)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)
  let hc' := isColimitOfPreserves F hc
  let t : Cocone (pair b b ⋙ F) :=
    { pt := Y, ι := Discrete.natTrans fun j => match j with
        | ⟨.left⟩ => f
        | ⟨.right⟩ => g }
  have h1 := hc'.fac t ⟨.left⟩
  have h2 := hc'.fac t ⟨.right⟩
  simp only [Functor.mapCocone_ι_app, c, BinaryCofan.mk_inl, BinaryCofan.mk_inr,
    BinaryCofan.ι_app_left, BinaryCofan.ι_app_right] at h1 h2
  exact h1.symm.trans h2⟩

/-- The poset `Bool` as an object of `Cat`. -/
abbrev BoolCat : Cat.{0, 0} := Cat.of Bool

/-- An exact functor out of `Bool` into any category is continuous. -/
theorem continuous_of_exact_bool {c : Cat.{0, 0}} (F : BoolCat ⟶ c)
    (hF : DGStructure.cat.IsExact F) : DGStructure.cat.IsContinuous F := by
  have : PreservesFiniteColimits F.toFunctor := hF
  exact preservesColimits_of_bool F.toFunctor (IsInitial.isInitialObj F.toFunctor _ boolInitial)
    (@subsingleton_of_exact _ _ F.toFunctor hF)

/-- A functor `Bool → Bool` fixing `false` is exact. -/
theorem exact_of_bool (F : BoolCat ⟶ BoolCat) (h : F.toFunctor.obj false = false) :
    DGStructure.cat.IsExact F := by
  exact @PreservesColimitsOfSize0.preservesFiniteColimits _ _ _ _ F.toFunctor
    (preservesColimits_of_bool F.toFunctor (boolInitial.ofIso (eqToIso h.symm))
      (fun _ _ => ⟨fun f g => bool_hom_eq f g⟩))

theorem hasColimits_bool : DGStructure.cat.IsCocomplete BoolCat :=
  (inferInstance : HasColimits Bool)

end Colimits

section Empty

/-- The empty category. -/
abbrev EmptyCat : Cat.{0, 0} := Cat.of (Discrete PEmpty.{1})

/-- The point. -/
abbrev PtCat : Cat.{0, 0} := Cat.of PUnit.{1}

theorem exact_of_empty {c : Cat.{0, 0}} (F : EmptyCat ⟶ c) : DGStructure.cat.IsExact F := by
  exact @PreservesColimitsOfSize0.preservesFiniteColimits _ _ _ _ F.toFunctor
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun {s} _ => PEmpty.elim s.pt.as⟩⟩⟩

/-- The point is initial in itself. -/
def ptInitial : IsInitial (⟨⟩ : PUnit.{1}) :=
  IsInitial.ofUniqueHom (fun _ => 𝟙 _) (fun _ _ => Subsingleton.elim _ _)

theorem continuous_of_pt {c : Cat.{0, 0}} (F : PtCat ⟶ c) (h : IsInitial (F.toFunctor.obj ⟨⟩)) :
    DGStructure.cat.IsContinuous F :=
  show PreservesColimitsOfSize.{0, 0} F.toFunctor from
    ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} _ => ⟨⟨fun t => h.to t.pt,
      fun _ _ => h.hom_ext _ _, fun _ _ _ => h.hom_ext _ _⟩⟩⟩⟩⟩

/-- The constant functor `pt → c` at an initial object. -/
noncomputable def initialAt (c : Cat.{0, 0}) (hc : DGStructure.cat.IsCocomplete c) : PtCat ⟶ c :=
  haveI : HasColimits c := hc
  ((Functor.const PUnit.{1}).obj (⊥_ c)).toCatHom

noncomputable def initialAt_isInitial (c : Cat.{0, 0}) (hc : DGStructure.cat.IsCocomplete c) :
    IsInitial ((initialAt c hc).toFunctor.obj ⟨⟩) :=
  haveI : HasColimits c := hc
  initialIsInitial

/-- Any two functors `pt → pt` are isomorphic. -/
def ptIso (F G : PtCat ⟶ PtCat) : F ≅ G :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))

/-- Postcomposition with the functor out of the empty category is fully faithful. -/
theorem postcomp_empty_full_faithful (a : Cat.{0, 0}) (F : EmptyCat ⟶ PtCat) :
    (Bicategory.postcomp a F).Full ∧ (Bicategory.postcomp a F).Faithful :=
  ⟨⟨fun {G _} _ => ⟨⟨NatTrans.mk (fun x => (G.toFunctor.obj x).as.elim)
      (fun x => (G.toFunctor.obj x).as.elim)⟩,
      Cat.Hom₂.ext (NatTrans.ext (funext fun x => (G.toFunctor.obj x).as.elim))⟩⟩,
    ⟨fun {G _} _ _ _ => Cat.Hom₂.ext (NatTrans.ext (funext fun x => (G.toFunctor.obj x).as.elim))⟩⟩

/-- `Coh(X) = ∅`, `IndCoh(X) = QCoh(X) = pt`, ind-extension the initial object. -/
noncomputable abbrev emptyData (𝒮 : Type u) [Category.{v} 𝒮] :
    IndCohData 𝒮 Cat.{0, 0} DGStructure.cat where
  qcoh _ := PtCat
  coh _ := EmptyCat
  indCoh _ := PtCat
  isCocomplete_qcoh _ := (inferInstance : HasColimits PUnit.{1})
  isCocomplete_indCoh _ := (inferInstance : HasColimits PUnit.{1})
  push _ := 𝟙 _
  isContinuous_push _ := continuous_of_pt _ ptInitial
  pushId _ := Iso.refl _
  pushComp _ _ := (λ_ _).symm
  cohIncl _ := (Functor.empty _).toCatHom
  isExact_cohIncl _ := exact_of_empty _
  full_cohIncl _ a := postcomp_empty_full_faithful a _
  cohYoneda _ := (Functor.empty _).toCatHom
  isExact_cohYoneda _ := exact_of_empty _
  indExt {_ c} hc _ _ := initialAt c hc
  indExtIso _ _ _ := Cat.Hom.isoMk (Functor.emptyExt _ _)
  isContinuous_indExt {_ c} hc _ _ := continuous_of_pt _ (initialAt_isInitial c hc)
  indExt_unique {_ c} hc _ _ G hG _ := by
    have : PreservesColimitsOfSize.{0, 0} G.toFunctor := hG
    have hGi := IsInitial.isInitialObj G.toFunctor _ ptInitial
    exact ⟨Cat.Hom.isoMk (NatIso.ofComponents
      (fun _ => hGi.uniqueUpToIso (initialAt_isInitial c hc)) (fun _ => hGi.hom_ext _ _))⟩
  proper := ⊤
  isOpen := ⊤
  cohPush _ _ := 𝟙 _
  isExact_cohPush _ _ := exact_of_empty _
  cohPushIso _ _ := Cat.Hom.isoMk (Functor.emptyExt _ _)
  openPush _ _ := 𝟙 _
  isContinuous_openPush _ _ := continuous_of_pt _ ptInitial
  openPushIso _ _ := ptIso _ _

/-- There is an `IndCohData` (`emptyData`) in which `Coh(X)` is not
cocomplete, so `indExt (𝟙 Coh(X))` is not available, and in which there is no 1-morphism
`IndCoh(X) → Coh(X)` at all, so `Coh(X)` is not a retract of `IndCoh(X)`.
Catalogue: ht-con-indcoh-direct-image-functor. -/
theorem emptyData_not_retract {𝒮 : Type u} [Category.{v} 𝒮] (X : 𝒮) :
    ¬ DGStructure.cat.IsCocomplete ((emptyData 𝒮).coh X) ∧
      IsEmpty ((emptyData 𝒮).indCoh X ⟶ (emptyData 𝒮).coh X) :=
  ⟨fun h => by
    have : HasColimits (Discrete PEmpty.{1}) := h
    exact (⊥_ (Discrete PEmpty.{1})).as.elim,
   ⟨fun r => (r.toFunctor.obj ⟨⟩).as.elim⟩⟩

/-- In `emptyData`, `Ψ_X` is the functor `pt → pt` (the zero object goes to the zero object).
Catalogue: ht-con-the-comparison-functor-z-indcoh-z-qcoh-z. -/
theorem psi_emptyData {𝒮 : Type u} [Category.{v} 𝒮] (X : 𝒮) :
    Nonempty ((emptyData 𝒮).psi X ≅ 𝟙 _) :=
  (psi_unique (emptyData 𝒮) X (𝟙 _) (continuous_of_pt _ ptInitial)
    (Cat.Hom.isoMk (Functor.emptyExt _ _))).map Iso.symm

end Empty

section Toy

/-- The constant functor `Bool → Bool` at `b`. -/
abbrev constF (b : Bool) : BoolCat ⟶ BoolCat :=
  (monotone_const : Monotone fun _ : Bool => b).functor.toCatHom

/-- `const false ⊣ const true` on `Bool`. -/
def adjFT : Bicategory.Adjunction (constF false) (constF true) :=
  (GaloisConnection.adjunction (l := fun _ : Bool => false) (u := fun _ : Bool => true)
    (fun a b => by cases a <;> cases b <;> decide)).toCat

/-- `f_*` on `QCoh` and `Coh` in the toy model. -/
def pushAt : Bool → Bool → (BoolCat ⟶ BoolCat)
  | false, true => constF false
  | _, _ => 𝟙 _

theorem boolLe {x y : Bool} (h : x ⟶ y) : x ≤ y := leOfHom h

theorem eq_true_of_le {b : Bool} (h : true ≤ b) : b = true := top_le_iff.mp h

theorem eq_false_of_le {b : Bool} (h : b ≤ false) : b = false := le_bot_iff.mp h

/-- Functors `Bool → Bool` agreeing objectwise are isomorphic. -/
def isoOfObjEq {F G : BoolCat ⟶ BoolCat} (h : ∀ b, F.toFunctor.obj b = G.toFunctor.obj b) :
    F ≅ G :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun b => eqToIso (h b)) (fun _ => rfl))

theorem pushAt_false (X Y : Bool) : (pushAt X Y).toFunctor.obj false = false := by
  cases X <;> cases Y <;> rfl

theorem pushAt_comp {X Y Z : Bool} (f : X ⟶ Y) (g : Y ⟶ Z) (b : Bool) :
    (pushAt X Z).toFunctor.obj b = (pushAt Y Z).toFunctor.obj ((pushAt X Y).toFunctor.obj b) := by
  have h₁ := boolLe f
  have h₂ := boolLe g
  cases X <;> cases Y <;> cases Z <;>
    first | rfl | exact nomatch eq_false_of_le h₁ | exact nomatch eq_false_of_le h₂

/-- The toy data, with the open embeddings `O`. -/
abbrev toyData (O : MorphismProperty Bool) : IndCohData Bool Cat.{0, 0} DGStructure.cat where
  qcoh _ := BoolCat
  coh _ := BoolCat
  indCoh _ := BoolCat
  isCocomplete_qcoh _ := hasColimits_bool
  isCocomplete_indCoh _ := hasColimits_bool
  push {X Y} _ := pushAt X Y
  isContinuous_push {X Y} _ := continuous_of_exact_bool _ (exact_of_bool _ (pushAt_false X Y))
  pushId X := isoOfObjEq fun b => by cases X <;> rfl
  pushComp f g := isoOfObjEq (pushAt_comp f g)
  cohIncl _ := 𝟙 _
  isExact_cohIncl _ := exact_of_bool _ rfl
  full_cohIncl _ a := postcomp_id_full_faithful a BoolCat
  cohYoneda _ := 𝟙 _
  isExact_cohYoneda _ := exact_of_bool _ rfl
  indExt _ F _ := F
  indExtIso _ F _ := λ_ F
  isContinuous_indExt _ F hF := continuous_of_exact_bool F hF
  indExt_unique _ _ _ G _ e := ⟨(λ_ G).symm ≪≫ e⟩
  proper := ⊤
  isOpen := O
  cohPush {X Y} _ _ := pushAt X Y
  isExact_cohPush {X Y} _ _ := exact_of_bool _ (pushAt_false X Y)
  cohPushIso _ _ := ρ_ _ ≪≫ (λ_ _).symm
  openPush {X Y} _ _ := pushAt X Y
  isContinuous_openPush {X Y} _ _ :=
    continuous_of_exact_bool _ (exact_of_bool _ (pushAt_false X Y))
  openPushIso _ _ := ρ_ _ ≪≫ (λ_ _).symm

/-- The non-identity map `false ⟶ true`. -/
abbrev arr : (false : Bool) ⟶ true := homOfLE bot_le

theorem rightAdjoint_obj {L : BoolCat ⟶ BoolCat} (_ : Bicategory.IsLeftAdjoint L)
    (hL : ∀ b, L.toFunctor.obj b = false) (c : Bool) :
    (Bicategory.rightAdjoint L).toFunctor.obj c = true := by
  have adj := Adjunction.ofCat (Bicategory.Adjunction.ofIsLeftAdjoint L)
  exact eq_true_of_le (boolLe (adj.homEquiv true c
    (eqToHom (hL true) ≫ homOfLE (X := Bool) bot_le)))

theorem leftAdjoint_obj {R : BoolCat ⟶ BoolCat} (_ : Bicategory.IsRightAdjoint R)
    (hR : ∀ b, R.toFunctor.obj b = true) (c : Bool) :
    (Bicategory.leftAdjoint R).toFunctor.obj c = false := by
  have adj := Adjunction.ofCat (Bicategory.Adjunction.ofIsRightAdjoint R)
  exact eq_false_of_le (boolLe ((adj.homEquiv c false).symm
    (homOfLE (X := Bool) (le_of_le_of_eq le_top (hR false).symm))))

theorem rightAdjoint_obj_of_id {L : BoolCat ⟶ BoolCat} (_ : Bicategory.IsLeftAdjoint L)
    (hL : ∀ b, L.toFunctor.obj b = b) (c : Bool) :
    (Bicategory.rightAdjoint L).toFunctor.obj c = c := by
  have adj := Adjunction.ofCat (Bicategory.Adjunction.ofIsLeftAdjoint L)
  apply le_antisymm (α := Bool)
  · exact le_of_eq_of_le (hL _).symm (boolLe ((adj.homEquiv _ c).symm (𝟙 _)))
  · exact boolLe (adj.homEquiv c c (eqToHom (hL c)))

theorem leftAdjoint_obj_of_id {R : BoolCat ⟶ BoolCat} (_ : Bicategory.IsRightAdjoint R)
    (hR : ∀ b, R.toFunctor.obj b = b) (c : Bool) :
    (Bicategory.leftAdjoint R).toFunctor.obj c = c := by
  have adj := Adjunction.ofCat (Bicategory.Adjunction.ofIsRightAdjoint R)
  apply le_antisymm (α := Bool)
  · exact boolLe ((adj.homEquiv c c).symm (eqToHom (hR c).symm))
  · exact le_of_le_of_eq (boolLe (adj.homEquiv c _ (𝟙 _))) (hR _)

/-- `const false ≫ id ⊣ id ≫ const true`. -/
def adjFT' : Bicategory.Adjunction (constF false ≫ 𝟙 BoolCat) (𝟙 BoolCat ≫ constF true) :=
  adjFT.comp (Bicategory.Adjunction.id _)

/-- `id ≫ id ⊣ id ≫ id`. -/
def adjId' : Bicategory.Adjunction (𝟙 BoolCat ≫ 𝟙 BoolCat) (𝟙 BoolCat ≫ 𝟙 BoolCat) :=
  (Bicategory.Adjunction.id _).comp (Bicategory.Adjunction.id _)

instance instPushFT (O : MorphismProperty Bool) (f : false ⟶ true) :
    Bicategory.IsLeftAdjoint ((toyData O).push f) := .mk adjFT

instance instProperFT (O : MorphismProperty Bool) (f : false ⟶ true) (hf : (toyData O).proper f) :
    Bicategory.IsLeftAdjoint ((toyData O).properIndCohPush f hf) := .mk adjFT'

instance instProperTT (O : MorphismProperty Bool) (f : true ⟶ true) (hf : (toyData O).proper f) :
    Bicategory.IsLeftAdjoint ((toyData O).properIndCohPush f hf) := .mk adjId'

instance instProperFF (O : MorphismProperty Bool) (f : false ⟶ false)
    (hf : (toyData O).proper f) :
    Bicategory.IsLeftAdjoint ((toyData O).properIndCohPush f hf) := .mk adjId'

instance instOpenFF (O : MorphismProperty Bool) (f : false ⟶ false) (hf : (toyData O).isOpen f) :
    Bicategory.IsRightAdjoint ((toyData O).openPush f hf) := .mk (Bicategory.Adjunction.id _)

/-- `arr_*` carries `Coh` into `Coh` (arr is proper). -/
abbrev toyCohP (O : MorphismProperty Bool) : (toyData O).CohPushforward arr :=
  ⟨(toyData O).cohPush arr trivial, (toyData O).isExact_cohPush arr trivial,
    (toyData O).cohPushIso arr trivial⟩

instance instCohP (O : MorphismProperty Bool) :
    Bicategory.IsLeftAdjoint ((toyData O).indCohPushOfCoh (toyCohP O)) := .mk adjFT'

/-- In the toy model `arr_* = const false` on `QCoh`, so `arr^{!,QCoh} = const true`, its right
adjoint (not `arr_*` itself, and `arr_*` has no left adjoint).
Catalogue: ht-def-exceptional-inverse-image-functor. -/
theorem qcohShriek_toy (O : MorphismProperty Bool) (c : Bool) :
    (@IndCohData.qcohShriek _ _ _ _ _ (toyData O) _ _ arr (instPushFT O arr)).toFunctor.obj c =
      true :=
  rightAdjoint_obj (instPushFT O arr) (fun _ => rfl) c

/-- In the toy model, every way `P` of carrying `Coh` into `Coh` along `arr` gives
`arr_*^IndCoh = const false`: the restriction is pinned by `f_*` on `QCoh`.
Catalogue: ht-con-f-indcoh-via-ind-extension-of-f-on-coh. -/
theorem indCohPushOfCoh_toy (O : MorphismProperty Bool) (P : (toyData O).CohPushforward arr)
    (b : Bool) : ((toyData O).indCohPushOfCoh P).toFunctor.obj b = false :=
  eq_false_of_le (boolLe ((Cat.Hom.toNatIso P.iso).hom.app b))

/-- In the toy model `arr^! = const true`, the right adjoint of `arr_*^IndCoh = const false`.
Catalogue: ht-con-f-as-right-adjoint-of-f-indcoh. -/
theorem shriekOfCoh_toy (O : MorphismProperty Bool) (c : Bool) :
    (@IndCohData.shriekOfCoh _ _ _ _ _ (toyData O) _ _ arr (toyCohP O)
      (instCohP O)).toFunctor.obj c = true :=
  rightAdjoint_obj (instCohP O) (fun _ => rfl) c

/-- In the toy model the proper direct image `arr_*^IndCoh` is `const false` (the ind-extension of
`arr_*` on `Coh`).
Catalogue: ht-con-indcoh-direct-image-functor. -/
theorem properIndCohPush_toy (O : MorphismProperty Bool) (b : Bool) :
    ((toyData O).properIndCohPush arr trivial).toFunctor.obj b = false :=
  rfl

/-- In the toy model `arr^! = const true` for the proper map `arr`.
Catalogue: ht-def-exceptional-inverse-image-functor-3. -/
theorem properShriek_toy (O : MorphismProperty Bool) (c : Bool) :
    (@IndCohData.properShriek _ _ _ _ _ (toyData O) _ _ arr trivial
      (instProperFT O arr trivial)).toFunctor.obj c = true :=
  rightAdjoint_obj (instProperFT O arr trivial) (fun _ => rfl) c

/-- In the toy model (`Coh = IndCoh = QCoh`, all objects compact) `Ψ` is the identity.
Catalogue: ht-con-the-comparison-functor-z-indcoh-z-qcoh-z. -/
theorem psi_toy (O : MorphismProperty Bool) (X c : Bool) :
    ((toyData O).psi X).toFunctor.obj c = c :=
  rfl

/-- `arr = id_true ∘ arr`, `arr` open. -/
abbrev fac1 : (toyData ⊤).OpenProperFactorization arr where
  mid := true
  openPart := arr
  properPart := 𝟙 true
  fac := Category.comp_id _
  isOpen_openPart := trivial
  proper_properPart := trivial

/-- `arr = arr ∘ id_false`, `arr` proper. -/
abbrev fac2 : (toyData ⊤).OpenProperFactorization arr where
  mid := false
  openPart := 𝟙 false
  properPart := arr
  fac := Category.id_comp _
  isOpen_openPart := trivial
  proper_properPart := trivial

/-- A functor `Bool → Bool` with constant value `false` has no left adjoint. -/
theorem not_isRightAdjoint_of_false {R : BoolCat ⟶ BoolCat} (hR : ∀ b, R.toFunctor.obj b = false) :
    ¬ Bicategory.IsRightAdjoint R := fun _ => by
  have adj := Adjunction.ofCat (Bicategory.Adjunction.ofIsRightAdjoint R)
  have h := boolLe (adj.homEquiv true _ (𝟙 _))
  rw [hR] at h
  exact absurd h (by decide)

/-- Along `arr = id ∘ arr` with `arr` open, `openPushIso` (with `Ψ = id`) forces
`arr_*^IndCoh = arr_* = const false`, which has no left adjoint: this factorization gives no
`arr^!`.
Catalogue: ht-con-f-for-a-general-map-of-schemes-via-open-proper-factorization. -/
theorem shriekOfFactorization_fac1 :
    ¬ Bicategory.IsRightAdjoint ((toyData ⊤).openPush fac1.openPart fac1.isOpen_openPart) :=
  not_isRightAdjoint_of_false fun b => eq_false_of_le
    (boolLe ((Cat.Hom.toNatIso ((toyData ⊤).openPushIso arr trivial)).hom.app b))

/-- Along `arr = arr ∘ id` with `arr` proper, `arr^! = const true`, the right adjoint of
`arr_*^IndCoh = const false`.
Catalogue: ht-con-f-for-a-general-map-of-schemes-via-open-proper-factorization. -/
theorem shriekOfFactorization_fac2 (c : Bool) :
    (@IndCohData.shriekOfFactorization _ _ _ _ _ (toyData ⊤) _ _ arr fac2
      (instProperFT ⊤ arr trivial) (instOpenFF ⊤ (𝟙 false) trivial)).toFunctor.obj c = true :=
  (leftAdjoint_obj_of_id (instOpenFF ⊤ (𝟙 false) trivial) (fun _ => rfl) _).trans
    (rightAdjoint_obj (instProperFT ⊤ arr trivial) (fun _ => rfl) c)

/-- Independence of the factorization in `toyData ⊤` (`arr` both open and proper): every
open/proper factorization of `arr` whose adjoints exist gives the same `arr^! = const true`.
Catalogue: ht-con-f-for-a-general-map-of-schemes-via-open-proper-factorization. -/
theorem shriekOfFactorization_toy_indep (F : (toyData ⊤).OpenProperFactorization arr)
    (iP : Bicategory.IsLeftAdjoint
      ((toyData ⊤).properIndCohPush F.properPart F.proper_properPart))
    (iO : Bicategory.IsRightAdjoint ((toyData ⊤).openPush F.openPart F.isOpen_openPart))
    (c : Bool) :
    (@IndCohData.shriekOfFactorization _ _ _ _ _ (toyData ⊤) _ _ arr F iP iO).toFunctor.obj c =
      true := by
  obtain ⟨m, o, p, _, _, _⟩ := F
  cases m
  · exact (leftAdjoint_obj_of_id iO (fun _ => rfl) _).trans
      (rightAdjoint_obj iP (fun _ => rfl) c)
  · exact absurd iO (not_isRightAdjoint_of_false fun _ => rfl)

/-- The open embeddings of the second toy model are the identity maps. -/
abbrev isos : MorphismProperty Bool := fun X Y _ => X = Y

/-- `f^!` in the second toy model. -/
def shriekAt : Bool → Bool → (BoolCat ⟶ BoolCat)
  | false, true => constF true
  | _, _ => 𝟙 _

/-- `Z ↦ Bool`, `f ↦ f^!`, a functor `Boolᵒᵖ ⥤ Cat`. -/
def shriekFunctor : Boolᵒᵖ ⥤ Cat.{0, 0} where
  obj _ := BoolCat
  map {X Y} _ := shriekAt Y.unop X.unop
  map_id X := by
    obtain ⟨x⟩ := X
    cases x <;> rfl
  map_comp {X Y Z} f g := by
    obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    obtain ⟨z⟩ := Z
    have h₁ : y ≤ x := boolLe f.unop
    have h₂ : z ≤ y := boolLe g.unop
    cases x <;> cases y <;> cases z <;>
      first | rfl | exact nomatch eq_false_of_le h₁ | exact nomatch eq_false_of_le h₂

theorem toy2_shriek_obj {X Y : Bool} {f : X ⟶ Y} (F : (toyData isos).OpenProperFactorization f)
    (iP : Bicategory.IsLeftAdjoint
      ((toyData isos).properIndCohPush F.properPart F.proper_properPart))
    (iO : Bicategory.IsRightAdjoint ((toyData isos).openPush F.openPart F.isOpen_openPart))
    (b : Bool) :
    ((toyData isos).shriekOfFactorization F).toFunctor.obj b = (shriekAt X Y).toFunctor.obj b := by
  have hm : F.mid = X := F.isOpen_openPart.symm
  have hXY : X ≤ Y := boolLe f
  have hO : ∀ c, ((toyData isos).openPush F.openPart F.isOpen_openPart).toFunctor.obj c = c := by
    intro c
    show (pushAt X F.mid).toFunctor.obj c = c
    rw [hm]
    cases X <;> rfl
  refine (leftAdjoint_obj_of_id iO hO _).trans ?_
  cases X <;> cases Y
  · exact rightAdjoint_obj_of_id iP (fun c => by
      show (pushAt F.mid false).toFunctor.obj c = c
      rw [hm]; rfl) b
  · exact rightAdjoint_obj iP (fun c => by
      show (pushAt F.mid true).toFunctor.obj c = false
      rw [hm]; rfl) b
  · exact nomatch eq_false_of_le hXY
  · exact rightAdjoint_obj_of_id iP (fun c => by
      show (pushAt F.mid true).toFunctor.obj c = c
      rw [hm]; rfl) b

/-- `IndCoh^!_Sch` in the second toy model. -/
noncomputable def toyShriek : (toyData isos).ShriekPseudofunctor where
  toPseudofunctor := shriekFunctor.toPseudofunctor'
  objEquiv _ := Bicategory.Equivalence.id _
  mapIso F iP iO := isoOfObjEq fun b => (toy2_shriek_obj F iP iO b).symm

/-- `arr = arr ∘ id_false`, the open/proper factorization of the second toy model. -/
abbrev facIso : (toyData isos).OpenProperFactorization arr where
  mid := false
  openPart := 𝟙 false
  properPart := arr
  fac := Category.id_comp _
  isOpen_openPart := rfl
  proper_properPart := trivial

/-- `IndCoh^!_Sch` exists in the second toy model (the notion is not vacuous).
Catalogue: ht-con-the-functor-indcoh-sch-sch-op-dgcat. -/
theorem shriekPseudofunctor_nonempty : Nonempty (toyData isos).ShriekPseudofunctor :=
  ⟨toyShriek⟩

/-- Every `IndCoh^!_Sch` of the second toy model sends `arr` to `arr^! = const true`.
Catalogue: ht-con-the-functor-indcoh-sch-sch-op-dgcat. -/
theorem shriekPseudofunctor_map_arr (Φ : (toyData isos).ShriekPseudofunctor) (b : Bool) :
    ((Φ.objEquiv true).inv ≫ Φ.toPseudofunctor.map arr.op.toLoc ≫
      (Φ.objEquiv false).hom).toFunctor.obj b = true := by
  have h := boolLe ((Cat.Hom.toNatIso (@IndCohData.ShriekPseudofunctor.mapIso _ _ _ _ _ _ Φ
    _ _ _ facIso (instProperFT isos arr trivial) (instOpenFF isos (𝟙 false) rfl))).inv.app b)
  rw [toy2_shriek_obj facIso (instProperFT isos arr trivial) (instOpenFF isos (𝟙 false) rfl) b] at h
  exact eq_true_of_le h

/-- Test (toy): over the scheme `X = true`, an object of `IndCoh(X) = lim_{Z → X} IndCoh(Z)` has
value `arr^!(M_true) = true` at the point `false → true`, i.e. is determined by `M_true`.
Catalogue: ht-con-indcoh-x-for-an-inf-scheme-as-a-limit-over-schemes-mapping-t. -/
theorem indCohLimit_obj_false (M : IndCohLimit toyShriek (yoneda.obj true)) (y : false ⟶ true) :
    M.obj false y = true :=
  eq_true_of_le (boolLe (M.hom arr (𝟙 false) (y₁ := 𝟙 true) (y₂ := y) rfl))

/-- The object of `IndCoh(yoneda true)` with value `m` at `id_true`. -/
noncomputable def toyLimitObj (m : Bool) : IndCohLimit toyShriek (yoneda.obj true) where
  obj S _ := (shriekAt S true).toFunctor.obj m
  hom T S₁ S₂ f₁ f₂ _ _ _ := homOfLE (X := Bool) (by
    have h₁ := boolLe f₁
    have h₂ := boolLe f₂
    cases T <;> cases S₁ <;> cases S₂ <;> cases m <;>
      first | exact le_rfl | exact nomatch eq_false_of_le h₁ | exact nomatch eq_false_of_le h₂)
  pullHom_hom := by intros; rfl
  hom_self := by intros; rfl
  hom_comp := by intros; rfl

theorem limHom_ext {M N : IndCohLimit toyShriek (yoneda.obj true)} (φ ψ : M ⟶ N) : φ = ψ :=
  Pseudofunctor.PresheafLimit.Hom.ext (by funext S y; exact bool_hom_eq _ _)

/-- Objects of `IndCoh(yoneda true)` with the same values are isomorphic. -/
noncomputable def limIso {M N : IndCohLimit toyShriek (yoneda.obj true)}
    (h : ∀ S y, M.obj S y = N.obj S y) : M ≅ N where
  hom := ⟨fun S y => eqToHom (h S y), by intros; exact bool_hom_eq _ _⟩
  inv := ⟨fun S y => eqToHom (h S y).symm, by intros; exact bool_hom_eq _ _⟩
  hom_inv_id := limHom_ext _ _
  inv_hom_id := limHom_ext _ _

theorem toyLimit_obj (M : IndCohLimit toyShriek (yoneda.obj true)) (S : Bool)
    (y : (yoneda.obj true).obj (op S)) :
    M.obj S y = (shriekAt S true).toFunctor.obj (M.obj true (𝟙 true)) := by
  cases S
  · exact indCohLimit_obj_false M y
  · obtain rfl : y = 𝟙 true := bool_hom_eq _ _
    rfl

/-- Test (toy): for the representable prestack `yoneda true`, `IndCoh(yoneda true) =
lim_{Z → true} IndCoh(Z)` recovers `IndCoh(true) = Bool` (evaluation at `id_true`).
Catalogue: ht-con-indcoh-x-for-an-inf-scheme-as-a-limit-over-schemes-mapping-t. -/
theorem indCohLimit_yoneda_toy :
    Nonempty (IndCohLimit toyShriek (yoneda.obj true) ≌ (toyData isos).indCoh true) :=
  ⟨CategoryTheory.Equivalence.mk (evalAt toyShriek (yoneda.obj true) true (𝟙 true))
    { obj := toyLimitObj
      map {m n} h := ⟨fun S _ => homOfLE (X := Bool) (by
        have := boolLe h
        cases S
        · exact le_rfl
        · exact this), by intros; exact bool_hom_eq _ _⟩
      map_id _ := limHom_ext _ _
      map_comp _ _ := limHom_ext _ _ }
    (NatIso.ofComponents (fun M => limIso (toyLimit_obj M)) (fun _ => limHom_ext _ _))
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => bool_hom_eq _ _))⟩

/-- Test (toy): `IndCoh(yoneda true)` realises the value `false` of `IndCoh(true) = Bool` at
`id_true`.
Catalogue: ht-con-indcoh-x-for-an-inf-scheme-as-a-limit-over-schemes-mapping-t. -/
theorem indCohLimit_exists_false :
    ∃ M : IndCohLimit toyShriek (yoneda.obj true), M.obj true (𝟙 true) = false :=
  ⟨toyLimitObj false, rfl⟩

/-- Identities are closed embeddings of prestacks. -/
theorem isClosedEmbedding_id' (Y : AffineScheme.{0}ᵒᵖ ⥤ Type) :
    AffineScheme.IsClosedEmbedding (𝟙 Y) := by
  have : (MorphismProperty.inverseImage @IsClosedImmersion
      AffineScheme.forgetToScheme.{0}).RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  show (MorphismProperty.inverseImage @IsClosedImmersion
    AffineScheme.forgetToScheme.{0}).relative yoneda (𝟙 Y)
  refine MorphismProperty.relative.of_exists
    (fun S g => ⟨S, g, 𝟙 S, by simpa only [CategoryTheory.Functor.map_id] using
      IsPullback.of_id_snd, ?_⟩)
  show IsClosedImmersion (AffineScheme.forgetToScheme.map (𝟙 S))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

/-- The points functor of the toy model, constant at the terminal prestack. -/
noncomputable abbrev toyPts : Bool ⥤ AffineScheme.{0}ᵒᵖ ⥤ Type :=
  (Functor.const Bool).obj ((Functor.const _).obj PUnit)

/-- The constant one-piece presentation `Y = X_* = false` over the point. -/
noncomputable abbrev toyIndPres : IndPresentation toyPts ((Functor.const _).obj PUnit) where
  I := Discrete PUnit
  X := (Functor.const _).obj false
  isClosedEmbedding_map _ _ _ := isClosedEmbedding_id' _
  ι := 𝟙 _
  isColimit :=
    haveI := IsFiltered.isConnected (Discrete PUnit)
    isColimitConstCocone (Discrete PUnit) ((Functor.const _).obj PUnit)

/-- The two-piece presentation `X_false → X_true` along `arr` over the point. -/
noncomputable def toyIndPres2 : IndPresentation toyPts ((Functor.const _).obj PUnit) where
  I := Bool
  X := 𝟭 Bool
  isClosedEmbedding_map _ _ _ := isClosedEmbedding_id' _
  ι := 𝟙 _
  isColimit :=
    haveI := IsFiltered.isConnected Bool
    isColimitConstCocone Bool ((Functor.const _).obj PUnit)

/-- The toy data of the second toy model, as a closed term. -/
abbrev toyDataIsos : IndCohData Bool Cat.{0, 0} DGStructure.cat := toyData isos

/-- `arr_*|Coh` in the second toy model, as a closed term. -/
abbrev toyCohPIsos : toyDataIsos.CohPushforward arr := toyCohP isos

/-- 2-morphisms into the thin category `Bool` are equal. -/
theorem hom₂_bool {A : Cat.{0, 0}} {F G : A ⟶ BoolCat} (α β : F ⟶ G) : α = β :=
  Cat.Hom₂.ext (NatTrans.ext (funext fun _ => bool_hom_eq _ _))

/-- The (2,1)-uniqueness of the naive colimit, in the toy: two continuous functors `C.cat → Bool`
whose restrictions along the insertions are isomorphic are isomorphic.
Catalogue: ht-con-naive-pushforward-colimit-of-qcoh-on-an-ind-scheme. -/
theorem naiveQCohColimit_uniq_toy (C : toyDataIsos.NaiveQCohColimit toyIndPres)
    (G₁ G₂ : C.cat ⟶ BoolCat) (hG₁ : DGStructure.cat.IsContinuous G₁)
    (hG₂ : DGStructure.cat.IsContinuous G₂) (φ : ∀ i, C.ins i ≫ G₁ ≅ C.ins i ≫ G₂) :
    Nonempty (G₁ ≅ G₂) :=
  C.uniq G₁ G₂ hG₁ hG₂ φ fun _ => hom₂_bool _ _

/-- The naive colimit over a presentation with a terminal index is `QCoh` of the top piece: over
the two-piece presentation `X_false → X_true` (`true` terminal), `C.cat ≃ QCoh(X_true)`, with
inverse the insertion `ins_true` and `C.cat → QCoh(X_true)` the descent (`exists_desc`) of the
cocone `(f_{i,true})_*`.
Catalogue: ht-con-naive-pushforward-colimit-of-qcoh-on-an-ind-scheme. -/
theorem naiveQCohColimit_twoPiece_equiv (C : toyDataIsos.NaiveQCohColimit toyIndPres2) :
    Nonempty (CategoryTheory.Equivalence (C.cat : Type) (toyDataIsos.qcoh true : Type)) := by
  let P := toyIndPres2
  let t : ∀ i : P.I, i ⟶ (true : Bool) := fun i => homOfLE (X := Bool) le_top
  obtain ⟨G, hG, φ, -⟩ := C.exists_desc (c := toyDataIsos.qcoh (P.X.obj true)) hasColimits_bool
    (fun i => toyDataIsos.push (P.X.map (t i))) (fun _ => toyDataIsos.isContinuous_push _)
    (fun {i j} g => isoOfObjEq fun b => (pushAt_comp (X := i) g (t j) b).symm)
    ⟨fun _ => hom₂_bool _ _, fun _ _ => hom₂_bool _ _⟩
  have hI : DGStructure.cat.IsContinuous (C.ins true) := C.isContinuous_ins true
  have : PreservesColimits G.toFunctor := hG
  have : PreservesColimits (C.ins true).toFunctor := hI
  obtain ⟨u⟩ := C.uniq (G ≫ C.ins true) (𝟙 C.cat)
    (show PreservesColimits (G.toFunctor ⋙ (C.ins true).toFunctor) from inferInstance)
    (show PreservesColimits (𝟭 C.cat) from inferInstance)
    (fun i => (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (φ i) (C.ins true) ≪≫
      C.insIso (t i) ≪≫ (ρ_ _).symm)
    (fun {i j} g => by
      have hcoh : (C.insIso (t i)).hom = _ := C.isCoherent_ins.2 g (t j)
      ext b
      have hb := congrArg (fun η => η.toNatTrans.app b) hcoh
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso, Cat.Hom₂.comp_app,
        Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.associator_hom_app,
        Cat.associator_inv_app, Cat.rightUnitor_inv_app, Cat.Hom.comp_map, Cat.Hom.id_map,
        eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] at hb ⊢
      rw [hb, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      congr 1)
  exact ⟨CategoryTheory.Equivalence.mk G.toFunctor (C.ins true).toFunctor
    (Cat.Hom.toNatIso u).symm (Cat.Hom.toNatIso (φ true))⟩

/-- Over the two-piece presentation, `ins_false ≃ ins_true ∘ arr_* = ins_true ∘ const false`: every
object of `QCoh(X_false)` goes to the image of `false ∈ QCoh(X_true)`.
Catalogue: ht-con-naive-pushforward-colimit-of-qcoh-on-an-ind-scheme. -/
theorem naiveQCohColimit_twoPiece (C : toyDataIsos.NaiveQCohColimit toyIndPres2) (b : Bool) :
    Nonempty ((C.ins false).toFunctor.obj b ≅ (C.ins true).toFunctor.obj false) :=
  ⟨((Cat.Hom.toNatIso (C.insIso (i := false) (j := true) arr)).app b).symm⟩

/-- Every data of the trivial model, over any `𝒮`: every DG category `Bool`, every functor
the identity. -/
abbrev trivData (𝒮 : Type u) [Category.{v} 𝒮] (O : MorphismProperty 𝒮) :
    IndCohData 𝒮 Cat.{0, 0} DGStructure.cat where
  qcoh _ := BoolCat
  coh _ := BoolCat
  indCoh _ := BoolCat
  isCocomplete_qcoh _ := hasColimits_bool
  isCocomplete_indCoh _ := hasColimits_bool
  push _ := 𝟙 _
  isContinuous_push _ := continuous_of_exact_bool _ (exact_of_bool _ rfl)
  pushId _ := Iso.refl _
  pushComp _ _ := (λ_ _).symm
  cohIncl _ := 𝟙 _
  isExact_cohIncl _ := exact_of_bool _ rfl
  full_cohIncl _ a := postcomp_id_full_faithful a BoolCat
  cohYoneda _ := 𝟙 _
  isExact_cohYoneda _ := exact_of_bool _ rfl
  indExt _ F _ := F
  indExtIso _ F _ := λ_ F
  isContinuous_indExt _ F hF := continuous_of_exact_bool F hF
  indExt_unique _ _ _ G _ e := ⟨(λ_ G).symm ≪≫ e⟩
  proper := ⊤
  isOpen := O
  cohPush _ _ := 𝟙 _
  isExact_cohPush _ _ := exact_of_bool _ rfl
  cohPushIso _ _ := ρ_ _ ≪≫ (λ_ _).symm
  openPush _ _ := 𝟙 _
  isContinuous_openPush _ _ := continuous_of_exact_bool _ (exact_of_bool _ rfl)
  openPushIso _ _ := Iso.refl _

/-- The naive colimit over the constant one-piece presentation: `QCoh(false) = Bool`
itself, with insertion the identity. -/
noncomputable def toyNaive : (trivData Bool isos).NaiveQCohColimit toyIndPres where
  cat := BoolCat
  isCocomplete_cat := hasColimits_bool
  ins _ := 𝟙 _
  isContinuous_ins _ := continuous_of_exact_bool _ (exact_of_bool _ rfl)
  insIso _ := λ_ _
  isCoherent_ins := ⟨fun _ => hom₂_bool _ _, fun _ _ => hom₂_bool _ _⟩
  exists_desc _ F hF e he := by
    refine ⟨F ⟨⟨⟩⟩, hF _, fun ⟨⟨⟩⟩ => λ_ _, fun {i j} g => ?_⟩
    obtain ⟨⟨⟩⟩ := i
    obtain ⟨⟨⟩⟩ := j
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    have h1 := he.1 ⟨⟨⟩⟩
    beta_reduce at h1
    rw [h1]
    simp only [eqToHom_refl, Iso.refl_hom, Category.id_comp, Bicategory.id_whiskerRight]
    bicategory
  uniq G₁ G₂ _ _ φ _ := by
    exact ⟨(λ_ G₁).symm ≪≫ φ ⟨⟨⟩⟩ ≪≫ λ_ G₂⟩

/-- The degenerate (one-piece) case of the naive colimit: over the constant one-piece
presentation `Y = X_* = false` of the trivial model, every naive colimit `C` satisfies
`C.cat ≃ QCoh(X_*) = Bool`, with inverse the insertion `ins_*` and `C.cat → Bool` the descent
(`exists_desc`) of the identity cocone; `uniq` makes the two composites isomorphic to identities.
Catalogue: ht-con-naive-pushforward-colimit-of-qcoh-on-an-ind-scheme. -/
theorem naiveQCohColimit_onePiece_equiv (C : (trivData Bool isos).NaiveQCohColimit toyIndPres) :
    Nonempty (CategoryTheory.Equivalence (C.cat : Type) Bool) := by
  let i₀ : toyIndPres.I := ⟨⟨⟩⟩
  let t : ∀ i : toyIndPres.I, i ⟶ i₀ := fun _ => 𝟙 _
  obtain ⟨G, hG, φ, -⟩ := C.exists_desc (c := BoolCat) hasColimits_bool
    (fun _ => 𝟙 BoolCat) (fun _ => continuous_of_exact_bool _ (exact_of_bool _ rfl))
    (fun _ => λ_ _) ⟨fun _ => hom₂_bool _ _, fun _ _ => hom₂_bool _ _⟩
  have : PreservesColimits G.toFunctor := hG
  have : PreservesColimits (C.ins i₀).toFunctor := C.isContinuous_ins i₀
  obtain ⟨u⟩ := C.uniq (G ≫ C.ins i₀) (𝟙 C.cat)
    (show PreservesColimits (G.toFunctor ⋙ (C.ins i₀).toFunctor) from inferInstance)
    (show PreservesColimits (𝟭 C.cat) from inferInstance)
    (fun i => (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (φ i) (C.ins i₀) ≪≫
      C.insIso (t i) ≪≫ (ρ_ _).symm)
    (fun {i j} g => by
      have hcoh : (C.insIso (t i)).hom = _ := C.isCoherent_ins.2 g (t j)
      ext b
      have hb := congrArg (fun η => η.toNatTrans.app b) hcoh
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso, Cat.Hom₂.comp_app,
        Cat.whiskerRight_app, Cat.whiskerLeft_app, Cat.associator_hom_app,
        Cat.associator_inv_app, Cat.rightUnitor_inv_app, Cat.Hom.comp_map, Cat.Hom.id_map,
        eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] at hb ⊢
      rw [hb, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      congr 1)
  exact ⟨CategoryTheory.Equivalence.mk G.toFunctor (C.ins i₀).toFunctor
    (Cat.Hom.toNatIso u).symm (Cat.Hom.toNatIso (φ i₀))⟩

/-- The identity maps, as the open embeddings. -/
abbrev idsOpen (𝒮 : Type u) [Category.{v} 𝒮] : MorphismProperty 𝒮 :=
  fun X Y f => ∃ h : X = Y, f = eqToHom h

/-- Over the non-thin `𝒮 = WalkingParallelPair` (two parallel arrows `left ≠ right`), with only the
identities open, every open/proper factorization of `left` has proper part `left`.
Catalogue: ht-con-f-for-a-general-map-of-schemes-via-open-proper-factorization. -/
theorem openProperFactorization_left
    (F : (trivData WalkingParallelPair (idsOpen _)).OpenProperFactorization
      WalkingParallelPairHom.left) :
    ∃ h : F.mid = .zero, F.properPart = eqToHom h ≫ WalkingParallelPairHom.left := by
  obtain ⟨h, hf⟩ := F.isOpen_openPart
  refine ⟨h.symm, ?_⟩
  have hfac : eqToHom h ≫ F.properPart = WalkingParallelPairHom.left := by
    rw [← hf]; exact F.fac
  simp only [← hfac, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

instance instTrivProper {𝒮 : Type u} [Category.{v} 𝒮] (O : MorphismProperty 𝒮) {X Y : 𝒮}
    (f : X ⟶ Y) (hf : (trivData 𝒮 O).proper f) :
    Bicategory.IsLeftAdjoint ((trivData 𝒮 O).properIndCohPush f hf) := .mk adjId'

instance instTrivOpen {𝒮 : Type u} [Category.{v} 𝒮] (O : MorphismProperty 𝒮) {X Y : 𝒮}
    (f : X ⟶ Y) (hf : (trivData 𝒮 O).isOpen f) :
    Bicategory.IsRightAdjoint ((trivData 𝒮 O).openPush f hf) := .mk (Bicategory.Adjunction.id _)

/-- Over the non-thin `𝒮 = WalkingParallelPair`, `left^!` of the trivial model is the identity.
Catalogue: ht-def-exceptional-inverse-image-functor-3. -/
theorem properShriek_left (c : Bool) :
    ((trivData WalkingParallelPair (idsOpen _)).properShriek WalkingParallelPairHom.left
      trivial).toFunctor.obj c = c :=
  rightAdjoint_obj_of_id (instTrivProper _ _ trivial) (fun _ => rfl) c

theorem trivShriek_obj {𝒮 : Type u} [Category.{v} 𝒮] {O : MorphismProperty 𝒮} {X Y : 𝒮}
    {f : X ⟶ Y} (F : (trivData 𝒮 O).OpenProperFactorization f)
    (iP : Bicategory.IsLeftAdjoint ((trivData 𝒮 O).properIndCohPush F.properPart
      F.proper_properPart))
    (iO : Bicategory.IsRightAdjoint ((trivData 𝒮 O).openPush F.openPart F.isOpen_openPart))
    (b : Bool) : ((trivData 𝒮 O).shriekOfFactorization F).toFunctor.obj b = b :=
  (leftAdjoint_obj_of_id iO (fun _ => rfl) _).trans (rightAdjoint_obj_of_id iP (fun _ => rfl) b)

/-- `IndCoh^!_Sch` of the trivial model: the constant pseudofunctor at `Bool`. -/
noncomputable def trivShriek (𝒮 : Type u) [Category.{v} 𝒮] (O : MorphismProperty 𝒮) :
    (trivData 𝒮 O).ShriekPseudofunctor where
  toPseudofunctor := ((Functor.const 𝒮ᵒᵖ).obj BoolCat).toPseudofunctor'
  objEquiv _ := Bicategory.Equivalence.id _
  mapIso F iP iO := isoOfObjEq fun b => (trivShriek_obj F iP iO b).symm

/-- Over the non-thin `𝒮 = WalkingParallelPair`, every `IndCoh^!_Sch` of the trivial model sends
`left` to a functor isomorphic to the identity (through the factorization `left ∘ id`).
Catalogue: ht-con-the-functor-indcoh-sch-sch-op-dgcat. -/
theorem shriekPseudofunctor_map_left
    (Φ : (trivData WalkingParallelPair (idsOpen _)).ShriekPseudofunctor) (b : Bool) :
    ((Φ.objEquiv .one).inv ≫ Φ.toPseudofunctor.map
      (Quiver.Hom.op (V := WalkingParallelPair) WalkingParallelPairHom.left).toLoc ≫
      (Φ.objEquiv .zero).hom).toFunctor.obj b = b := by
  let F : (trivData WalkingParallelPair (idsOpen _)).OpenProperFactorization
      WalkingParallelPairHom.left :=
    ⟨.zero, 𝟙 _, WalkingParallelPairHom.left, Category.id_comp _, ⟨rfl, rfl⟩, trivial⟩
  have e := (Cat.Hom.toNatIso (Φ.mapIso F)).app b
  have h := trivShriek_obj F (instTrivProper _ _ trivial) (instTrivOpen _ _ ⟨rfl, rfl⟩) b
  exact @le_antisymm Bool _ _ _ (le_of_le_of_eq (boolLe e.hom) h)
    (le_of_eq_of_le h.symm (boolLe e.inv))

/-- The IndCoh pushforward on schemes of the trivial model: the identity everywhere. -/
noncomputable def trivPush (𝒮 : Type u) [Category.{v} 𝒮] (O : MorphismProperty 𝒮) :
    (trivData 𝒮 O).SchemePushforward (trivShriek 𝒮 O) where
  push _ := 𝟙 _
  pushId _ := Iso.refl _
  pushComp _ _ := (λ_ _).symm
  pushComp_assoc _ _ _ := hom₂_bool _ _
  pushComp_id_left _ := hom₂_bool _ _
  pushComp_id_right _ := hom₂_bool _ _
  pushIso _ := isoOfObjEq fun _ => rfl
  baseChange _ _ := isoOfObjEq fun _ => rfl
  baseChange_paste_horiz _ _ _ _ _ := hom₂_bool _ _
  baseChange_paste_vert _ _ _ _ _ := hom₂_bool _ _

/-- In the trivial model every Cartesian square is Tor-independent.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem _root_.ComplementaryLemmas.isTorIndependent_trivData {𝒮 : Type u} [Category.{v} 𝒮]
    {O : MorphismProperty 𝒮} {X' X Y' Y : 𝒮} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY) :
    ComplementaryLemmas.IndCohData.IsTorIndependent (trivData 𝒮 O) sq :=
  ⟨𝟙 _, 𝟙 _, Bicategory.Adjunction.id _, Bicategory.Adjunction.id _,
    ⟨(isoOfObjEq fun _ => rfl).hom, hom₂_bool _ _, hom₂_bool _ _⟩⟩

/-- In the trivial model every map of prestacks is flat.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem _root_.ComplementaryLemmas.isFlat_trivData {𝒮 : Type u} [Category.{v} 𝒮]
    {O : MorphismProperty 𝒮} {𝒳 𝒴 : 𝒮ᵒᵖ ⥤ Type v} (g : 𝒳 ⟶ 𝒴) :
    ComplementaryLemmas.IndCohData.IsFlat (trivData 𝒮 O) g :=
  fun _ _ _ _ _ _ _ _ _ _ _ c => ComplementaryLemmas.isTorIndependent_trivData c

/-- In the trivial model over `Bool`, every IndCoh pushforward `PF` on schemes is the identity on
every map (by its agreement with `openPush ∘ properIndCohPush` along `f = f ∘ id`), so a schematic
pushforward along `arr` has value `M(S', x')` at `id_true`, by base change (1.7).
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem schematicIndCohPush_triv (PF : (trivData Bool isos).SchemePushforward (trivShriek _ _))
    (G : SchematicIndCohPush PF (yoneda.map arr) (ComplementaryLemmas.isFlat_trivData _))
    (M : IndCohLimit (trivShriek Bool isos) (yoneda.obj false)) :
    (G.functor.obj M).obj true (𝟙 true) =
      M.obj (G.base true (𝟙 true)) (G.basePoint true (𝟙 true)) := by
  let F : (trivData Bool isos).OpenProperFactorization (G.baseMap true (𝟙 true)) :=
    ⟨_, 𝟙 _, G.baseMap true (𝟙 true), Category.id_comp _, rfl, trivial⟩
  have e₁ := (Cat.Hom.toNatIso (PF.pushIso F)).app
    (M.obj (G.base true (𝟙 true)) (G.basePoint true (𝟙 true)))
  have e₂ := (G.iso (𝟙 true) _ _ (G.isPullback true (𝟙 true))).app M
  exact @le_antisymm Bool _ _ _ (@le_trans Bool _ _ _ _ (boolLe e₂.hom) (boolLe e₁.hom))
    (@le_trans Bool _ _ _ _ (boolLe e₁.inv) (boolLe e₂.inv))

/-- In the trivial model over `Bool`, an object of `IndCoh(yoneda true)` has the same value
at every two points related by a map. -/
theorem trivLimit_obj_eq (M : IndCohLimit (trivShriek Bool isos) (yoneda.obj true)) {S S' : Bool}
    (f : S' ⟶ S) (y : (yoneda.obj true).obj (op S)) (x : (yoneda.obj true).obj (op S')) :
    M.obj S y = M.obj S' x :=
  @le_antisymm Bool _ _ _ (boolLe (M.hom f (𝟙 S') (bool_hom_eq _ _)))
    (boolLe (M.hom (𝟙 S') f (bool_hom_eq _ _)))

/-- The schematic pushforward along the identity of `yoneda true`. -/
noncomputable def toySchematic :
    SchematicIndCohPush (trivPush Bool isos) (𝟙 (yoneda.obj true))
      (ComplementaryLemmas.isFlat_trivData _) where
  functor := 𝟭 _
  base S _ := S
  baseMap S _ := 𝟙 S
  basePoint _ y := y
  isPullback S y := by
    show IsPullback _ (yoneda.map (𝟙 S)) _ _
    rw [yoneda.map_id]
    exact IsPullback.of_id_snd
  iso y g' x _ := NatIso.ofComponents (fun M => eqToIso (trivLimit_obj_eq M g' y x))
    (fun _ => bool_hom_eq _ _)
  iso_comm := by intros; exact bool_hom_eq _ _

end Toy

section Inhabit

/-- The structure `DGStructure.cat` on `Cat.{0, 1}`: large categories with all small colimits,
functors preserving finite colimits, functors preserving small colimits. Non-degenerate: `Vect_ℚ` is
cocomplete (`dgStructureCat_isCocomplete_vect`). -/
abbrev dgStructureCat : DGStructure Cat.{0, 1} := DGStructure.cat.{0, 1}

/-- In `dgStructureCat`, `Vect_ℚ = ModuleCat ℚ` is cocomplete.
Catalogue: ht-con-indcoh-direct-image-functor. -/
theorem dgStructureCat_isCocomplete_vect :
    dgStructureCat.IsCocomplete (Cat.of (ModuleCat.{0} ℚ)) :=
  (inferInstance : HasColimits (ModuleCat.{0} ℚ))

/-- `dgStructureCat` asks for colimits alone: in it the category of sets is cocomplete, although it
has no linear structure.
Catalogue: ht-con-indcoh-direct-image-functor. -/
theorem dgStructureCat_isCocomplete_type :
    dgStructureCat.IsCocomplete (Cat.of Type) ∧ IsEmpty (Preadditive Type) :=
  ⟨(inferInstance : HasColimits Type),
    ⟨fun _ => ((0 : PUnit.{1} ⟶ PEmpty.{1}) PUnit.unit).elim⟩⟩

open Pretriangulated in
/-- In a pretriangulated category every morphism `f` with a cokernel is `f g f` for some
`g`. -/
theorem exists_eq_comp_comp {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y : C}
    (f : X ⟶ Y) [HasCokernel f] : ∃ g : Y ⟶ X, f = f ≫ g ≫ f := by
  obtain ⟨W, δ, ε, hW⟩ := distinguished_cocone_triangle (cokernel.π f)
  have hδ : δ = 0 := by
    rw [← cancel_epi (cokernel.π f), comp_zero]
    exact comp_distTriang_mor_zero₁₂ _ hW
  obtain ⟨s, hs⟩ : ∃ s : cokernel f ⟶ Y, 𝟙 (cokernel f) = s ≫ cokernel.π f :=
    Triangle.coyoneda_exact₂ _ hW (𝟙 (cokernel f)) (by
      change 𝟙 (cokernel f) ≫ δ = 0
      rw [hδ, comp_zero])
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle f
  have hfa : f ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨g, hg⟩ : ∃ g : Y ⟶ X, 𝟙 Y - cokernel.π f ≫ s = g ≫ f :=
    Triangle.coyoneda_exact₂ _ hT (𝟙 Y - cokernel.π f ≫ s) (by
      change (𝟙 Y - cokernel.π f ≫ s) ≫ a = 0
      rw [← cokernel.π_desc f a hfa, Preadditive.sub_comp, Category.assoc, reassoc_of% hs.symm,
        Category.id_comp, sub_self])
  exact ⟨g, by rw [← hg, Preadditive.comp_sub, Category.comp_id, cokernel.condition_assoc,
    zero_comp, sub_zero]⟩

/-- The derived category of abelian groups, which is the homotopy category of a cocomplete DG
category, is not cocomplete in `dgStructureCat`: multiplication by `2` on `ℤ` has no cokernel.
Catalogue: ht-con-indcoh-direct-image-functor. -/
theorem dgStructureCat_not_isCocomplete_derivedCategory
    [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)] :
    ¬ dgStructureCat.IsCocomplete (Cat.of (DerivedCategory (ModuleCat.{0} ℤ))) := by
  intro h
  have : HasColimits (DerivedCategory (ModuleCat.{0} ℤ)) := h
  let F := DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0
  let t : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  obtain ⟨g, hg⟩ := exists_eq_comp_comp (F.map t)
  obtain ⟨g, rfl⟩ := F.map_surjective g
  rw [← F.map_comp, ← F.map_comp] at hg
  obtain ⟨m, hm⟩ : ∃ m : ℤ, g.hom (1 : ℤ) = m := ⟨_, rfl⟩
  have h2 : g.hom (2 : ℤ) = 2 * m := by simpa [hm] using g.hom.map_smul (2 : ℤ) (1 : ℤ)
  have h1 : (2 : ℤ) = 2 * (2 * m) := by
    simpa [t, h2] using congrArg (fun φ => φ.hom (1 : ℤ)) (F.map_injective hg)
  omega

/-- Degenerate witness, closed: the IndCoh pushforward on schemes of the trivial model over
`Bool` with the identities open (`trivPush Bool isos`). -/
noncomputable def trivPushBool : (trivData Bool isos).SchemePushforward (trivShriek Bool isos) :=
  trivPush Bool isos

/-- The empty category of schemes. -/
abbrev NoSch : Type := Discrete PEmpty.{1}

/-- Degenerate: the `IndCohData` over `(SSet.QCat, DGStructure.qcat)` on no schemes. -/
def noSchData : IndCohData NoSch SSet.QCat.{0} DGStructure.qcat.{0, 0} where
  qcoh X := X.as.elim
  coh X := X.as.elim
  indCoh X := X.as.elim
  isCocomplete_qcoh X := X.as.elim
  isCocomplete_indCoh X := X.as.elim
  push {X} := X.as.elim
  isContinuous_push {X} := X.as.elim
  pushId X := X.as.elim
  pushComp {X} := X.as.elim
  cohIncl X := X.as.elim
  isExact_cohIncl X := X.as.elim
  full_cohIncl X := X.as.elim
  cohYoneda X := X.as.elim
  isExact_cohYoneda X := X.as.elim
  indExt {X} := X.as.elim
  indExtIso {X} := X.as.elim
  isContinuous_indExt {X} := X.as.elim
  indExt_unique {X} := X.as.elim
  proper := ⊤
  isOpen := ⊤
  cohPush {X} := X.as.elim
  isExact_cohPush {X} := X.as.elim
  cohPushIso {X} := X.as.elim
  openPush {X} := X.as.elim
  isContinuous_openPush {X} := X.as.elim
  openPushIso {X} := X.as.elim

/-- Degenerate: the `IndCohTheory` on no schemes (every value the point `Δ[0]`). -/
noncomputable def noSchTheory : IndCohTheory.{0, 0} NoSch where
  qcoh := (Functor.const _).obj (SSet.stdSimplex.obj (SimplexCategory.mk 0))
  quasicategory_qcoh X := X.as.elim
  t X := X.as.elim
  IsCoh _ _ := True
  indCoh := (Functor.const _).obj (SSet.stdSimplex.obj (SimplexCategory.mk 0))
  quasicategory_indCoh X := X.as.elim
  indCohPush := (Functor.const _).obj (SSet.stdSimplex.obj (SimplexCategory.mk 0))
  indCohPush_obj _ := rfl
  Ψ _ := 𝟙 _
  isCompactlyGenerated X := X.as.elim
  continuousExact_Ψ X := X.as.elim
  isCoh_iff X := X.as.elim
  tIndCoh X := X.as.elim
  le_iff X := X.as.elim
  ge_Ψ X := X.as.elim
  plus_of_isCompactObject X := X.as.elim
  isFullyFaithful_Ψ X := X.as.elim
  exists_of_ge X := X.as.elim
  continuousExact_push {X} := X.as.elim
  ge_push {X} := X.as.elim
  push_Ψ {X} := X.as.elim
  adj_proper {X} := X.as.elim
  adj_open {X} := X.as.elim

/-- Degenerate witness, closed: `Ψ` of `noSchData` agrees with that of `noSchTheory` (there are no
schemes). -/
def noSchPsiAgreement : PsiAgreement noSchData noSchTheory where
  qcohEquiv X := X.as.elim
  indCohEquiv X := X.as.elim
  psiIso X := X.as.elim

end Inhabit

end AlgebraicGeometry.IndCohShriekSanity

namespace ComplementaryLemmas.IndCohShriek

open IndCohShriekSanity

/-- The trivial model over `Bool`, with the identities as the only proper and the only open
maps. -/
noncomputable abbrev rigidData : IndCohData Bool Cat.{0, 0} DGStructure.cat where
  __ := trivData Bool isos
  proper := isos
  cohPush _ _ := 𝟙 _
  isExact_cohPush _ _ := exact_of_bool _ rfl
  cohPushIso _ _ := ρ_ _ ≪≫ (λ_ _).symm

/-- `f^!` in `rigidData`: only the identities are constrained, and `arr^! = const true`. -/
noncomputable def rigidShriek : rigidData.ShriekPseudofunctor where
  toPseudofunctor := shriekFunctor.toPseudofunctor'
  objEquiv _ := Bicategory.Equivalence.id _
  mapIso {X Y _} F iP iO := isoOfObjEq fun b => by
    have h : X = Y := F.isOpen_openPart.trans F.proper_properPart
    refine Eq.trans ?_ ((leftAdjoint_obj_of_id iO (fun _ => rfl) _).trans
      (rightAdjoint_obj_of_id iP (fun _ => rfl) b)).symm
    subst h
    cases X <;> rfl

/-- The base change (1.8) is a real constraint: with `arr_* = id` on quasi-coherent sheaves the
self-intersection of `arr` is Tor-independent, and with `arr^! = const true` there is no IndCoh
pushforward that has base change on it.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem isEmpty_schemePushforward : IsEmpty (rigidData.SchemePushforward rigidShriek) := by
  refine ⟨fun PF => ?_⟩
  have : Mono arr := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  let F : rigidData.OpenProperFactorization (𝟙 false) :=
    ⟨false, 𝟙 false, 𝟙 false, Category.id_comp _, rfl, rfl⟩
  have hq : (PF.push (𝟙 false)).toFunctor.obj false = false :=
    eq_false_of_le (boolLe ((Cat.Hom.toNatIso (PF.pushIso F)).hom.app false))
  have hb : @LE.le Bool _ true ((PF.push (𝟙 false)).toFunctor.obj false) :=
    boolLe ((Cat.Hom.toNatIso (PF.baseChange (IsKernelPair.id_of_mono arr)
      (isTorIndependent_trivData (O := isos) (IsKernelPair.id_of_mono arr)))).hom.app false)
  rw [hq] at hb
  exact absurd hb (by decide)

/-- The comparison `f_* ∘ (g_X)_* ≅ (g_Y)_* ∘ f'_*` of a Cartesian square is an
isomorphism. -/
theorem isIso_exchange {𝒮 : Type u} [Category.{v} 𝒮] {B : Type u₁} [Bicategory.{w₁, w} B]
    {K : DGStructure B} (D : IndCohData 𝒮 B K) {X' X Y' Y : 𝒮} {gX : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY) : IsIso ((D.pushComp gX f).inv ≫
      eqToHom (congrArg D.push sq.w) ≫ (D.pushComp f' gY).hom) :=
  inferInstance

/-- A map of schemes is its own base change to the identity point. -/
theorem isPullback_yoneda {𝒮 : Type u} [Category.{v} 𝒮] {X Y : 𝒮} (f : X ⟶ Y) :
    IsPullback (yonedaEquiv.symm (𝟙 X)) (yoneda.map f) (yoneda.map f) (yonedaEquiv.symm (𝟙 Y)) := by
  have h (Z : 𝒮) : yonedaEquiv.symm (𝟙 Z) = 𝟙 (yoneda.obj Z) :=
    yonedaEquiv.symm_apply_eq.2 ((yonedaEquiv_yoneda_map (𝟙 Z)).symm.trans
      (congrArg _ (yoneda.map_id Z)))
  rw [h, h]
  exact IsPullback.of_id_fst

/-- For a flat map `f : X → Y` of schemes the schematic pushforward is the pushforward `f_*^IndCoh`
on schemes.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem nonempty_schematicIndCohPush_iso {𝒮 : Type u} [Category.{v} 𝒮]
    {K : DGStructure Cat.{w₁, u₁}} {D : IndCohData 𝒮 Cat.{w₁, u₁} K} {Φ : D.ShriekPseudofunctor}
    {PF : D.SchemePushforward Φ} {X Y : 𝒮} {f : X ⟶ Y}
    {hf : ComplementaryLemmas.IndCohData.IsFlat D (yoneda.map f)}
    (G : SchematicIndCohPush PF (yoneda.map f) hf) :
    Nonempty (G.functor ⋙ evalAt Φ (yoneda.obj Y) Y (𝟙 Y) ≅
      evalAt Φ (yoneda.obj X) X (𝟙 X) ⋙ (PF.push f).toFunctor) :=
  ⟨G.iso (𝟙 Y) f (𝟙 X) (isPullback_yoneda f)⟩

section Functoriality

variable {𝒮 : Type u} [Category.{v} 𝒮] {K : DGStructure Cat.{w₁, u₁}}
  {D : IndCohData 𝒮 Cat.{w₁, u₁} K} {Φ : D.ShriekPseudofunctor} (PF : D.SchemePushforward Φ)

/-- Two squares with a common isomorphism `β'`. -/
theorem map_comp_eq_of_comm {C C' : Type*} [Category C] [Category C'] {F : C' ⥤ C'} {P : C ⥤ C'}
    {A : C'} {B B' : C} {b : F.obj A ⟶ P.obj B} {m m' : B ⟶ B'} {n : F.obj A ⟶ F.obj (F.obj A)}
    {u : A ⟶ F.obj A} {v : A ⟶ P.obj B} (β' : F.obj (P.obj B) ≅ P.obj B') (hm : m = m')
    (hn : n = F.map u) (e : b ≫ P.map m = n ≫ F.map b ≫ β'.hom)
    (e' : F.map v ≫ β'.hom = b ≫ P.map m') : F.map (u ≫ b) = F.map v := by
  rw [← cancel_mono β'.hom, F.map_comp, Category.assoc, ← hn, ← e, e', hm]

/-- Base change along an identity is the identity: it is functorial for compositions.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem baseChange_id {X Y : 𝒮} (f : X ⟶ Y)
    (h : IndCohData.IsTorIndependent D (IsPullback.id_horiz f))
    (N : Φ.toPseudofunctor.obj (.mk (op X))) :
    (Φ.toPseudofunctor.mapId (.mk (op Y))).inv.toNatTrans.app ((PF.push f).toFunctor.obj N) ≫
        (PF.baseChange (IsPullback.id_horiz f) h).hom.toNatTrans.app N =
      (PF.push f).toFunctor.map ((Φ.toPseudofunctor.mapId (.mk (op X))).inv.toNatTrans.app N) := by
  have key {kX : X ⟶ X} {kY : Y ⟶ Y} (c : IsPullback kX f f kY) (hX : kX = 𝟙 X ≫ 𝟙 X)
      (hY : kY = 𝟙 Y ≫ 𝟙 Y) (hc : IndCohData.IsTorIndependent D c) :
      (PF.baseChange c hc).hom.toNatTrans.app N ≫ (PF.push f).toFunctor.map
          ((Φ.toPseudofunctor.mapComp' (𝟙 X).op.toLoc (𝟙 X).op.toLoc kX.op.toLoc
            (by rw [hX]; rfl)).hom.toNatTrans.app N) =
        (Φ.toPseudofunctor.mapComp' (𝟙 Y).op.toLoc (𝟙 Y).op.toLoc kY.op.toLoc
            (by rw [hY]; rfl)).hom.toNatTrans.app ((PF.push f).toFunctor.obj N) ≫
          (Φ.toPseudofunctor.map (𝟙 Y).op.toLoc).toFunctor.map
            ((PF.baseChange (IsPullback.id_horiz f) h).hom.toNatTrans.app N) ≫
          (PF.baseChange (IsPullback.id_horiz f) h).hom.toNatTrans.app
            ((Φ.toPseudofunctor.map (𝟙 X).op.toLoc).toFunctor.obj N) := by
    subst hX hY
    exact SchematicPushforward.baseChange_paste_app PF _ _ h h hc N
  have e := key (IsPullback.id_horiz f) (Category.comp_id _).symm (Category.comp_id _).symm h
  have n := (PF.baseChange (IsPullback.id_horiz f) h).hom.toNatTrans.naturality
    ((Φ.toPseudofunctor.mapId (.mk (op X))).inv.toNatTrans.app N)
  have : (Φ.toPseudofunctor.map (𝟙 Y).op.toLoc).toFunctor.Faithful :=
    Functor.Faithful.of_iso (F := 𝟭 _)
      (Cat.Hom.toNatIso (Φ.toPseudofunctor.mapId (.mk (op Y)))).symm
  refine (Φ.toPseudofunctor.map (𝟙 Y).op.toLoc).toFunctor.map_injective ?_
  exact map_comp_eq_of_comm (P := (PF.push f).toFunctor)
    ((Cat.Hom.toNatIso (PF.baseChange (IsPullback.id_horiz f) h)).app _)
    (Φ.toPseudofunctor.mapComp'_id_comp_hom_app (𝟙 (.mk (op X))) N)
    (Φ.toPseudofunctor.mapComp'_id_comp_hom_app (𝟙 (.mk (op Y))) ((PF.push f).toFunctor.obj N)) e n

/-- A flat schematic map of prestacks has an IndCoh pushforward: base change on schemes, functorial
for compositions, gives (1.7).
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem nonempty_schematicIndCohPush {𝒳 𝒴 : 𝒮ᵒᵖ ⥤ Type v} {g : 𝒳 ⟶ 𝒴} (hg : IndCohData.IsFlat D g)
    (h : ∀ (S : 𝒮) (y : 𝒴.obj (op S)), ∃ (S' : 𝒮) (g' : S' ⟶ S) (x' : 𝒳.obj (op S')),
      IsPullback (yonedaEquiv.symm x') (yoneda.map g') g (yonedaEquiv.symm y)) :
    Nonempty (SchematicIndCohPush PF g hg) := by
  choose S' g' x' sq using h
  exact ⟨SchematicPushforward.schematicPush PF hg fun y => ⟨_, _, _, sq _ y⟩⟩

end Functoriality

end ComplementaryLemmas.IndCohShriek

namespace ComplementaryLemmas.OriginOfLine

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-- No conditions on categories and functors. -/
def anyFunctor : DGStructure Cat.{1, 1} where
  IsCocomplete _ := True
  IsExact _ := True
  IsContinuous _ := True
  isExact_comp _ _ := trivial
  isExact_of_isContinuous _ := trivial

/-- `D(ℚ)` for the origin (`false`), `D(ℚ[X])` for the line (`true`). -/
def qcoh : Bool → Cat.{1, 1}
  | false => .of (DerivedCategory (ModuleCat.{0} ℚ))
  | true => .of (DerivedCategory (ModuleCat.{0} (Polynomial ℚ)))

/-- `i_*` for the inclusion `i` of the origin, and the identity for the identities. -/
def pushAt : ∀ {a b : Bool}, (a ⟶ b) → (qcoh a ⟶ qcoh b)
  | false, false, _ => 𝟙 _
  | false, true, _ => push.toCatHom
  | true, true, _ => 𝟙 _
  | true, false, f => absurd (leOfHom f) (by decide)

/-- `(g ∘ f)_* ≅ g_* ∘ f_*`. -/
def pushComp : ∀ {a b c : Bool} (f : a ⟶ b) (g : b ⟶ c), pushAt (f ≫ g) ≅ pushAt f ≫ pushAt g
  | false, false, false, _, _ => (λ_ _).symm
  | false, false, true, _, _ => (λ_ _).symm
  | false, true, true, _, _ => (ρ_ _).symm
  | true, true, true, _, _ => (λ_ _).symm
  | true, false, _, f, _ => absurd (leOfHom f) (by decide)
  | _, true, false, _, g => absurd (leOfHom g) (by decide)

/-- Sheaves on the origin and on the line, with `Coh = IndCoh = QCoh` the derived category of
modules: both rings are regular. The inclusion of the origin is proper, and only the identities are
open. -/
def data : IndCohData Bool Cat.{1, 1} anyFunctor where
  qcoh := qcoh
  coh := qcoh
  indCoh := qcoh
  isCocomplete_qcoh _ := trivial
  isCocomplete_indCoh _ := trivial
  push := pushAt
  isContinuous_push _ := trivial
  pushId
    | false => Iso.refl _
    | true => Iso.refl _
  pushComp := pushComp
  cohIncl _ := 𝟙 _
  isExact_cohIncl _ := trivial
  full_cohIncl _ a := IndCohShriekSanity.postcomp_id_full_faithful a _
  cohYoneda _ := 𝟙 _
  isExact_cohYoneda _ := trivial
  indExt _ F _ := F
  indExtIso _ F _ := λ_ F
  isContinuous_indExt _ _ _ := trivial
  indExt_unique _ _ _ G _ e := ⟨(λ_ G).symm ≪≫ e⟩
  proper := ⊤
  isOpen := fun a b _ => a = b
  cohPush f _ := pushAt f
  isExact_cohPush _ _ := trivial
  cohPushIso _ _ := ρ_ _ ≪≫ (λ_ _).symm
  openPush f _ := pushAt f
  isContinuous_openPush _ _ := trivial
  openPushIso _ _ := ρ_ _ ≪≫ (λ_ _).symm

/-- `i^!` for the inclusion `i` of the origin, and the identity for the identities. -/
def shriekAt : ∀ {a b : Bool}, (a ⟶ b) → (qcoh b ⟶ qcoh a)
  | false, false, _ => 𝟙 _
  | false, true, _ => shriek.toCatHom
  | true, true, _ => 𝟙 _
  | true, false, f => absurd (leOfHom f) (by decide)

/-- `f_* ⊣ f^!`. -/
def pushAtAdjunction : ∀ {a b : Bool} (f : a ⟶ b), Bicategory.Adjunction (pushAt f) (shriekAt f)
  | false, false, _ => Bicategory.Adjunction.id _
  | false, true, _ => pushAdjunction.toCat
  | true, true, _ => Bicategory.Adjunction.id _
  | true, false, f => absurd (leOfHom f) (by decide)

/-- `a ↦ D(a)`, `f ↦ f^!`. -/
def shriekFunctor : Boolᵒᵖ ⥤ Cat.{1, 1} where
  obj a := qcoh a.unop
  map f := shriekAt f.unop
  map_id := by
    rintro ⟨_ | _⟩ <;> rfl
  map_comp := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ f g
    all_goals first
      | rfl
      | exact absurd (leOfHom f.unop) (by decide)
      | exact absurd (leOfHom g.unop) (by decide)

/-- Right adjoints of isomorphic 1-morphisms are isomorphic. -/
def rightAdjointIso {B : Type*} [Bicategory B] {a b : B} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂) (e : l₁ ≅ l₂) :
    r₁ ≅ r₂ where
  hom := Bicategory.conjugateEquiv adj₁ adj₂ e.inv
  inv := Bicategory.conjugateEquiv adj₂ adj₁ e.hom
  hom_inv_id := Bicategory.conjugateEquiv_comm adj₁ adj₂ e.hom_inv_id
  inv_hom_id := Bicategory.conjugateEquiv_comm adj₂ adj₁ e.inv_hom_id

/-- Left adjoints of one 1-morphism are isomorphic. -/
def leftAdjointIso {B : Type*} [Bicategory B] {a b : B} {l₁ l₂ : a ⟶ b} {r : b ⟶ a}
    (adj₁ : Bicategory.Adjunction l₁ r) (adj₂ : Bicategory.Adjunction l₂ r) : l₁ ≅ l₂ where
  hom := (Bicategory.conjugateEquiv adj₂ adj₁).symm (𝟙 r)
  inv := (Bicategory.conjugateEquiv adj₁ adj₂).symm (𝟙 r)
  hom_inv_id := Bicategory.conjugateEquiv_symm_comm adj₁ adj₂ (Category.id_comp _)
  inv_hom_id := Bicategory.conjugateEquiv_symm_comm adj₂ adj₁ (Category.id_comp _)

/-- `f^! ⊣ f_*` for the identities `f`. -/
def shriekAtAdjunction : ∀ {a b : Bool} (f : a ⟶ b), a = b →
    Bicategory.Adjunction (shriekAt f) (pushAt f)
  | false, false, _, _ => Bicategory.Adjunction.id _
  | true, true, _, _ => Bicategory.Adjunction.id _
  | false, true, _, h => absurd h (by decide)
  | true, false, _, h => absurd h (by decide)

/-- `a ↦ D(a)`, `f ↦ f^!`, the right adjoint of `f_*`. -/
def shriekPseudofunctor : data.ShriekPseudofunctor where
  toPseudofunctor := shriekFunctor.toPseudofunctor'
  objEquiv _ := Bicategory.Equivalence.id _
  mapIso F _ _ :=
    λ_ _ ≪≫ ρ_ _ ≪≫
      eqToIso (show shriekFunctor.map _ = shriekAt F.properPart ≫ shriekAt F.openPart from
        (congrArg (fun t => shriekFunctor.map (Quiver.Hom.op t)) F.fac).symm.trans
          (shriekFunctor.map_comp F.properPart.op F.openPart.op)) ≪≫
      Bicategory.whiskerRightIso (rightAdjointIso (pushAtAdjunction F.properPart)
        (Bicategory.Adjunction.ofIsLeftAdjoint
          (data.properIndCohPush F.properPart F.proper_properPart)) (ρ_ _).symm) _ ≪≫
      Bicategory.whiskerLeftIso _ (leftAdjointIso (shriekAtAdjunction F.openPart F.isOpen_openPart)
        (Bicategory.Adjunction.ofIsRightAdjoint
          (data.openPush F.openPart F.isOpen_openPart)))

/-- The self-intersection of the origin is not Tor-independent: `i^* i_*` is not the identity. -/
theorem not_isTorIndependent {gX f' : false ⟶ false} {f gY : false ⟶ true}
    (sq : IsPullback gX f' f gY) : ¬ IndCohData.IsTorIndependent data sq := by
  rintro ⟨pX, pY, aX, aY, h⟩
  have adj : pY.toFunctor ⊣ push := Adjunction.ofCat aY
  have e : push ⋙ pY.toFunctor ≅ 𝟭 _ := Cat.Hom.toNatIso
    (@asIso _ _ _ _ _ h ≪≫ ρ_ pX ≪≫ leftAdjointIso aX (Bicategory.Adjunction.id _))
  have := adj.isIso_counit_of_iso e
  exact not_full_push adj.fullyFaithfulROfIsIsoCounit.full

/-- `id_* = id`. -/
theorem pushAt_id : ∀ a : Bool, pushAt (𝟙 a) = 𝟙 _
  | false => rfl
  | true => rfl

/-- `(g ∘ f)_* = g_* ∘ f_*`. -/
theorem pushAt_comp : ∀ {a b c : Bool} (f : a ⟶ b) (g : b ⟶ c),
    pushAt (f ≫ g) = pushAt f ≫ pushAt g
  | false, false, false, _, _ => (Category.comp_id (𝟙 _)).symm
  | false, false, true, _, _ => (Category.id_comp _).symm
  | false, true, true, _, _ => (Category.comp_id _).symm
  | true, true, true, _, _ => (Category.comp_id (𝟙 _)).symm
  | true, false, _, f, _ => absurd (leOfHom f) (by decide)
  | _, true, false, _, g => absurd (leOfHom g) (by decide)

/-- Base change `g_Y^! f_* = f'_* g_X^!` on the Tor-independent squares. -/
theorem pushAt_shriekAt : ∀ {X' X Y' Y : Bool} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY), IndCohData.IsTorIndependent data sq →
      pushAt f ≫ shriekAt gY = shriekAt gX ≫ pushAt f'
  | false, false, false, false, _, _, _, _, _, _ => rfl
  | false, false, true, true, _, _, _, _, _, _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  | false, true, false, true, _, _, _, _, _, _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm
  | true, true, true, true, _, _, _, _, _, _ => rfl
  | false, false, false, true, _, _, _, _, sq, h => absurd h (not_isTorIndependent sq)
  | false, true, true, true, _, _, _, _, sq, _ =>
    absurd (leOfHom (sq.lift (𝟙 true) (𝟙 true) rfl)) (by decide)
  | true, false, _, _, f, _, _, _, _, _ => absurd (leOfHom f) (by decide)
  | true, _, false, _, _, f, _, _, _, _ => absurd (leOfHom f) (by decide)
  | _, true, _, false, _, _, f, _, _, _ => absurd (leOfHom f) (by decide)
  | _, _, true, false, _, _, _, f, _, _ => absurd (leOfHom f) (by decide)

/-- `f_*`, with its base change. -/
def schemePushforward : data.SchemePushforward shriekPseudofunctor where
  push := pushAt
  pushId a := eqToIso (pushAt_id a)
  pushComp f g := eqToIso (pushAt_comp f g)
  pushComp_assoc f g h := StrictPasting.eqToHom_assoc (pushAt_comp (f ≫ g) h) (pushAt_comp f g)
    _ (pushAt_comp f (g ≫ h)) (pushAt_comp g h)
  pushComp_id_left {a _} f := StrictPasting.eqToHom_leftUnitor (pushAt_comp (𝟙 _) f) (pushAt_id a) _
  pushComp_id_right {_ b} f :=
    StrictPasting.eqToHom_rightUnitor (pushAt_comp f (𝟙 _)) (pushAt_id b) _
  pushIso F := λ_ _ ≪≫ ρ_ _ ≪≫ eqToIso (congrArg pushAt F.fac).symm ≪≫
    pushComp F.openPart F.properPart ≪≫ Bicategory.whiskerLeftIso _ (ρ_ _).symm
  baseChange sq h := eqToIso (pushAt_shriekAt sq h)
  baseChange_paste_horiz sq₂ sq₁ h₂ h₁ h := StrictPasting.mapComp'_paste_horiz shriekFunctor
    (pushAt_shriekAt _ h) (pushAt_shriekAt sq₁ h₁) (pushAt_shriekAt sq₂ h₂)
  baseChange_paste_vert sq₁ sq₂ h₁ h₂ h := StrictPasting.eqToHom_paste_vert (pushAt_shriekAt _ h)
    (pushAt_comp _ _) (pushAt_comp _ _) (pushAt_shriekAt sq₂ h₂) (pushAt_shriekAt sq₁ h₁)

/-- The theory of the inclusion of the origin in the line has an IndCoh pushforward: base change is
asked on every Cartesian square but the self-intersection of the origin, where `i^! i_*` is not the
identity.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem nonempty_schemePushforward : Nonempty (data.SchemePushforward shriekPseudofunctor) :=
  ⟨schemePushforward⟩

/-- `f_*` has a left adjoint `f^*`. -/
theorem exists_adjunction : ∀ {a b : Bool} (f : a ⟶ b),
    ∃ l : qcoh b ⟶ qcoh a, Nonempty (Bicategory.Adjunction l (pushAt f))
  | false, false, _ => ⟨_, ⟨Bicategory.Adjunction.id _⟩⟩
  | false, true, _ => have := isRightAdjoint_push; ⟨_, ⟨(Adjunction.ofIsRightAdjoint push).toCat⟩⟩
  | true, true, _ => ⟨_, ⟨Bicategory.Adjunction.id _⟩⟩
  | true, false, f => absurd (leOfHom f) (by decide)

/-- The self-intersection of the origin is the only Cartesian square of this theory that is not
Tor-independent.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem isTorIndependent_iff : ∀ {X' X Y' Y : Bool} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {gY : Y' ⟶ Y} (sq : IsPullback gX f' f gY),
    IndCohData.IsTorIndependent data sq ↔ ¬ (X = false ∧ Y' = false ∧ Y = true)
  | false, false, false, true, _, _, _, _, sq =>
    iff_of_false (not_isTorIndependent sq) (not_not_intro ⟨rfl, rfl, rfl⟩)
  | false, false, false, false, _, _, _, _, sq => iff_of_true
    ⟨_, _, Bicategory.Adjunction.id _, Bicategory.Adjunction.id _,
      @isIso_mateEquiv_symm_id _ _ _ _ _ _ _ (IndCohShriek.isIso_exchange data sq)⟩
    (by simp)
  | false, false, true, true, _, _, _, _, sq => iff_of_true
    ⟨_, _, Bicategory.Adjunction.id _, Bicategory.Adjunction.id _,
      @isIso_mateEquiv_symm_id _ _ _ _ _ _ _ (IndCohShriek.isIso_exchange data sq)⟩
    (by simp)
  | true, true, true, true, _, _, _, _, sq => iff_of_true
    ⟨_, _, Bicategory.Adjunction.id _, Bicategory.Adjunction.id _,
      @isIso_mateEquiv_symm_id _ _ _ _ _ _ _ (IndCohShriek.isIso_exchange data sq)⟩
    (by simp)
  | false, true, false, true, _, _, _, _, sq => iff_of_true
    (by
      obtain ⟨l, ⟨adj⟩⟩ := exists_adjunction (homOfLE (show false ≤ true by decide))
      exact ⟨l, l, adj, adj, isIso_mateEquiv_symm_unitors adj⟩)
    (by simp)
  | false, true, true, true, _, _, _, _, sq =>
    absurd (leOfHom (sq.lift (𝟙 true) (𝟙 true) rfl)) (by decide)
  | true, false, _, _, f, _, _, _, _ => absurd (leOfHom f) (by decide)
  | true, _, false, _, _, f, _, _, _ => absurd (leOfHom f) (by decide)
  | _, true, _, false, _, _, f, _, _ => absurd (leOfHom f) (by decide)
  | _, _, true, false, _, _, _, f, _ => absurd (leOfHom f) (by decide)

/-- The base change of an isomorphism of prestacks is an identity. -/
theorem eq_of_isPullback {𝒳 𝒴 : Boolᵒᵖ ⥤ Type} {g : 𝒳 ⟶ 𝒴} [IsIso g] {S S' : Bool} {g' : S' ⟶ S}
    {a : yoneda.obj S' ⟶ 𝒳} {b : yoneda.obj S ⟶ 𝒴} (sq : IsPullback a (yoneda.map g') g b) :
    S' = S := by
  have : IsIso (yoneda.map g') := sq.isIso_snd_of_isIso
  have : IsIso g' := isIso_of_fully_faithful yoneda g'
  exact le_antisymm (leOfHom g') (leOfHom (inv g'))

/-- Isomorphisms of prestacks are flat.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem isFlat_of_isIso {𝒳 𝒴 : Boolᵒᵖ ⥤ Type} (g : 𝒳 ⟶ 𝒴) [IsIso g] :
    IndCohData.IsFlat data g := by
  intro S S' y x' g' sq T T' f k gT c
  obtain rfl := eq_of_isPullback sq
  exact (isTorIndependent_iff c).2 fun ⟨h, _, h'⟩ => absurd (h.symm.trans h') (by decide)

/-- The point of a square over the identity. -/
theorem point_eq_of_isPullback {𝒴 : Boolᵒᵖ ⥤ Type} {S : Bool} {g' : S ⟶ S} {x y : 𝒴.obj (op S)}
    (sq : IsPullback (yonedaEquiv.symm x) (yoneda.map g') (𝟙 𝒴) (yonedaEquiv.symm y)) : x = y := by
  have h := sq.w
  rw [Category.comp_id, Subsingleton.elim g' (𝟙 S), yoneda.map_id, Category.id_comp] at h
  exact yonedaEquiv.symm.injective h

/-- (1.7) for the identity of a prestack. -/
def schematicIdIso (𝒴 : Boolᵒᵖ ⥤ Type) : ∀ {S S' : Bool} (y : 𝒴.obj (op S)) (g' : S' ⟶ S)
    (x' : 𝒴.obj (op S')),
    IsPullback (yonedaEquiv.symm x') (yoneda.map g') (𝟙 𝒴) (yonedaEquiv.symm y) →
    (𝟭 (IndCohLimit shriekPseudofunctor 𝒴) ⋙ evalAt shriekPseudofunctor 𝒴 S y ≅
      evalAt shriekPseudofunctor 𝒴 S' x' ⋙ (pushAt g').toFunctor)
  | false, false, _, _, _, sq => eqToIso (by rw [point_eq_of_isPullback sq]; rfl)
  | true, true, _, _, _, sq => eqToIso (by rw [point_eq_of_isPullback sq]; rfl)
  | false, true, _, g', _, _ => absurd (leOfHom g') (by decide)
  | true, false, _, _, _, sq => absurd (eq_of_isPullback sq) (by decide)

/-- The identity of a prestack has a schematic pushforward, the identity.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
def schematicId (𝒴 : Boolᵒᵖ ⥤ Type) :
    SchematicIndCohPush schemePushforward (𝟙 𝒴) (isFlat_of_isIso _) where
  functor := 𝟭 _
  base S _ := S
  baseMap S _ := 𝟙 S
  basePoint _ y := y
  isPullback S y := by
    show IsPullback _ (yoneda.map (𝟙 S)) _ _
    rw [yoneda.map_id]
    exact IsPullback.of_id_snd
  iso := schematicIdIso 𝒴
  iso_comm {T S₁ S₂ T' S₁' S₂'} f₁ f₂ {y₁ y₂} h g₁ g₂ {x₁ x₂} sq₁ sq₂ gT k₁ k₂ c₁ c₂ hx M := by
    obtain rfl := eq_of_isPullback sq₁
    obtain rfl := eq_of_isPullback sq₂
    obtain rfl := point_eq_of_isPullback sq₁
    obtain rfl := point_eq_of_isPullback sq₂
    obtain rfl := Subsingleton.elim g₁ (𝟙 _)
    obtain rfl := Subsingleton.elim g₂ (𝟙 _)
    have := c₁.isIso_snd_of_isIso
    obtain rfl : T' = T := le_antisymm (leOfHom gT) (leOfHom (inv gT))
    obtain rfl := Subsingleton.elim gT (𝟙 _)
    obtain rfl := Subsingleton.elim k₁ f₁
    obtain rfl := Subsingleton.elim k₂ f₂
    have key {C D₁ D₂ : Cat.{1, 1}} (F₁ : D₁ ⟶ C) (F₂ : D₂ ⟶ C) {a : D₁} {b : D₂}
        (f : F₁.toFunctor.obj a ⟶ F₂.toFunctor.obj b) :
        F₁.toFunctor.map (𝟙 a) ≫ 𝟙 _ ≫ f = f ≫ F₂.toFunctor.map (𝟙 b) ≫ 𝟙 _ := by simp
    match T', S₁', S₂', k₁, k₂ with
    | false, false, false, k₁, k₂ => exact key (shriekAt k₁) (shriekAt k₂) _
    | false, false, true, k₁, k₂ => exact key (shriekAt k₁) (shriekAt k₂) _
    | false, true, false, k₁, k₂ => exact key (shriekAt k₁) (shriekAt k₂) _
    | false, true, true, k₁, k₂ => exact key (shriekAt k₁) (shriekAt k₂) _
    | true, true, true, k₁, k₂ => exact key (shriekAt k₁) (shriekAt k₂) _
    | true, false, _, f₁, _ => exact absurd (leOfHom f₁) (by decide)
    | true, _, false, _, f₂ => exact absurd (leOfHom f₂) (by decide)

/-- In this theory exactly the identities are flat: the inclusion of the origin is not.
Catalogue: ht-con-indcoh-direct-image-functor-2. -/
theorem isFlat_yoneda_iff {a b : Bool} (f : a ⟶ b) :
    IndCohData.IsFlat data (yoneda.map f) ↔ a = b := by
  constructor
  · intro h
    match a, b, f with
    | false, false, _ => rfl
    | true, true, _ => rfl
    | true, false, f => exact absurd (leOfHom f) (by decide)
    | false, true, f =>
      have : Mono f := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
      exact absurd (h (IndCohShriek.isPullback_yoneda f) (IsKernelPair.id_of_mono f))
        (not_isTorIndependent _)
  · rintro rfl
    have : IsIso f := by rw [Subsingleton.elim f (𝟙 a)]; infer_instance
    exact isFlat_of_isIso _

end

end ComplementaryLemmas.OriginOfLine
