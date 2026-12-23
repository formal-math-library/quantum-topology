import Canon.AlgebraicGeometry.EtaleCohomology.SheafExt
import Canon.Lemmas.ComplementaryLemmas.ElementaryFibration.AffineLine
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Groupoid.VertexGroup

universe w u u'

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {A : Type u'} [Category.{u} A]

section Preadditive

variable [Preadditive A]

/-- The sections of `Hom(F, G)` over `V` are (shrunk) `Hom(F|V, G|V)`; catches swapped arguments
and a carrier that is not the morphisms of the restrictions to `X_et/V`.
Catalogue: nt-con-sheaf-hom-internal-hom-of-sheaves. -/
theorem etaleSheafHom_obj_obj (F G : Sheaf X.smallEtaleTopology A) (V : X.Etale) :
    (etaleSheafHom F G).obj.obj (op V) =
      AddCommGrpCat.of (Shrink.{u} ((Over.forget V).op ⋙ F.obj ⟶ (Over.forget V).op ⋙ G.obj)) :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The compatible families of sections of `Hom(F, G)` are the morphisms `F → G`; catches
restriction maps other than restriction of morphisms (a sign, zero).
Catalogue: nt-con-sheaf-hom-internal-hom-of-sheaves. -/
theorem etaleSheafHom_sections (F G : Sheaf X.smallEtaleTopology A) :
    Nonempty (((etaleSheafHom F G).obj ⋙ CategoryTheory.forget AddCommGrpCat.{u}).sections ≃
      (F.obj ⟶ G.obj)) := by
  refine ⟨Equiv.trans (β := (presheafHom F.obj G.obj).sections) ?_
    (presheafHomSectionsEquiv F.obj G.obj)⟩
  exact
    { toFun s := ⟨fun V => (equivShrink (etaleHomRestrict F G V.unop)).symm (s.1 V),
        fun {V W} f => (equivShrink (etaleHomRestrict F G W.unop)).eq_symm_apply.2 (s.2 f)⟩
      invFun s := ⟨fun V => equivShrink (etaleHomRestrict F G V.unop) (s.1 V),
        fun {V W} f => congrArg (equivShrink (etaleHomRestrict F G W.unop))
          ((congrArg ((presheafHom F.obj G.obj).map f).hom
            ((equivShrink (etaleHomRestrict F G V.unop)).symm_apply_apply (s.1 V))).trans
              (s.2 f))⟩
      left_inv s := Subtype.ext (funext fun V =>
        (equivShrink (etaleHomRestrict F G V.unop)).apply_symm_apply (s.1 V))
      right_inv s := Subtype.ext (funext fun V =>
        (equivShrink (etaleHomRestrict F G V.unop)).symm_apply_apply (s.1 V)) }

set_option backward.isDefEq.respectTransparency.types false in
/-- A morphism `φ : F → G` gives the compatible family `V ↦ φ|V` of sections of `Hom(F, G)`;
catches restriction maps other than restriction of morphisms (a sign flip, zero).
Catalogue: nt-con-sheaf-hom-internal-hom-of-sheaves. -/
theorem etaleSheafHom_restrict_mem_sections (F G : Sheaf X.smallEtaleTopology A)
    (φ : F.obj ⟶ G.obj) :
    (fun V : X.Etaleᵒᵖ => equivShrink (etaleHomRestrict F G V.unop)
        (Functor.whiskerLeft (Over.forget V.unop).op φ)) ∈
      ((etaleSheafHom F G).obj ⋙ CategoryTheory.forget AddCommGrpCat.{u}).sections :=
  fun {V W} f => congrArg (equivShrink (etaleHomRestrict F G W.unop))
    ((congrArg ((presheafHom F.obj G.obj).map f).hom
      ((equivShrink (etaleHomRestrict F G V.unop)).symm_apply_apply
        (Functor.whiskerLeft (Over.forget V.unop).op φ))).trans rfl)

/-- Degenerate case: `Hom(F, 0) = 0`; catches a carrier that does not depend on `G`.
Catalogue: nt-con-sheaf-hom-internal-hom-of-sheaves. -/
theorem etaleSheafHom_isZero_right (F G : Sheaf X.smallEtaleTopology A) (hG : IsZero G) :
    IsZero (etaleSheafHom F G) :=
  (etaleSheafHomFunctor F).map_isZero hG

set_option backward.isDefEq.respectTransparency.types false in
/-- `Hom(F₀, g)` is postcomposition with `g|V`; catches a functor sending `g` to `0` (or `-g`).
Catalogue: nt-con-local-ext-sheaves. -/
theorem etaleSheafHomFunctor_map_app (F₀ : Sheaf X.smallEtaleTopology A)
    {G G' : Sheaf X.smallEtaleTopology A} (g : G ⟶ G') (V : X.Etale)
    (φ : etaleHomRestrict F₀ G V) :
    ((etaleSheafHomFunctor F₀).map g).hom.app (op V) (equivShrink _ φ) =
      equivShrink (etaleHomRestrict F₀ G' V) (φ ≫ Functor.whiskerLeft (Over.forget V).op g.hom) :=
  congrArg (equivShrink (etaleHomRestrict F₀ G' V))
    (congrArg (· ≫ Functor.whiskerLeft (Over.forget V).op g.hom)
      ((equivShrink (etaleHomRestrict F₀ G V)).symm_apply_apply φ))

end Preadditive

/-- `Ext⁰_X(F₀, F) = Hom_X(F₀, F)`; catches a degree shift.
Catalogue: nt-con-ext-groups-sheaf-ext. -/
theorem etaleExt_zero [HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (F₀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Nonempty (Abelian.Ext.{w} F₀ F 0 ≃ (F₀ ⟶ F)) :=
  ⟨Abelian.Ext.homEquiv₀⟩

section LocalExt

variable [Abelian A] [HasSheafify X.smallEtaleTopology A]
  [HasInjectiveResolutions (Sheaf X.smallEtaleTopology A)]

/-- `Ext⁰(F₀, I) ≅ Hom(F₀, I)` for an injective sheaf `I` (degree `0` is the sheaf Hom); catches a
shifted degree. Catalogue: nt-con-local-ext-sheaves. -/
theorem etaleLocalExt_zero_injective (F₀ I : Sheaf X.smallEtaleTopology A) [Injective I] :
    Nonempty ((etaleLocalExt F₀ 0).obj I ≅ etaleSheafHom F₀ I) :=
  ⟨(asIso ((etaleSheafHomFunctor F₀).toRightDerivedZero.app I)).symm⟩

/-- `Ext^{r+1}(F₀, I) = 0` for an injective sheaf `I`; catches a functor that ignores `r` or is not
derived. Catalogue: nt-con-local-ext-sheaves. -/
theorem etaleLocalExt_injective_succ (F₀ I : Sheaf X.smallEtaleTopology A) [Injective I]
    (r : ℕ) : IsZero ((etaleLocalExt F₀ (r + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ _ _ _

end LocalExt

/-- Degenerate case: `O_{X_et}(U)` is the zero ring for an empty étale `U → X`; catches the
constant presheaf `U ↦ Γ(X, 𝒪_X)`. Catalogue: nt-def-structure-sheaf-of-the-small-tale-site. -/
theorem etaleStructurePresheaf_subsingleton (U : X.Etale) [IsEmpty U.left] :
    Subsingleton (X.etaleStructurePresheaf.obj (op U)) :=
  inferInstanceAs (Subsingleton Γ(U.left, ⊤))

/-- For `X = Spec R` and the étale `U = Spec R_r → Spec R` (a localisation), `O_{X_et}(U) ≅ R_r`;
catches the constant presheaf `U ↦ Γ(X, 𝒪_X) = R`.
Catalogue: nt-def-structure-sheaf-of-the-small-tale-site. -/
theorem etaleStructurePresheaf_away (R : CommRingCat.{u}) (r : R) :
    Nonempty ((Spec R).etaleStructurePresheaf.obj
        (op (Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))) ≅
      CommRingCat.of (Localization.Away r)) :=
  ⟨Scheme.ΓSpecIso _⟩

/-- `M_et(X) = Hom(𝒪_X, M)`; catches the dual `Hom(M, 𝒪_X)` and `M_et` not depending on `M`.
Catalogue: nt-con-pullback-of-a-coherent-sheaf-to-the-tale-site. -/
theorem Modules.etalePresheaf_global (M : X.Modules) :
    Nonempty (M.etalePresheaf.obj (op (Etale.mk (𝟙 X))) ≃
      ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)) :=
  ⟨(Pseudofunctor.presheafHomObjHomEquiv
    (F := Modules.pseudofunctor.comp Bicategory.Adj.forget₁)).symm⟩

/-- `M_et(X) = Γ(X, M)`, the global sections of `M` (the source's `U ↦ Γ(U, φ^*M)` at `U = X`);
catches the dual `Hom(M, 𝒪_X)` and the endomorphisms `Hom(M, M)`.
Catalogue: nt-con-pullback-of-a-coherent-sheaf-to-the-tale-site. -/
theorem Modules.etalePresheaf_global_sections (M : X.Modules) :
    Nonempty (M.etalePresheaf.obj (op (Etale.mk (𝟙 X))) ≃ SheafOfModules.sections M) :=
  ⟨(Pseudofunctor.presheafHomObjHomEquiv
    (F := Modules.pseudofunctor.comp Bicategory.Adj.forget₁)).symm.trans
      (SheafOfModules.unitHomEquiv M)⟩

/-- The presheaf of sets underlying `M_et` is Mathlib's `presheafHom 𝒪_X M` (pulled back to
`X_et`); catches restriction maps other than the pullback of morphisms, and `Hom(M, 𝒪_X)`.
Catalogue: nt-con-pullback-of-a-coherent-sheaf-to-the-tale-site. -/
theorem Modules.etalePresheaf_comp_forget (M : X.Modules) :
    M.etalePresheaf ⋙ CategoryTheory.forget AddCommGrpCat =
      (Etale.forget X).op ⋙ (Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) M :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The source's example `(𝒪_X)_et = O_{X_et}`, as abelian groups at every étale `φ : U → X`:
`Hom(φ^*𝒪_X, φ^*𝒪_X) ≅ Hom(𝒪_U, 𝒪_U) ≅ Γ(U, 𝒪_U)` (`φ^*𝒪_X ≅ 𝒪_U` by Mathlib's
`pullbackObjUnitToUnit`, `Opens.map φ` being final); catches `M_et` not depending on `M`.
Catalogue: nt-con-pullback-of-a-coherent-sheaf-to-the-tale-site. -/
theorem Modules.etalePresheaf_unit (U : X.Etale) :
    Nonempty ((Modules.etalePresheaf (SheafOfModules.unit X.ringCatSheaf)).obj (op U) ≅
      AddCommGrpCat.of (X.etaleStructurePresheaf.obj (op U))) := by
  have : (SheafOfModules.pushforward U.hom.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Modules.pushforward U.hom).IsRightAdjoint
  have : (TopologicalSpace.Opens.map U.hom.base).Final :=
    Functor.final_of_exists_of_isFiltered _ (fun _ => ⟨⊤, ⟨homOfLE le_top⟩⟩)
      (fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)
  let e := @asIso _ _ _ _ _
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal U.hom.toRingCatSheafHom)
  let e₁ : ((Modules.pullback U.hom).obj (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (Modules.pullback U.hom).obj (SheafOfModules.unit X.ringCatSheaf : X.Modules)) ≃+
      ((SheafOfModules.unit U.left.ringCatSheaf : U.left.Modules) ⟶
        SheafOfModules.unit U.left.ringCatSheaf) :=
    { e.homCongr e with
      map_add' a b := (congrArg (e.inv ≫ ·) (Preadditive.add_comp _ _ _ a b e.hom)).trans
        (Preadditive.comp_add _ _ _ _ _ _) }
  let e₂ : ((SheafOfModules.unit U.left.ringCatSheaf : U.left.Modules) ⟶
      SheafOfModules.unit U.left.ringCatSheaf) ≃+ Γ(U.left, ⊤) :=
    AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun φ : (SheafOfModules.unit U.left.ringCatSheaf : U.left.Modules) ⟶
        SheafOfModules.unit U.left.ringCatSheaf => (φ.val.app (op ⊤) (1 : Γ(U.left, ⊤)) :
          Γ(U.left, ⊤))) fun _ _ => rfl)
      (by
        refine ((show Function.Bijective
            fun s : (SheafOfModules.unit U.left.ringCatSheaf).sections =>
              (s.val (op ⊤) : Γ(U.left, ⊤)) from ⟨fun s t h => ?_, fun x => ?_⟩).comp
          (SheafOfModules.unitHomEquiv _).bijective)
        · exact Subtype.ext (funext fun V =>
            ((s.property (homOfLE le_top).op).symm.trans ((congrArg _ h).trans
              (t.property (homOfLE le_top).op))))
        · refine ⟨⟨fun V => ((SheafOfModules.unit U.left.ringCatSheaf).val.presheaf ⋙
              CategoryTheory.forget _).map (homOfLE le_top).op x, fun {V W} g => ?_⟩, ?_⟩
          · rw [← Functor.map_comp_apply]
            rfl
          · change ((SheafOfModules.unit U.left.ringCatSheaf).val.presheaf ⋙
              CategoryTheory.forget _).map (homOfLE le_top).op x = x
            rw [show (homOfLE le_top : (⊤ : U.left.Opens) ⟶ ⊤) = 𝟙 _ from
              Subsingleton.elim _ _]
            rw [op_id, CategoryTheory.Functor.map_id]
            rfl)
  exact ⟨AddEquiv.toAddCommGrpIso (e₁.trans e₂)⟩

/-- Degenerate case: `0_et(U) = 0` for every étale `φ : U → X` (`φ^*0 = 0`); catches `M_et` not
depending on `M` (e.g. `U ↦ Γ(U, 𝒪_U)`).
Catalogue: nt-con-pullback-of-a-coherent-sheaf-to-the-tale-site. -/
theorem Modules.etalePresheaf_subsingleton (M : X.Modules) (hM : IsZero M) (U : X.Etale) :
    Subsingleton (M.etalePresheaf.obj (op U)) := by
  have : IsZero ((Modules.pullback U.hom).obj M) := (Modules.pullback U.hom).map_isZero hM
  exact ⟨fun _ _ => this.eq_of_tgt _ _⟩

section BaseChange

variable {S T X' : Scheme.{u}} {π : X ⟶ S} {f : T ⟶ S} {π' : X' ⟶ T} {f' : X' ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison `(U ×_S X) ×_X X' ≅ (U ×_S T) ×_T X'` commutes with the projections to `U`;
catches an arbitrary isomorphism of the two base-change functors.
Catalogue: nt-con-base-change-morphism. -/
theorem etaleBaseChangeIso_hom_fst (w : f' ≫ π = π' ≫ f) (U : S.Etale) :
    ((etaleBaseChangeIso w).hom.app U).left ≫ pullback.fst (pullback.snd U.hom f) π' ≫
      pullback.fst U.hom f = pullback.fst (pullback.snd U.hom π) f' ≫ pullback.fst U.hom π := by
  have e : ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
        f' π).inv.app U ≫
      (MorphismProperty.Over.pullbackCongr (P := @AlgebraicGeometry.Etale) (Q := ⊤) w).hom.app U ≫
      (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
        π' f).hom.app U).left ≫ pullback.fst (pullback.snd U.hom f) π' ≫ pullback.fst U.hom f =
      pullback.fst (pullback.snd U.hom π) f' ≫ pullback.fst U.hom π := by
    simp only [Functor.comp_obj, Functor.id_obj, MorphismProperty.Comma.comp_hom,
      Comma.comp_left, MorphismProperty.Over.pullbackComp_inv_app_left, pullback.map_id,
      Category.comp_id, MorphismProperty.Over.pullbackComp_hom_app_left, Category.id_comp,
      Functor.const_obj_obj, Category.assoc]
    erw [pullbackLeftPullbackSndIso_inv_fst,
      MorphismProperty.Over.pullbackCongr_hom_app_left_fst, pullbackLeftPullbackSndIso_hom_fst]
  exact e

/-- The presheaf base change map is the mate, under `lan ⊣ precomposition`, of the unit
`P → f'_* f'' P` followed by `etaleBaseChangeIso`; catches an arbitrary map.
Catalogue: nt-con-base-change-morphism. -/
theorem etalePresheafBaseChange_mate (w : f' ≫ π = π' ≫ f)
    [∀ P : S.Etaleᵒᵖ ⥤ A, f.etaleBaseChange.op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ A, f'.etaleBaseChange.op.HasLeftKanExtension P] (P : X.Etaleᵒᵖ ⥤ A) :
    (f.etaleBaseChange.op.lanAdjunction A).homEquiv ((π.etaleDirectImage A).obj P)
        ((π'.etaleDirectImage A).obj ((f'.etaleInverseImagePresheaf A).obj P))
        (etalePresheafBaseChange w P) =
      Functor.whiskerLeft π.etaleBaseChange.op (f'.etaleBaseChange.op.lanUnit.app P) ≫
        Functor.whiskerRight (NatTrans.op (etaleBaseChangeIso w).inv)
          (f'.etaleBaseChange.op.lan.obj P) :=
  Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- The presheaf base change map `f'(π_* P) → π'_*(f'' P)` is natural in the presheaf `P`;
catches an arbitrary (unspecified) family of maps. Catalogue: nt-con-base-change-morphism. -/
theorem etalePresheafBaseChange_naturality (w : f' ≫ π = π' ≫ f)
    [∀ P : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, f.etaleBaseChange.op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, f'.etaleBaseChange.op.HasLeftKanExtension P]
    {P Q : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} (g : P ⟶ Q) :
    (f.etaleInverseImagePresheaf AddCommGrpCat.{u}).map
        (((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj π.etaleBaseChange.op).map g) ≫
      etalePresheafBaseChange w Q =
    etalePresheafBaseChange w P ≫
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj π'.etaleBaseChange.op).map
        ((f'.etaleInverseImagePresheaf AddCommGrpCat.{u}).map g) := by
  have h : ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj π.etaleBaseChange.op).map g ≫
      (Functor.whiskerLeft π.etaleBaseChange.op (f'.etaleBaseChange.op.lanUnit.app Q) ≫
        Functor.whiskerRight (NatTrans.op (etaleBaseChangeIso w).inv)
          (f'.etaleBaseChange.op.lan.obj Q)) =
      (Functor.whiskerLeft π.etaleBaseChange.op (f'.etaleBaseChange.op.lanUnit.app P) ≫
        Functor.whiskerRight (NatTrans.op (etaleBaseChangeIso w).inv)
          (f'.etaleBaseChange.op.lan.obj P)) ≫
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj f.etaleBaseChange.op).map
        (((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj π'.etaleBaseChange.op).map
          (f'.etaleBaseChange.op.lan.map g)) := by
    ext V
    have h := NatTrans.congr_app (f'.etaleBaseChange.op.lanUnit.naturality g)
      (π.etaleBaseChange.op.obj V)
    simp only [Functor.id_map, NatTrans.comp_app] at h
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.whiskeringLeft_obj_map, Category.assoc]
    rw [reassoc_of% h]
    simp only [Functor.comp_obj, Functor.op_obj, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, NatTrans.op_app,
      AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply, Functor.id_obj,
      NatTrans.naturality]
  exact (((f.etaleBaseChange.op.lanAdjunction
    AddCommGrpCat.{u}).homEquiv_naturality_left_symm _ _).symm.trans (congrArg _ h)).trans
    ((f.etaleBaseChange.op.lanAdjunction AddCommGrpCat.{u}).homEquiv_naturality_right_symm _ _)

end BaseChange

/-- Paths `x̄ ⟶ ȳ` are the isomorphisms `F_x̄ ≅ F_ȳ` of fibre functors; catches paths that are
natural transformations rather than isomorphisms. Catalogue: nt-def-fundamental-groupoid. -/
theorem etaleFundamentalGroupoid_homEquiv (x y : X.GeometricPoint) :
    Nonempty (@Quiver.Hom X.EtaleFundamentalGroupoid _ x y ≃
      (FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y)) :=
  ⟨{ toFun p := p.hom.iso
     invFun e := InducedCategory.homMk (Core.isoMk e).hom
     left_inv _ := rfl
     right_inv _ := rfl }⟩

/-- The vertex group of the fundamental groupoid at `x̄` is `π₁(X, x̄)` (via `p ↦ p⁻¹`, as `p ≫ q`
is `p` first and `σ * τ` is `τ` first); catches paths that are not isomorphisms of fibre functors
at the same basepoint. Catalogue: nt-def-fundamental-groupoid. -/
theorem etaleFundamentalGroupoid_vertexGroup (x : X.GeometricPoint) :
    Nonempty (@Quiver.Hom X.EtaleFundamentalGroupoid _ x x ≃* EtaleFundamentalGroup X x) :=
  ⟨{ toFun p := p.hom.iso.symm
     invFun σ := InducedCategory.homMk (Core.isoMk
       (Iso.symm (σ : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor x))).hom
     left_inv _ := rfl
     right_inv _ := rfl
     map_mul' _ _ := Iso.ext rfl }⟩

/-- Degenerate case: the empty scheme has no geometric points, so its groupoid is empty.
Catalogue: nt-def-fundamental-groupoid. -/
theorem etaleFundamentalGroupoid_isEmpty [IsEmpty X] : IsEmpty X.EtaleFundamentalGroupoid :=
  ⟨fun (x : X.GeometricPoint) => by
    obtain ⟨p⟩ : Nonempty (Spec (.of x.field)) := inferInstance
    exact isEmptyElim (α := X) (x.hom.base p)⟩

/-- An elementary fibration is surjective (every fibre of `g` is nonempty and `j(U)` is dense in
every fibre of `h`); catches the definition without either condition.
Catalogue: nt-def-elementary-fibration. -/
theorem Hom.IsElementaryFibration.surjective {U S : Scheme.{u}} {f : U ⟶ S}
    (hf : f.IsElementaryFibration) : Function.Surjective f.base := by
  obtain ⟨Y, Z, j, i, h, rfl, -, -, hd, -, -, -, -, -, -, hg⟩ := hf
  intro s
  obtain ⟨z, hz⟩ := hg s
  have hmem : i.base z ∈ h.base ⁻¹' {s} := by simpa using hz
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := closure_nonempty_iff.mp ⟨_, hd s hmem⟩
  exact ⟨u, by simpa using hu⟩

/-- In an elementary fibration `Z` is a closed subscheme of `Y` (`i` injective with closed image),
`i(Z)` is the complement of `j(U)` and `g = h ∘ i` is finite étale; catches `i` an arbitrary morphism `Z → Y`
(two points of `Z` over one point of `Y`). Catalogue: nt-def-elementary-fibration. -/
theorem Hom.IsElementaryFibration.exists_isClosed_injective {U S : Scheme.{u}} {f : U ⟶ S}
    (hf : f.IsElementaryFibration) :
    ∃ (Y Z : Scheme.{u}) (j : U ⟶ Y) (i : Z ⟶ Y) (h : Y ⟶ S), f = j ≫ h ∧
      Function.Injective i.base ∧ IsClosed (Set.range i.base) ∧
      Set.range i.base = (Set.range j.base)ᶜ ∧ IsFinite (i ≫ h) ∧ Etale (i ≫ h) := by
  obtain ⟨Y, Z, j, i, h, hf, -, hi, -, hU, -, -, -, hfin, het, -⟩ := hf
  exact ⟨Y, Z, j, i, h, hf, i.isClosedEmbedding.injective, i.isClosedEmbedding.isClosed_range,
    hU.symm.compl_eq.symm, hfin, het⟩

/-- Non-instance: a map from the empty scheme to a nonempty scheme is not an elementary
fibration; catches a definition without the nonempty-fibre or density condition.
Catalogue: nt-def-elementary-fibration. -/
theorem not_isElementaryFibration_of_isEmpty {U S : Scheme.{u}} [IsEmpty U] [Nonempty S]
    (f : U ⟶ S) : ¬ f.IsElementaryFibration := fun hf =>
  isEmptyElim (hf.surjective (Classical.arbitrary S)).choose

end AlgebraicGeometry.Scheme

namespace ComplementaryLemmas.ElementaryFibration

open AlgebraicGeometry

/-- **Example:** the affine line over a scheme `S` is an elementary fibration. Its complement in the
projective line is the section at infinity. -/
theorem isElementaryFibration_affineLine (S : Scheme.{u}) :
    (𝔸(PUnit.{u + 1}; S) ↘ S).IsElementaryFibration := by
  have h : lineOver.infinity S ≫ lineOver.hom S = 𝟙 S := lineOver.infinity_hom S
  exact ⟨lineOver S, S, lineOver.affine S, lineOver.infinity S, lineOver.hom S,
    (lineOver.affine_hom S).symm, inferInstance, inferInstance, lineOver.preimage_subset_closure S,
    lineOver.isCompl_range S, inferInstance, inferInstance, lineOver.exists_isClosedImmersion S,
    h ▸ inferInstance, h ▸ inferInstance, h ▸ fun s => ⟨s, rfl⟩⟩

/-- **Complete curves are no elementary fibrations**, such as the projective line: at least one
point is missing from each fibre. -/
theorem not_isElementaryFibration_of_universallyClosed {U S : Scheme.{u}} (f : U ⟶ S)
    [UniversallyClosed f] [Nonempty S] : ¬ f.IsElementaryFibration := by
  rintro ⟨Y, Z, j, i, h, rfl, _, _, hd, hij, _, _, ⟨n, ι, _, rfl⟩, -, -, hs⟩
  have : Surjective (i ≫ ι ≫ pullback.fst _ _) := ⟨hs⟩
  have := isEmpty_of_universallyClosed j i (ι ≫ pullback.fst _ _) hd hij.disjoint
  exact not_isEmpty_of_nonempty S this

end ComplementaryLemmas.ElementaryFibration
