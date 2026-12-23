import Canon.ClassicalLanglands.CohomologyBaseChange
import Canon.ClassicalLanglands.CoherentCohomology.Sanity
import Canon.ClassicalLanglands.DerivedExtendScalars.Sanity
import Canon.Lemmas.ClassicalLanglands.Coherent.PerfectCech
import Canon.Lemmas.ClassicalLanglands.RightDerivedExact
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the base change map

The base change map sends `s ⊗ a` to `a` times the pullback of a global section `s`, and is natural
in the module. For a cartesian square and a flat quasi-coherent module it is an isomorphism, and so
it is for the identity square; in particular it is not zero. For a square that is not Tor
independent it can fail to be an isomorphism.
-/

namespace AlgebraicGeometry.Scheme.Modules

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits

variable {A A' : CommRingCat.{u}} {φ : A ⟶ A'} {X X' : Scheme.{u}} (f : X ⟶ Spec A)
  (f' : X' ⟶ Spec A') (g : X' ⟶ X)
  [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₃} X'.Modules] [HasDerivedCategory.{w₄} (ModuleCat.{u} A')]

/-- Restricted to global sections in degree zero, `RΓ(X, F) ⟶ RΓ(X', g^* F)` pulls a section
back along `g`. -/
theorem toRightDerivedPlusSingle_comp_pullbackSectionsHom (h : g ≫ f = f' ≫ Spec.map φ)
    (F : X.Modules) :
    DerivedCategory.Plus.ι.map ((sectionsFunctor f).toRightDerivedPlusSingle.app F) ≫
        pullbackSectionsHom f f' g h F =
      DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor _ 0).map
          ((sectionsFunctor f).map ((pullbackPushforwardAdjunction g).unit.app F) ≫
            (sectionsPushforwardIso f f' g h).hom.app ((pullback g).obj F)) ≫
          (ModuleCat.restrictScalars.{u} φ.hom).toRightDerivedPlusSingle.app _) ≫
        (ModuleCat.restrictScalars.{u} φ.hom).rightDerivedPlusIsoMapDerivedCategory.hom.app _ ≫
        (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.map
          (DerivedCategory.Plus.ι.map
            ((sectionsFunctor f').toRightDerivedPlusSingle.app ((pullback g).obj F))) := by
  let S := sectionsFunctor f
  let S' := sectionsFunctor f'
  let R := ModuleCat.restrictScalars.{u} φ.hom
  let N := (pullback g).obj F
  let e := sectionsPushforwardIso f f' g h
  have := isIso_derivedSections_comp f g e
  let η := (pullbackPushforwardAdjunction g).unit.app F
  let s := DerivedCategory.Plus.singleFunctor X'.Modules 0
  have h1 : (DerivedCategory.Plus.singleFunctor _ 0).map (S.map η) ≫
      S.toRightDerivedPlusSingle.app ((pushforward g).obj N) =
      S.toRightDerivedPlusSingle.app F ≫
        (derivedSections f).map ((DerivedCategory.Plus.singleFunctor _ 0).map η) :=
    S.toRightDerivedPlusSingle.naturality η
  have h2 : S.toRightDerivedPlusSingle.app ((pushforward g).obj N) ≫
      (derivedSections f).map ((pushforward g).toRightDerivedPlusSingle.app N) ≫
        (inv (Functor.rightDerivedPlusCompHom e)).app (s.obj N) =
      (DerivedCategory.Plus.singleFunctor _ 0).map (e.hom.app N) ≫
        (S' ⋙ R).toRightDerivedPlusSingle.app N := by
    have ha := Functor.toRightDerivedPlusSingle_comp e N
    have : IsIso ((Functor.rightDerivedPlusCompHom e).app (s.obj N)) :=
      NatIso.isIso_app_of_isIso _ _
    rw [NatIso.isIso_inv_app]
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [IsIso.comp_inv_eq]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((DerivedCategory.Plus.singleFunctor _ 0).map (e.hom.app N) ≫ ·)
      ha).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans (Category.id_comp _).symm (congrArg (· ≫ _) ?_)
    rw [← Functor.map_comp, e.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rfl
  have h3 : (S' ⋙ R).toRightDerivedPlusSingle.app N ≫
      (Functor.rightDerivedPlusCompHom (Iso.refl (S' ⋙ R))).app (s.obj N) =
      R.toRightDerivedPlusSingle.app (S'.obj N) ≫
        R.rightDerivedFunctorPlus.map (S'.toRightDerivedPlusSingle.app N) := by
    refine (Functor.toRightDerivedPlusSingle_comp (Iso.refl (S' ⋙ R)) N).trans ?_
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have key : S.toRightDerivedPlusSingle.app F ≫
      (derivedSections f).map ((DerivedCategory.Plus.singleFunctor _ 0).map η ≫
        (pushforward g).toRightDerivedPlusSingle.app N) ≫
        (inv (Functor.rightDerivedPlusCompHom e)).app (s.obj N) ≫
        (Functor.rightDerivedPlusCompHom (Iso.refl (S' ⋙ R))).app (s.obj N) =
      ((DerivedCategory.Plus.singleFunctor _ 0).map (S.map η ≫ e.hom.app N) ≫
        R.toRightDerivedPlusSingle.app (S'.obj N)) ≫
        R.rightDerivedFunctorPlus.map (S'.toRightDerivedPlusSingle.app N) := by
    rw [Functor.map_comp (derivedSections f)]
    simp only [Category.assoc]
    refine Eq.trans (congrArg (S.toRightDerivedPlusSingle.app F ≫ ·) (Category.assoc _ _ _)) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h3)))))).trans ?_
    rw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm
  have hn := (R.rightDerivedPlusIsoMapDerivedCategory).hom.naturality
    (S'.toRightDerivedPlusSingle.app N)
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [← Functor.map_comp, key, Functor.map_comp, Category.assoc]
  exact congrArg _ hn

/-- The map `A ⟶ RΓ(X, F)` that sends `1` to a global section `s`. -/
noncomputable def sectionHom (F : X.Modules) (s : Γ(F, ⊤)) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
      derivedSectionsObj f F :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton A ((sectionsFunctor f).obj F) s)) ≫
    DerivedCategory.Plus.ι.map ((sectionsFunctor f).toRightDerivedPlusSingle.app F)

variable (φ) in
/-- The map `A ⊗^L_A A' ⟶ A'` that sends `1 ⊗ a` to `a`. -/
noncomputable def extendSelfHom :
    (ModuleCat.derivedExtendScalars φ).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A') 0).obj (ModuleCat.of A' A') :=
  let R := ModuleCat.restrictScalars.{u} φ.hom
  let u : ModuleCat.of A A ⟶ R.obj (ModuleCat.of A' A') :=
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A (R.obj (ModuleCat.of A' A')) (1 : A')) :)
  ((ModuleCat.derivedExtendScalarsAdj φ).homEquiv _ _).symm
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map u ≫
      (R.mapDerivedCategorySingleFunctor 0).inv.app (ModuleCat.of A' A'))

/-- The base change map sends `s ⊗ a` to `a` times the pullback of a global section `s`. -/
theorem map_sectionHom_comp_derivedBaseChangeMap (h : g ≫ f = f' ≫ Spec.map φ) (F : X.Modules)
    (s : Γ(F, ⊤)) :
    (ModuleCat.derivedExtendScalars φ).map (sectionHom f F s) ≫ derivedBaseChangeMap f f' g h F =
      extendSelfHom φ ≫ sectionHom f' ((pullback g).obj F)
        (((pullbackPushforwardAdjunction g).unit.app F).app ⊤ s) := by
  let R := ModuleCat.restrictScalars.{u} φ.hom
  let adj := ModuleCat.derivedExtendScalarsAdj φ
  let N := (pullback g).obj F
  let t : (sectionsFunctor f').obj N :=
    (show Γ(N, ⊤) from ((pullbackPushforwardAdjunction g).unit.app F).app ⊤ s)
  let S₀ := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let a : ModuleCat.of A A ⟶ (sectionsFunctor f).obj F :=
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A ((sectionsFunctor f).obj F) s) :)
  let b : ModuleCat.of A' A' ⟶ (sectionsFunctor f').obj N :=
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A' ((sectionsFunctor f').obj N) t) :)
  let c : ModuleCat.of A A ⟶ R.obj (ModuleCat.of A' A') :=
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A (R.obj (ModuleCat.of A' A')) (1 : A')) :)
  let d := (sectionsFunctor f).map ((pullbackPushforwardAdjunction g).unit.app F) ≫
    (sectionsPushforwardIso f f' g h).hom.app N
  let r : R.mapDerivedCategory.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A') 0).obj
      ((sectionsFunctor f').obj N)) ⟶ R.mapDerivedCategory.obj (derivedSectionsObj f' N) :=
    R.mapDerivedCategory.map (DerivedCategory.Plus.ι.map
      ((sectionsFunctor f').toRightDerivedPlusSingle.app N))
  let σ := R.mapDerivedCategorySingleFunctor 0
  have key : a ≫ d = c ≫ R.map b := by
    ext
    have hd : d.hom s = t := sectionsPushforwardIso_hom_app_apply g f f' h N t
    let x : (sectionsFunctor f).obj F := s
    let y : R.obj (ModuleCat.of A' A') := (1 : A')
    show d.hom ((1 : A) • x) = b.hom ((1 : A) • y)
    rw [one_smul, one_smul]
    exact hd.trans (one_smul A' t).symm
  have h1 := toRightDerivedPlusSingle_comp_pullbackSectionsHom f f' g h F
  have h2 := R.toRightDerivedPlusSingle_rightDerivedPlusIsoMapDerivedCategory
    ((sectionsFunctor f').obj N)
  have h3 : S₀.map (R.map b) ≫ σ.inv.app _ = σ.inv.app _ ≫ R.mapDerivedCategory.map
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A') 0).map b) := σ.inv.naturality b
  have h4 : DerivedCategory.Plus.ι.map ((sectionsFunctor f).toRightDerivedPlusSingle.app F) ≫
      pullbackSectionsHom f f' g h F = S₀.map d ≫ σ.inv.app _ ≫ r := by
    rw [h1, Functor.map_comp]
    refine (Category.assoc _ _ _).trans (congrArg (S₀.map d ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) h2)
  have h5 : S₀.map a ≫ S₀.map d ≫ σ.inv.app _ ≫ r =
      S₀.map c ≫ σ.inv.app _ ≫ R.mapDerivedCategory.map
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A') 0).map b) ≫ r := by
    rw [← Functor.map_comp_assoc, key, Functor.map_comp_assoc, reassoc_of% h3]
  apply (adj.homEquiv _ _).injective
  refine (adj.homEquiv_naturality_left _ _).trans ?_
  refine Eq.trans ?_ (adj.homEquiv_naturality_right _ _).symm
  rw [derivedBaseChangeMap, extendSelfHom, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine (Category.assoc _ _ _).trans ((congrArg (S₀.map a ≫ ·) h4).trans (h5.trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun x ↦ S₀.map c ≫ σ.inv.app _ ≫ x) (R.mapDerivedCategory.map_comp _ _).symm

/-- The map `RΓ(X, F) ⟶ RΓ(X, G)` of a map of modules. -/
noncomputable def derivedSectionsMap {F G : X.Modules} (u : F ⟶ G) :
    derivedSectionsObj f F ⟶ derivedSectionsObj f G :=
  DerivedCategory.Plus.ι.map
    ((derivedSections f).map ((DerivedCategory.Plus.singleFunctor X.Modules 0).map u))

/-- The map `RΓ(X, F) ⟶ RΓ(X', g^* F)` is natural in `F`. -/
theorem derivedSectionsMap_comp_pullbackSectionsHom (h : g ≫ f = f' ≫ Spec.map φ)
    {F G : X.Modules} (u : F ⟶ G) :
    derivedSectionsMap f u ≫ pullbackSectionsHom f f' g h G =
      pullbackSectionsHom f f' g h F ≫ (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.map
        (derivedSectionsMap f' ((pullback g).map u)) := by
  have := isIso_derivedSections_comp f g (sectionsPushforwardIso f f' g h)
  let s := DerivedCategory.Plus.singleFunctor X.Modules 0
  let s' := DerivedCategory.Plus.singleFunctor X'.Modules 0
  let D := derivedSections f
  let v := (pullback g).map u
  let η := (pullbackPushforwardAdjunction g).unit
  have h1 : D.map (s.map u) ≫
      D.map (s.map (η.app G) ≫ (pushforward g).toRightDerivedPlusSingle.app _) =
      D.map (s.map (η.app F) ≫ (pushforward g).toRightDerivedPlusSingle.app _) ≫
        D.map ((pushforward g).rightDerivedFunctorPlus.map (s'.map v)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    have hu : s.map u ≫ s.map (η.app G) = s.map (η.app F) ≫ s.map ((pushforward g).map v) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg s.map (η.naturality u)
    refine congrArg D.map ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))))
    exact congrArg (_ ≫ ·) ((pushforward g).toRightDerivedPlusSingle.naturality v)
  have h2 := (inv (Functor.rightDerivedPlusCompHom
    (sectionsPushforwardIso f f' g h))).naturality (s'.map v)
  have h3 := (Functor.rightDerivedPlusCompHom
    (Iso.refl (sectionsFunctor f' ⋙ ModuleCat.restrictScalars.{u} φ.hom))).naturality (s'.map v)
  have h4 := (ModuleCat.restrictScalars.{u} φ.hom).rightDerivedPlusIsoMapDerivedCategory.hom.naturality
    ((derivedSections f').map (s'.map v))
  unfold pullbackSectionsHom derivedSectionsMap
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h4)
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  refine (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    (Eq.trans (congrArg DerivedCategory.Plus.ι.map ?_) (DerivedCategory.Plus.ι.map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans
    ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) h3) (Category.assoc _ _ _).symm)))

/-- The base change map is natural in the module. -/
theorem derivedBaseChangeMap_naturality (h : g ≫ f = f' ≫ Spec.map φ) {F G : X.Modules}
    (u : F ⟶ G) :
    (ModuleCat.derivedExtendScalars φ).map (derivedSectionsMap f u) ≫
        derivedBaseChangeMap f f' g h G =
      derivedBaseChangeMap f f' g h F ≫ derivedSectionsMap f' ((pullback g).map u) := by
  let adj := ModuleCat.derivedExtendScalarsAdj φ
  exact (adj.homEquiv_naturality_left_symm _ _).symm.trans
    ((congrArg (adj.homEquiv _ _).symm
      (derivedSectionsMap_comp_pullbackSectionsHom f f' g h u)).trans
        (adj.homEquiv_naturality_right_symm _ _))

/-- For a flat quasi-coherent module on a quasi-compact separated scheme, the base change map of a
cartesian square is an isomorphism. -/
theorem isIso_derivedBaseChangeMap_of_isPullback [IsSeparated f] [CompactSpace X]
    (h : IsPullback g f' f (Spec.map φ)) (F : X.Modules) [F.IsQuasicoherent]
    (hF : IsFlatOverSpec f F) : IsIso (derivedBaseChangeMap f f' g h.w F) := by
  have := isSeparated_of_spec f
  obtain ⟨n, U, haff, hU⟩ := X.exists_finite_affine_cover
  exact isIso_baseChangeMap_of_isPullback f h F hF hU haff

/-- For a flat `A`-module `M` the map `RΓ(Spec A, M~) ⊗^L_A A' ⟶ RΓ(Spec A', (M ⊗_A A')~)` is an
isomorphism. -/
theorem isIso_derivedBaseChangeMap_tilde [HasDerivedCategory.{w₁} (Spec A).Modules]
    [HasDerivedCategory.{w₃} (Spec A').Modules] (M : ModuleCat.{u} A) [Module.Flat A M] :
    IsIso (derivedBaseChangeMap (φ := φ) (𝟙 (Spec A)) (𝟙 (Spec A')) (Spec.map φ) (by simp)
      (tilde M)) := by
  have h : IsPullback (Spec.map φ) (𝟙 (Spec A')) (𝟙 (Spec A)) (Spec.map φ) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  exact isIso_derivedBaseChangeMap_of_isPullback (𝟙 (Spec A)) (𝟙 (Spec A')) (Spec.map φ) h
    (tilde M) (isFlatOver_tilde M)

omit [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₃} X'.Modules]
  [HasDerivedCategory.{w₄} (ModuleCat.{u} A')] in
/-- Restriction of scalars along the identity induces the identity on derived categories. -/
theorem nonempty_mapDerivedCategory_restrictScalars_id_iso :
    Nonempty ((ModuleCat.restrictScalars.{u} (CommRingCat.Hom.hom (𝟙 A))).mapDerivedCategory ≅
      𝟭 (DerivedCategory (ModuleCat.{u} A))) :=
  let R := ModuleCat.restrictScalars.{u} (CommRingCat.Hom.hom (𝟙 A))
  let e : R ≅ 𝟭 (ModuleCat.{u} A) := ModuleCat.restrictScalarsId' _ rfl
  ⟨Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
    (R.mapHomologicalComplex _ ⋙ DerivedCategory.Q) DerivedCategory.Q _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e _ ≪≫
      Functor.mapHomologicalComplexIdIso _ _) DerivedCategory.Q ≪≫ Functor.leftUnitor _)⟩

/-- For the identity square, the base change map is an isomorphism. -/
theorem isIso_baseChangeMap_id (F : X.Modules) :
    IsIso (derivedBaseChangeMap (φ := 𝟙 A) f f (𝟙 X) (by simp) F) := by
  have h0 : 𝟙 X ≫ f = f ≫ Spec.map (𝟙 A) := by simp
  let R := ModuleCat.restrictScalars.{u} (CommRingCat.Hom.hom (𝟙 A))
  obtain ⟨e⟩ := nonempty_mapDerivedCategory_restrictScalars_id_iso (A := A)
  have : R.mapDerivedCategory.Full := Functor.Full.of_iso e.symm
  have : R.mapDerivedCategory.Faithful := Functor.Faithful.of_iso e.symm
  have : (pullback (𝟙 X)).Full := Functor.Full.of_iso (pullbackId X).symm
  have : (pullback (𝟙 X)).Faithful := Functor.Faithful.of_iso (pullbackId X).symm
  have : PreservesFiniteLimits (pushforward (𝟙 X)) :=
    preservesFiniteLimits_of_natIso (pushforwardId X).symm
  have : PreservesFiniteColimits (pushforward (𝟙 X)) :=
    preservesFiniteColimits_of_natIso (pushforwardId X).symm
  have := (pushforward (𝟙 X)).isIso_toRightDerivedPlusSingle_of_exact
  have := isIso_derivedSections_comp f (𝟙 X) (sectionsPushforwardIso f f (𝟙 X) h0)
  have := isIso_derivedSections_restrictScalars (φ := 𝟙 A) f
  have : IsIso (pullbackSectionsHom f f (𝟙 X) h0 F) := by
    unfold pullbackSectionsHom
    refine IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ ?_) (NatIso.isIso_app_of_isIso _ _)
    refine IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ ?_)
      (IsIso.comp_isIso' (NatIso.isIso_app_of_isIso _ _) (NatIso.isIso_app_of_isIso _ _))
    exact IsIso.comp_isIso' inferInstance (NatIso.isIso_app_of_isIso _ _)
  rw [derivedBaseChangeMap, Adjunction.homEquiv_counit]
  infer_instance

/-- The base change map of the identity square on `Spec A`, for a nonzero ring `A`, is not zero. -/
theorem baseChangeMap_id_ne_zero [Nontrivial A] [HasDerivedCategory.{w₁} (Spec A).Modules] :
    derivedBaseChangeMap (φ := 𝟙 A) (𝟙 (Spec A)) (𝟙 (Spec A)) (𝟙 (Spec A)) (by simp)
      (tilde (ModuleCat.of A A)) ≠ 0 := by
  intro h0
  have hiso := isIso_baseChangeMap_id (𝟙 (Spec A)) (tilde (ModuleCat.of A A))
  rw [h0] at hiso
  refine not_isZero_cohomology_zero (A := A) ?_
  have : Epi (0 : (ModuleCat.derivedExtendScalars (𝟙 A)).obj
      (derivedSectionsObj (𝟙 (Spec A)) (tilde (ModuleCat.of A A))) ⟶
      derivedSectionsObj (𝟙 (Spec A)) ((pullback (𝟙 (Spec A))).obj (tilde (ModuleCat.of A A)))) :=
    inferInstance
  have hz := IsZero.of_epi_zero
    ((ModuleCat.derivedExtendScalars (𝟙 A)).obj
      (derivedSectionsObj (𝟙 (Spec A)) (tilde (ModuleCat.of A A))))
    (derivedSectionsObj (𝟙 (Spec A)) ((pullback (𝟙 (Spec A))).obj (tilde (ModuleCat.of A A))))
  exact ((DerivedCategory.homologyFunctor _ 0).map_isZero hz).of_iso
    ((DerivedCategory.homologyFunctor _ 0).mapIso (DerivedCategory.Plus.ι.mapIso
      ((derivedSections (𝟙 (Spec A))).mapIso ((DerivedCategory.Plus.singleFunctor _ 0).mapIso
        ((pullbackId (Spec A)).app (tilde (ModuleCat.of A A))).symm))))

/-- The base change map of the identity square on `Spec (ℤ/2)` is not zero. -/
theorem derivedBaseChangeMap_zmod_two_ne_zero :
    letI := HasDerivedCategory.standard (Spec (CommRingCat.of (ZMod 2))).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of (ZMod 2)))
    derivedBaseChangeMap (φ := 𝟙 (CommRingCat.of (ZMod 2))) (𝟙 (Spec (.of (ZMod 2))))
      (𝟙 (Spec (.of (ZMod 2)))) (𝟙 (Spec (.of (ZMod 2)))) (by simp)
      (tilde (ModuleCat.of (CommRingCat.of (ZMod 2)) (ZMod 2))) ≠ 0 := by
  let := HasDerivedCategory.standard (Spec (CommRingCat.of (ZMod 2))).Modules
  let := HasDerivedCategory.standard (ModuleCat.{0} (CommRingCat.of (ZMod 2)))
  exact baseChangeMap_id_ne_zero (A := CommRingCat.of (ZMod 2))

/-- Every `O`-module on a scheme with one point is flasque. -/
theorem isFlasque_of_subsingleton {X : Scheme.{u}} [Subsingleton X] (M : X.Modules) : M.IsFlasque := by
  intro U V h s
  by_cases hV : ∃ x, x ∈ V
  · obtain ⟨x, hx⟩ := hV
    obtain rfl : U = V := le_antisymm (fun y hy ↦ by rwa [Subsingleton.elim y x]) h
    refine ⟨s, ?_⟩
    rw [show (homOfLE h).op = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    rfl
  · obtain rfl : V = ⊥ := le_antisymm (fun y hy ↦ absurd ⟨y, hy⟩ hV) bot_le
    have hs : Subsingleton Γ(M, (⊥ : X.Opens)) :=
      AddCommGrpCat.subsingleton_of_isZero
        ((toAbSheaf.obj M).isTerminalOfEmpty.isZero)
    exact ⟨0, Subsingleton.elim _ _⟩

/-- The point `Spec (ℤ/2)` has one point. -/
instance : Subsingleton (Spec (CommRingCat.of (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun (x y : PrimeSpectrum (ZMod 2)) ↦ PrimeSpectrum.ext ?_⟩
  have h (z : PrimeSpectrum (ZMod 2)) : z.asIdeal = ⊥ :=
    (Ideal.eq_bot_or_top (K := ZMod 2) z.asIdeal).resolve_right z.isPrime.ne_top
  rw [h x, h y]

/-- For the square of `Spec (ℤ/2)` over itself and over `Spec ℤ`, which is commutative but not
cartesian up to derived base change, the base change map is not an isomorphism. -/
theorem not_isIso_derivedBaseChangeMap_zmod_two
    [HasDerivedCategory.{w₁} (Spec (CommRingCat.of (ZMod 2))).Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{0} (CommRingCat.of ℤ))]
    [HasDerivedCategory.{w₃} (ModuleCat.{0} (CommRingCat.of (ZMod 2)))] :
    ¬ IsIso (derivedBaseChangeMap (φ := ModuleCat.reductionTwo) (Spec.map ModuleCat.reductionTwo)
      (𝟙 (Spec (CommRingCat.of (ZMod 2)))) (𝟙 (Spec (CommRingCat.of (ZMod 2)))) (by simp)
      (tilde (ModuleCat.of (CommRingCat.of (ZMod 2)) (ZMod 2)))) := by
  intro hiso
  let k := CommRingCat.of (ZMod 2)
  let F := tilde (ModuleCat.of k (ZMod 2))
  let F' := (pullback (𝟙 (Spec k))).obj F
  let f := Spec.map ModuleCat.reductionTwo
  let R := ModuleCat.restrictScalars.{0} ModuleCat.reductionTwo.hom
  obtain ⟨e₀⟩ := nonempty_sectionsFunctor_tilde_iso (ModuleCat.of k (ZMod 2))
  obtain ⟨e₁⟩ := nonempty_derivedSectionsObj_iso_of_isFlasque f F (isFlasque_of_subsingleton F)
  obtain ⟨e₂⟩ := nonempty_derivedSectionsObj_iso_of_isFlasque (𝟙 (Spec k)) F'
    (isFlasque_of_subsingleton F')
  let a : (sectionsFunctor f).obj F ≅ ModuleCat.of (CommRingCat.of ℤ) (ZMod 2) :=
    (sectionsFunctor f).mapIso ((pushforwardId (Spec k)).app F).symm ≪≫
      (sectionsPushforwardIso f (𝟙 _) (𝟙 _) (by simp [f])).app F ≪≫ R.mapIso e₀ ≪≫
      (AddEquiv.refl (ZMod 2)).toIntLinearEquiv.toModuleIso
  let b : (sectionsFunctor (𝟙 (Spec k))).obj F' ≅ ModuleCat.of k (ZMod 2) :=
    (sectionsFunctor (𝟙 (Spec k))).mapIso ((pullbackId (Spec k)).app F) ≪≫ e₀
  exact ModuleCat.not_nonempty_derivedExtendScalars_zmod_two_iso
    ⟨(ModuleCat.derivedExtendScalars ModuleCat.reductionTwo).mapIso
        (e₁ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso a).symm ≪≫
      @asIso _ _ _ _ _ hiso ≪≫ e₂ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso b⟩

end AlgebraicGeometry.Scheme.Modules
