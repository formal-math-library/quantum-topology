import Canon.Lemmas.Algebra.Homology.LeftResolutionMap
import Canon.Lemmas.Algebra.Homology.TotalisationExchange
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionTensor

/-!
# The derived tensor product and restriction to opens

Let `T` be a relative bimodule along `f : X ⟶ Y` and let `f` carry the open `U` of `X` into the
open `V` of `Y`. The resolutions by induced modules commute with restriction, so the restriction
to `U` of `T ⊗^L K` is `T|U ⊗^L K|V`, on complexes and in derived categories.

## Main results

* `ClassicalLanglands.RelativeBimodule.tensorComplexRestrictIso`
* `ClassicalLanglands.RelativeBimodule.quasiIso_restrict_tensorComplexAugmentation_iff`
* `ClassicalLanglands.RelativeBimodule.derivedTensorRestrictIso`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ w₄ u

namespace ClassicalLanglands

variable {Y : TopCat.{u}} (D : Opens Y) {k : Type u} [CommRing k]

section Induced

variable {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (α : constRing Y k ⟶ R)

/-- The structure map of the constant ring, on an open. -/
abbrev restrictScalar : constRing ((Opens.toTopCat Y).obj D) k ⟶ restrictRing D R where
  app W := α.app (op ((openImage D).obj W.unop))
  naturality _ _ i := α.naturality ((openImage D).map i.unop).op

/-- The inclusion of an open lies over the identity. -/
lemma id_comp_inclusion' :
    𝟙 ((Opens.toTopCat Y).obj D) ≫ D.inclusion' = D.inclusion' ≫ 𝟙 Y := by simp

/-- Restricting the constant ring gives the constant ring. -/
abbrev scalarTensorRestrictIso :
    restrictPresheaf D (constRing Y k) ⋙ (scalarBimodule (restrictScalar D α)).tensor ≅
      (scalarBimodule α).tensor ⋙ restrictPresheaf D R :=
  (scalarBimodule α).tensorRestrictIso (id_comp_inclusion' D)

lemma restrictScalars_map_restrictPresheaf_map {M N : PresheafOfModules.{u} R} (φ : M ⟶ N) :
    (restrictPresheaf D (constRing Y k)).map ((PresheafOfModules.restrictScalars α).map φ) =
      (PresheafOfModules.restrictScalars (restrictScalar D α)).map
        ((restrictPresheaf D R).map φ) := rfl

/-- An exchange of functors over the restriction is natural at maps of modules over `R`. -/
private theorem exchange_inv_naturality
    {T : PresheafOfModules.{u} (constRing Y k) ⥤ PresheafOfModules.{u} R}
    {T' : PresheafOfModules.{u} (restrictRing D (constRing Y k)) ⥤
      PresheafOfModules.{u} (restrictRing D R)}
    (e : restrictPresheaf D (constRing Y k) ⋙ T' ≅ T ⋙ restrictPresheaf D R)
    {M N : PresheafOfModules.{u} R} (φ : M ⟶ N) :
    (restrictPresheaf D R).map ((PresheafOfModules.restrictScalars α ⋙ T).map φ) ≫
        e.inv.app ((PresheafOfModules.restrictScalars α).obj N) =
      e.inv.app ((PresheafOfModules.restrictScalars α).obj M) ≫
        (PresheafOfModules.restrictScalars (restrictScalar D α) ⋙ T').map
          ((restrictPresheaf D R).map φ) :=
  e.inv.naturality ((PresheafOfModules.restrictScalars α).map φ)

/-- The component of `inducedRestrictIso`. -/
def inducedRestrictAppIso (M : PresheafOfModules.{u} R) :
    (restrictPresheaf D R).obj ((induced α).obj M) ≅
      (induced (restrictScalar D α)).obj ((restrictPresheaf D R).obj M) :=
  ((scalarTensorRestrictIso D α).app ((PresheafOfModules.restrictScalars α).obj M)).symm

lemma inducedRestrictAppIso_naturality {M N : PresheafOfModules.{u} R} (φ : M ⟶ N) :
    (restrictPresheaf D R).map ((induced α).map φ) ≫ (inducedRestrictAppIso D α N).hom =
      (inducedRestrictAppIso D α M).hom ≫
        (induced (restrictScalar D α)).map ((restrictPresheaf D R).map φ) :=
  exchange_inv_naturality D α (scalarTensorRestrictIso D α) φ

/-- Induced modules commute with restriction. -/
def inducedRestrictIso :
    induced α ⋙ restrictPresheaf D R ≅ restrictPresheaf D R ⋙ induced (restrictScalar D α) :=
  NatIso.ofComponents (inducedRestrictAppIso D α) fun φ => inducedRestrictAppIso_naturality D α φ

lemma inducedActionApp_tensorRestrictInv (M : PresheafOfModules.{u} R)
    (W : Opens ((Opens.toTopCat Y).obj D))
    (x : (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj M)
      ((openImage D).obj W)) :
    inducedActionApp (restrictScalar D α) ((restrictPresheaf D R).obj M) W
        ((scalarBimodule α).tensorRestrictInv (id_comp_inclusion' D)
          ((PresheafOfModules.restrictScalars α).obj M) W x) =
      inducedActionApp α M ((openImage D).obj W) x :=
  DFunLike.congr_fun (inducedTmul_ext α (M := M)
    (φ := (inducedActionApp (restrictScalar D α)
        ((restrictPresheaf D R).obj M) W).toAddMonoidHom.comp
      ((scalarBimodule α).tensorRestrictInv (id_comp_inclusion' D)
        ((PresheafOfModules.restrictScalars α).obj M) W))
    (ψ := (inducedActionApp α M ((openImage D).obj W)).toAddMonoidHom)
    fun W' h r m => by
      refine (congrArg (inducedActionApp (restrictScalar D α) ((restrictPresheaf D R).obj M) W)
        ((scalarBimodule α).tensorRestrictInv_tmul (id_comp_inclusion' D)
          ((PresheafOfModules.restrictScalars α).obj M) W ⟨W', h⟩ r m)).trans ?_
      refine (inducedActionApp_tmul (restrictScalar D α) ((restrictPresheaf D R).obj M)
        (RelativeBimodule.le_map_of_openImage_le (id_comp_inclusion' D) h) r
        (M.map (homOfLE (openImage_obj_map_le D W')).op m)).trans
        ((congrArg (HSMul.hSMul r) ?_).trans (inducedActionApp_tmul α M h r m).symm)
      exact (M.map_comp_apply _ _ m).symm.trans (M.congr_map_apply (Subsingleton.elim _ _) m)) x

lemma inducedRestrictIso_hom_app_apply (M : PresheafOfModules.{u} R)
    (W : (Opens ((Opens.toTopCat Y).obj D))ᵒᵖ)
    (x : ((induced α ⋙ restrictPresheaf D R).obj M).obj W) :
    ((inducedRestrictIso D α).hom.app M).app W x =
      (scalarBimodule α).tensorRestrictInv (id_comp_inclusion' D)
        ((PresheafOfModules.restrictScalars α).obj M) W.unop x := by
  rfl

lemma inducedRestrictIso_hom_comp_inducedAction (M : PresheafOfModules.{u} R) :
    (inducedRestrictIso D α).hom.app M ≫
        (inducedAction (restrictScalar D α)).app ((restrictPresheaf D R).obj M) =
      (restrictPresheaf D R).map ((inducedAction α).app M) :=
  PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    (congrArg (inducedActionApp (restrictScalar D α) ((restrictPresheaf D R).obj M) W.unop)
      (inducedRestrictIso_hom_app_apply D α M W x)).trans
      (inducedActionApp_tensorRestrictInv D α M W.unop x)

instance : (restrictPresheaf D R).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (restrictPresheaf D R) :=
  have : (restrictPresheaf D R).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  have : PreservesLimitsOfSize.{0, 0} (restrictPresheaf D R) :=
    (Adjunction.ofIsRightAdjoint (restrictPresheaf D R)).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

lemma inducedRestrictIso_inv_comp (M : PresheafOfModules.{u} R) :
    (inducedRestrictIso D α).inv.app M ≫ (restrictPresheaf D R).map ((inducedAction α).app M) =
      (inducedAction (restrictScalar D α)).app ((restrictPresheaf D R).obj M) :=
  (Iso.inv_comp_eq ((inducedRestrictIso D α).app M)).2
    (inducedRestrictIso_hom_comp_inducedAction D α M).symm

end Induced

/-- The structure map of the constant ring, over a sheaf of rings on an open. -/
abbrev restrictSheafScalar {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (α : constRing Y k ⟶ R.obj) :
    constRing ((Opens.toTopCat Y).obj D) k ⟶ (restrictSheafRing D R).obj :=
  restrictScalar D α

section Augmentation

variable {B B' A A' : Type*} [Category* B] [Category* B'] [Category* A] [Category* A']
  [Preadditive A] [Preadditive A'] [Preadditive B] [Preadditive B'] (G' : B' ⥤ B) [G'.Additive]
  [HasZeroObject B] [HasZeroObject B'] [∀ J : Type, PreservesColimitsOfShape (Discrete J) G']
  [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  [∀ K : HomologicalComplex₂ B' (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  {F : A' ⥤ A} [F.Additive] {Φ : A ⥤ CochainComplex B ℤ} [Φ.PreservesZeroMorphisms]
  {Φ' : A' ⥤ CochainComplex B' ℤ} [Φ'.PreservesZeroMorphisms]
  {E : A ⥤ B} [E.PreservesZeroMorphisms] {E' : A' ⥤ B'} [E'.PreservesZeroMorphisms] [E'.Additive]

/-- An exchange of totalisations over an invertible exchange of functors detects
quasi-isomorphisms through the augmentations; the functors, maps and comparisons are any ones
equal to the totalised ones. -/
private theorem quasiIso_map_iff_of_exchange [CategoryWithHomology B]
    (e : F ⋙ Φ ≅ Φ' ⋙ G'.mapHomologicalComplex (ComplexShape.up ℤ)) (ν : F ⋙ E ≅ E' ⋙ G')
    (a : Φ ⟶ E ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0)
    (a' : Φ' ⟶ E' ⋙ HomologicalComplex.single B' (ComplexShape.up ℤ) 0)
    (h : ∀ M, e.hom.app M ≫ (G'.mapHomologicalComplex _).map (a'.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex G' (ComplexShape.up ℤ) 0).hom.app
          (E'.obj M) =
      a.app (F.obj M) ≫ (HomologicalComplex.single B (ComplexShape.up ℤ) 0).map (ν.hom.app M))
    {Ψ : CochainComplex A ℤ ⥤ CochainComplex B ℤ} (hΨ : Ψ = totalisation Φ)
    {Ψ' : CochainComplex A' ℤ ⥤ CochainComplex B' ℤ} (hΨ' : Ψ' = totalisation Φ')
    (ε : Ψ ⟶ E.mapHomologicalComplex (ComplexShape.up ℤ))
    (hε : HEq ε (totalisationMap a ≫ (totalisationSingleIso E).hom))
    (ε' : Ψ' ⟶ E'.mapHomologicalComplex (ComplexShape.up ℤ))
    (hε' : HEq ε' (totalisationMap a' ≫ (totalisationSingleIso E').hom))
    (K : CochainComplex A' ℤ) :
    QuasiIso ((G'.mapHomologicalComplex (ComplexShape.up ℤ)).map (ε'.app K)) ↔
      QuasiIso (ε.app ((F.mapHomologicalComplex _).obj K)) := by
  subst hΨ hΨ'
  obtain rfl := eq_of_heq hε
  obtain rfl := eq_of_heq hε'
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomologicalComplex.mem_quasiIso_iff,
    ← MorphismProperty.cancel_left_of_respectsIso (HomologicalComplex.quasiIso _ _)
      ((totalisationExchangeIso G' e).hom.app K)]
  refine (Eq.to_iff (congrArg (fun g => HomologicalComplex.quasiIso B (ComplexShape.up ℤ) g)
    (totalisationExchange_augmentation G' e.hom ν.hom a a' h K))).trans ?_
  exact MorphismProperty.cancel_right_of_respectsIso (HomologicalComplex.quasiIso _ _) _
    ((NatIso.mapHomologicalComplex ν (ComplexShape.up ℤ)).hom.app K)

end Augmentation

section Exchange

variable {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

section

variable {B B' : Type*} [Category* B] [Category* B']
  {E : PresheafOfModules.{u} (restrictSheafRing D R).obj ⥤ B}
  {E' : PresheafOfModules.{u} R.obj ⥤ B'} {G : B' ⥤ B}
  {P : SheafOfModules.{u} R ⥤ B'} {Q : SheafOfModules.{u} (restrictSheafRing D R) ⥤ B}
  (e : restrictSheafPresheaf D R ⋙ E ≅ E' ⋙ G) (hP : P = SheafOfModules.forget R ⋙ E')
  (hQ : Q = SheafOfModules.forget _ ⋙ E)

/-- The components on sheaves of an exchange of functors over the restriction of presheaves. -/
private def exchangeApp : ∀ M, (P ⋙ G).obj M ≅ (restrictModules D R ⋙ Q).obj M := by
  subst hP hQ
  exact fun M => (e.app M.val).symm

private theorem exchangeApp_naturality {M N : SheafOfModules.{u} R} (a : M ⟶ N) :
    (P ⋙ G).map a ≫ (exchangeApp D e hP hQ N).hom =
      (exchangeApp D e hP hQ M).hom ≫ (restrictModules D R ⋙ Q).map a := by
  subst hP hQ
  exact e.inv.naturality a.val

end

/-- An exchange of functors over the restriction of presheaves is natural at maps of sheaves. -/
private theorem exchange_hom_naturality {B B' : Type*} [Category* B] [Category* B']
    {E : PresheafOfModules.{u} (restrictSheafRing D R).obj ⥤ B}
    {E' : PresheafOfModules.{u} R.obj ⥤ B'} {G : B' ⥤ B}
    (e : restrictSheafPresheaf D R ⋙ E ≅ E' ⋙ G) {M N : SheafOfModules.{u} R} (a : M ⟶ N) :
    (restrictModules D R ⋙ SheafOfModules.forget _ ⋙ E).map a ≫ e.hom.app N.val =
      e.hom.app M.val ≫ ((SheafOfModules.forget R ⋙ E') ⋙ G).map a :=
  e.hom.naturality a.val

open Abelian.LeftResolution in
/-- On sheaves, an exchange with resolutions lies over the exchange of functors. -/
private theorem exchangeApp_augmentation {B B' : Type*} [Category* B] [Category* B']
    [Preadditive B] [Preadditive B'] [HasZeroObject B] [HasZeroObject B']
    [(restrictSheafPresheaf D R).Additive]
    [∀ {M N : PresheafOfModules.{u} R.obj} (a : M ⟶ N),
      PreservesLimit (parallelPair a 0) (restrictSheafPresheaf D R)]
    {Λ : Abelian.LeftResolution (𝟭 (PresheafOfModules.{u} (restrictSheafRing D R).obj))}
    {Λ' : Abelian.LeftResolution (𝟭 (PresheafOfModules.{u} R.obj))}
    {H : PresheafOfModules.{u} (restrictSheafRing D R).obj ⥤ B} [H.Additive]
    {H' : PresheafOfModules.{u} R.obj ⥤ B'} [H'.Additive] {G : B' ⥤ B} [G.Additive]
    (γ : restrictSheafPresheaf D R ⋙ Λ.F ≅ Λ'.F ⋙ restrictSheafPresheaf D R)
    (hγ : ∀ M, γ.hom.app M ≫ (restrictSheafPresheaf D R).map (Λ'.π.app M) =
      Λ.π.app ((restrictSheafPresheaf D R).obj M))
    (ν : restrictSheafPresheaf D R ⋙ H ≅ H' ⋙ G)
    {P : SheafOfModules.{u} R ⥤ CochainComplex B' ℤ}
    {Q : SheafOfModules.{u} (restrictSheafRing D R) ⥤ CochainComplex B ℤ}
    (hP : P = SheafOfModules.forget R ⋙ extendedResolution Λ' H')
    (hQ : Q = SheafOfModules.forget _ ⋙ extendedResolution Λ H)
    (i : P ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ≅ restrictModules D R ⋙ Q)
    (hi : ∃ h, i = NatIso.ofComponents (exchangeApp D (extendedExchangeIso γ hγ ν) hP hQ) h)
    (a : Q ⟶ (SheafOfModules.forget _ ⋙ H) ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0)
    (ha : HEq a (Functor.whiskerLeft (SheafOfModules.forget _) (mapAugmentation Λ H)))
    (a' : P ⟶ (SheafOfModules.forget R ⋙ H') ⋙
      HomologicalComplex.single B' (ComplexShape.up ℤ) 0)
    (ha' : HEq a' (Functor.whiskerLeft (SheafOfModules.forget R) (mapAugmentation Λ' H')))
    (n : restrictModules D R ⋙ SheafOfModules.forget _ ⋙ H ≅ (SheafOfModules.forget R ⋙ H') ⋙ G)
    (hn : ∃ h, n = NatIso.ofComponents (fun M => ν.app M.val) h)
    (M : SheafOfModules.{u} R) :
    i.inv.app M ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (a'.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).hom.app
          (H'.obj M.val) =
      a.app ((restrictModules D R).obj M) ≫
        (HomologicalComplex.single B (ComplexShape.up ℤ) 0).map (n.hom.app M) := by
  subst hP hQ
  obtain ⟨_, rfl⟩ := hi
  obtain ⟨_, rfl⟩ := hn
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq ha'
  exact extendedExchange_augmentation γ.hom hγ ν.hom M.val

end Exchange

namespace RelativeBimodule

variable {X : TopCat.{u}} {f : X ⟶ Y} {U : Opens X}
  {g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj D}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj) (w : g ≫ D.inclusion' = U.inclusion' ≫ f)

instance : (restrictSheafPresheaf D R).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (restrictSheafPresheaf D R) :=
  inferInstanceAs (PreservesFiniteLimits (restrictPresheaf D R.obj))

local instance restrictSheafPresheaf_preservesKernels {M N : PresheafOfModules.{u} R.obj}
    (a : M ⟶ N) : PreservesLimit (parallelPair a 0) (restrictSheafPresheaf D R) :=
  inferInstance

instance : (restrictModules U S).IsLeftAdjoint := (restrictModulesAdjunction U S).isLeftAdjoint

/-- The exchange between the tensored resolutions on `U` and on `X`. -/
abbrev presheafTensorResolutionRestrictIso :=
  Abelian.LeftResolution.extendedExchangeIso (Λ := inducedResolution (restrictSheafScalar D α))
    (Λ' := inducedResolution α) (G := restrictSheafPresheaf D R)
    (inducedRestrictIso D α).symm (inducedRestrictIso_inv_comp D α)
    (T.sheafTensorRestrictIso w)

/-- The tensored resolution commutes with restriction. -/
def tensorResolutionRestrictIso :
    tensorResolution α T ⋙ (restrictModules U S).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      restrictModules D R ⋙ tensorResolution (restrictSheafScalar D α) (T.restrictSheafOpen w) :=
  NatIso.ofComponents (exchangeApp D (P := tensorResolution α T)
      (Q := tensorResolution (restrictSheafScalar D α) (T.restrictSheafOpen w))
      (presheafTensorResolutionRestrictIso D α T w) rfl rfl)
    fun a => exchangeApp_naturality D (P := tensorResolution α T)
      (Q := tensorResolution (restrictSheafScalar D α) (T.restrictSheafOpen w))
      (presheafTensorResolutionRestrictIso D α T w) rfl rfl a

/-- Tensor product commutes with restriction, on sheaves. -/
def sheafTensorOnSheavesRestrictIso :
    restrictModules D R ⋙ (T.restrictSheafOpen w).sheafTensorOnSheaves ≅
      T.sheafTensorOnSheaves ⋙ restrictModules U S :=
  NatIso.ofComponents (fun M => (T.sheafTensorRestrictIso w).app M.val)
    fun a => exchange_hom_naturality D (T.sheafTensorRestrictIso w) a

/-- On resolutions, the comparison with restriction lies over the comparison of tensor
products. -/
theorem tensorResolutionRestrictIso_inv_augmentation (M : SheafOfModules.{u} R) :
    (tensorResolutionRestrictIso D α T w).inv.app M ≫
        ((restrictModules U S).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((tensorResolutionAugmentation α T).app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex (restrictModules U S)
          (ComplexShape.up ℤ) 0).hom.app (T.sheafTensor.obj M.val) =
      (tensorResolutionAugmentation (restrictSheafScalar D α) (T.restrictSheafOpen w)).app
          ((restrictModules D R).obj M) ≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
          ((sheafTensorOnSheavesRestrictIso D T w).hom.app M) :=
  exchangeApp_augmentation D (Λ := inducedResolution (restrictSheafScalar D α))
    (Λ' := inducedResolution α) (inducedRestrictIso D α).symm (inducedRestrictIso_inv_comp D α)
    (T.sheafTensorRestrictIso w) (P := tensorResolution α T)
    (Q := tensorResolution (restrictSheafScalar D α) (T.restrictSheafOpen w)) rfl rfl
    (tensorResolutionRestrictIso D α T w) ⟨_, rfl⟩
    (tensorResolutionAugmentation (restrictSheafScalar D α) (T.restrictSheafOpen w)) HEq.rfl
    (tensorResolutionAugmentation α T) HEq.rfl (sheafTensorOnSheavesRestrictIso D T w) ⟨_, rfl⟩
    M

/-- The derived tensor product on complexes commutes with restriction. -/
def tensorComplexRestrictIso :
    tensorComplex α T ⋙ (restrictModules U S).mapHomologicalComplex _ ≅
      (restrictModules D R).mapHomologicalComplex _ ⋙
        tensorComplex (restrictSheafScalar D α) (T.restrictSheafOpen w) :=
  (totalisationExchangeIso (restrictModules U S) (F := restrictModules D R)
    (tensorResolutionRestrictIso D α T w).symm).symm

/-- The restricted augmentation of a complex is a quasi-isomorphism exactly when the augmentation
of the restricted complex for the restricted bimodule is. -/
theorem quasiIso_restrict_tensorComplexAugmentation_iff
    (L : CochainComplex (SheafOfModules.{u} R) ℤ) :
    QuasiIso (((restrictModules U S).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((tensorComplexAugmentation α T).app L)) ↔
      QuasiIso ((tensorComplexAugmentation (restrictSheafScalar D α) (T.restrictSheafOpen w)).app
        (((restrictModules D R).mapHomologicalComplex _).obj L)) :=
  quasiIso_map_iff_of_exchange (restrictModules U S) (F := restrictModules D R)
    (Φ := tensorResolution (restrictSheafScalar D α) (T.restrictSheafOpen w))
    (Φ' := tensorResolution α T) (E := (T.restrictSheafOpen w).sheafTensorOnSheaves)
    (E' := T.sheafTensorOnSheaves) (tensorResolutionRestrictIso D α T w).symm
    (sheafTensorOnSheavesRestrictIso D T w)
    (tensorResolutionAugmentation (restrictSheafScalar D α) (T.restrictSheafOpen w))
    (tensorResolutionAugmentation α T)
    (fun M => tensorResolutionRestrictIso_inv_augmentation D α T w M)
    (Ψ := tensorComplex (restrictSheafScalar D α) (T.restrictSheafOpen w)) rfl
    (Ψ' := tensorComplex α T) rfl
    (tensorComplexAugmentation (restrictSheafScalar D α) (T.restrictSheafOpen w)) HEq.rfl
    (tensorComplexAugmentation α T) HEq.rfl L

end RelativeBimodule

namespace RelativeBimodule

variable {X : TopCat.{u}} {f : X ⟶ Y} {U : Opens X}
  {g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj D}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {K : Type u} [Field K]
  (α : constRing Y K ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj) (w : g ≫ D.inclusion' = U.inclusion' ≫ f)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (restrictSheafRing D R))]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u} (restrictSheafRing U S))]

/-- **Locality of the derived tensor product**: `(T ⊗^L M)|U` is `T|U ⊗^L M|V`. -/
def derivedTensorRestrictIso :
    derivedTensor α T ⋙ (restrictModules U S).mapDerivedCategory ≅
      (restrictModules D R).mapDerivedCategory ⋙
        derivedTensor (restrictSheafScalar D α) (T.restrictSheafOpen w) :=
  let e : DerivedCategory.Q ⋙ derivedTensor α T ⋙ (restrictModules U S).mapDerivedCategory ≅
      DerivedCategory.Q ⋙ (restrictModules D R).mapDerivedCategory ⋙
        derivedTensor (restrictSheafScalar D α) (T.restrictSheafOpen w) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedTensorFactors α T) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (restrictModules U S).mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (tensorComplexRestrictIso D α T w) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (derivedTensorFactors (restrictSheafScalar D α)
        (T.restrictSheafOpen w)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (restrictModules D R).mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ derivedTensor α T ⋙ (restrictModules U S).mapDerivedCategory)
      (derivedTensor α T ⋙ (restrictModules U S).mapDerivedCategory) := ⟨Iso.refl _⟩
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ (restrictModules D R).mapDerivedCategory ⋙
        derivedTensor (restrictSheafScalar D α) (T.restrictSheafOpen w))
      ((restrictModules D R).mapDerivedCategory ⋙
        derivedTensor (restrictSheafScalar D α) (T.restrictSheafOpen w)) := ⟨Iso.refl _⟩
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (ComplexShape.up ℤ)) _ _ _ _ e

end RelativeBimodule

end ClassicalLanglands
