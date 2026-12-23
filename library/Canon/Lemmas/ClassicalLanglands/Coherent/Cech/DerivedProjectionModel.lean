import Canon.Lemmas.ClassicalLanglands.KFlatFamily.PullbackPairs
import Mathlib.CategoryTheory.Localization.HomEquiv

/-!
# The projection formula on K-flat complexes

Let `f : X ⟶ Y` be a morphism of quasi-compact separated schemes and `b : f^* M ⟶ N` an arrow of
derived categories, for K-flat complexes, through which composition gives all arrows from inverse
images to `N`.  Then every K-flat complex `G` gives the same property of the arrow
`f^* (G ⊗ M) ⟶ f^* G ⊗ f^* M ⟶ f^* G ⊗ N`.  This is the projection formula, with no choice of
an adjoint in the statement.

## Main definitions and results

* `CategoryTheory.Localization.exists_lift_comparison`: a comparison of functors lifts to
  localisations where the derived functors are computed on a full subcategory.
* `CategoryTheory.Adjunction.isIso_homEquiv_comparison`,
  `CategoryTheory.Adjunction.bijective_comp_of_homEquiv`: through a lifted comparison, composition
  with the induced arrow is bijective if composition with the given one is.
* `AlgebraicGeometry.Scheme.pullbackLocalizer`, `AlgebraicGeometry.Scheme.tensorLeftLocalizer`.
* `AlgebraicGeometry.Scheme.Modules.bijective_homMap_comp_tensor`: the projection formula.
-/

universe w w' u

open CategoryTheory Limits HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory

variable {By Bx Dy Dx : Type*} [Category By] [Category Bx] [Category Dy] [Category Dx]
  {Qy : By ⥤ Dy} {Qx : Bx ⥤ Dx} {P : By ⥤ Bx} {F : Dy ⥤ Dx} {Ty : By ⥤ By} {Tx : Bx ⥤ Bx}
  {T : Dy ⥤ Dy} {T' : Dx ⥤ Dx} (facY : Qy ⋙ T ≅ Ty ⋙ Qy) (facX : Qx ⋙ T' ≅ Tx ⋙ Qx)
  (ε : Qy ⋙ F ⟶ P ⋙ Qx) (θ : Ty ⋙ P ⟶ P ⋙ Tx)

/-- A comparison of functors lifts to the localisation, where the derived functors are computed
on a subcategory that localises to the same category. -/
theorem Localization.exists_lift_comparison (PP : ObjectProperty By)
    (W : MorphismProperty PP.FullSubcategory) [(PP.ι ⋙ Qy).IsLocalization W]
    (hε : ∀ N, PP N → IsIso (ε.app N)) :
    ∃ τ : T ⋙ F ⟶ F ⋙ T', ∀ N, PP N →
      τ.app (Qy.obj N) ≫ T'.map (ε.app N) ≫ facX.hom.app (P.obj N) =
        F.map (facY.hom.app N) ≫ ε.app (Ty.obj N) ≫ Qx.map (θ.app N) := by
  let L := PP.ι ⋙ Qy
  let εK : PP.ι ⋙ Qy ⋙ F ≅ PP.ι ⋙ P ⋙ Qx :=
    NatIso.ofComponents (fun K ↦ @asIso _ _ _ _ (ε.app K.obj) (hε _ K.property))
      fun φ ↦ ε.naturality φ.hom
  let α : Qy ⋙ T ⋙ F ⟶ P ⋙ Qx ⋙ T' :=
    Functor.whiskerRight facY.hom F ≫ Functor.whiskerLeft Ty ε ≫ Functor.whiskerRight θ Qx ≫
      Functor.whiskerLeft P facX.inv
  let l : L ⋙ T ⋙ F ⟶ L ⋙ F ⋙ T' :=
    Functor.whiskerLeft PP.ι α ≫ Functor.whiskerRight εK.inv T'
  let : Localization.Lifting L W (L ⋙ T ⋙ F) (T ⋙ F) := ⟨Iso.refl _⟩
  let : Localization.Lifting L W (L ⋙ F ⋙ T') (F ⋙ T') := ⟨Iso.refl _⟩
  refine ⟨Localization.liftNatTrans L W (L ⋙ T ⋙ F) (L ⋙ F ⋙ T') _ _ l, fun N hN ↦ ?_⟩
  have h : (Localization.liftNatTrans L W (L ⋙ T ⋙ F) (L ⋙ F ⋙ T') (T ⋙ F) (F ⋙ T') l).app
      (Qy.obj N) =
      l.app ⟨N, hN⟩ := by
    refine (Localization.liftNatTrans_app L W _ _ _ _ l ⟨N, hN⟩).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  have := hε N hN
  rw [h]
  simp [l, α, εK]

/-- If the adjunct of `b` and the mate of a comparison are invertible, so is the adjunct of the
comparison followed by `b`. -/
theorem Adjunction.isIso_homEquiv_comparison {R : Dx ⥤ Dy} (adj : F ⊣ R)
    {τ : T ⋙ F ⟶ F ⋙ T'} {M : By} {A A' : Dx}
    (hτ : τ.app (Qy.obj M) ≫ T'.map (ε.app M) ≫ facX.hom.app (P.obj M) =
      F.map (facY.hom.app M) ≫ ε.app (Ty.obj M) ≫ Qx.map (θ.app M))
    (b : Qx.obj (P.obj M) ⟶ A) (hb : IsIso (adj.homEquiv (Qy.obj M) A (ε.app M ≫ b)))
    (hm : IsIso (adj.unit.app (T.obj (R.obj A)) ≫
      R.map (τ.app (R.obj A) ≫ T'.map (adj.counit.app A))))
    (j : T'.obj A ⟶ A') [IsIso j] :
    IsIso (adj.homEquiv (Qy.obj (Ty.obj M)) A' (ε.app (Ty.obj M) ≫
      Qx.map (θ.app M) ≫ facX.inv.app (P.obj M) ≫ T'.map b ≫ j)) := by
  have hd : ε.app (Ty.obj M) ≫ Qx.map (θ.app M) ≫ facX.inv.app (P.obj M) ≫ T'.map b ≫ j =
      F.map (facY.inv.app M) ≫ (τ.app (Qy.obj M) ≫ T'.map (ε.app M ≫ b)) ≫ j := by
    have hτ' : τ.app (Qy.obj M) ≫ T'.map (ε.app M) =
        F.map (facY.hom.app M) ≫ ε.app (Ty.obj M) ≫ Qx.map (θ.app M) ≫
          facX.inv.app (P.obj M) := by
      rw [← reassoc_of% hτ]
      simp
    simp [Functor.map_comp, reassoc_of% hτ', ← Functor.map_comp_assoc]
  have hT : adj.homEquiv (T.obj (Qy.obj M)) (T'.obj A)
      (τ.app (Qy.obj M) ≫ T'.map (ε.app M ≫ b)) =
      T.map (adj.homEquiv (Qy.obj M) A (ε.app M ≫ b)) ≫ adj.unit.app (T.obj (R.obj A)) ≫
        R.map (τ.app (R.obj A) ≫ T'.map (adj.counit.app A)) := by
    have h₁ := τ.naturality (adj.homEquiv (Qy.obj M) A (ε.app M ≫ b))
    have h₂ := adj.unit.naturality (T.map (adj.homEquiv (Qy.obj M) A (ε.app M ≫ b)))
    have h₃ : F.map (adj.homEquiv (Qy.obj M) A (ε.app M ≫ b)) ≫ adj.counit.app A = ε.app M ≫ b :=
      (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
    conv_lhs => rw [← h₃]
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h₁ h₂
    rw [adj.homEquiv_unit, T'.map_comp, ← reassoc_of% h₁, R.map_comp, ← reassoc_of% h₂]
  rw [hd, adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  erw [hT]
  infer_instance

/-- If composing with `b` gives all arrows from inverse images, the adjunct of `b` is invertible;
so composing with every arrow whose adjunct is then invertible gives all of them too. -/
theorem Adjunction.bijective_comp_of_homEquiv {Cy Cx : Type*} [Category Cy] [Category Cx]
    {Ly : Cy ⥤ Dy} [Ly.EssSurj] {Lx : Cx ⥤ Dx} {Pc : Cy ⥤ Cx} {R : Dx ⥤ Dy} (adj : F ⊣ R)
    (e : Ly ⋙ F ≅ Pc ⋙ Lx)
    (m : ∀ {C K : Cy}, (Ly.obj C ⟶ Ly.obj K) → (Lx.obj (Pc.obj C) ⟶ Lx.obj (Pc.obj K)))
    (hm : ∀ {C K : Cy} (χ : Ly.obj C ⟶ Ly.obj K),
      m χ = e.inv.app C ≫ F.map χ ≫ e.hom.app K)
    {M M' : Cy} {A A' : Dx} (b : Lx.obj (Pc.obj M) ⟶ A) (d : Lx.obj (Pc.obj M') ⟶ A')
    (hb : ∀ C, Function.Bijective fun χ : Ly.obj C ⟶ Ly.obj M ↦ m χ ≫ b)
    (hd : IsIso (adj.homEquiv _ _ (e.hom.app M ≫ b)) →
      IsIso (adj.homEquiv _ _ (e.hom.app M' ≫ d))) (C : Cy) :
    Function.Bijective fun χ : Ly.obj C ⟶ Ly.obj M' ↦ m χ ≫ d := by
  have hadj {C K : Cy} {Z : Dx} (β : Lx.obj (Pc.obj K) ⟶ Z) (χ : Ly.obj C ⟶ Ly.obj K) :
      adj.homEquiv _ _ (e.hom.app C ≫ m χ ≫ β) = χ ≫ adj.homEquiv _ _ (e.hom.app K ≫ β) := by
    rw [hm, Category.assoc, Category.assoc, e.hom_inv_id_app_assoc]
    exact adj.homEquiv_naturality_left _ _
  let a := adj.homEquiv (Ly.obj M) A (e.hom.app M ≫ b)
  have ha : IsIso a := by
    obtain ⟨χ, hχ⟩ := (hb (Ly.objPreimage (R.obj A))).2 (e.inv.app _ ≫
      (adj.homEquiv _ _).symm (Ly.objObjPreimageIso (R.obj A)).hom)
    have hs : χ ≫ a = (Ly.objObjPreimageIso (R.obj A)).hom := by
      refine (hadj b χ).symm.trans
        ((congrArg (fun z ↦ adj.homEquiv _ _ (e.hom.app _ ≫ z)) hχ).trans ?_)
      rw [e.hom_inv_id_app_assoc]
      exact (adj.homEquiv _ _).apply_symm_apply _
    have ht : ((Ly.objObjPreimageIso (R.obj A)).inv ≫ χ) ≫ a = 𝟙 _ := by
      rw [Category.assoc, hs, Iso.inv_hom_id]
    refine ⟨(Ly.objObjPreimageIso (R.obj A)).inv ≫ χ, (hb M).1
      ((cancel_epi (e.hom.app M)).1 ((adj.homEquiv _ _).injective ?_)), ht⟩
    rw [hadj, hadj, Category.assoc, ht, Category.comp_id, Category.id_comp]
  have := hd ha
  refine ⟨fun χ χ' h ↦ (cancel_mono (adj.homEquiv _ _ (e.hom.app M' ≫ d))).1
    ((hadj d χ).symm.trans ((congrArg (fun z ↦ adj.homEquiv _ _ (e.hom.app C ≫ z)) h).trans
      (hadj d χ'))), fun ρ ↦ ?_⟩
  refine ⟨adj.homEquiv _ _ (e.hom.app C ≫ ρ) ≫ inv (adj.homEquiv _ _ (e.hom.app M' ≫ d)),
    (cancel_epi (e.hom.app C)).1 ((adj.homEquiv _ _).injective ((hadj d _).trans ?_))⟩
  simp

/-- A bifunctor with one argument fixed respects a class of morphisms if it does so on pairs. -/
theorem MorphismProperty.le_inverseImage_const_prod' {C : Type*} [Category C]
    (W : MorphismProperty C) (T : C × C ⥤ C) (G : C)
    (h : ∀ (N N' : C) (φ : N ⟶ N'), W φ → W (T.map (X := (G, N)) (Y := (G, N')) (𝟙 G, φ))) :
    W ≤ W.inverseImage (((Functor.const C).obj G).prod' (𝟭 C) ⋙ T) :=
  fun N N' φ hφ ↦ h N N' φ hφ

end CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- Inverse image of K-flat complexes respects quasi-isomorphisms. -/
def pullbackLocalizer (f : X ⟶ Y) : LocalizerMorphism (kFlatQuasiIso Y) (kFlatQuasiIso X) where
  functor := kFlatPullback f
  map K L φ hφ :=
    have : QuasiIso φ.hom := hφ
    quasiIso_pullback f K.property L.property φ.hom

/-- The tensor product with a K-flat complex respects quasi-isomorphisms. -/
def tensorLeftLocalizer (G : (isKFlatQuasicoherent X).FullSubcategory) :
    LocalizerMorphism (kFlatQuasiIso X) (kFlatQuasiIso X) where
  functor := ((CategoryTheory.Functor.const _).obj G).prod' (𝟭 _) ⋙ kFlatTensor X
  map := MorphismProperty.le_inverseImage_const_prod' (kFlatQuasiIso X) (kFlatTensor X) G
    fun N N' φ hφ ↦
    quasiIso_kFlatTensor_map (p := (G, N)) (p' := (G, N')) (𝟙 G, φ)
      (show QuasiIso (𝟙 G.obj) from inferInstance) hφ

namespace Modules

/-- A K-flat complex of quasi-coherent sheaves is one of quasi-coherent modules. -/
theorem qcKFlat_ofKFlat (G : (isKFlatQuasicoherent X).FullSubcategory) :
    qcKFlat X ((ofKFlat X).obj G) :=
  ((qcKFlatEquivalence X).inverse.obj G).property

variable [X.IsSeparated] [Y.IsSeparated] [CompactSpace X] [CompactSpace Y] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]

local instance : (kFlatToDerived X).IsLocalization (kFlatQuasiIso X) :=
  isLocalization_kFlatToDerived

/-- The tensor product with a K-flat complex, on K-flat complexes in the derived category. -/
def tensorLeftLocalizerIso (G : (isKFlatQuasicoherent X).FullSubcategory) :
    (tensorLeftLocalizer G).functor ⋙ kFlatToDerived X ≅
      kFlatToDerived X ⋙ derivedTensorLeft (G := (ofKFlat X).obj G)
        (qcKFlat_ofKFlat G) :=
  NatIso.ofComponents
    (fun N ↦ ((derivedTensorLeftFactors (G := (ofKFlat X).obj G)
      (qcKFlat_ofKFlat G)).app ((ofKFlat X).obj N)).symm)
    fun φ ↦ (derivedTensorLeftFactors (G := (ofKFlat X).obj G)
      (qcKFlat_ofKFlat G)).inv.naturality ((ofKFlat X).map φ)

section Cover

variable {κ : Type u} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}
  (hV : ∀ i, IsAffineOpen (V i)) (hVc : ⨆ i, V i = ⊤)

/-- The derived inverse image of a K-flat complex is its inverse image. -/
def derivedPullbackModelIso :
    kFlatToDerived Y ⋙ derivedPullback f hV hVc ≅
      (pullbackLocalizer f).functor ⋙ kFlatToDerived X :=
  show (ofKFlat Y ⋙ DerivedCategory.Q) ⋙ derivedPullback f hV hVc ≅
      (ofKFlat Y ⋙ (qcPullback f).mapHomologicalComplex (.up ℤ)) ⋙ DerivedCategory.Q from
    @asIso _ _ _ _ (Functor.whiskerLeft (ofKFlat Y) (derivedPullbackCounit f hV hVc))
      (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _
        fun K ↦ isIso_derivedPullbackCounit_app f hV hVc (qcKFlat_ofKFlat K))

omit [X.IsSeparated] [CompactSpace X] in
/-- The derived comparison exists and lifts that of complexes. -/
theorem exists_liftsPullbackTensorHom [QuasiCompact f] [QuasiSeparated f]
    {G : CochainComplex (qcProp Y).FullSubcategory ℤ} (hG : qcKFlat Y G) :
    ∃ τ : derivedTensorLeft hG ⋙ derivedPullback f hV hVc ⟶
        derivedPullback f hV hVc ⋙ derivedTensorLeft (qcKFlat_pullback f hG),
      LiftsPullbackTensorHom f hV hVc hG τ := by
  have := isLocalization_qcKFlat_ι_comp_Q (X := Y)
  obtain ⟨τ, hτ⟩ := Localization.exists_lift_comparison (derivedTensorLeftFactors hG)
    (derivedTensorLeftFactors (qcKFlat_pullback f hG)) (derivedPullbackCounit f hV hVc)
    (pullbackTensorHom f G) (qcKFlat Y)
    ((HomologicalComplex.quasiIso (qcProp Y).FullSubcategory (.up ℤ)).inverseImage (qcKFlat Y).ι)
    fun N hN ↦ isIso_derivedPullbackCounit_app f hV hVc hN
  exact ⟨τ, liftsPullbackTensorHom_of_kFlat f hV hVc hG hτ⟩

omit [X.IsSeparated] [CompactSpace X] in
/-- The adjunct of the induced arrow of tensor products is invertible if that of the arrow is. -/
theorem isIso_homEquiv_tensor [QuasiCompact f] [QuasiSeparated f] {ι : Type} [LinearOrder ι]
    [Fintype ι] (U : ι → X.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
    (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
    (hUc : ⨆ i, U i = ⊤) {G M : CochainComplex (qcProp Y).FullSubcategory ℤ} (hG : qcKFlat Y G)
    {A A' : DerivedCategory (qcProp X).FullSubcategory}
    (b : DerivedCategory.Q.obj (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj M) ⟶ A)
    (hb : IsIso ((derivedPullbackPushforwardAdjunction f hV hVc U hUf hUc).homEquiv _ _
      ((derivedPullbackCounit f hV hVc).app M ≫ b)))
    (j : (derivedTensorLeft (qcKFlat_pullback f hG)).obj A ⟶ A') [IsIso j] :
    IsIso ((derivedPullbackPushforwardAdjunction f hV hVc U hUf hUc).homEquiv _ _
      ((derivedPullbackCounit f hV hVc).app ((qcTensorLeft G).obj M) ≫
        DerivedCategory.Q.map ((pullbackTensorHom f G).app M) ≫
          (derivedTensorLeftFactors (qcKFlat_pullback f hG)).inv.app
              (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj M) ≫
            (derivedTensorLeft (qcKFlat_pullback f hG)).map b ≫ j)) := by
  obtain ⟨τ, hτ⟩ := exists_liftsPullbackTensorHom f hV hVc hG
  exact Adjunction.isIso_homEquiv_comparison (derivedTensorLeftFactors hG)
    (derivedTensorLeftFactors (qcKFlat_pullback f hG)) (derivedPullbackCounit f hV hVc)
    (pullbackTensorHom f G) (derivedPullbackPushforwardAdjunction f hV hVc U hUf hUc) (hτ M) b hb
    (isIso_unit_comp_lift_comp_counit f hV hVc hG U hUi hUf hUc hτ A) j

end Cover

variable {f}

set_option maxHeartbeats 800000 in
/-- **The projection formula**: if composing with `b` gives all arrows from inverse images to
`N`, so does composing with the arrow that `b` induces on tensor products. -/
theorem bijective_homMap_comp_tensor (G M : (isKFlatQuasicoherent Y).FullSubcategory)
    (N : (isKFlatQuasicoherent X).FullSubcategory)
    (b : (kFlatToDerived X).obj ((kFlatPullback f).obj M) ⟶ (kFlatToDerived X).obj N)
    (hb : ∀ C, Function.Bijective fun χ : (kFlatToDerived Y).obj C ⟶ (kFlatToDerived Y).obj M ↦
      (pullbackLocalizer f).homMap (kFlatToDerived Y) (kFlatToDerived X) χ ≫ b)
    (C : (isKFlatQuasicoherent Y).FullSubcategory) :
    Function.Bijective fun χ : (kFlatToDerived Y).obj C ⟶
        (kFlatToDerived Y).obj ((kFlatTensor Y).obj (G, M)) ↦
      (pullbackLocalizer f).homMap (kFlatToDerived Y) (kFlatToDerived X) χ ≫
        (kFlatToDerived X).map (kFlatPullbackTensor f G M) ≫
        (tensorLeftLocalizer ((kFlatPullback f).obj G)).homMap (kFlatToDerived X)
          (kFlatToDerived X) b := by
  obtain ⟨nY, V, hV, hVc⟩ := exists_finite_affine_cover Y
  obtain ⟨nX, U, hU, hUc⟩ := exists_finite_affine_cover X
  let hV' (i : ULift.{u} (Fin nY)) : IsAffineOpen (V i.down) := hV i.down
  have hVc' : ⨆ i : ULift.{u} (Fin nY), V i.down = ⊤ := (Equiv.ulift.iSup_comp).trans hVc
  have hqc := quasiCompact_finsetInf_ι U hU
  have hUf := isAffineOpen_finsetInf_inf_preimage U f hU
  have hUi (s : Finset (Fin nX)) (hs : s.Nonempty) : IsAffineHom (s.inf U).ι := by
    have : IsAffine (s.inf U : X.Opens) := isAffineOpen_finsetInf hU hs
    have : IsAffineHom ((s.inf U).ι ≫ terminal.from X) := by
      rw [terminal.hom_ext ((s.inf U).ι ≫ terminal.from X)
        (terminal.from (s.inf U : X.Opens).toScheme)]
      infer_instance
    exact MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) _
      (terminal.from X) inferInstance inferInstance
  have : (kFlatToDerived Y).EssSurj := Localization.essSurj _ (kFlatQuasiIso Y)
  let e := derivedPullbackModelIso f hV' hVc'
  let t := tensorLeftLocalizerIso ((kFlatPullback f).obj G)
  rw [(tensorLeftLocalizer ((kFlatPullback f).obj G)).homMap_apply (kFlatToDerived X)
    (kFlatToDerived X) _ t b]
  refine Adjunction.bijective_comp_of_homEquiv
    (derivedPullbackPushforwardAdjunction f hV' hVc' U hUf hUc) e
    (fun {C K} χ ↦ (pullbackLocalizer f).homMap (kFlatToDerived Y) (kFlatToDerived X) χ)
    (fun {C K} χ ↦ (pullbackLocalizer f).homMap_apply (kFlatToDerived Y) (kFlatToDerived X) _
      e.symm χ) b _ hb (fun hM ↦ ?_) C
  exact isIso_homEquiv_tensor f hV' hVc' U hUi hUf hUc (G := (ofKFlat Y).obj G)
    (M := (ofKFlat Y).obj M) (qcKFlat_ofKFlat G) (A := (kFlatToDerived X).obj N)
    (A' := (kFlatToDerived X).obj ((tensorLeftLocalizer ((kFlatPullback f).obj G)).functor.obj N))
    b hM (t.inv.app N)

end Modules

end AlgebraicGeometry.Scheme
