import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedBaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ExchangeVertex

/-!
# The exchange map of the derived adjunctions is the base change map

For a cartesian square with `g` flat and `f` any quasi-compact quasi-separated morphism, let `θ` be
a transformation of derived inverse images that lifts the isomorphism `f'^* g^* ≅ g'^* f^*`. Its
mate for the derived adjunctions along `f` and `f'` is the derived base change map, hence an
isomorphism at every object.

## Main results

* `Scheme.Modules.derivedPushforwardExchange_fac`
* `Scheme.Modules.unit_comp_derivedSquare_comp_counit`
* `Scheme.Modules.isIso_unit_comp_derivedSquare_comp_counit`
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
  [QuasiCompact g] [QuasiSeparated g] [Flat g] [QuasiCompact g'] [QuasiSeparated g'] [Flat g']
  (H : IsPullback f' g' g f)
  [Y.IsSeparated] {κ : Type u} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}
  (hV : ∀ i, IsAffineOpen (V i)) (hVcov : ⨆ i, V i = ⊤)
  [Y'.IsSeparated] {κ' : Type u} [LinearOrder κ'] [Fintype κ'] {V' : κ' → Y'.Opens}
  (hV' : ∀ i, IsAffineOpen (V' i)) (hV'cov : ⨆ i, V' i = ⊤)
  {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
  [HasDerivedCategory.{w₁} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w₂} (qcProp Y).FullSubcategory]
  [HasDerivedCategory.{w₃} (qcProp X').FullSubcategory]
  [HasDerivedCategory.{w₄} (qcProp Y').FullSubcategory]
  (hU : ⨆ i, U i = ⊤) (hU' : ⨆ i, g' ⁻¹ᵁ U i = ⊤)

omit [Y.IsSeparated] [Y'.IsSeparated] in
/-- The exchange map extends the base change map of direct images. -/
theorem derivedPushforwardExchange_fac (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    (qcPullback g).mapDerivedCategory.map ((derivedPushforwardUnit f U hUf).app K) ≫
        (derivedPushforwardExchange H U hUf hU).app (DerivedCategory.Q.obj K) =
      (qcPullback g).mapDerivedCategoryFactors.hom.app _ ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (qcBaseChangeMap f g f' g' H.w.symm) (.up ℤ)).app K) ≫
        (derivedPushforwardUnit f' (fun i ↦ g' ⁻¹ᵁ U i) _).app
          (((qcPullback g').mapHomologicalComplex (.up ℤ)).obj K) ≫
        (derivedPushforward f' (fun i ↦ g' ⁻¹ᵁ U i)
          (isAffineOpen_finsetInf_preimage_inf H U hUf)).map
          ((qcPullback g').mapDerivedCategoryFactors.inv.app K) :=
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hU
    (qcPullback g).mapDerivedCategory
  Functor.exactExchange_fac (derivedPushforwardUnit f U hUf) (derivedPushforwardUnit f' _ _)
    (qcBaseChangeMap f g f' g' H.w.symm) K

/-- A transformation of derived inverse images lifts the square isomorphism. -/
def LiftsSquareIso (w : g' ≫ f = f' ≫ g)
    (θ : (qcPullback g).mapDerivedCategory ⋙ derivedPullback f' hV' hV'cov ⟶
      derivedPullback f hV hVcov ⋙ (qcPullback g').mapDerivedCategory) : Prop :=
  ∀ N : CochainComplex (qcProp Y).FullSubcategory ℤ,
    θ.app (DerivedCategory.Q.obj N) ≫
        (qcPullback g').mapDerivedCategory.map ((derivedPullbackCounit f hV hVcov).app N) ≫
        (qcPullback g').mapDerivedCategoryFactors.hom.app
          (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj N) =
      (derivedPullback f' hV' hV'cov).map ((qcPullback g).mapDerivedCategoryFactors.hom.app N) ≫
        (derivedPullbackCounit f' hV' hV'cov).app
          (((qcPullback g).mapHomologicalComplex (.up ℤ)).obj N) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (qcPullbackSquareIso f g f' g' w).hom (.up ℤ)).app N)

variable {θ : (qcPullback g).mapDerivedCategory ⋙ derivedPullback f' hV' hV'cov ⟶
      derivedPullback f hV hVcov ⋙ (qcPullback g').mapDerivedCategory}

/-- **The mate of a lift of the square isomorphism is the derived base change map.** -/
theorem unit_comp_derivedSquare_comp_counit (hθ : LiftsSquareIso hV hVcov hV' hV'cov H.w.symm θ)
    (A : DerivedCategory (qcProp X).FullSubcategory) :
    (derivedPullbackPushforwardAdjunction f' hV' hV'cov (fun i ↦ g' ⁻¹ᵁ U i)
        (isAffineOpen_finsetInf_preimage_inf H U hUf) hU').unit.app
          ((qcPullback g).mapDerivedCategory.obj ((derivedPushforward f U hUf).obj A)) ≫
      (derivedPushforward f' (fun i ↦ g' ⁻¹ᵁ U i)
        (isAffineOpen_finsetInf_preimage_inf H U hUf)).map
        (θ.app ((derivedPushforward f U hUf).obj A) ≫ (qcPullback g').mapDerivedCategory.map
          ((derivedPullbackPushforwardAdjunction f hV hVcov U hUf hU).counit.app A)) =
      (derivedPushforwardExchange H U hUf hU).app A := by
  let adj := derivedPullbackPushforwardAdjunction f hV hVcov U hUf hU
  let adj' := derivedPullbackPushforwardAdjunction f' hV' hV'cov (fun i ↦ g' ⁻¹ᵁ U i)
    (isAffineOpen_finsetInf_preimage_inf H U hUf) hU'
  let R := derivedPushforward f U hUf
  let R' := derivedPushforward f' (fun i ↦ g' ⁻¹ᵁ U i)
    (isAffineOpen_finsetInf_preimage_inf H U hUf)
  let G := (qcPullback g).mapDerivedCategory
  let G' := (qcPullback g').mapDerivedCategory
  let c : R ⋙ G ⟶ G' ⋙ R' :=
    { app := fun A ↦ adj'.unit.app (G.obj (R.obj A)) ≫
        R'.map (θ.app (R.obj A) ≫ G'.map (adj.counit.app A))
      naturality := fun A B φ ↦ by
        have h₁ := adj'.unit.naturality (G.map (R.map φ))
        have h₂ := θ.naturality (R.map φ)
        have h₃ := adj.counit.naturality φ
        simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h₁ h₂ h₃ ⊢
        rw [reassoc_of% h₁, Category.assoc, ← R'.map_comp, ← R'.map_comp, reassoc_of% h₂,
          ← G'.map_comp, h₃, G'.map_comp, Category.assoc] }
  suffices h : c = derivedPushforwardExchange H U hUf hU from congr($(h).app A)
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hU G
  refine (R ⋙ G).rightDerived_ext (Functor.whiskerRight (derivedPushforwardUnit f U hUf) G ≫
    (Functor.associator _ _ _).hom) (HomologicalComplex.quasiIso _ (.up ℤ)) _ _ _ ?_
  ext L
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.comp_id]
  refine Eq.trans ?_ (derivedPushforwardExchange_fac H U hUf hU L).symm
  let N := ((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj L
  let γ := (qcPullback g).mapDerivedCategoryFactors.hom.app N
  let gN := ((qcPullback g).mapHomologicalComplex (.up ℤ)).obj N
  let sq := (NatTrans.mapHomologicalComplex (qcPullbackSquareIso f g f' g' H.w.symm).hom (.up ℤ)).app N
  let ε := ((qcPullback g').mapHomologicalComplex (.up ℤ)).map
    ((qcPullbackPushforwardAdjunction f).mapComplexes.counit.app L)
  let γ' := (qcPullback g').mapDerivedCategoryFactors.inv.app L
  -- the component through the adjunctions, with the square and the counit on complexes
  have h₁ : θ.app (DerivedCategory.Q.obj N) ≫
      G'.map ((derivedPullback f hV hVcov).map ((derivedPushforwardUnit f U hUf).app L) ≫
        adj.counit.app (DerivedCategory.Q.obj L)) =
      (derivedPullback f' hV' hV'cov).map γ ≫ (derivedPullbackCounit f' hV' hV'cov).app gN ≫
        DerivedCategory.Q.map (sq ≫ ε) ≫ γ' := by
    rw [derivedPullbackPushforwardAdjunction_counit_app]
    have hn := (qcPullback g').mapDerivedCategoryFactors.hom.naturality
      ((qcPullbackPushforwardAdjunction f).mapComplexes.counit.app L)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hn
    have he : G'.map (DerivedCategory.Q.map
        ((qcPullbackPushforwardAdjunction f).mapComplexes.counit.app L)) =
        (qcPullback g').mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map ε ≫ γ' :=
      (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
        ((qcPullback g').mapDerivedCategoryFactors.hom_inv_id_app L).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ γ') hn).trans (Category.assoc _ _ _))))
    rw [G'.map_comp, he]
    erw [reassoc_of% (hθ N)]
    rw [DerivedCategory.Q.map_comp]
    simp only [Category.assoc]
    rfl
  have h₂ := adj'.unit.naturality γ
  have h₃ := derivedPullbackPushforwardAdjunction_unit_app f' hV' hV'cov
    (fun i ↦ g' ⁻¹ᵁ U i) (isAffineOpen_finsetInf_preimage_inf H U hUf) hU' gN
  have h₄ := (derivedPushforwardUnit f' (fun i ↦ g' ⁻¹ᵁ U i)
    (isAffineOpen_finsetInf_preimage_inf H U hUf)).naturality (sq ≫ ε)
  have h₅ : (qcPullbackPushforwardAdjunction f').mapComplexes.unit.app gN ≫
      ((qcPushforward f').mapHomologicalComplex (.up ℤ)).map (sq ≫ ε) =
      (NatTrans.mapHomologicalComplex (qcBaseChangeMap f g f' g' H.w.symm) (.up ℤ)).app L :=
    HomologicalComplex.hom_ext _ _ fun n ↦ qcUnit_comp_squareIso_comp_counit H.w.symm (L.X n)
  have hθ' := θ.naturality ((derivedPushforwardUnit f U hUf).app L)
  have hu := adj'.unit.naturality (G.map ((derivedPushforwardUnit f U hUf).app L))
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h₂ h₄ hθ' hu
  change G.map ((derivedPushforwardUnit f U hUf).app L) ≫ adj'.unit.app _ ≫
    R'.map (θ.app _ ≫ G'.map (adj.counit.app (DerivedCategory.Q.obj L))) = _
  erw [reassoc_of% hu]
  rw [← R'.map_comp]
  erw [reassoc_of% hθ', ← G'.map_comp]
  erw [h₁]
  rw [R'.map_comp, ← reassoc_of% h₂, R'.map_comp, R'.map_comp]
  erw [reassoc_of% h₃, ← reassoc_of% h₄]
  rw [← reassoc_of% (DerivedCategory.Q.map_comp _ _)]
  erw [h₅]

/-- **Flat base change for derived adjunctions**: the mate is an isomorphism at every object. -/
theorem isIso_unit_comp_derivedSquare_comp_counit
    (hθ : LiftsSquareIso hV hVcov hV' hV'cov H.w.symm θ)
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
    (A : DerivedCategory (qcProp X).FullSubcategory) :
    IsIso ((derivedPullbackPushforwardAdjunction f' hV' hV'cov (fun i ↦ g' ⁻¹ᵁ U i)
        (isAffineOpen_finsetInf_preimage_inf H U hUf) hU').unit.app
          ((qcPullback g).mapDerivedCategory.obj ((derivedPushforward f U hUf).obj A)) ≫
      (derivedPushforward f' (fun i ↦ g' ⁻¹ᵁ U i)
        (isAffineOpen_finsetInf_preimage_inf H U hUf)).map
        (θ.app ((derivedPushforward f U hUf).obj A) ≫ (qcPullback g').mapDerivedCategory.map
          ((derivedPullbackPushforwardAdjunction f hV hVcov U hUf hU).counit.app A))) := by
  have := isIso_derivedPushforwardExchange H U hUf hU hUi
  rw [unit_comp_derivedSquare_comp_counit H hV hVcov hV' hV'cov U hUf hU hU' hθ]
  infer_instance

section Square

/-- The map on complexes that a lift of the square isomorphism lifts. -/
def squareToDerived (w : g' ≫ f = f' ≫ g) :
    DerivedCategory.Q ⋙ (qcPullback g).mapDerivedCategory ⋙ derivedPullback f' hV' hV'cov ⟶
      ((qcPullback f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) ⋙
        (qcPullback g').mapDerivedCategory :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (qcPullback g).mapDerivedCategoryFactors.hom _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((qcPullback g).mapHomologicalComplex (.up ℤ))
      (derivedPullbackCounit f' hV' hV'cov) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      (NatTrans.mapHomologicalComplex (qcPullbackSquareIso f g f' g' w).hom (.up ℤ)) _ ≫
    Functor.whiskerLeft ((qcPullback f).mapHomologicalComplex (.up ℤ))
      (qcPullback g').mapDerivedCategoryFactors.inv ≫
    (Functor.associator _ _ _).inv

/-- The lift of the square isomorphism to derived inverse images. -/
def derivedSquare (w : g' ≫ f = f' ≫ g) :
    (qcPullback g).mapDerivedCategory ⋙ derivedPullback f' hV' hV'cov ⟶
      derivedPullback f hV hVcov ⋙ (qcPullback g').mapDerivedCategory :=
  have := isLeftDerivedFunctor_derivedPullback_comp f hV hVcov (qcPullback g').mapDerivedCategory
  (derivedPullback f hV hVcov ⋙ (qcPullback g').mapDerivedCategory).leftDerivedLift
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedPullbackCounit f hV hVcov) _)
    (HomologicalComplex.quasiIso _ (.up ℤ)) _ (squareToDerived hV' hV'cov w)

/-- The derived square lifts the square isomorphism. -/
theorem liftsSquareIso_derivedSquare (w : g' ≫ f = f' ≫ g) :
    LiftsSquareIso hV hVcov hV' hV'cov w (derivedSquare hV hVcov hV' hV'cov w) := fun N ↦ by
  have := isLeftDerivedFunctor_derivedPullback_comp f hV hVcov (qcPullback g').mapDerivedCategory
  have h := (derivedPullback f hV hVcov ⋙ (qcPullback g').mapDerivedCategory).leftDerived_fac_app
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedPullbackCounit f hV hVcov) _)
    (HomologicalComplex.quasiIso _ (.up ℤ)) _ (squareToDerived hV' hV'cov w) N
  simp only [squareToDerived, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.comp_id] at h
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
    (qcPullback g').mapDerivedCategoryFactors.hom.app _) h).trans ?_)
  simp only [Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The square map on complexes is invertible at K-flat complexes. -/
lemma isIso_squareToDerived_app (w : g' ≫ f = f' ≫ g)
    {N : CochainComplex (qcProp Y).FullSubcategory ℤ} (hN : qcKFlat Y N) :
    IsIso ((squareToDerived hV' hV'cov w).app N) := by
  have := isIso_derivedPullbackCounit_app f' hV' hV'cov (qcKFlat_pullback g hN)
  have (n : ℤ) : IsIso (((NatTrans.mapHomologicalComplex (qcPullbackSquareIso f g f' g' w).hom
      (.up ℤ)).app N).f n) :=
    (inferInstance : IsIso ((qcPullbackSquareIso f g f' g' w).hom.app (N.X n)))
  have := HomologicalComplex.Hom.isIso_of_components ((NatTrans.mapHomologicalComplex
    (qcPullbackSquareIso f g f' g' w).hom (.up ℤ)).app N)
  simp only [squareToDerived, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

/-- Every lift of the square isomorphism on K-flat complexes is the derived square. -/
theorem eq_derivedSquare_of_kFlat (w : g' ≫ f = f' ≫ g)
    (θ' : (qcPullback g).mapDerivedCategory ⋙ derivedPullback f' hV' hV'cov ⟶
      derivedPullback f hV hVcov ⋙ (qcPullback g').mapDerivedCategory)
    (h : ∀ N, qcKFlat Y N → θ'.app (DerivedCategory.Q.obj N) =
      (derivedSquare hV hVcov hV' hV'cov w).app (DerivedCategory.Q.obj N)) :
    θ' = derivedSquare hV hVcov hV' hV'cov w := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (qcProp Y).FullSubcategory (.up ℤ)) fun K ↦ ?_
  have h₁ := h _ (qcKFlat_kFlatReplacement hV K)
  have := quasiIso_kFlatReplacementToSections hV K
  have := quasiIso_toSectionsReplacement hV hVcov K
  have e : IsIso (DerivedCategory.Q.map ((kFlatReplacementToSections hV).app K) ≫
      inv (DerivedCategory.Q.map ((toSectionsReplacement hV).app K))) := inferInstance
  rw [← cancel_epi (((qcPullback g).mapDerivedCategory ⋙ derivedPullback f' hV' hV'cov).map
      (DerivedCategory.Q.map ((kFlatReplacementToSections hV).app K) ≫
        inv (DerivedCategory.Q.map ((toSectionsReplacement hV).app K))))]
  exact (θ'.naturality _).trans ((congrArg (· ≫ _) h₁).trans
    ((derivedSquare hV hVcov hV' hV'cov w).naturality _).symm)

/-- The derived square is an isomorphism. -/
theorem isIso_derivedSquare (w : g' ≫ f = f' ≫ g) :
    IsIso (derivedSquare hV hVcov hV' hV'cov w) := by
  let τ := derivedSquare hV hVcov hV' hV'cov w
  have hK (N : CochainComplex (qcProp Y).FullSubcategory ℤ) (hN : qcKFlat Y N) :
      IsIso (τ.app (DerivedCategory.Q.obj N)) := by
    have := isLeftDerivedFunctor_derivedPullback_comp f hV hVcov (qcPullback g').mapDerivedCategory
    have := isIso_derivedPullbackCounit_app f hV hVcov hN
    have h := (derivedPullback f hV hVcov ⋙ (qcPullback g').mapDerivedCategory).leftDerived_fac_app
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight (derivedPullbackCounit f hV hVcov) _)
      (HomologicalComplex.quasiIso _ (.up ℤ)) _ (squareToDerived hV' hV'cov w) N
    simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
      Category.id_comp] at h
    have := isIso_squareToDerived_app (f := f) (g' := g') hV' hV'cov w hN
    have : IsIso (τ.app (DerivedCategory.Q.obj N) ≫
        (qcPullback g').mapDerivedCategory.map ((derivedPullbackCounit f hV hVcov).app N)) := by
      refine (congrArg (fun x ↦ IsIso x) h).mpr ?_
      assumption
    exact IsIso.of_isIso_comp_right _
      ((qcPullback g').mapDerivedCategory.map ((derivedPullbackCounit f hV hVcov).app N))
  have (A : DerivedCategory (qcProp Y).FullSubcategory) : IsIso (τ.app A) := by
    have := Localization.essSurj DerivedCategory.Q
      (HomologicalComplex.quasiIso (qcProp Y).FullSubcategory (.up ℤ))
    let K := DerivedCategory.Q.objPreimage A
    have := quasiIso_kFlatReplacementToSections hV K
    have := quasiIso_toSectionsReplacement hV hVcov K
    exact (NatTrans.isIso_app_iff_of_iso τ
      ((asIso (DerivedCategory.Q.map ((kFlatReplacementToSections hV).app K))) ≪≫
        (asIso (DerivedCategory.Q.map ((toSectionsReplacement hV).app K))).symm ≪≫
        DerivedCategory.Q.objObjPreimageIso A)).1 (hK _ (qcKFlat_kFlatReplacement hV K))
  exact NatIso.isIso_of_isIso_app τ

end Square

end AlgebraicGeometry.Scheme.Modules
