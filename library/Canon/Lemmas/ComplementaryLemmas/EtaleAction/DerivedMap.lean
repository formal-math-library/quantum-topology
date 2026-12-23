import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Maps between right derived functors over an exact functor

Let `E : C ⥤ C'` be an exact functor that sends injective objects to injective objects. A natural
transformation `α : S ⟶ E ⋙ S'` of additive functors gives maps `RⁿS(X) ⟶ RⁿS'(E X)`.

## Main definitions

* `ComplementaryLemmas.EtaleAction.mapResolution`: the image of an injective resolution.
* `ComplementaryLemmas.EtaleAction.derivedMap`: the maps of derived functors.

## Main results

* `ComplementaryLemmas.EtaleAction.derivedMap_app_eq`: any injective resolution computes them.
* `ComplementaryLemmas.EtaleAction.derivedMap_comp_app`: they respect composition.
* `ComplementaryLemmas.EtaleAction.toRightDerivedZero_derivedMap`: in degree `0` they extend `α`.
-/

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.EtaleAction

variable {C C' C'' D : Type*} [Category* C] [Category* C'] [Category* C''] [Category* D]
  [Abelian C] [Abelian C'] [Abelian C''] [Abelian D]

/-- The image of an injective resolution under an exact functor that preserves injective objects. -/
abbrev mapResolution (E : C ⥤ C') [E.Additive] [E.PreservesHomology] [E.PreservesInjectiveObjects]
    {X : C} (I : InjectiveResolution X) : InjectiveResolution (E.obj X) where
  cocomplex := (E.mapHomologicalComplex _).obj I.cocomplex
  injective n := E.injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex _ _ _).inv.app _ ≫
    (E.mapHomologicalComplex _).map I.ι
  quasiIso := inferInstance

theorem mapResolution_ι_f_zero (E : C ⥤ C') [E.Additive] [E.PreservesHomology]
    [E.PreservesInjectiveObjects] {X : C} (I : InjectiveResolution X) :
    (mapResolution E I).ι.f 0 = E.map (I.ι.f 0) := by
  simp
  exact Category.id_comp _

variable [HasInjectiveResolutions C] [HasInjectiveResolutions C'] [HasInjectiveResolutions C'']
  (E : C ⥤ C') [E.Additive] [E.PreservesHomology] [E.PreservesInjectiveObjects]
  {S : C ⥤ D} {S' : C' ⥤ D} [S.Additive] [S'.Additive] (α : S ⟶ E ⋙ S') (n : ℕ)

/-- The map `α` on a complex, term by term. -/
@[simps]
def complexMap (K : CochainComplex C ℕ) : (S.mapHomologicalComplex _).obj K ⟶
    (S'.mapHomologicalComplex _).obj ((E.mapHomologicalComplex _).obj K) where
  f i := α.app (K.X i)
  comm' i j _ := (α.naturality (K.d i j)).symm

/-- The map on the `n`-th cohomology of a resolution. -/
def resolutionMap {X : C} (I : InjectiveResolution X) :
    (S.rightDerived n).obj X ⟶ (S'.rightDerived n).obj (E.obj X) :=
  (I.isoRightDerivedObj S n).hom ≫
    (HomologicalComplex.homologyFunctor D _ n).map (complexMap E α I.cocomplex) ≫
      ((mapResolution E I).isoRightDerivedObj S' n).inv

theorem resolutionMap_naturality {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X)
    (J : InjectiveResolution Y) : (S.rightDerived n).map f ≫ resolutionMap E α n J =
      resolutionMap E α n I ≫ (S'.rightDerived n).map (E.map f) := by
  have hφ := InjectiveResolution.desc_commutes_zero f J I
  set φ := InjectiveResolution.desc f J I
  have hE : (mapResolution E I).ι.f 0 ≫ ((E.mapHomologicalComplex _).map φ).f 0 =
      E.map f ≫ (mapResolution E J).ι.f 0 := by
    rw [mapResolution_ι_f_zero, mapResolution_ι_f_zero]
    exact (E.map_comp _ _).symm.trans ((congrArg E.map hφ).trans (E.map_comp _ _))
  have hc : (S.mapHomologicalComplex _).map φ ≫ complexMap E α J.cocomplex =
      complexMap E α I.cocomplex ≫
        (S'.mapHomologicalComplex _).map ((E.mapHomologicalComplex _).map φ) := by
    ext i
    exact α.naturality (φ.f i)
  rw [resolutionMap, resolutionMap,
    InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f I J φ hφ, Category.assoc,
    Category.assoc, InjectiveResolution.isoRightDerivedObj_inv_naturality (E.map f)
      (mapResolution E I) (mapResolution E J) ((E.mapHomologicalComplex _).map φ) hE]
  dsimp only [Functor.comp_map]
  rw [← Functor.map_comp_assoc, hc, Functor.map_comp_assoc]

/-- The maps `RⁿS(X) ⟶ RⁿS'(E X)` that `α` gives. -/
def derivedMap : S.rightDerived n ⟶ E ⋙ S'.rightDerived n where
  app X := resolutionMap E α n (injectiveResolution X)
  naturality _ _ f := resolutionMap_naturality E α n f _ _

/-- Any injective resolution computes `derivedMap`. -/
theorem derivedMap_app_eq {X : C} (I : InjectiveResolution X) :
    (derivedMap E α n).app X = resolutionMap E α n I := by
  have h := resolutionMap_naturality E α n (𝟙 X) (injectiveResolution X) I
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- Over a functor with a natural transformation from the identity, the map is one of derived
functors. -/
theorem derivedMap_app_of_id {E₂ : C ⥤ C} [E₂.Additive] [E₂.PreservesHomology]
    [E₂.PreservesInjectiveObjects] (η : 𝟭 C ⟶ E₂) (β : S ⟶ E₂ ⋙ S)
    (hβ : ∀ X, β.app X = S.map (η.app X)) (X : C) :
    (derivedMap E₂ β n).app X = (S.rightDerived n).map (η.app X) := by
  let I := injectiveResolution X
  let φ : I.cocomplex ⟶ (mapResolution E₂ I).cocomplex :=
    { f i := η.app (I.cocomplex.X i)
      comm' i j _ := (η.naturality (I.cocomplex.d i j)).symm }
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality (η.app X) I (mapResolution E₂ I) φ
    (by
      rw [mapResolution_ι_f_zero]
      exact η.naturality (I.ι.f 0)) S n
  change resolutionMap _ _ n I = _
  have hβ' : complexMap E₂ β I.cocomplex = (S.mapHomologicalComplex _).map φ := by
    ext i
    exact hβ _
  rw [resolutionMap, hβ', ← cancel_mono ((mapResolution E₂ I).isoRightDerivedObj S n).hom, h,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The maps of derived functors respect composition. -/
theorem derivedMap_comp_app {E' : C' ⥤ C''} [E'.Additive] [E'.PreservesHomology]
    [E'.PreservesInjectiveObjects] {S'' : C'' ⥤ D} [S''.Additive] (α' : S' ⟶ E' ⋙ S'')
    {E₂ : C ⥤ C''} [E₂.Additive] [E₂.PreservesHomology] [E₂.PreservesInjectiveObjects]
    (η : E ⋙ E' ⟶ E₂) (β : S ⟶ E₂ ⋙ S'')
    (hβ : ∀ X, β.app X = α.app X ≫ α'.app (E.obj X) ≫ S''.map (η.app X)) (X : C) :
    (derivedMap E₂ β n).app X = (derivedMap E α n).app X ≫ (derivedMap E' α' n).app (E.obj X) ≫
      (S''.rightDerived n).map (η.app X) := by
  let I := injectiveResolution X
  let J := mapResolution E' (mapResolution E I)
  let φ : J.cocomplex ⟶ (mapResolution E₂ I).cocomplex :=
    { f i := η.app (I.cocomplex.X i)
      comm' i j _ := (η.naturality (I.cocomplex.d i j)).symm }
  have h := InjectiveResolution.isoRightDerivedObj_inv_naturality (η.app X) J (mapResolution E₂ I) φ
    (by
      rw [mapResolution_ι_f_zero, mapResolution_ι_f_zero, mapResolution_ι_f_zero]
      exact η.naturality (I.ι.f 0)) S'' n
  have hβ' : complexMap E₂ β I.cocomplex = complexMap E α I.cocomplex ≫
      complexMap E' α' (mapResolution E I).cocomplex ≫ (S''.mapHomologicalComplex _).map φ := by
    ext i
    exact hβ _
  rw [derivedMap_app_eq E' α' n (mapResolution E I)]
  change resolutionMap _ _ n I = resolutionMap _ _ n I ≫ _
  rw [resolutionMap, resolutionMap, resolutionMap, hβ']
  simp only [Category.assoc, Functor.map_comp, Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h.symm))

/-- In degree `0` the map of derived functors extends `α`. -/
theorem toRightDerivedZero_derivedMap (X : C) :
    S.toRightDerivedZero.app X ≫ (derivedMap E α 0).app X =
      α.app X ≫ S'.toRightDerivedZero.app (E.obj X) := by
  let I := injectiveResolution X
  have hι : (mapResolution E I).toRightDerivedZero' S' ≫ HomologicalComplex.iCycles _ 0 =
      S'.map (E.map (I.ι.f 0)) :=
    ((mapResolution E I).toRightDerivedZero'_comp_iCycles S').trans
      (congrArg S'.map (mapResolution_ι_f_zero E I))
  have h : I.toRightDerivedZero' S ≫ HomologicalComplex.cyclesMap (complexMap E α I.cocomplex) 0 =
      α.app X ≫ (mapResolution E I).toRightDerivedZero' S' := by
    rw [← cancel_mono (HomologicalComplex.iCycles _ _), Category.assoc,
      HomologicalComplex.cyclesMap_i, InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
    exact (α.naturality (I.ι.f 0)).trans
      ((congrArg (α.app X ≫ ·) hι.symm).trans (Category.assoc _ _ _).symm)
  rw [derivedMap_app_eq E α 0 I, I.toRightDerivedZero_eq, (mapResolution E I).toRightDerivedZero_eq,
    resolutionMap, ← reassoc_of% h]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc (I.isoRightDerivedObj S 0) _)).trans ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (HomologicalComplex.homologyπ_naturality (complexMap E α I.cocomplex) 0)).trans
      (Category.assoc _ _ _))

section Coefficients

variable {B : Type*} [Category* B] {K : B ⥤ C} {K' : B ⥤ C'} {K'' : B ⥤ C''}

/-- The maps `RⁿS(K A) ⟶ RⁿS'(K' A)` for coefficients `K`, `K'` with a natural map
`E (K A) ⟶ K' A`. -/
def coefficientMap (c : K ⋙ E ⟶ K') : K ⋙ S.rightDerived n ⟶ K' ⋙ S'.rightDerived n where
  app A := (derivedMap E α n).app (K.obj A) ≫ (S'.rightDerived n).map (c.app A)
  naturality A A' f := by
    have h := (derivedMap E α n).naturality (K.map f)
    have h' := c.naturality f
    dsimp only [Functor.comp_map, Functor.comp_obj] at h h' ⊢
    rw [reassoc_of% h, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h']

theorem coefficientMap_app_of_id {E₂ : C ⥤ C} [E₂.Additive] [E₂.PreservesHomology]
    [E₂.PreservesInjectiveObjects] (η : 𝟭 C ⟶ E₂) (β : S ⟶ E₂ ⋙ S)
    (hβ : ∀ X, β.app X = S.map (η.app X)) (c : K ⋙ E₂ ⟶ K) (A : B)
    (hc : η.app (K.obj A) ≫ c.app A = 𝟙 _) : (coefficientMap E₂ β n c).app A = 𝟙 _ := by
  change (derivedMap E₂ β n).app (K.obj A) ≫ (S.rightDerived n).map (c.app A) = _
  rw [derivedMap_app_of_id n η β hβ, ← Functor.map_comp, hc, CategoryTheory.Functor.map_id]
  rfl

theorem coefficientMap_comp_app {E' : C' ⥤ C''} [E'.Additive] [E'.PreservesHomology]
    [E'.PreservesInjectiveObjects] {S'' : C'' ⥤ D} [S''.Additive] (α' : S' ⟶ E' ⋙ S'')
    {E₂ : C ⥤ C''} [E₂.Additive] [E₂.PreservesHomology] [E₂.PreservesInjectiveObjects]
    (η : E ⋙ E' ⟶ E₂) (β : S ⟶ E₂ ⋙ S'')
    (hβ : ∀ X, β.app X = α.app X ≫ α'.app (E.obj X) ≫ S''.map (η.app X)) (c : K ⋙ E ⟶ K')
    (c' : K' ⋙ E' ⟶ K'') (c₂ : K ⋙ E₂ ⟶ K'') (A : B)
    (hc : η.app (K.obj A) ≫ c₂.app A = E'.map (c.app A) ≫ c'.app A) :
    (coefficientMap E₂ β n c₂).app A =
      (coefficientMap E α n c).app A ≫ (coefficientMap E' α' n c').app A := by
  have h := (derivedMap E' α' n).naturality (c.app A)
  dsimp only [coefficientMap, Functor.comp_map, Functor.comp_obj] at h ⊢
  rw [derivedMap_comp_app E α n α' η β hβ, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, hc, reassoc_of% h, ← Functor.map_comp]

theorem toRightDerivedZero_coefficientMap (c : K ⋙ E ⟶ K') (A : B) :
    S.toRightDerivedZero.app (K.obj A) ≫ (coefficientMap E α 0 c).app A =
      (α.app (K.obj A) ≫ S'.map (c.app A)) ≫ S'.toRightDerivedZero.app (K'.obj A) := by
  have h := toRightDerivedZero_derivedMap E α (K.obj A)
  have h' := S'.toRightDerivedZero.naturality (c.app A)
  dsimp only [coefficientMap, Functor.comp_obj] at h h' ⊢
  rw [reassoc_of% h, Category.assoc, h']

end Coefficients

end ComplementaryLemmas.EtaleAction
