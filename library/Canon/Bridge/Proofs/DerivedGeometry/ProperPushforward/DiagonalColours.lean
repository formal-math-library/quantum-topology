import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.ColourSquare
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalSquare
import Canon.Lemmas.DerivedGeometry.QCohPullback

/-!
# The square of the self-product of a map, on homotopy categories of sheaves

For `f : X ⟶ Y` the two projections of `fibreProduct f f` and `f` form, on homotopy categories of
sheaves, a monoidal square whose exchange maps are invertible when base change holds: the strict
square through the path replacement, moved along the equivalence of `X` with it.  The diagonal is
the map to `fibreProduct f f` with constant paths.

## Main definitions

* `DerivedGeometry.Prestack.selfDiagonal f`: the diagonal.

## Main results

* `DerivedGeometry.Prestack.exists_selfSquare`: the square.
* `DerivedGeometry.Prestack.nonempty_colourPullback_section`: a map after a section of it, so
  `DerivedGeometry.Prestack.nonempty_colourPullback_selfDiagonal_fst`, the first projection after
  the diagonal.
* `InfinityCat.Operators.isLeftAdjoint_colourFunctor_rightAdjoint`: on homotopy categories
  pushforward is a left adjoint when it is one of infinity-categories.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace InfinityCat.Operators

variable {C D E : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {g : D.total ⟶ E.total} (hf : IsSymmetricMonoidalFunctor C D f)
  (hg : IsSymmetricMonoidalFunctor D E g)

instance isMonoidal_colourMapComp {h : C.total ⟶ E.total} (hh : IsSymmetricMonoidalFunctor C E h)
    (e : f ≫ g = h) :
    NatTrans.IsMonoidal (colourMapComp hf hg hh e).hom := by
  rw [colourMapComp]
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((colourFunctorComp _ _ _ _ _).inv ≫ (colourFunctorCongr _ _ _).hom))

variable {D' : SymmetricMonoidalInfinityCategory.{u}} {f' : C.total ⟶ D'.total}
  {g' : D'.total ⟶ E.total} (hf' : IsSymmetricMonoidalFunctor C D' f')
  (hg' : IsSymmetricMonoidalFunctor D' E g')

set_option backward.isDefEq.respectTransparency false in
instance isMonoidal_colourStrictSquare (w : f ≫ g = f' ≫ g') :
    NatTrans.IsMonoidal (colourStrictSquare hf hg hf' hg' w).hom := by
  dsimp only [colourStrictSquare, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- A right adjoint of the functor of homotopy categories is a left adjoint, if the right adjoint
of infinity-categories is one. -/
theorem isLeftAdjoint_colourFunctor_rightAdjoint {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : Adjunction (underlyingFunctor hf) G) {R : underlyingQCat C ⟶ underlyingQCat D}
    (adjR : Adjunction G R)
    {Γ : Colours (isOperatorCategory_homotopyIndex D) ⥤
      Colours (isOperatorCategory_homotopyIndex C)}
    (adjC : colourMap hf ⊣ Γ) : Γ.IsLeftAdjoint := by
  let eC := (underlyingToColours C).asEquivalence
  let eD := (underlyingToColours D).asEquivalence
  let i : colourMap hf ≅ eC.inverse ⋙ HoCat.functor (underlyingFunctor hf) ⋙ eD.functor :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight eC.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (underlyingToColoursIso hf)
  let a := (eC.symm.toAdjunction.comp (Adjunction.homotopyCategoryAdjunction adj)).comp
    eD.toAdjunction
  let j : eD.inverse ⋙ HoCat.functor G ⋙ eC.functor ≅ Γ :=
    (a.ofNatIsoLeft ((Functor.associator _ _ _) ≪≫ i.symm)).rightAdjointUniq adjC
  have := (Adjunction.homotopyCategoryAdjunction adjR).isLeftAdjoint
  exact Functor.isLeftAdjoint_of_iso j

end InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k} (f : X ⟶ Y)

/-- The diagonal of `f`, with constant paths. -/
noncomputable abbrev selfDiagonal : X ⟶ fibreProduct f f :=
  fibreProduct.lift (𝟙 X) (𝟙 X) rfl

variable [Algebra ℚ k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pulling back along a map and then along a section of it changes nothing. -/
theorem nonempty_colourPullback_section {X T : Prestack k} {g : X ⟶ T} {h : T ⟶ X}
    (w : g ≫ h = 𝟙 X) : Nonempty (colourPullback hq h ⋙ colourPullback hq g ≅ 𝟭 _) := by
  have e : pullback h ≫ pullback g = pullback (𝟙 X) :=
    (pullback_comp _ _).symm.trans (congrArg pullback w)
  have h' : ofSymMon (isSymmetricMonoidalFunctor_pullback hq (𝟙 X)) = OperatorMap.id _ :=
    OperatorMap.ext' ((congrArg Cat.Hom.toFunctor
      (congrArg SSet.hoFunctor.map (pullback_id X))).trans
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)))
  exact ⟨colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq (𝟙 X)) e ≪≫
    colourFunctorCongr _ _ h' ≪≫ colourFunctorId _⟩

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- Pulling back along the first projection and then along the diagonal changes nothing. -/
theorem nonempty_colourPullback_selfDiagonal_fst :
    Nonempty (colourPullback hq (fibreProduct.fst f f) ⋙ colourPullback hq (selfDiagonal f) ≅
      𝟭 _) :=
  nonempty_colourPullback_section hq (fibreProduct.lift_fst _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **The square of the self-product.** -/
theorem exists_selfSquare
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adj : InfinityCat.Adjunction (qcatPullback hq f) G)
    {G' : underlyingQCat (qcohMonoidal hq (fibreProduct f f)) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adj' : InfinityCat.Adjunction (qcatPullback hq (fibreProduct.fst f f)) G')
    (hbc : IsExchangeEquivalence adj adj' (qcatPullback hq f)
      (qcatPullback hq (fibreProduct.snd f f)) (fibreProduct.pullbackTransformation f f))
    {G'' : underlyingQCat (qcohMonoidal hq (fibreProduct (pathReplacement.proj f) f)) ⟶
      underlyingQCat (qcohMonoidal hq (pathReplacement f))}
    (adj'' : InfinityCat.Adjunction
      (qcatPullback hq (fibreProduct.fst (pathReplacement.proj f) f)) G'')
    (hbc' : IsExchangeEquivalence adj adj'' (qcatPullback hq (pathReplacement.proj f))
      (qcatPullback hq (fibreProduct.snd (pathReplacement.proj f) f))
      (fibreProduct.pullbackTransformation (pathReplacement.proj f) f))
    {Γ p' q'} (adjπ : colourPullback hq f ⊣ Γ)
    (adjp : colourPullback hq (fibreProduct.fst f f) ⊣ p')
    (adjq : colourPullback hq (fibreProduct.snd f f) ⊣ q') :
    ∃ w : colourPullback hq f ⋙ colourPullback hq (fibreProduct.snd f f) ≅
        colourPullback hq f ⋙ colourPullback hq (fibreProduct.fst f f),
      NatTrans.IsMonoidal w.hom ∧ (∀ a, IsIso (adjπ.exchangeMap adjp w.inv a)) ∧
        ∀ a, IsIso (adjπ.exchangeMap adjq w.hom a) := by
  let hS := isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd (𝟙 Y) f)
  let S := colourPullback hq (fibreProduct.snd (𝟙 Y) f)
  let I := colourPullback hq (pathReplacement.incl f)
  have : S.IsEquivalence :=
    isEquivalence_colourMap hS (pathReplacement.isEquivalence_underlyingPullback_snd f)
  have hid' : pullback (fibreProduct.snd (𝟙 Y) f) ≫ pullback (pathReplacement.incl f) =
      pullback (𝟙 X) :=
    (pullback_comp _ _).symm.trans (congrArg pullback (pathReplacement.incl_snd f))
  have h : ofSymMon (isSymmetricMonoidalFunctor_pullback hq (𝟙 X)) = OperatorMap.id _ :=
    OperatorMap.ext' ((congrArg Cat.Hom.toFunctor
      (congrArg SSet.hoFunctor.map (pullback_id X))).trans
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)))
  let SI : S ⋙ I ≅ 𝟭 _ :=
    colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq (𝟙 X)) hid' ≪≫
      colourFunctorCongr _ _ h ≪≫ colourFunctorId _
  have : I.IsEquivalence := by
    have := Functor.isEquivalence_of_iso SI.symm
    exact Functor.isEquivalence_of_comp_left S I
  let c := colourMapComp (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj f))
    (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.incl f))
    (isSymmetricMonoidalFunctor_pullback hq f)
    ((pullback_comp _ _).symm.trans (congrArg pullback (pathReplacement.incl_proj f)))
  let v : colourPullback hq (pathReplacement.proj f) ⋙ I ≅ (colourPullback hq f ⋙ S) ⋙ I :=
    c ≪≫ (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ SI.symm ≪≫
      (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal v.hom := by
    have h₁ : NatTrans.IsMonoidal c.hom := isMonoidal_colourMapComp _ _ _ _
    have h₂ : NatTrans.IsMonoidal SI.hom := by
      dsimp only [SI, Iso.trans_hom]
      have := isMonoidal_colourMapComp hS
        (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.incl f))
        (isSymmetricMonoidalFunctor_pullback hq (𝟙 X)) hid'
      infer_instance
    have h₃ : NatTrans.IsMonoidal SI.inv := inferInstance
    dsimp only [v, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  let u := NatIso.ofComponents
    (fun a => I.preimageIso (v.app a))
    (fun {a b} z => I.map_injective (by simpa using v.hom.naturality z))
  have hu : Functor.whiskerRight u.hom I = v.hom := by
    ext a
    simp [u]
  have : NatTrans.IsMonoidal (Functor.whiskerRight u.hom I) := hu ▸ inferInstance
  have := ProperPushforward.isMonoidal_of_whiskerRight_faithful u.hom I
  let θ₀ := colourMapComp hS
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.toPathReplacement f f))
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd f f))
    ((pullback_comp _ _).symm.trans
      (congrArg pullback (fibreProduct.toPathReplacement_snd f f)))
  have : NatTrans.IsMonoidal θ₀.hom := isMonoidal_colourMapComp _ _ _ _
  let θ := θ₀.symm
  have : NatTrans.IsMonoidal θ.hom := inferInstanceAs (NatTrans.IsMonoidal θ₀.inv)
  have : NatTrans.IsMonoidal (colourSquare hq f f).hom :=
    isMonoidal_colourStrictSquare _ _ _ _ _
  have := adjπ.isLeftAdjoint
  have := adjq.isLeftAdjoint
  have : (colourPullback hq (pathReplacement.proj f)).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso u.symm
  have : (colourPullback hq (fibreProduct.toPathReplacement f f)).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (Functor.isoWhiskerLeft S.asEquivalence.inverse θ ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight S.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)
  let adjπ' := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (colourPullback hq (pathReplacement.proj f))
  let adjr := CategoryTheory.Adjunction.ofIsLeftAdjoint
    (colourPullback hq (fibreProduct.toPathReplacement f f))
  exact ProperPushforward.exists_square_of_equivalence adjπ adjπ' adjp adjq adjr u θ
    (colourSquare hq f f)
    (isIso_exchangeMap_fst hq f f adj adj' hbc adjπ' adjp)
    (isIso_exchangeMap_toPathReplacement hq f f adj adj'' hbc' adjπ adjr)

end DerivedGeometry.Prestack
