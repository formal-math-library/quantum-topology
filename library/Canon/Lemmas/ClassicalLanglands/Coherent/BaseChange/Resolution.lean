import Canon.Lemmas.ClassicalLanglands.Coherent.BaseChange.Derived

/-!
# Maps between right derived functors on resolutions

Let `P`, `S`, `T`, `G` be additive functors of abelian categories with `P ⋙ S ≅ T ⋙ G` and `G` exact.
A map `M ⟶ P N` induces a map from `R S (M[0])` to the image of `R T (N[0])` under `G`. If complexes
`K` and `L` resolve `M` and `N` and `K ⟶ P L` lifts the given map, then it is the map of complexes
`S K ⟶ G (T L)`.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]

section Resolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {P : D ⥤ C} [P.Additive] {M : C} {N : D} (u : M ⟶ P.obj N) {K : CochainComplex.Plus C}
  {L : CochainComplex.Plus D} {hM : CochainComplex.plus C ((CochainComplex.singleFunctor C 0).obj M)}
  {hN : CochainComplex.plus D ((CochainComplex.singleFunctor D 0).obj N)}
  (a : (⟨_, hM⟩ : CochainComplex.Plus C) ⟶ K) (b : (⟨_, hN⟩ : CochainComplex.Plus D) ⟶ L)
  (θ : K ⟶ P.mapCochainComplexPlus.obj L)

/-- A lift of a map `M ⟶ P N` to resolutions is a lift in the homotopy category. -/
lemma quotient_map_comp_eq
    (hθ : a.hom.f 0 ≫ θ.hom.f 0 = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
      u ≫ P.map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv ≫ b.hom.f 0)) :
    (HomotopyCategory.Plus.quotient C).map a ≫ (HomotopyCategory.Plus.quotient C).map θ =
      (HomotopyCategory.Plus.singleFunctor C 0).map u ≫
        (mapHomotopyCategoryPlusSingleFunctorIso P).inv.app N ≫
          P.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient D).map b) := by
  apply (HomotopyCategory.Plus.ι C).map_injective
  simp only [Functor.map_comp]
  have e₁ : (HomotopyCategory.Plus.ι C).map
      ((mapHomotopyCategoryPlusSingleFunctorIso P).inv.app N) =
      (HomotopyCategory.quotient C (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.app N) := by
    simp only [mapHomotopyCategoryPlusSingleFunctorIso]
    simp
    exact Category.comp_id _
  rw [e₁]
  change (HomotopyCategory.quotient C (.up ℤ)).map a.hom ≫
      (HomotopyCategory.quotient C (.up ℤ)).map θ.hom =
    (HomotopyCategory.quotient C (.up ℤ)).map ((CochainComplex.singleFunctor C 0).map u) ≫
      (HomotopyCategory.quotient C (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.app N) ≫
        (HomotopyCategory.quotient C (.up ℤ)).map ((P.mapHomologicalComplex _).map b.hom)
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (HomologicalComplex.from_single_hom_ext ?_)
  simp only [HomologicalComplex.comp_f, hθ]
  simp [CochainComplex.singleFunctor, CochainComplex.singleFunctors,
    HomologicalComplex.single_map_f_self]

section

variable {E : Type u₃} [Category.{v₃} E] [Abelian E] {E' : Type u₄} [Category.{v₄} E'] [Abelian E']
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} E]
  [HasDerivedCategory.{w₄} E'] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E']
  {S : C ⥤ E} [S.Additive] {T : D ⥤ E'} [T.Additive] {G : E' ⥤ E} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : P ⋙ S ≅ T ⋙ G)

/-- The map `R S (M[0]) ⟶ G (R T (N[0]))` induced by `u : M ⟶ P N` and `P ⋙ S ≅ T ⋙ G` for an
exact functor `G`, on resolutions of `M` and `N` with a map lifting `u`. -/
theorem unit_map_mapDerivedCategory [IsIso (rightDerivedPlusCompHom e)]
    [IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map a))]
    [IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map b))]
    (hθ : a.hom.f 0 ≫ θ.hom.f 0 = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫
      u ≫ P.map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv ≫ b.hom.f 0)) :
    ((DerivedCategory.quotientCompQhIso E).inv.app _ ≫ DerivedCategory.Plus.ι.map
        (S.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
          S.rightDerivedFunctorPlus.map (CategoryTheory.inv
            (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient C).map a))))) ≫
      DerivedCategory.Plus.ι.map
          (S.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map u ≫
              P.toRightDerivedPlusSingle.app N) ≫
            (CategoryTheory.inv (rightDerivedPlusCompHom e)).app _ ≫
            (rightDerivedPlusCompHom (Iso.refl (T ⋙ G))).app _) ≫
        G.rightDerivedPlusIsoMapDerivedCategory.hom.app _ =
      DerivedCategory.Q.map ((S.mapHomologicalComplex _).map θ.hom ≫
          (NatTrans.mapHomologicalComplex e.hom _).app L.obj) ≫
        G.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex _).obj L.obj) ≫
          G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso E').inv.app _ ≫
            DerivedCategory.Plus.ι.map
              (T.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient D).obj L) ≫
                T.rightDerivedFunctorPlus.map (CategoryTheory.inv
                  (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map b))))) := by
  let H := T ⋙ G
  let K' := (HomotopyCategory.Plus.quotient C).obj K
  let L' := (HomotopyCategory.Plus.quotient D).obj L
  let a' := (HomotopyCategory.Plus.quotient C).map a
  let b' := (HomotopyCategory.Plus.quotient D).map b
  let θ' := (HomotopyCategory.Plus.quotient C).map θ
  have h1 := unit_map_toRightDerivedPlusSingle e u a' b' θ' (quotient_map_comp_eq u a b θ hθ)
  have h2 : H.rightDerivedFunctorPlusUnit.app L' ≫
      H.rightDerivedFunctorPlus.map (CategoryTheory.inv (DerivedCategory.Plus.Qh.map b')) ≫
        (rightDerivedPlusCompHom (Iso.refl H)).app _ =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusCompIso (Iso.refl H)).inv.app L') ≫
        G.rightDerivedFunctorPlusUnit.app (T.mapHomotopyCategoryPlus.obj L') ≫
          G.rightDerivedFunctorPlus.map (T.rightDerivedFunctorPlusUnit.app L' ≫
            T.rightDerivedFunctorPlus.map
              (CategoryTheory.inv (DerivedCategory.Plus.Qh.map b'))) := by
    rw [(rightDerivedPlusCompHom (Iso.refl H)).naturality,
      reassoc_of% (unit_rightDerivedPlusCompHom (Iso.refl H) L')]
    simp only [Functor.comp_map, Functor.map_comp]
  have h3 := unit_rightDerivedPlusIsoMapDerivedCategory G (T.mapHomotopyCategoryPlus.obj L')
  let eL := T.rightDerivedFunctorPlusUnit.app L' ≫
    T.rightDerivedFunctorPlus.map (CategoryTheory.inv (DerivedCategory.Plus.Qh.map b'))
  have h4 := G.rightDerivedPlusIsoMapDerivedCategory.hom.naturality eL
  let x : S.mapHomotopyCategoryPlus.obj K' ⟶
      G.mapHomotopyCategoryPlus.obj (T.mapHomotopyCategoryPlus.obj L') :=
    (S.mapHomotopyCategoryPlus.map θ' ≫ (mapHomotopyCategoryPlusCompIso e).hom.app L') ≫
      (mapHomotopyCategoryPlusCompIso (Iso.refl H)).inv.app L'
  have h5 : S.rightDerivedFunctorPlusUnit.app K' ≫
      S.rightDerivedFunctorPlus.map (CategoryTheory.inv (DerivedCategory.Plus.Qh.map a') ≫
        (DerivedCategory.Plus.singleFunctor C 0).map u ≫ P.toRightDerivedPlusSingle.app N) ≫
      (CategoryTheory.inv (rightDerivedPlusCompHom e)).app _ ≫
      (rightDerivedPlusCompHom (Iso.refl H)).app _ =
        DerivedCategory.Plus.Qh.map x ≫ G.rightDerivedFunctorPlusUnit.app _ ≫
          G.rightDerivedFunctorPlus.map eL := by
    rw [Functor.map_comp]
    simp only [Category.assoc]
    erw [reassoc_of% h1]
    simp only [x, Functor.map_comp, Category.assoc]
    erw [h2]
  have h6 {M : HomotopyCategory.Plus E}
      (y : M ⟶ G.mapHomotopyCategoryPlus.obj (T.mapHomotopyCategoryPlus.obj L')) :
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Qh.map y ≫
          G.rightDerivedFunctorPlusUnit.app _ ≫ G.rightDerivedFunctorPlus.map eL) ≫
        G.rightDerivedPlusIsoMapDerivedCategory.hom.app _ =
      DerivedCategory.Qh.map y.hom ≫ G.mapDerivedCategoryFactorsh.inv.app _ ≫
        G.mapDerivedCategory.map (DerivedCategory.Plus.ι.map eL) := by
    rw [Functor.map_comp DerivedCategory.Plus.ι, Functor.map_comp DerivedCategory.Plus.ι,
      Category.assoc, Category.assoc]
    refine congrArg (DerivedCategory.Qh.map y.hom ≫ ·) ?_
    erw [h4, reassoc_of% h3]
    simp only [DerivedCategory.Plus.QhCompιIsoιCompQh, Iso.refl_hom, Iso.refl_inv,
      NatTrans.id_app]
    erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hr : ((mapHomotopyCategoryPlusCompIso (Iso.refl H)).inv.app L').hom = 𝟙 _ :=
    (congrArg (HomotopyCategory.quotient E (.up ℤ)).map
      (HomologicalComplex.hom_ext _ (𝟙 _) fun _ ↦ rfl)).trans (Functor.map_id _ _)
  obtain ⟨y, hy⟩ : ∃ y, y = (S.mapHomologicalComplex _).map θ.hom ≫
    (NatTrans.mapHomologicalComplex e.hom _).app L.obj := ⟨_, rfl⟩
  have hx : x.hom = (HomotopyCategory.quotient _ _).map y := by
    refine (congrArg ((S.mapHomotopyCategoryPlus.map θ' ≫
      (mapHomotopyCategoryPlusCompIso e).hom.app L').hom ≫ ·) hr).trans ((Category.comp_id _).trans ?_)
    rw [hy, Functor.map_comp]
    rfl
  rw [← hy]
  simp only [Category.assoc, ← Functor.map_comp_assoc]
  refine (congrArg ((DerivedCategory.quotientCompQhIso _).inv.app _ ≫ ·)
    ((congrArg (fun t ↦ DerivedCategory.Plus.ι.map t ≫
      G.rightDerivedPlusIsoMapDerivedCategory.hom.app _) h5).trans (h6 x))).trans ?_
  rw [hx, Functor.map_comp]
  have h7 := G.mapDerivedCategoryFactorsh_hom_app
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj)
  let M := (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj
  have h8 : (DerivedCategory.quotientCompQhIso E).inv.app
      ((G.mapHomologicalComplex _).obj M) ≫ G.mapDerivedCategoryFactorsh.inv.app
        ((HomotopyCategory.quotient _ _).obj M) =
      G.mapDerivedCategoryFactors.inv.app M ≫
        G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso _).inv.app M) := by
    have e2 : DerivedCategory.Qh.map ((G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app M)
        = 𝟙 _ := DerivedCategory.Qh.map_id _
    rw [← cancel_mono (G.mapDerivedCategoryFactorsh.hom.app _), Category.assoc,
      Iso.inv_hom_id_app, h7, e2]
    simp [← Functor.map_comp_assoc, M]
    erw [Category.comp_id]
  have h9 := DerivedCategory.quotientCompQhIso_inv_naturality y
  rw [Functor.map_comp]
  refine Eq.trans ?_ (congrArg (DerivedCategory.Q.map y ≫ ·)
    ((congrArg (· ≫ G.mapDerivedCategory.map (DerivedCategory.Plus.ι.map eL)) h8).trans
      ((Category.assoc _ _ _).trans ?_)))
  · erw [← reassoc_of% h9]
    simp only [eL, Functor.map_comp, Category.assoc]
    rfl
  · simp [eL, M, Functor.map_comp]

end

end Resolution

end CategoryTheory.Functor
