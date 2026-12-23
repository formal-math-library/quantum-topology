import Canon.Lemmas.EtaleDuality.Purity
import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal

/-!
# Smooth base change and the affine line

Let `α` be a natural transformation between left exact functors on the complexes of étale sheaves on
a noetherian scheme, whose cohomology commutes with direct sums of sheaves. If `α` is an isomorphism
for the direct images of complexes on geometric points, then it is one for all complexes. We apply
this to base change maps and to the units of the adjunctions of inverse and direct image.

## Main results

* `EtaleComplex.isIso_app_of_geometricPoints`: natural transformations.
* `EtaleComplex.isIso_baseChange_of_smooth`: direct images commute with smooth base change if those
  from geometric points do.
* `EtaleComplex.isIso_unit_affineSpace`: every complex is the direct image of its inverse image on
  the affine line, if this holds over geometric points.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

/-- A natural transformation is an isomorphism at direct summands of objects where it is one. -/
theorem isIso_app_of_retract {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (α : F ⟶ G)
    {X Y : C} (r : Retract X Y) (h : IsIso (α.app Y)) : IsIso (α.app X) :=
  (MorphismProperty.isomorphisms _).of_retract (NatTrans.retractArrowApp α r) h

section Single

variable {C D E : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [Category* D] [Abelian D]
  [HasDerivedCategory D] [Category* E] [Abelian E] [HasDerivedCategory E]

attribute [local instance] commShiftRightDerivedFunctorPlus in
/-- The right derived functor of `F` at an injective object is the value of `F`. -/
theorem nonempty_rightDerivedFunctorPlus_single_iso [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (I : C) [Injective I] (n : ℤ) :
    Nonempty (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C n).obj I) ≅
      (Plus.singleFunctor D n).obj (F.obj I)) := by
  let K := (HomotopyCategory.Plus.singleFunctor C 0).obj I
  have hK (i : ℤ) : Injective (K.obj.as.X i) := by
    obtain rfl | hi := eq_or_ne i 0
    · exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 I).symm ‹_›
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 I i hi).injective
  have := F.isIso_rightDerivedUnit_of_injective hK
  have : IsIso (F.toRightDerivedPlusSingle.app I) := IsIso.comp_isIso'
    (Functor.map_isIso Plus.Qh (F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app I)) this
  exact ⟨F.rightDerivedFunctorPlus.mapIso
      (((Plus.singleFunctors C).shiftIso (-n) n 0 (by simp)).app I).symm ≪≫
    (F.rightDerivedFunctorPlus.commShiftIso (-n)).app _ ≪≫
      (shiftFunctor _ (-n)).mapIso (asIso (F.toRightDerivedPlusSingle.app I)).symm ≪≫
        ((Plus.singleFunctors D).shiftIso (-n) n 0 (by simp)).app _⟩

variable {J : Type*} [Category* J] (F : Plus C ⥤ Plus D) (G : Plus D ⥤ Plus E) (m n : ℤ)

/-- The cohomology of a composition with a functor that commutes with cohomology. -/
theorem preservesColimitsOfShape_comp_of_homology {H : D ⥤ E} [PreservesColimitsOfShape J H]
    [PreservesColimitsOfShape J (Plus.singleFunctor C m ⋙ F ⋙ Plus.homologyFunctor D n)]
    (e : G ⋙ Plus.homologyFunctor E n ≅ Plus.homologyFunctor D n ⋙ H) :
    PreservesColimitsOfShape J (Plus.singleFunctor C m ⋙ (F ⋙ G) ⋙ Plus.homologyFunctor E n) := by
  have h : PreservesColimitsOfShape J
    ((Plus.singleFunctor _ m ⋙ F ⋙ Plus.homologyFunctor _ n) ⋙ H) := inferInstance
  rw [Functor.assoc, Functor.assoc] at h
  rw [Functor.assoc]
  exact preservesColimitsOfShape_of_natIso
    (Functor.isoWhiskerLeft (Plus.singleFunctor _ m) (Functor.isoWhiskerLeft F e).symm)

/-- The cohomology of a composition with a functor that extends a functor on objects. -/
theorem preservesColimitsOfShape_comp_of_single {H : C ⥤ D} [PreservesColimitsOfShape J H]
    [PreservesColimitsOfShape J (Plus.singleFunctor D m ⋙ G ⋙ Plus.homologyFunctor E n)]
    (e : Plus.singleFunctor C m ⋙ F ≅ H ⋙ Plus.singleFunctor D m) :
    PreservesColimitsOfShape J (Plus.singleFunctor C m ⋙ (F ⋙ G) ⋙ Plus.homologyFunctor E n) := by
  have h : PreservesColimitsOfShape J
    (H ⋙ Plus.singleFunctor _ m ⋙ G ⋙ Plus.homologyFunctor _ n) := inferInstance
  rw [← Functor.assoc] at h
  rw [Functor.assoc, ← Functor.assoc]
  exact preservesColimitsOfShape_of_natIso (Functor.isoWhiskerRight e.symm _)

end Single

namespace EtaleComplex

variable {κ : Type u} [CommRing κ] {X Y X' Y' : Scheme.{u}}

/-- The derived direct image of an injective sheaf is its direct image. -/
theorem nonempty_push_single_iso (f : Y ⟶ X) (I : EtaleSheaf κ Y) [Injective I] (n : ℤ) :
    Nonempty ((push κ f).obj ((Plus.singleFunctor _ n).obj I) ≅
      (Plus.singleFunctor _ n).obj ((EtaleSheaf.push κ f).obj I)) :=
  nonempty_rightDerivedFunctorPlus_single_iso _ I n

variable [Finite κ]

/-- A natural transformation between left exact functors whose cohomology commutes with direct sums
of sheaves is an isomorphism if it is one for the direct images of complexes on geometric points. -/
theorem isIso_app_of_geometricPoints [IsNoetherian X] {F G : EtaleComplex κ X ⥤ EtaleComplex κ Y}
    [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated] (α : F ⟶ G)
    (hF : ∀ (K : EtaleComplex κ X) (n : ℤ) [K.IsGE n], (F.obj K).IsGE n)
    (hG : ∀ (K : EtaleComplex κ X) (n : ℤ) [K.IsGE n], (G.obj K).IsGE n)
    (hF' : ∀ (J : Type u) (m n : ℤ), PreservesColimitsOfShape (Discrete J)
      (Plus.singleFunctor _ m ⋙ F ⋙ Plus.homologyFunctor _ n))
    (hG' : ∀ (J : Type u) (m n : ℤ), PreservesColimitsOfShape (Discrete J)
      (Plus.singleFunctor _ m ⋙ G ⋙ Plus.homologyFunctor _ n))
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
      (K : EtaleComplex κ (Spec (.of Ω))), IsIso (α.app ((push κ x).obj K)))
    (K : EtaleComplex κ X) : IsIso (α.app K) := by
  refine isIso_app_of_injective α hF hG (fun I _ n ↦ ?_) K
  let P : ObjectProperty (EtaleSheaf κ X) := fun F ↦
    IsIso (α.app ((Plus.singleFunctor _ n).obj F))
  have : P.IsStableUnderRetracts := ⟨fun ρ h ↦ isIso_app_of_retract α (ρ.map _) h⟩
  refine prop_of_injective (P := P)
    (fun {J} F _ hF ↦ Plus.isIso_app_sigma α (hF' J n) (hG' J n) hF) (fun x M _ ↦ ?_) I
  obtain ⟨e⟩ := nonempty_push_single_iso x M n
  exact (NatTrans.isIso_app_iff_of_iso α e).1 (h x _)

variable {k : Type u} [Field k]
  (smooth : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] {S S' T : Scheme.{u}} [IsNoetherian S]
    (_ : S ⟶ Spec (.of k)) {x : Spec (.of Ω) ⟶ S} {g : S' ⟶ S} [Smooth g] {t : T ⟶ Spec (.of Ω)}
    {y : T ⟶ S'} (sq : IsPullback t y x g) (K : EtaleComplex κ (Spec (.of Ω))),
      IsIso ((baseChange sq.w).app K))

include smooth

/-- **Smooth base change**: direct images commute with smooth base change if the direct images from
geometric points do. -/
theorem isIso_baseChange_of_smooth [IsNoetherian X] [IsNoetherian Y] [IsNoetherian X']
    (s : X ⟶ Spec (.of k)) {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (sq : IsPullback g' f' f g) [Smooth g] (K : EtaleComplex κ Y) :
    IsIso ((baseChange sq.w).app K) := by
  have : Smooth g' := MorphismProperty.of_isPullback sq.flip ‹_›
  have : QuasiCompact g' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsNoetherian Y' := isNoetherian_of_finiteType g'
  refine isIso_app_of_geometricPoints (baseChange sq.w) (fun K n _ ↦ ?_) (fun K n _ ↦ ?_)
    (fun J m n ↦ preservesColimitsOfShape_comp_of_homology _ _ m n (pullHomologyIso κ g n))
    (fun J m n ↦ preservesColimitsOfShape_comp_of_single _ _ m n (pullSingleIso κ g' m))
    (fun x K ↦ ?_) K
  · rw [Functor.comp_obj]
    infer_instance
  · rw [Functor.comp_obj]
    infer_instance
  · have sq₁ := IsPullback.of_hasPullback x g'
    have sq₂ := sq₁.paste_vert sq
    have := smooth (f ≫ s) sq₁ K
    exact (isIso_baseChange_comp_iff rfl rfl sq₁.w sq.w sq₂.w K).1 (smooth s sq₂ K)

omit [Finite κ] smooth in
/-- If a direct image commutes with a base change, then so does the unit of the adjunction. -/
theorem isIso_unit_app_push {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) (K : EtaleComplex κ Y) [IsIso ((baseChange w).app K)]
    [IsIso ((pullPushAdj κ g').unit.app K)] :
    IsIso ((pullPushAdj κ g).unit.app ((push κ f).obj K)) := by
  have h := unit_app_comp_map_mate_app (pullPushAdj κ g') (pullPushAdj κ g) (pushSquareIso w).hom K
  rw [← baseChange_eq] at h
  rw [← isIso_comp_right_iff _ ((push κ g).map ((baseChange w).app K)), h]
  infer_instance

/-- The complexes on a noetherian scheme are the direct images of their inverse images on the affine
line, if this holds over geometric points. -/
theorem isIso_unit_affineSpace (line : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (_ : Spec (.of Ω) ⟶ Spec (.of k)) (K : EtaleComplex κ (Spec (.of Ω))),
      IsIso ((pullPushAdj κ (𝔸(PUnit.{u + 1}; Spec (.of Ω)) ↘ Spec (.of Ω))).unit.app K))
    [IsNoetherian X] (s : X ⟶ Spec (.of k)) (K : EtaleComplex κ X) :
    IsIso ((pullPushAdj κ (𝔸(PUnit.{u + 1}; X) ↘ X)).unit.app K) := by
  have : Smooth (𝔸(PUnit.{u + 1}; X) ↘ X) :=
    (AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} X).smooth _ _
  have : IsNoetherian 𝔸(PUnit.{u + 1}; X) := isNoetherian_of_finiteType (𝔸(_; X) ↘ X)
  refine isIso_app_of_geometricPoints (pullPushAdj κ (𝔸(PUnit.{u + 1}; X) ↘ X)).unit
    (fun K n _ ↦ ?_) (fun K n _ ↦ ?_) (fun J m n ↦ ?_)
    (fun J m n ↦ preservesColimitsOfShape_comp_of_single _ _ m n (pullSingleIso κ _ m))
    (fun x K ↦ ?_) K
  · rwa [Functor.id_obj]
  · rw [Functor.comp_obj]
    infer_instance
  · exact preservesColimitsOfShape_of_natIso (Functor.isoWhiskerLeft (Plus.singleFunctor _ m)
      (Functor.isoWhiskerRight (pushId κ) (Plus.homologyFunctor _ n)))
  · have sq := (AffineSpace.isPullback_map (n := PUnit.{u + 1}) x).flip
    have := smooth s sq K
    have := line (x ≫ s) K
    exact isIso_unit_app_push sq.w K

end EtaleComplex

end EtaleDuality
