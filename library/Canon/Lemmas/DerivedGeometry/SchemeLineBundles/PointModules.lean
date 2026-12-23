import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineResolution
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.PointClasses
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.TupleSheaves
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.FamilyIso

/-!
# The values of complexes at an affine point

For a fixed affine point of a scheme, the values at the point of the complexes on the scheme are
equivalent, in the family of all modules, to the modules that resolve their inverse images.

## Main definitions and results

* `DerivedGeometry.singleTuples`: the complexes, as tuples of one complex.
* `DerivedGeometry.pointModules`: the modules of the inverse images.
* `DerivedGeometry.areNaturallyEquivalentOver_pointModules`: the comparison.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

section

variable {k : Type u} [Field k] (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  {X : (qcsSchemes k).FullSubcategory}
  (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements)

/-- The complexes on a scheme with a fixed affine point. -/
abbrev TuplePoint.singleAt :
    (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⥤
      TuplePoint (le_rfl : qcsSchemes k ≤ qcsSchemes k) :=
  Functor.prod' ((Functor.const _).obj x) (𝟭 _) ⋙ TuplePoint.single le_rfl X

/-- **At an affine point the pullback of complexes is their inverse image.** -/
theorem TuplePoint.exists_singleAt_iso :
    ∃ e : TuplePoint.singleAt x ⋙ pullback le_rfl c ≅ pointPullback x ⋙ affineComplexes x.1,
      ∀ K, (Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsHomLift
        (𝟙 ((affineSchemes k).obj x.1, FinPtd.of.{u + 1} 1)) (e.hom.app K) := by
  let p := Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)
  let z := TuplePoint.singleAt x ⋙ arrow le_rfl
  let ψ : ∀ K, (z.obj K).left ⟶ (pointPullback x ⋙ affineComplexes x.1).obj K := fun K =>
    Scheme.KFlatTuple.pullbackHom (affinePointHom x) K
  have hψ : ∀ K, p.IsStronglyCocartesian (z.obj K).hom (ψ K) := fun K =>
    Scheme.KFlatTuple.isStronglyCocartesian_pullbackHom (affinePointHom x) K
  let e := fun K => Functor.IsCocartesian.codomainUniqueUpToIso p (z.obj K).hom (c.lift (z.obj K))
    (ψ K)
  let R : (qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1} :=
    ((affineSchemes k).obj x.1, FinPtd.of 1)
  have he : ∀ K, p.IsHomLift (𝟙 R) (e K).hom := fun K =>
    Functor.IsCocartesian.map_isHomLift p (z.obj K).hom (c.lift (z.obj K)) (ψ K)
  refine ⟨NatIso.ofComponents e fun {K L} φ => ?_, he⟩
  let θ := z.map φ
  have hr : θ.right = 𝟙 R := Prod.ext ((affineSchemes k).map_id x.1) rfl
  have h₁ : p.IsHomLift (𝟙 R) (c.mapLift θ) :=
    hr ▸ (inferInstance : p.IsHomLift θ.right (c.mapLift θ))
  have h₃ : p.IsHomLift (𝟙 R) (c.mapLift θ ≫ (e L).hom) :=
    have := he L
    IsHomLift.comp_lift_id_right p (𝟙 R) (c.mapLift θ) (e L).hom
  let ν := (pointPullback x ⋙ affineComplexes x.1).map φ
  have h₄ : p.IsHomLift (𝟙 R) ν := Scheme.KFlatTuple.isHomLift_ofHoms _
  have h₅ : p.IsHomLift (𝟙 R) ((e K).hom ≫ ν) :=
    have := he K
    IsHomLift.comp_lift_id_right p (𝟙 R) (e K).hom ν
  refine @Functor.IsCocartesian.ext _ _ _ _ p _ _ _ _ (z.obj K).hom (c.lift (z.obj K)) _ _ _ _
    h₃ h₅ ?_
  have hK : c.lift (z.obj K) ≫ (e K).hom = ψ K :=
    Functor.IsCocartesian.fac p (z.obj K).hom (c.lift (z.obj K)) (ψ K)
  have hL : c.lift (z.obj L) ≫ (e L).hom = ψ L :=
    Functor.IsCocartesian.fac p (z.obj L).hom (c.lift (z.obj L)) (ψ L)
  refine (c.lift_mapLift_assoc θ (e L).hom).trans ((congrArg (θ.left ≫ ·) hL).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ ν) hK).symm.trans (Category.assoc _ _ _))
  exact (Scheme.KFlatTuple.pullbackTrans (affinePointHom x)).naturality φ

end

variable {k : Type u} [Field k] [CharZero k]
  (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  {X : (qcsSchemes k).FullSubcategory}
  (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements)

variable (X) in
/-- The complexes on a scheme, as tuples of one complex. -/
def singleTuples :
    nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X :=
  nerveMap
      { obj := fun K => overScheme fun _ : Fin 1 => K
        map := fun φ => overSchemeHom ((Scheme.KFlatTuple.single X).map φ) rfl
        map_id := fun K => Subtype.ext ((Scheme.KFlatTuple.single X).map_id K)
        map_comp := fun φ ψ => Subtype.ext ((Scheme.KFlatTuple.single X).map_comp φ ψ) } ≫
    (nerveFamilyFibreIso (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)) X).hom

/-- The modules of the inverse images of complexes at an affine point. -/
abbrev pointModules : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
    moduleCategory (affineResolved x.1) :=
  nerveMap (pointPullback x ⋙ affineResolution x.1) ≫ nerveToModules (affineResolved x.1)

/-- **The values of complexes at an affine point** are the modules of their inverse images. -/
theorem areNaturallyEquivalentOver_pointModules :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (singleTuples X ≫ lift (SSet.const (ComposableArrows.mk₀ x)) (𝟙 (kFlatFibre X)) ≫
        tupleValues c X)
      (pointModules x ≫ moduleCategoryIncl (affineResolved x.1)) := by
  let F := TuplePoint.singleAt x
  have hb : F ⋙ TuplePoint.base le_rfl =
      pointPullback x ⋙ (Functor.const (AffineKFlat x.1)).obj (x.1, FinPtd.of.{u + 1} 1) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  have h : (F ⋙ TuplePoint.pullback le_rfl c) ⋙ Scheme.KFlatTuple.proj =
      (F ⋙ TuplePoint.base le_rfl) ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
    (Functor.assoc _ _ _).trans ((congrArg (F ⋙ ·) (TuplePoint.pullback_proj le_rfl c)).trans
      (Functor.assoc _ _ _).symm)
  have h' : (pointPullback x ⋙ affineComplexes x.1) ⋙ Scheme.KFlatTuple.proj =
      (pointPullback x ⋙ (Functor.const (AffineKFlat x.1)).obj (x.1, FinPtd.of.{u + 1} 1)) ⋙
        (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
    (Functor.assoc _ _ _).trans ((congrArg (pointPullback x ⋙ ·) (affineComplexes_proj x.1)).trans
      (Functor.assoc _ _ _).symm)
  obtain ⟨e, he⟩ := TuplePoint.exists_singleAt_iso c x
  have h'' := h'.trans (congrArg (· ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) hb).symm
  have key := areNaturallyEquivalentOver_affineFamily (F ⋙ TuplePoint.base le_rfl) h h'' e (by
    ext K : 2
    rw [Functor.whiskerRight_app, eqToHom_app]
    have := he K
    exact (IsHomLift.fac' (Scheme.KFlatTuple.proj (P := qcsSchemes k))
      (𝟙 ((affineSchemes k).obj x.1, FinPtd.of.{u + 1} 1)) (e.hom.app K)).trans
        ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)))
  refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) ?_ ?_).mp key
  · rw [← affineFamily_comp F _ _ (TuplePoint.pullback_proj le_rfl c) h]
    have h₁ : singleTuples X ≫ lift (SSet.const (ComposableArrows.mk₀ x)) (𝟙 (kFlatFibre X)) ≫
        pointPairs.atScheme X = lift (SSet.const (ComposableArrows.mk₀ x)) (𝟙 _) ≫
          pointPairs.single X := by
      ext d σ
      rfl
    have h₂ : nerveMap F = lift (SSet.const (ComposableArrows.mk₀ x)) (𝟙 _) ≫
        pointComplexes X ≫ nerveMap (TuplePoint.single le_rfl X) := by
      ext d σ
      rfl
    rw [tupleValues, pointPairs.family, reassoc_of% h₁, ← Category.assoc (pointPairs.single X),
      pointPairs.single_toTuplePoint, h₂]
    rfl
  · have h₃ : ∀ b (hb : b = pointPullback x ⋙ (Functor.const (AffineKFlat x.1)).obj
        (x.1, FinPtd.of.{u + 1} 1)) h, affineFamily (pointPullback x ⋙ affineComplexes x.1) b h =
          affineFamily (pointPullback x ⋙ affineComplexes x.1) _ h' := by
      rintro _ rfl _
      rfl
    rw [h₃ _ hb, ← affineFamily_comp (pointPullback x) _ _ (affineComplexes_proj x.1) h',
      affineFamily_affineComplexes]
    rfl

end DerivedGeometry
