import Canon.Lemmas.Algebra.Homology.DerivedCategory.ContravariantDescent
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualAction
import Canon.Lemmas.ClassicalLanglands.SixOperations.EmbeddingHomComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorHomCoherent

/-!
# Duality and the embedding image of coherent complexes

Let `f : X ⟶ Y` be a closed embedding of the space of a smooth scheme and `T` a bimodule, flat
from the right, with tensor products killed by equations of `X`. A quasi-isomorphism
`T ⊗ I_X ⟶ Hom(T, f⁻¹I)` identifies `f_*(T ⊗ D_X -)` with the homomorphisms of `f_*(T ⊗ -)`
into `I` on bounded complexes with coherent cohomology.

## Main results

* `ClassicalLanglands.RelativeBimodule.isKInjective_restrictScalars_map_biRestriction`
* `ClassicalLanglands.nonempty_duality_embeddingImage_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  SheafOfModules

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
/-- The restriction of a complex K-injective for the first action is K-injective for the first
action. -/
theorem isKInjective_restrictScalars_map_biRestriction (hf : Topology.IsClosedEmbedding f)
    (hflat : T.IsStalkFlat) (hAnn : ∀ N, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    (I : CochainComplex (SheafOfModules.{u} E) ℤ)
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  let adj := T.embeddingAdjunction hf hAnn
  obtain ⟨h₁, h₂⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  have : T.embeddingRestriction.Additive := adj.right_adjoint_additive
  have : CochainComplex.IsKInjective (((SheafOfModules.restrictScalars φ ⋙
      T.embeddingRestriction).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    adj.isKInjective_map
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  exact CochainComplex.isKInjective_of_iso
    ((NatIso.mapHomologicalComplex (biRestrictionIso hT h hφ hπ) (ComplexShape.up ℤ)).app I).symm

end ClassicalLanglands.RelativeBimodule

namespace ClassicalLanglands

open RelativeBimodule

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Y : TopCat.{u}} {f : X.left.toTopCat ⟶ Y}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {α : CentralConstants k R}
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  {T : RelativeBimodule (𝟙 X.left.toTopCat) (inverseImageRing f R.obj).obj
    (differentialOperatorSheaf X).obj}
  (hT : T.HasConstants (α.pullback f) (operatorConstants X))
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]

/-- The embedding image of a dual, as a complex. -/
def embeddingImageDualityQIso :
    DerivedCategory.Q.op ⋙ duality X ⋙ T.embeddingImage.mapDerivedCategory ≅
      ((dualComplexFunctor X (dualityResolution X) ⋙
        T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
          (inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
            DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (dualityQIso X) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (T.embeddingImage.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso
        (Iso.refl T.embeddingImage) (ComplexShape.up ℤ)).symm DerivedCategory.Q) ≪≫
    (Functor.associator _ _ _).symm

/-- **The embedding image commutes with the dualities on bounded coherent complexes**, given a
quasi-isomorphism of the complexes behind them. -/
theorem nonempty_duality_embeddingImage_iso (hf : Topology.IsClosedEmbedding f)
    (hflat : T.IsStalkFlat) (hAnn : ∀ N, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    (I : CochainComplex (SheafOfModules.{u} E) ℤ)
    [CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
    (b : ((dualSecondTensor hT).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (dualityResolution X) ⟶
      ((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    [hb : QuasiIso b] {D : (DerivedCategory (SheafOfModules.{u} R))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} R)}
    (e : DerivedCategory.Q.op ⋙ D ≅
      SheafHomComplex.functor (fun U => h.map_mul_comm hφ hπ U.unop) I ⋙ DerivedCategory.Q) :
    Nonempty ((DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙ duality X ⋙
        T.embeddingImage.mapDerivedCategory ≅
      (DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := X))).ι.op ⋙
        T.embeddingImage.mapDerivedCategory.op ⋙ D) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (inverseImageRing f R.obj))
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  obtain ⟨h₁, h₂⟩ := preservesFiniteLimits_colimits_inverseImagePushforward R hf
  have : CochainComplex.IsKInjective (((SheafOfModules.restrictScalars (pairFirst
      (operatorConstants X) (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
    -- the two sides differ in the spelling of `X`: compare the functors, not their values
    have h₀ := (ObjectProperty.prop_inverseImage_iff (fun K => CochainComplex.IsKInjective K) _
      (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).2
        (isKInjective_restrictScalars_map_biRestriction @hT h hφ hπ hf hflat hAnn I)
    exact (ObjectProperty.prop_inverseImage_iff (fun K => CochainComplex.IsKInjective K)
      ((SheafOfModules.restrictScalars (pairFirst (operatorConstants X)
        (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)) _).1 h₀
  have := isKInjective_firstFactor X (dualityResolution X)
  let push := (inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ)
  let image := T.embeddingImage.mapHomologicalComplex (ComplexShape.up ℤ)
  let F := (dualComplexFunctor X (dualityResolution X) ⋙
    T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ push
  let G := image.op ⋙ SheafHomComplex.functor (fun U => h.map_mul_comm hφ hπ U.unop) I
  let τ : F ⟶ G := Functor.whiskerRight (dualTensorPostcomp hT b) push ≫
    imageRestrictionComparison hT h hφ hπ hf hAnn I
  have hF : (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op.IsInvertedBy (F ⋙ DerivedCategory.Q) := fun K L g hg => by
    have : QuasiIso g.unop := hg
    have : QuasiIso ((dualComplexFunctor X (dualityResolution X)).map g) :=
      SheafHomComplex.quasiIso_complexMap (φ := firstFactor X) (ψ := secondFactor X)
        (dualityResolution X) (fun W => firstFactor_mul_secondFactor X W.unop) g.unop
    have : QuasiIso ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((dualComplexFunctor X (dualityResolution X)).map g)) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ T.sheafTensorOnSheaves
    have : QuasiIso (push.map ((T.sheafTensorOnSheaves.mapHomologicalComplex
        (ComplexShape.up ℤ)).map ((dualComplexFunctor X (dualityResolution X)).map g))) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ (inverseImagePushforward f R)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 this
  have hG : (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)).op.IsInvertedBy (G ⋙ DerivedCategory.Q) :=
    DerivedCategory.isInvertedBy_op_comp_Q image _ fun K L g _ => by
      have : QuasiIso (image.map g) :=
        HomologicalComplex.quasiIso_map_of_preservesHomology _ T.embeddingImage
      exact SheafHomComplex.quasiIso_complexMap I (fun U => h.map_mul_comm hφ hπ U.unop)
        (image.map g)
  have : IsIso (imageRestrictionComparison hT h hφ hπ hf hAnn I) := by
    have := isIso_imageRestrictionComparison_app @hT h hφ hπ hf hAnn I
    exact NatIso.isIso_of_isIso_app _
  refine DerivedCategory.nonempty_iso_of_le_quasiIsoLocus hF hG τ
    (embeddingImageDualityQIso (T := T))
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ((Functor.opComp _ _).symm ≪≫
        (NatIso.op T.embeddingImage.mapDerivedCategoryFactors).symm ≪≫ Functor.opComp _ _) D ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫ (Functor.associator _ _ _).symm)
    _ (DerivedCategory.le_quasiIsoLocus_whiskerRight_comp (inverseImagePushforward f R)
      (dualTensorPostcomp hT b) (imageRestrictionComparison hT h hφ hπ hf hAnn I) hF hG _
      (quasiIso_tensorHomPostcomp_of_boundedCoherent @hT b))

end ClassicalLanglands

end
