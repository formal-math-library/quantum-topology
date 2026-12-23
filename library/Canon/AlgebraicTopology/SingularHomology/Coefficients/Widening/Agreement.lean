import Canon.AlgebraicTopology.SingularHomology.Coefficients
import Canon.AlgebraicTopology.SingularHomology.RelativeCoefficients


universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace TopPair.CoefficientsAgreement

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

@[simps]
def tensorRightFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj A := ModuleCat.of R (TensorProduct R A M)
  map f := ModuleCat.ofHom (LinearMap.rTensor M f.hom)
  map_id A := by
    ext : 1
    exact LinearMap.rTensor_id M A
  map_comp f g := by
    ext : 1
    exact LinearMap.rTensor_comp M g.hom f.hom

@[simps]
def homFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj B := ModuleCat.of R (M →ₗ[R] B)
  map g := ModuleCat.ofHom (LinearMap.llcomp R M _ _ g.hom)
  map_id B := by
    ext φ : 2
    rfl
  map_comp f g := by
    ext φ : 2
    rfl

def tensorHomAdjunction : tensorRightFunctor M ⊣ homFunctor M :=
  Adjunction.mkOfHomEquiv
    { homEquiv A B :=
        { toFun f := ModuleCat.ofHom (TensorProduct.curry f.hom)
          invFun g := ModuleCat.ofHom (TensorProduct.uncurry (RingHom.id R) A M B g.hom)
          left_inv f := by
            ext : 1
            exact TensorProduct.ext' fun _ _ => rfl
          right_inv g := by
            ext a : 2
            rfl }
      homEquiv_naturality_left_symm f g := by
        ext : 1
        exact TensorProduct.ext' fun _ _ => rfl
      homEquiv_naturality_right f g := by
        ext a : 2
        rfl }

instance tensorRightFunctor_additive : (tensorRightFunctor M).Additive where
  map_add {A B f g} := by
    ext : 1
    exact LinearMap.rTensor_add M f.hom g.hom

instance tensorRightFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (tensorRightFunctor M) :=
  (tensorHomAdjunction M).leftAdjoint_preservesColimits

def sigmaConstTensorIso (A : ModuleCat.{u} R) :
    sigmaConst.{u}.obj ((tensorRightFunctor M).obj A) ≅
      sigmaConst.{u}.obj A ⋙ tensorRightFunctor M :=
  NatIso.ofComponents (fun n => asIso (sigmaComparison (tensorRightFunctor M) fun _ : n => A))
    (fun {n n'} f => by
      refine Sigma.hom_ext _ _ fun j => ?_
      simp only [sigmaConst_obj_map, Functor.comp_map, asIso_hom, ι_comp_sigmaComparison_assoc,
        Sigma.ι_comp_map'_assoc, Category.id_comp, ← Functor.map_comp, Sigma.ι_comp_map',
        ι_comp_sigmaComparison])

def sSetChainComplexTensorIso (A : ModuleCat.{u} R) :
    (SSet.chainComplexFunctor (ModuleCat.{u} R)).obj A ⋙
        (tensorRightFunctor M).mapHomologicalComplex _ ≅
      (SSet.chainComplexFunctor (ModuleCat.{u} R)).obj ((tensorRightFunctor M).obj A) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (map_alternatingFaceMapComplex (tensorRightFunctor M))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((SimplicialObject.whiskering _ _).mapIso (sigmaConstTensorIso M A)).symm
      (alternatingFaceMapComplex _)

def singularChainComplexTensorIso :
    TopCat.singularChainComplex R ⋙ (tensorRightFunctor M).mapHomologicalComplex _ ≅
      (singularChainComplexFunctor (ModuleCat.{u} R)).obj M :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft TopCat.toSSet
      (sSetChainComplexTensorIso M (ModuleCat.of R R) ≪≫
        (SSet.chainComplexFunctor (ModuleCat.{u} R)).mapIso
          (LinearEquiv.toModuleIso (TensorProduct.lid R M)))

def relativeChainsIsoTensor (P : TopPair.{u}) :
    cokernel (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map P.map) ≅
      ((tensorRightFunctor M).mapHomologicalComplex _).obj (TopPair.singularChainComplex R P) :=
  cokernel.mapIso _ _ ((singularChainComplexTensorIso M).app _).symm
      ((singularChainComplexTensorIso M).app _).symm
      ((singularChainComplexTensorIso M).inv.naturality P.map) ≪≫
    (PreservesCokernel.iso ((tensorRightFunctor M).mapHomologicalComplex _)
      ((TopCat.singularChainComplex R).map P.map)).symm

@[reassoc]
theorem π_relativeChainsIsoTensor_hom (P : TopPair.{u}) :
    cokernel.π (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map P.map) ≫
        (relativeChainsIsoTensor M P).hom =
      (singularChainComplexTensorIso M).inv.app P.fst ≫
        ((tensorRightFunctor M).mapHomologicalComplex _).map
          (cokernel.π ((TopCat.singularChainComplex R).map P.map)) := by
  simp only [relativeChainsIsoTensor, cokernel.mapIso, Iso.trans_hom, Iso.symm_hom,
    PreservesCokernel.iso_inv, cokernel.map, cokernel.π_desc_assoc, Category.assoc,
    Iso.app_inv]
  exact congrArg (CategoryStruct.comp _)
    (π_comp_cokernelComparison ((TopCat.singularChainComplex R).map P.map)
      ((tensorRightFunctor M).mapHomologicalComplex _))

theorem relativeChainsIsoTensor_hom_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) :
    cokernel.map (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map P.map)
        (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map Q.map)
        (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map (TopPair.Hom.snd f))
        (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map (TopPair.Hom.fst f))
        (by rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w]) ≫
        (relativeChainsIsoTensor M Q).hom =
      (relativeChainsIsoTensor M P).hom ≫
        ((tensorRightFunctor M).mapHomologicalComplex _).map
          (cokernel.map ((TopCat.singularChainComplex R).map P.map)
            ((TopCat.singularChainComplex R).map Q.map)
            ((TopCat.singularChainComplex R).map (TopPair.Hom.snd f))
            ((TopCat.singularChainComplex R).map (TopPair.Hom.fst f))
            (by rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w])) := by
  rw [← cancel_epi (cokernel.π (((singularChainComplexFunctor (ModuleCat.{u} R)).obj M).map P.map))]
  simp only [cokernel.map, cokernel.π_desc_assoc, Category.assoc, π_relativeChainsIsoTensor_hom,
    π_relativeChainsIsoTensor_hom_assoc]
  rw [← Functor.map_comp, cokernel.π_desc, Functor.map_comp, NatTrans.naturality_assoc]
  rfl

def relativeHomologyWithCoefficientsIsoTensor (P : TopPair.{u}) (n : ℕ) :
    TopPair.relativeHomologyWithCoefficients R M P n ≅
      (((tensorRightFunctor M).mapHomologicalComplex _).obj
        (TopPair.singularChainComplex R P)).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (relativeChainsIsoTensor M P)

end TopPair.CoefficientsAgreement
