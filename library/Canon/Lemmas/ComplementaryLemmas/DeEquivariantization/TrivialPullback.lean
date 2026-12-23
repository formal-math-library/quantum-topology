import Canon.Lemmas.ComplementaryLemmas.DeEquivariantization.TrivialGroup
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Functoriality
import Canon.Lemmas.FurtherNotions.ModuleUnit.ExteriorProduct

/-!
# Sheaves on the trivial group

The external tensor product of the complexes with themselves is their tensor product over
themselves.  Read on a prestack isomorphic to the point, it is the external tensor product with
values in the sheaves on that prestack.

## Main results

* `ComplementaryLemmas.DeEquivariantization.exists_isExternalTensorProduct_of_isIso`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

namespace ComplementaryLemmas.DeEquivariantization

/-- Mutually inverse symmetric monoidal functors under an algebra are so as maps of modules
over it. -/
theorem functorModule_map_map {V B T : SSet.{u}} {qB : B ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}}
    {fB : V ⟶ B} {fT : V ⟶ T} {h : B ⟶ T} {g : T ⟶ B} (hh : IsSymMonFunctor qB qT h)
    (hg : IsSymMonFunctor qT qB g) (e : fB ≫ h = fT) (e' : fT ≫ g = fB) (hi : h ≫ g = 𝟙 B) :
    functorModule.map hh e ≫ functorModule.map hg e' = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, functorModule.map, functorModule.map, pullback.lift_fst,
      pullback.lift_fst_assoc, Category.assoc, selfModule_map_map hh hg hi, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, functorModule.map, functorModule.map, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.comp_id, Category.comp_id, Category.id_comp]

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **Sheaves on a copy of the point.**  The complexes are the tensor product of the sheaves on a
copy `Y` of the point and themselves, and their isomorphism with these sheaves takes it to the
external tensor product. -/
theorem exists_isExternalTensorProduct_of_isIso (p : Y ⟶ point k) [IsIso p] :
    ∃ P, IsModuleTensorProduct.{u} (qcohProj (point k))
      (functorModule.toBase (qcohProj Y) (Prestack.pullback p))
      (functorModule.toAlgebra (qcohProj Y) (Prestack.pullback p))
      (functorModule.toBase (qcohProj (point k)) (Prestack.pullback (𝟙 (point k))))
      (functorModule.toAlgebra (qcohProj (point k)) (Prestack.pullback (𝟙 (point k))))
      (functorModule.toBase (qcohProj (point k)) (Prestack.pullback (𝟙 (point k))))
      (functorModule.toAlgebra (qcohProj (point k)) (Prestack.pullback (𝟙 (point k)))) P ∧
    ∃ (F : functorModule (qcohProj (point k)) (Prestack.pullback (𝟙 (point k))) ⟶
        functorModule (qcohProj Y) (Prestack.pullback (p ≫ 𝟙 (point k))))
      (hF : IsCocontinuousModuleFunctor.{u} (functorModule.toBase _ _) (functorModule.toAlgebra _ _)
        (functorModule.toBase _ _) (functorModule.toAlgebra _ _) F),
      InfinityCat.IsEquivalence (fibreMap F hF.2.1 (NMarked.pt 0)) ∧
      IsExternalTensorProduct (qcohProj Y) (qcohProj (point k)) (qcohProj Y) (Prestack.pullback p)
        (Prestack.pullback (𝟙 (point k))) (Prestack.pullback (p ≫ 𝟙 (point k)))
        (Prestack.pullback (𝟙 Y)) (Prestack.pullback p) (P ≫ F) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hk := isSymmetricMonoidal_qcohProj hm (point k)
  have hY := isSymmetricMonoidal_qcohProj hm Y
  have h₁ := isSymMonFunctor_pullback hm (𝟙 (point k))
  have hp := isSymMonFunctor_pullback hm p
  have hp' := isSymMonFunctor_pullback hm (inv p)
  have hM := isPresentableCommutativeModule_functorModule (𝟙 (point k))
  have := FurtherNotions.quasicategory_qcoh (point k)
  have hV := (FurtherNotions.isPresentableCommutativeModule_selfModule_iff
    (FurtherNotions.sheafTensor (point k))).2 (FurtherNotions.isPresentablySymmetricMonoidal_sheaves
      (FurtherNotions.isPerfectStack_point k).2.1.isPresentable)
  have i₁ : Prestack.pullback p ≫ Prestack.pullback (inv p) = Prestack.pullback (𝟙 (point k)) := by
    rw [← pullback_comp, IsIso.inv_hom_id]
  have i₂ : Prestack.pullback (inv p) ≫ Prestack.pullback p = 𝟙 _ := by
    rw [← pullback_comp, IsIso.hom_inv_id, pullback_id]
  have i₃ : Prestack.pullback (𝟙 (point k)) ≫ Prestack.pullback p =
      Prestack.pullback (p ≫ 𝟙 (point k)) := (pullback_comp _ _).symm
  obtain ⟨P, hP⟩ := exists_isExternalTensorProduct hk hk hk hk h₁ h₁ h₁ h₁
    (fT := Prestack.pullback (𝟙 (point k))) (by rw [← pullback_comp, Category.comp_id])
    (by rw [← pullback_comp, Category.comp_id])
  have h := (FurtherNotions.isModuleTensorProduct_of_isExternalTensorProduct (pullback_id _)
    (pullback_id _) hM hV hk h₁ hM hP).1
  have i₄ : Prestack.pullback (p ≫ 𝟙 (point k)) ≫ Prestack.pullback (inv p) =
      Prestack.pullback (𝟙 (point k)) := by rw [Category.comp_id, i₁]
  have i₅ : Prestack.pullback (𝟙 (point k)) ≫ Prestack.pullback p = Prestack.pullback p := by
    rw [← pullback_comp, Category.comp_id]
  let e : functorModule (qcohProj Y) (Prestack.pullback p) ≅
      functorModule (qcohProj (point k)) (Prestack.pullback (𝟙 (point k))) :=
    ⟨functorModule.map hp' i₁, functorModule.map hp i₅, functorModule_map_map hp' hp _ _ i₂,
      functorModule_map_map hp hp' _ _ (i₁.trans (pullback_id _))⟩
  let e' : functorModule (qcohProj (point k)) (Prestack.pullback (𝟙 (point k))) ≅
      functorModule (qcohProj Y) (Prestack.pullback (p ≫ 𝟙 (point k))) :=
    ⟨functorModule.map hp i₃, functorModule.map hp' i₄,
      functorModule_map_map hp hp' _ _ (i₁.trans (pullback_id _)),
      functorModule_map_map hp' hp _ _ i₂⟩
  have hP' := (hP.mapFst_comp hY hp' (h₁.1.symm ▸ hp) i₁).comp_map hY hp i₃
  have j₁ : (Prestack.pullback (inv p) ≫ Prestack.pullback (𝟙 (point k))) ≫ Prestack.pullback p =
      Prestack.pullback (𝟙 Y) := by rw [Category.assoc, i₅, i₂, pullback_id]
  rw [j₁, i₅] at hP'
  have hN := isPresentableCommutativeModule_functorModule (p ≫ 𝟙 (point k))
  have hF := FurtherNotions.isCocontinuousModuleFunctor_of_iso.{u} hM.1.isCoCartesianFibration
    hN.1.isCoCartesianFibration e' (functorModule.map_toBase hp i₃)
    (functorModule.map_toAlgebra hp i₃)
  refine ⟨_, FurtherNotions.isModuleTensorProduct_mapFst h
    (isPresentableCommutativeModule_functorModule p) e (functorModule.map_toBase hp' i₁)
    (functorModule.map_toAlgebra hp' i₁), e'.hom, hF, ?_, hP'⟩
  have := hM.1.isCoCartesianFibration.1
  have := hN.1.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre (functorModule.toBase (qcohProj (point k))
    (Prestack.pullback (𝟙 (point k)))) (NMarked.pt.{u + 1} (ι := Unit) 0)
  have := quasicategory_fibre (functorModule.toBase (qcohProj Y)
    (Prestack.pullback (p ≫ 𝟙 (point k)))) (NMarked.pt.{u + 1} (ι := Unit) 0)
  have : IsIso (fibreMap e'.hom hF.2.1 (NMarked.pt.{u + 1} (ι := Unit) 0)) :=
    ⟨fibreMap e'.inv ((Iso.inv_comp_eq _).2 hF.2.1.symm) _,
      (cancel_mono (fibre _ _).ι).1 (by simp [fibreMap]),
      (cancel_mono (fibre _ _).ι).1 (by simp [fibreMap])⟩
  exact isEquivalence_of_isIso _

end ComplementaryLemmas.DeEquivariantization
