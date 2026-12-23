import Canon.AlgebraicGeometry.Group.Action.Category.DeEquivariantization
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.InitialPoint
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Nonzero
import Canon.Lemmas.InfinityCat.FunctorModule.Map
import Canon.Lemmas.FurtherNotions.ModuleUnit.Sheaves
import Canon.Lemmas.FurtherNotions.ModuleUnit.ZeroTensor

/-!
# The complexes and the trivial group

Paths in the point are constant, so the fibre products of the point with itself over itself are the
point.  The complexes are their own de-equivariantization for the trivial group.  From it to the
sheaves on the group there are several functors that preserve colimits and are linear over the
representations, among them an equivalence and zero.

## Main definitions and results

* `ComplementaryLemmas.DeEquivariantization.isIso_fibreProduct_fst`
* `ComplementaryLemmas.DeEquivariantization.functorModuleIso`: an isomorphism of symmetric monoidal
  infinity-categories is one of modules.
* `ComplementaryLemmas.DeEquivariantization.exists_not_areNaturallyEquivalent`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

namespace ComplementaryLemmas.DeEquivariantization

/-- The vertical paths of a monomorphism are constant, so they are the pairs of their ends. -/
theorem isIso_ends {E B : SSet.{u}} (p : E ⟶ B) [Mono p] : IsIso (VerticalPath.ends p) := by
  have h : pullback.fst p p = pullback.snd p p := (cancel_mono p).1 pullback.condition
  refine ⟨pullback.fst p p ≫ VerticalPath.refl p, ?_, pullback.hom_ext ?_ ?_⟩
  · rw [VerticalPath.ends_fst_assoc]
    refine VerticalPath.hom_ext p ((cancel_mono p).1 ?_)
    rw [Category.assoc, Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc,
      whiskerRight_fst_assoc, Category.id_comp, ← VerticalPath.source_comp, Category.assoc,
      VerticalPath.refl_source_assoc, VerticalPath.source_comp]
  · rw [Category.assoc, Category.assoc, VerticalPath.ends_fst, VerticalPath.refl_source,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target,
      Category.comp_id, Category.id_comp, h]

section FunctorModule

variable {V B : SSet.{u}} {q : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {f : V ⟶ B} {g : B ⟶ V}

/-- Maps to an algebra as a module over itself are determined by their edges and marked sets. -/
theorem selfModule_hom_ext {X : SSet.{u}} {a b : X ⟶ selfModule q}
    (h : a ≫ selfModule.toBase q = b ≫ selfModule.toBase q)
    (h' : a ≫ selfModule.arrow q = b ≫ selfModule.arrow q) : a = b :=
  pullback.hom_ext ((cancel_mono (coCartesianArrows q).ι).1
    ((Category.assoc _ _ _).trans (h'.trans (Category.assoc _ _ _).symm))) h

/-- Mutually inverse symmetric monoidal functors are so on modules. -/
theorem selfModule_map_map (hf : IsSymMonFunctor q qB f) (hg : IsSymMonFunctor qB q g)
    (h : f ≫ g = 𝟙 V) : selfModule.map hf ≫ selfModule.map hg = 𝟙 _ := by
  refine selfModule_hom_ext ?_ ?_
  · rw [Category.assoc, selfModule.map_toBase, selfModule.map_toBase, Category.id_comp]
  · rw [Category.assoc, selfModule.map_arrow, selfModule.map_arrow_assoc, ← Functor.map_comp, h,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- An isomorphism of symmetric monoidal infinity-categories is one of modules over the first. -/
@[simps hom]
noncomputable def functorModuleIso (hf : IsSymMonFunctor q qB f) (hg : IsSymMonFunctor qB q g)
    (h : f ≫ g = 𝟙 V) (h' : g ≫ f = 𝟙 B) : selfModule q ≅ functorModule qB f where
  hom := functorModule.ofSelf hf
  inv := pullback.fst _ _ ≫ selfModule.map hg
  hom_inv_id := by
    rw [functorModule.ofSelf, pullback.lift_fst_assoc, selfModule_map_map hf hg h]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [functorModule.ofSelf, Category.assoc, Category.assoc, pullback.lift_fst,
        selfModule_map_map hg hf h', Category.comp_id, Category.id_comp]
    · rw [functorModule.ofSelf, Category.assoc, Category.assoc, pullback.lift_snd,
        selfModule.map_toAlgebra, ← Category.assoc, pullback.condition, Category.assoc, h,
        Category.comp_id, Category.id_comp]

end FunctorModule

section Point

variable {k : Type u} [CommRing k]

/-- The fibre product of a map to the point and one from the point to itself is the source of the
first. -/
theorem isIso_fibreProduct_fst {X : Prestack k} (f : X ⟶ point k) (g : point k ⟶ point k) :
    IsIso (fibreProduct.fst f g) := by
  have : IsIso (point k).obj.hom := inferInstanceAs (IsIso (𝟙 _))
  have := isIso_ends (point k).obj.hom
  have : IsIso ((Over.forget _).map (fibreProduct.fst f g).hom) := by
    change IsIso (pullback.fst (imagesOfPair f.hom g.hom) (VerticalPath.ends (point k).obj.hom) ≫
      pullback.fst X.obj.hom (point k).obj.hom)
    infer_instance
  have : IsIso ((ObjectProperty.ι _).map (fibreProduct.fst f g)) :=
    isIso_of_reflects_iso (fibreProduct.fst f g).hom (Over.forget _)
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

attribute [local instance] quasicategory_dgAlgebra

variable [Algebra ℚ k] {X Y : Prestack k}

/-- The sheaves on isomorphic prestacks are isomorphic modules. -/
noncomputable def sheavesIso (i : X ⟶ Y) [IsIso i] :
    selfModule (qcohProj Y) ≅ functorModule (qcohProj X) (Prestack.pullback i) :=
  functorModuleIso (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) i)
    (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) (inv i))
    (by rw [← pullback_comp, IsIso.inv_hom_id, pullback_id])
    (by rw [← pullback_comp, IsIso.hom_inv_id, pullback_id])

/-- The sheaves on a prestack that is isomorphic to the point are a module in presentable
infinity-categories over those on the point. -/
theorem isPresentableCommutativeModule_functorModule (i : X ⟶ point k) [IsIso i] :
    IsPresentableCommutativeModule.{u} (qcohProj (point k))
      (functorModule.toBase (qcohProj X) (Prestack.pullback i))
      (functorModule.toAlgebra (qcohProj X) (Prestack.pullback i)) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := FurtherNotions.quasicategory_qcoh (point k)
  have := FurtherNotions.quasicategory_qcoh X
  have hi := isSymMonFunctor_pullback hq i
  have : IsIso (fibreMap (Prestack.pullback i) hi.1 (NFin.pt.{u + 1} 1)) :=
    ⟨fibreMap (Prestack.pullback (inv i)) (isSymMonFunctor_pullback hq (inv i)).1 _,
      (cancel_mono (fibre _ _).ι).1 (by simp [fibreMap, ← pullback_comp, pullback_id]),
      (cancel_mono (fibre _ _).ι).1 (by simp [fibreMap, ← pullback_comp, pullback_id])⟩
  exact FurtherNotions.isPresentableCommutativeModule_functorModule (C := FurtherNotions.sheafTensor X)
    (FurtherNotions.isPresentablySymmetricMonoidal_sheaves
      ((isEquivalence_of_isIso (fibreMap (Prestack.pullback i) hi.1 _)).isPresentable_iff.1
        (FurtherNotions.isPerfectStack_point k).2.1.isPresentable))
    (isSymmetricMonoidal_qcohProj hq (point k)) hi
    (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback i)

end Point

section TrivialGroup

variable (k : Type u) [Field k]

/-- The point as classifying stack of the trivial group. -/
noncomputable abbrev toClassifyingStack : classifyingPoints k k ⟶ (point k).obj :=
  Over.homMk (classifyingPoints k k).hom (Category.comp_id _)

/-- The identity of the point is the trivial torsor of the trivial group. -/
theorem isTrivialTorsorPoint_id :
    IsTrivialTorsorPoint k k (toClassifyingStack k) (𝟙 (point k)) :=
  (isStronglyInitial_trivialTorsor (isClassifyingStack_trivialGroup k)).nonempty_edge _

attribute [local instance] quasicategory_dgAlgebra

/-- **For the trivial group the complexes have a de-equivariantization from which two different
functors go to the sheaves on the group**, although both preserve colimits and are linear over the
representations: an equivalence and zero.  The sheaves on the group are presentable. -/
theorem exists_not_areNaturallyEquivalent [CharZero k] :
    IsPresentableCommutativeModule.{u} (qcohProj (point k))
      (functorModule.toBase (qcohProj (fibreProduct (𝟙 (point k)) (𝟙 (point k))))
        (Prestack.pullback (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k)) ≫ 𝟙 (point k))))
      (functorModule.toAlgebra _ _) ∧
    ∃ (D : MonoidalDGCatCont.DeEquivariantization (isClassifyingStack_trivialGroup k)
        (isTrivialTorsorPoint_id k)
        (functorModule.toBase (qcohProj (pathReplacement (𝟙 (point k))))
          (Prestack.pullback (pathReplacement.proj (𝟙 (point k)))))
        (functorModule.toAlgebra (qcohProj (pathReplacement (𝟙 (point k))))
          (Prestack.pullback (pathReplacement.proj (𝟙 (point k))))))
      (F G : D.cat ⟶ functorModule (qcohProj (fibreProduct (𝟙 (point k)) (𝟙 (point k))))
        (Prestack.pullback (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k)) ≫ 𝟙 (point k))))
      (hF : IsCocontinuousModuleFunctor.{u} D.toMarked D.toRep (functorModule.toBase _ _)
        (functorModule.toAlgebra _ _) F)
      (hG : IsCocontinuousModuleFunctor.{u} D.toMarked D.toRep (functorModule.toBase _ _)
        (functorModule.toAlgebra _ _) G),
      ¬ AreNaturallyEquivalent (fibreMap F hF.2.1 (NMarked.pt 0))
        (fibreMap G hG.2.1 (NMarked.pt 0)) := by
  have := FurtherNotions.quasicategory_qcoh (point k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hk := isSymmetricMonoidal_qcohProj hq (point k)
  have : IsIso (pathReplacement.proj (𝟙 (point k))) := isIso_fibreProduct_fst _ _
  have : IsIso (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k))) := isIso_fibreProduct_fst _ _
  have hV := (FurtherNotions.isPresentableCommutativeModule_selfModule_iff
    (FurtherNotions.sheafTensor (point k))).2 (FurtherNotions.isPresentablySymmetricMonoidal_sheaves
      (FurtherNotions.isPerfectStack_point k).2.1.isPresentable)
  have hM := isPresentableCommutativeModule_functorModule (𝟙 (point k))
  have hT := isPresentableCommutativeModule_functorModule
    (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k)) ≫ 𝟙 (point k))
  obtain ⟨act, ha⟩ := IsSelfAction.exists_action hM.1
  have hD := FurtherNotions.isModuleTensorProduct_mapFst (ha.isModuleTensorProduct hV hM)
    (isPresentableCommutativeModule_functorModule (pathReplacement.proj (𝟙 (point k))))
    (sheavesIso (pathReplacement.proj (𝟙 (point k)))).symm
    ((Iso.inv_comp_eq _).2 (functorModule.ofSelf_toBase _).symm)
    ((Iso.inv_comp_eq _).2 (functorModule.ofSelf_toAlgebra _).symm)
  obtain ⟨F, hF, hF₀⟩ := hT.exists_isCocontinuousModuleFunctor_initial hM.1
  let e := (sheavesIso (𝟙 (point k))).symm ≪≫
    sheavesIso (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k)) ≫ 𝟙 (point k))
  have hs : e.hom ≫ functorModule.toBase _ _ = functorModule.toBase _ _ :=
    (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2
      ((functorModule.ofSelf_toBase _).trans (functorModule.ofSelf_toBase _).symm))
  have hr : e.hom ≫ functorModule.toAlgebra _ _ = functorModule.toAlgebra _ _ :=
    (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2
      ((functorModule.ofSelf_toAlgebra _).trans (functorModule.ofSelf_toAlgebra _).symm))
  refine ⟨hT, ⟨_, _, _, _, hD⟩, F, e.hom, hF, FurtherNotions.isCocontinuousModuleFunctor_of_iso
    hM.1.isCoCartesianFibration hT.1.isCoCartesianFibration e hs hr, fun h => ?_⟩
  obtain ⟨-, o, ho⟩ := hT.exists_isHomInitial
  have : Quasicategory (NMarked.{u + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hM.1.isCoCartesianFibration.1
  have := hT.1.isCoCartesianFibration.1
  have := quasicategory_fibre (functorModule.toBase (qcohProj (point k))
    (Prestack.pullback (𝟙 (point k)))) (NMarked.pt.{u + 1} (ι := Unit) 0)
  have := quasicategory_fibre
    (functorModule.toBase (qcohProj (fibreProduct (𝟙 (point k)) (𝟙 (point k))))
      (Prestack.pullback (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k)) ≫ 𝟙 (point k))))
    (NMarked.pt.{u + 1} (ι := Unit) 0)
  have hs' := (Iso.inv_comp_eq _).2 hs.symm
  have h₁ : fibreMap e.hom hs (NMarked.pt.{u + 1} (ι := Unit) 0) ≫ fibreMap e.inv hs' _ = 𝟙 _ :=
    (cancel_mono (fibre _ _).ι).1 (by simp [fibreMap])
  have h₂ := ((FurtherTheory.areNaturallyEquivalent_of_isHomInitial (F := SSet.const o)
    (fun x => by rwa [SSet.const_app_vertex]) hF₀).trans h).comp_right (fibreMap e.inv hs' _)
  rw [h₁, SSet.const_comp] at h₂
  have h₃ : IsEquivalence (ZeroCategory.isTerminalPoint.from (fibre (functorModule.toBase
      (qcohProj (point k)) (Prestack.pullback (𝟙 (point k)))) (NMarked.pt 0) : SSet.{u + 1})) := by
    refine ⟨inferInstance, inferInstance, SSet.const _, (SSet.comp_const _ _).symm ▸ h₂.symm, ?_⟩
    rw [ZeroCategory.isTerminalPoint.hom_ext (_ ≫ _) (𝟙 _)]
    exact areNaturallyEquivalent_refl _
  exact LinearSheaves.not_isEquivalence_toPoint_qcoh_point (k := k)
    ((FurtherNotions.isEquivalence_functorModuleFamily_zero hk hk (isSymMonFunctor_pullback hq
      (𝟙 (point k)))).of_comp_left ((congrArg IsEquivalence
        (ZeroCategory.isTerminalPoint.hom_ext _ _)).mpr h₃))

end TrivialGroup

end ComplementaryLemmas.DeEquivariantization
