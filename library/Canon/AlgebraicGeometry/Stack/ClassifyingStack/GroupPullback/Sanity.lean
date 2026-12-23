import Canon.AlgebraicGeometry.Stack.ClassifyingStack.GroupPullback
import Canon.InfinityCat.ModuleTensorProduct.Sanity
import Canon.Lemmas.ComplementaryLemmas.DeEquivariantization.TrivialPullback
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Ends

/-!
# Tests of the functor from the de-equivariantization of the complexes to the sheaves on the group
-/

namespace SSet.MonoidalDGCatCont.GroupPullbackSanity

universe u

open CategoryTheory SSet Simplicial InfinityCat DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : point k ⟶ Z}
  {hη : IsClassifyingStack k H η} {hπ : IsTrivialTorsorPoint k H η π}
  {D : DeEquivariantization hη hπ
    (functorModule.toBase (qcohProj (pathReplacement π)) (pullback (pathReplacement.proj π)))
    (functorModule.toAlgebra (qcohProj (pathReplacement π))
      (pullback (pathReplacement.proj π)))}

/-- The functor `p^*` is unique up to natural equivalence. -/
theorem areNaturallyEquivalent_map (hG : IsPresentableCommutativeModule.{u} (qcohProj Z)
    (functorModule.toBase (qcohProj (fibreProduct π π)) (pullback (fibreProduct.fst π π ≫ π)))
    (functorModule.toAlgebra (qcohProj (fibreProduct π π)) (pullback (fibreProduct.fst π π ≫ π))))
    (p p' : GroupPullback D) :
    AreNaturallyEquivalent
      (fibreMap p.map p.isCocontinuousModuleFunctor.2.1 (NMarked.pt 0))
      (fibreMap p'.map p'.isCocontinuousModuleFunctor.2.1 (NMarked.pt 0)) := by
  have hP := D.isModuleTensorProduct
  have hF := p.isCocontinuousModuleFunctor
  have hF' := p'.isCocontinuousModuleFunctor
  obtain ⟨Q, hQ, -⟩ := hP.2.2.2.2.2
  have hEs := hG.1.isCoCartesianFibration
  have := hEs.1
  have : Quasicategory (NMarked.{u + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre (functorModule.toBase (qcohProj (fibreProduct π π))
    (pullback (fibreProduct.fst π π ≫ π))) (NMarked.pt 0) : SSet.{u + 1}) := quasicategory_fibre _ _
  have hc : HasSmallColimits.{u} (fibre (functorModule.toBase (qcohProj (fibreProduct π π))
      (pullback (fibreProduct.fst π π ≫ π))) (NMarked.pt 0) : SSet.{u + 1}) :=
    FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK => hG.hasColimitsOfShape_fibre hK
  have hQ' := ModuleTensorProductSanity.isBalancedValue_iff.1 hQ
  have e := (hQ'.comp p.map hF.2.1 hF.2.2.1).areNaturallyEquivalent hEs
    (hQ'.comp p'.map hF'.2.1 hF'.2.2.1) (by
      have h := (p.isExternalTensorProduct.areNaturallyEquivalentOver
        p'.isExternalTensorProduct).comp_of_comm (𝟙 _) (Limits.pullback.snd _ _)
          ((Category.id_comp _).trans (IsCommutativeModule.toAlgebraOver_snd _).symm)
      rw [Category.comp_id, Category.comp_id] at h
      rw [Category.assoc, Category.assoc]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ h))
  obtain ⟨χ, -, -, hχ⟩ := ModuleTensorProductSanity.exists_unique_factor hP hQ hc
    ((ModuleTensorProductSanity.isBalancedCocontinuous hP hQ).comp hF'.2.2.2)
  exact (hχ _ hF.2.2.2 e).symm.trans (hχ _ hF'.2.2.2 (areNaturallyEquivalent_refl _))

/-! ### The trivial group -/

open ComplementaryLemmas.DeEquivariantization in
/-- **For the trivial group** the functor `p^*` exists and is an equivalence. -/
theorem exists_isEquivalence_trivialGroup (k : Type u) [Field k] [CharZero k] :
    ∃ (D : DeEquivariantization (isClassifyingStack_trivialGroup k) (isTrivialTorsorPoint_id k)
        (functorModule.toBase (qcohProj (pathReplacement (𝟙 (point k))))
          (pullback (pathReplacement.proj (𝟙 (point k)))))
        (functorModule.toAlgebra (qcohProj (pathReplacement (𝟙 (point k))))
          (pullback (pathReplacement.proj (𝟙 (point k))))))
      (p : GroupPullback D),
      InfinityCat.IsEquivalence
        (fibreMap p.map p.isCocontinuousModuleFunctor.2.1 (NMarked.pt 0)) := by
  have : IsIso (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k))) := isIso_fibreProduct_fst _ _
  have ha : fibreProduct.toPathReplacement (𝟙 (point k)) (𝟙 (point k)) = 𝟙 _ := by
    refine (cancel_mono (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k)))).1 ?_
    exact (fibreProduct.toPathReplacement_proj _ _).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨P, hP, F, hF, he, hE⟩ :=
    exists_isExternalTensorProduct_of_isIso (fibreProduct.fst (𝟙 (point k)) (𝟙 (point k)))
  rw [← ha] at hE
  exact ⟨⟨_, _, _, P, hP⟩, ⟨F, hF, hE⟩, he⟩

end SSet.MonoidalDGCatCont.GroupPullbackSanity
