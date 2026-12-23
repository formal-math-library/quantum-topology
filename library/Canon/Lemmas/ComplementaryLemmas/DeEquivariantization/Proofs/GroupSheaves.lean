import Canon.AlgebraicGeometry.Stack.ClassifyingStack.GroupPullback
import Canon.Lemmas.ComplementaryLemmas.DeEquivariantization.Proofs.QuotientStacks
import Canon.Lemmas.ComplementaryLemmas.DeEquivariantization.TensorEquivalence
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryAffine
import Canon.Lemmas.FurtherNotions.SelfModule.TensorIso

/-!
# The complexes de-equivariantize to the sheaves on the group

For a smooth affine group `G` over a field of characteristic zero the functor
`p^* : Vect ⊗_{Rep(G)} Vect ⟶ QCoh(G)`, the external tensor product of sheaves along the two maps
from `G = pt ×_{pt/G} pt` to the point, exists and is an equivalence.

## Main results

* `ComplementaryLemmas.DeEquivariantization.exists_groupPullback`
* `ComplementaryLemmas.DeEquivariantization.isEquivalence_groupPullback`
-/

universe u

open CategoryTheory Limits SSet Simplicial InfinityCat DerivedGeometry DerivedGeometry.Prestack
  SSet.MonoidalDGCatCont

namespace ComplementaryLemmas.DeEquivariantization

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : point k ⟶ Z}

/-- The sheaves on a smooth affine group are the tensor product of the complexes with themselves
over the representations, through any external tensor product. -/
theorem isModuleTensorProduct_group (hη : IsClassifyingStack k H η)
    {E : functorPairs (qcohProj (pathReplacement π)) (qcohProj (point k))
      (pullback (pathReplacement.proj π)) (pullback π) ⟶
        functorModule (qcohProj (fibreProduct π π)) (pullback (fibreProduct.fst π π ≫ π))}
    (hE : IsExternalTensorProduct (qcohProj (pathReplacement π)) (qcohProj (point k))
      (qcohProj (fibreProduct π π)) (pullback (pathReplacement.proj π)) (pullback π)
      (pullback (fibreProduct.fst π π ≫ π)) (pullback (fibreProduct.toPathReplacement π π))
      (pullback (fibreProduct.fst π π)) E) :
    IsModuleTensorProduct.{u} (qcohProj Z)
      (functorModule.toBase (qcohProj (pathReplacement π)) (pullback (pathReplacement.proj π)))
      (functorModule.toAlgebra (qcohProj (pathReplacement π)) (pullback (pathReplacement.proj π)))
      (functorModule.toBase (qcohProj (point k)) (pullback π))
      (functorModule.toAlgebra (qcohProj (point k)) (pullback π))
      (functorModule.toBase (qcohProj (fibreProduct π π)) (pullback (fibreProduct.fst π π ≫ π)))
      (functorModule.toAlgebra (qcohProj (fibreProduct π π)) (pullback (fibreProduct.fst π π ≫ π)))
      E := by
  have hZ := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨o, ho⟩ := animatedAlgebras.exists_isStronglyInitial k
  exact isModuleTensorProduct_of_isAffineMorphism hZ (isPerfectArtinStack_pointPrestack k)
    (pathReplacement.proj π) (leftFibrations_pathReplacement_proj π)
    (FurtherTheorems.PerfectTransforms.isAffineMorphism_proj_of_isStronglyInitial hZ.1.2.1 (o := o) ho
      π) π (fibreProduct.toPathReplacement_proj π π) (isPullback_points_toPathReplacement π π) hE

/-- **The functor `p^*` exists** for a smooth affine group. -/
theorem exists_groupPullback (hη : IsClassifyingStack k H η) (hπ : IsTrivialTorsorPoint k H η π) :
    ∃ D : DeEquivariantization hη hπ
        (functorModule.toBase (qcohProj (pathReplacement π)) (pullback (pathReplacement.proj π)))
        (functorModule.toAlgebra (qcohProj (pathReplacement π))
          (pullback (pathReplacement.proj π))), Nonempty (GroupPullback D) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨E, hE⟩ := exists_isExternalTensorProduct (isSymmetricMonoidal_qcohProj hm Z)
    (isSymmetricMonoidal_qcohProj hm (pathReplacement π))
    (isSymmetricMonoidal_qcohProj hm (point k)) (isSymmetricMonoidal_qcohProj hm (fibreProduct π π))
    (isSymMonFunctor_pullback hm (pathReplacement.proj π)) (isSymMonFunctor_pullback hm π)
    (isSymMonFunctor_pullback hm (fibreProduct.toPathReplacement π π))
    (isSymMonFunctor_pullback hm (fibreProduct.fst π π))
    (fT := pullback (fibreProduct.fst π π ≫ π))
    (by rw [← pullback_comp, fibreProduct.toPathReplacement_proj]) (by rw [← pullback_comp])
  have hD := isModuleTensorProduct_group hη hE
  obtain ⟨-, -, -, hT, -⟩ := id hD
  exact ⟨⟨_, _, _, E, hD⟩, ⟨𝟙 _, FurtherNotions.isCocontinuousModuleFunctor_of_iso
    hT.1.isCoCartesianFibration hT.1.isCoCartesianFibration (Iso.refl _) (Category.id_comp _)
    (Category.id_comp _), by rwa [Category.comp_id]⟩⟩

/-- **The functor `p^*` is an equivalence** for a smooth affine group. -/
theorem isEquivalence_groupPullback {hη : IsClassifyingStack k H η}
    {hπ : IsTrivialTorsorPoint k H η π}
    {D : DeEquivariantization hη hπ
      (functorModule.toBase (qcohProj (pathReplacement π)) (pullback (pathReplacement.proj π)))
      (functorModule.toAlgebra (qcohProj (pathReplacement π)) (pullback (pathReplacement.proj π)))}
    (p : GroupPullback D) :
    InfinityCat.IsEquivalence
      (fibreMap p.map p.isCocontinuousModuleFunctor.2.1 (NMarked.pt 0)) :=
  D.isModuleTensorProduct.isEquivalence_fibreMap p.isCocontinuousModuleFunctor
    (isModuleTensorProduct_group hη p.isExternalTensorProduct)

end ComplementaryLemmas.DeEquivariantization
