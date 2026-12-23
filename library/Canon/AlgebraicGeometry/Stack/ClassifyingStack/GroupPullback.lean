import Canon.AlgebraicGeometry.Group.Action.Category.DeEquivariantization
import Canon.DerivedGeometry.IntegralTransform

/-!
# From the de-equivariantization of the complexes to the sheaves on the group

Let `π : pt ⟶ pt/G` be the trivial torsor of an affine algebraic group `G` over a field of
characteristic zero.  The complexes, on which the representations of `G` act through the forgetful
functor, have a de-equivariantization `Vect ⊗_{Rep(G)} Vect`.  Pulling sheaves back along the two
projections of `G = pt ×_{pt/G} pt` gives a functor from it to the sheaves on `G`.

## Main definitions

* `SSet.MonoidalDGCatCont.GroupPullback`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SSet.MonoidalDGCatCont

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : point k ⟶ Z}
  {hη : IsClassifyingStack k H η} {hπ : IsTrivialTorsorPoint k H η π}

/-- The functor `p^* : Vect ⊗_{Rep(G)} Vect ⟶ QCoh(G)` for an affine algebraic group `G`, from the
de-equivariantization `D` of the complexes.  It preserves colimits, is linear over the
representations, and takes `v ⊠ w` to the tensor product of the pullbacks of `v` and `w` along the
two maps `G = pt ×_{pt/G} pt ⟶ pt`.

See more: gaitsgory-sheaves-of-categories p.63
Convention: the fibre product of prestacks is taken with paths, so one copy of the point is replaced by the path space of the trivial torsor, which is equivalent to it; the functor is given with its action of the representations, and is unique up to equivalence; its linearity over `G` is no part of the notion. -/
structure GroupPullback (D : DeEquivariantization hη hπ
    (functorModule.toBase (qcohProj (pathReplacement π)) (pullback (pathReplacement.proj π)))
    (functorModule.toAlgebra (qcohProj (pathReplacement π))
      (pullback (pathReplacement.proj π)))) where
  /-- The functor `p^*`. -/
  map : D.cat ⟶ functorModule (qcohProj (fibreProduct π π)) (pullback (fibreProduct.fst π π ≫ π))
  /-- It preserves colimits and is linear over the representations. -/
  isCocontinuousModuleFunctor : IsCocontinuousModuleFunctor.{u} D.toMarked D.toRep
    (functorModule.toBase _ _) (functorModule.toAlgebra _ _) map
  /-- On pairs of complexes it is the external tensor product. -/
  isExternalTensorProduct : IsExternalTensorProduct (qcohProj (pathReplacement π))
    (qcohProj (point k)) (qcohProj (fibreProduct π π)) (pullback (pathReplacement.proj π))
    (pullback π) (pullback (fibreProduct.fst π π ≫ π))
    (pullback (fibreProduct.toPathReplacement π π)) (pullback (fibreProduct.fst π π)) (D.pair ≫ map)

end SSet.MonoidalDGCatCont
