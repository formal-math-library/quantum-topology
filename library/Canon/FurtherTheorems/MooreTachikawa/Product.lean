/-
Products of correspondences.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tensor
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.FurtherTheorems.MooreTachikawa.Action
import Canon.FurtherTheorems.MooreTachikawa.ScalingProduct

/-!
# Products of correspondences

## Main definitions

* `FurtherTheorems.MooreTachikawa.Correspondence.prod X Y`: the product of two correspondences, between
  the products of their sources and of their targets.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

namespace Correspondence

variable {G G' H H' : ComplexAlgebraicGroup}

/-- The product of two correspondences. -/
def prod (X : Correspondence G H) (Y : Correspondence G' H') :
    Correspondence (prodGroup G G') (prodGroup H H') where
  carrier := X.carrier ⊗[ℂ] Y.carrier
  poisson := X.poisson.tensorProduct Y.poisson
  isSymplectic :=
    have := X.isSymplectic.finiteType
    have := Y.isSymplectic.finiteType
    have := X.isSymplectic.isReduced
    have := Y.isSymplectic.isReduced
    have : IsReduced (X.carrier ⊗[ℂ] Y.carrier) :=
      GarsideBaxter.MooreTachikawa.isReduced_tensorProduct
    have : Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
      .trans (S := X.carrier) inferInstance inferInstance
    (X.isHolonomic.tensorProduct Y.isHolonomic).isHolomorphicSymplecticVariety
  isHolonomic := X.isHolonomic.tensorProduct Y.isHolonomic
  source := externalAction X.source Y.source
  target := externalAction X.target Y.target
  act_comm g h x := by
    rw [externalAction_act, externalAction_act]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [Algebra.TensorProduct.map_tmul, X.act_comm, Y.act_comm]
  source_comoment g η := by
    rw [externalAction_act, externalAction_comoment]
    simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, X.source_comoment,
      Y.source_comoment]
  target_comoment h ξ := by
    rw [externalAction_act, externalAction_comoment]
    simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, X.target_comoment,
      Y.target_comoment]
  scaling := X.scaling.prod Y.scaling
  scale_source t g x := by
    rw [externalAction_act, Scaling.prod_act]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [Algebra.TensorProduct.map_tmul, X.scale_source, Y.scale_source]
  scale_target t g x := by
    rw [externalAction_act, Scaling.prod_act]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [Algebra.TensorProduct.map_tmul, X.scale_target, Y.scale_target]
  scale_source_comoment t ξ := by
    rw [Scaling.prod_act, externalAction_comoment]
    simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, X.scale_source_comoment,
      Y.scale_source_comoment, smul_add, smul_tmul', tmul_smul]
  scale_target_comoment t ξ := by
    rw [Scaling.prod_act, externalAction_comoment]
    simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, X.scale_target_comoment,
      Y.scale_target_comoment, smul_add, smul_tmul', tmul_smul]

end Correspondence

end FurtherTheorems.MooreTachikawa
