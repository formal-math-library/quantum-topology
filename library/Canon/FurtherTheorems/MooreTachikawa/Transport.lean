/-
Correspondences with their groups read in other ways.
-/
import Canon.Lemmas.Hamiltonian.Point
import Canon.FurtherTheorems.MooreTachikawa.Action
import Canon.FurtherTheorems.MooreTachikawa.Basic

/-!
# The groups of a correspondence

A group of a correspondence may be replaced along a homomorphism, and both groups may be gathered
on one side.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Correspondence.pullSource`,
  `FurtherTheorems.MooreTachikawa.Correspondence.pullTarget`: another source or target, acting through
  a homomorphism.
* `FurtherTheorems.MooreTachikawa.Correspondence.toSource`,
  `FurtherTheorems.MooreTachikawa.Correspondence.toTarget`: both groups on one side.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open HamiltonianWitness (trivialAction trivialGroup)

namespace FurtherTheorems.MooreTachikawa

variable {G H K : ComplexAlgebraicGroup}

/-- The trivial action is trivial. -/
theorem trivialAction_act {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A)
    (g : G.Point) (x : A) : (trivialAction P G).act g x = x := by
  rw [HamiltonianAction.act_apply]
  refine (HamiltonianWitness.formAction_trivialAlgebra g.toLinearMap x).trans ?_
  rw [AlgHom.toLinearMap_apply, map_one, one_smul]

namespace Correspondence

/-- The correspondence `X` from `G` to `H` as one from `K` to `H`, along a homomorphism `K → G`. -/
def pullSource (φ : G.functions →ₐc[ℂ] K.functions) (X : Correspondence G H) :
    Correspondence K H where
  carrier := X.carrier
  poisson := X.poisson
  isSymplectic := X.isSymplectic
  isHolonomic := X.isHolonomic
  source := pullAction φ X.source
  target := X.target
  act_comm k h x := by rw [pullAction_act, X.act_comm]
  source_comoment k η := by rw [pullAction_act, X.source_comoment]
  target_comoment h ξ := X.target_comoment h _
  scaling := X.scaling
  scale_source t k x := by rw [pullAction_act, X.scale_source]
  scale_target := X.scale_target
  scale_source_comoment t ξ := X.scale_source_comoment t _
  scale_target_comoment := X.scale_target_comoment

/-- The correspondence `X` from `G` to `H` as one from `G` to `K`, along a homomorphism `K → H`. -/
def pullTarget (φ : H.functions →ₐc[ℂ] K.functions) (X : Correspondence G H) :
    Correspondence G K where
  carrier := X.carrier
  poisson := X.poisson
  isSymplectic := X.isSymplectic
  isHolonomic := X.isHolonomic
  source := X.source
  target := pullAction φ X.target
  act_comm g k x := by rw [pullAction_act, X.act_comm]
  source_comoment g η := X.source_comoment g _
  target_comoment k ξ := by rw [pullAction_act, X.target_comoment]
  scaling := X.scaling
  scale_source := X.scale_source
  scale_target t k x := by rw [pullAction_act, X.scale_target]
  scale_source_comoment := X.scale_source_comoment
  scale_target_comoment t ξ := X.scale_target_comoment t _

/-- The two groups of a correspondence commute. -/
theorem commutingActions (X : Correspondence G H) : CommutingActions X.source X.target :=
  ⟨X.act_comm, X.source_comoment, X.target_comoment⟩

/-- The correspondence `X` from `G` to `H` as one from `G × H` to the trivial group. -/
def toSource (X : Correspondence G H) : Correspondence (prodGroup G H) trivialGroup where
  carrier := X.carrier
  poisson := X.poisson
  isSymplectic := X.isSymplectic
  isHolonomic := X.isHolonomic
  source := prodAction X.source X.target X.commutingActions
  target := trivialAction X.poisson trivialGroup
  act_comm p k x := by rw [trivialAction_act, trivialAction_act]
  source_comoment p η := map_zero _
  target_comoment k ζ := trivialAction_act _ _ _
  scaling := X.scaling
  scale_source t p x := by rw [prodAction_act, prodAction_act, X.scale_source, X.scale_target]
  scale_target t k x := by rw [trivialAction_act, trivialAction_act]
  scale_source_comoment t ζ := by
    rw [prodAction_comoment, map_add, X.scale_source_comoment, X.scale_target_comoment, smul_add]
  scale_target_comoment t η := (map_zero _).trans (smul_zero _).symm

/-- The correspondence `X` from `G` to `H` as one from the trivial group to `G × H`. -/
def toTarget (X : Correspondence G H) : Correspondence trivialGroup (prodGroup G H) where
  carrier := X.carrier
  poisson := X.poisson
  isSymplectic := X.isSymplectic
  isHolonomic := X.isHolonomic
  source := trivialAction X.poisson trivialGroup
  target := prodAction X.source X.target X.commutingActions
  act_comm k p x := by rw [trivialAction_act, trivialAction_act]
  source_comoment k ζ := trivialAction_act _ _ _
  target_comoment p η := map_zero _
  scaling := X.scaling
  scale_source t k x := by rw [trivialAction_act, trivialAction_act]
  scale_target t p x := by rw [prodAction_act, prodAction_act, X.scale_source, X.scale_target]
  scale_source_comoment t η := (map_zero _).trans (smul_zero _).symm
  scale_target_comoment t ζ := by
    rw [prodAction_comoment, map_add, X.scale_source_comoment, X.scale_target_comoment, smul_add]

end Correspondence

end FurtherTheorems.MooreTachikawa
