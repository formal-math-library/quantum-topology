/-
Hamiltonian spaces of complex algebraic groups.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.PointTranslation
import Canon.RepresentationTheory.GeometricLanglands.Relative.Anomaly

/-!
# Hamiltonian spaces of complex algebraic groups

A Hamiltonian space of a complex algebraic group `G` is a Hamiltonian action of `G` on an affine
Poisson scheme in the sense of `HamiltonianAction`.  There the group acts on functions by
`(g f)(x) = f(g⁻¹ x)`, so the coaction is twisted by the antipode.

## Main results

* `ComplementaryLemmas.rightCoaction`: the action on functions.
* `ComplementaryLemmas.hamiltonianAction`: the Hamiltonian action.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas

section Coaction

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]

/-- The map `h ⊗ a ↦ a ⊗ S(h)`. -/
def antipodeSwap (k H A : Type*) [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A]
    [Algebra k A] : H ⊗[k] A →ₐ[k] A ⊗[k] H :=
  (Algebra.TensorProduct.comm k H A).toAlgHom.comp
    (Algebra.TensorProduct.map (antipodeAlgHom k H) (AlgHom.id k A))

/-- The value of `antipodeSwap` on a pure tensor. -/
theorem antipodeSwap_tmul (h : H) (a : A) : antipodeSwap k H A (h ⊗ₜ a) = a ⊗ₜ antipode k h := by
  simp [antipodeSwap]

/-- The action of `G` on the functions of a `G`-variety, `(g f)(x) = f(g⁻¹ x)`, as a right
coaction. -/
def rightCoaction (X : ComoduleAlgebra k H A) : RightComodule k H A where
  coact := ((antipodeSwap k H A).comp X.coaction).toLinearMap
  coassoc := by
    let L : H ⊗[k] (H ⊗[k] A) →ₗ[k] A ⊗[k] (H ⊗[k] H) :=
      (TensorProduct.assoc k A H H).toLinearMap ∘ₗ
        (TensorProduct.comm k H (A ⊗[k] H)).toLinearMap ∘ₗ
          TensorProduct.map (antipode k) (antipodeSwap k H A).toLinearMap
    have h₁ (z : H ⊗[k] A) : TensorProduct.assoc k A H H
        (((antipodeSwap k H A).comp X.coaction).toLinearMap.rTensor H (antipodeSwap k H A z)) =
        L (X.coaction.toLinearMap.lTensor H z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul h a => simp [L, antipodeSwap_tmul]
    have h₂ (z : H ⊗[k] A) : (comul (R := k)).lTensor A (antipodeSwap k H A z) =
        L (TensorProduct.assoc k H H A ((comul (R := k)).rTensor A z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul h a =>
        rw [antipodeSwap_tmul, LinearMap.lTensor_tmul, Hopf.comul_antipode, LinearMap.rTensor_tmul]
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [map_add, tmul_add, add_tmul, hz, hw]
        | tmul x y => simp [L, antipodeSwap_tmul]
    refine LinearMap.ext fun f => (h₁ _).trans (Eq.trans (congrArg L ?_) (h₂ _).symm)
    have := LinearMap.congr_fun X.coassoc f
    exact ((LinearEquiv.eq_symm_apply _).1 this).symm
  coact_counit := by
    refine LinearMap.ext fun f => Eq.trans ?_ (LinearMap.congr_fun X.counit f)
    change TensorProduct.rid k A ((counit (R := k)).lTensor A (antipodeSwap k H A (X.coaction f))) =
      TensorProduct.lid k A ((counit (R := k)).rTensor A (X.coaction f))
    induction X.coaction f using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul h a => simp [antipodeSwap_tmul, counit_antipode]

/-- A linear form on the group acts on functions through the antipode. -/
theorem formAction_rightCoaction (X : ComoduleAlgebra k H A) (φ : H →ₗ[k] k) (f : A) :
    (rightCoaction X).formAction φ f =
      TensorProduct.lid k A ((φ ∘ₗ antipode k).rTensor A (X.coaction f)) := by
  change TensorProduct.rid k A (φ.lTensor A (antipodeSwap k H A (X.coaction f))) = _
  induction X.coaction f using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul h a => simp [antipodeSwap_tmul]

/-- A tangent vector at the unit, as a point derivation. -/
def toTangent (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H] :
    PointDerivation k H →ₗ[k] tangentAtOne k H :=
  (PointDerivation.toForm k H).codRestrict _ fun ξ => (mem_tangentAtOne k H).2 fun a b => by
    rw [PointDerivation.toForm_mul, mul_comm (PointDerivation.toForm k H ξ a)]

/-- The contraction of the extended bracket with a point. -/
theorem lid_rTensor_baseChange (P : PoissonAlgebra k A) (g : H →ₐ[k] k) (u v : H ⊗[k] A) :
    TensorProduct.lid k A (g.toLinearMap.rTensor A
      (LinearMap.BilinMap.baseChange H P.bracket u v)) =
      P.bracket (TensorProduct.lid k A (g.toLinearMap.rTensor A u))
        (TensorProduct.lid k A (g.toLinearMap.rTensor A v)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
  | tmul h a =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul h' b => simp [mul_smul, smul_comm (g h)]

end Coaction

/-- A Hamiltonian space of a complex algebraic group `G` is a Hamiltonian action of `G`. -/
def hamiltonianAction (G : ComplexAlgebraicGroup) {A : Type} [CommRing A] [Algebra ℂ A]
    (M : HamiltonianSpace ℂ G.functions A) : HamiltonianAction M.poisson G where
  coaction := rightCoaction M.toComoduleAlgebra
  coact_one := map_one ((antipodeSwap ℂ G.functions A).comp M.coaction)
  coact_mul := map_mul ((antipodeSwap ℂ G.functions A).comp M.coaction)
  act_bracket g a b := by
    simp only [formAction_rightCoaction]
    exact (congrArg _ (congrArg _ (M.symplectic a b))).trans
      (lid_rTensor_baseChange M.poisson (pointInv g) _ _)
  comoment := M.comoment ∘ₗ toTangent ℂ G.functions
  comoment_lie ξ η := (M.equivariant _ _ _ rfl).symm
  comoment_adjoint g ξ := by
    have hform : tangentAtOneForm ℂ G.functions ℂ
        (1 ⊗ₜ toTangent ℂ G.functions (PointDerivation.adjoint g ξ)) =
        PointDerivation.toForm ℂ G.functions (PointDerivation.adjoint g ξ) := by
      ext f
      simp [tangentAtOneForm, toTangent]
    have hinv : toConv (pointInv g).toLinearMap * toConv g.toLinearMap = 1 :=
      Hopf.toConv_comp_antipode_mul g
    have h := M.equivariant_point ℂ (pointInv g) (toTangent ℂ G.functions ξ)
      (1 ⊗ₜ toTangent ℂ G.functions (PointDerivation.adjoint g ξ)) (by
        rw [hform, PointDerivation.toConv_toForm_adjoint, ← mul_assoc, ← mul_assoc, hinv, one_mul]
        rfl)
    rw [formAction_rightCoaction]
    refine (congrArg (TensorProduct.lid ℂ A) h).trans ?_
    simp
  bracket_comoment ξ a := by
    rw [formAction_rightCoaction]
    refine (M.isMoment _ a).trans ?_
    have : PointDerivation.toForm ℂ G.functions ξ ∘ₗ antipode ℂ =
        -PointDerivation.toForm ℂ G.functions ξ :=
      LinearMap.ext fun f => PointDerivation.toForm_antipode ξ f
    rw [this, LinearMap.rTensor_neg, LinearMap.neg_apply, map_neg]
    rfl

end ComplementaryLemmas

end
