/-
A natural action of the points of an affine group on a vector space is a comodule.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.ComodulePoints

/-!
# Comodules from actions of the points

Let `G = Spec H` be an affine group over a field and `V` a vector space.  If the groups `G(R)` act
on `R ⊗ V`, naturally in the algebra `R`, then `V` is a comodule over `H`: the coaction is the
action of the universal point.

## Main definitions

* `ComplementaryLemmas.ComodulePoints.ofPoints`: the comodule.

## Main results

* `ComplementaryLemmas.ComodulePoints.act_ofPoints`: the points act on the comodule as given.
-/

universe u w

noncomputable section

open WithConv Coalgebra HopfAlgebra
open scoped TensorProduct

namespace ComplementaryLemmas.ComodulePoints

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {V : Type w}
  [AddCommGroup V] [Module k V]

variable (k H) in
/-- The comultiplication as a point of `G × G` is the product of the two projections. -/
theorem ofAlgHom_comul : Points.ofAlgHom k H (Bialgebra.comulAlgHom k H) =
    Points.ofAlgHom k H (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) *
      Points.ofAlgHom k H Algebra.TensorProduct.includeRight := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))
  change comul (R := k) h = LinearMap.mul' k (H ⊗[k] H) (TensorProduct.map
    (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toLinearMap
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap (comul (R := k) h))
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]
  | tmul x y => simp

variable (a : ∀ (R : Type u) [CommRing R] [Algebra k R], Points k H R →* Module.End R (R ⊗[k] V))

/-- The coaction of a group of points that acts naturally: the action of the universal point. -/
def pointsCoact : V →ₗ[k] V ⊗[k] H :=
  (TensorProduct.comm k H V).toLinearMap ∘ₗ
    (a H (universalPoint k H)).restrictScalars k ∘ₗ TensorProduct.mk k H V 1

/-- The value of the coaction. -/
theorem comm_pointsCoact (v : V) :
    TensorProduct.comm k V H (pointsCoact a v) = a H (universalPoint k H) (1 ⊗ₜ v) :=
  (TensorProduct.comm k H V).symm_apply_apply _

variable {a} (ha : ∀ {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  (φ : R →ₐ[k] R') (g : Points k H R) (x : R ⊗[k] V),
    φ.toLinearMap.rTensor V (a R g x) = a R' (pointsMap k H φ g) (φ.toLinearMap.rTensor V x))

include ha in
/-- The action of a point through the coaction. -/
theorem apply_ofAlgHom {R : Type u} [CommRing R] [Algebra k R] (φ : H →ₐ[k] R) (v : V) :
    a R (Points.ofAlgHom k H φ) (1 ⊗ₜ v) =
      φ.toLinearMap.rTensor V (TensorProduct.comm k V H (pointsCoact a v)) := by
  rw [comm_pointsCoact, ha, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  rfl

/-- A group of points that acts on `V` naturally makes `V` a comodule. -/
def ofPoints : RightComodule k H V where
  coact := pointsCoact a
  coassoc := by
    refine LinearMap.ext fun v => (TensorProduct.comm k V (H ⊗[k] H)).injective ?_
    have h1 (s : V ⊗[k] H) (h : H) :
        TensorProduct.comm k V (H ⊗[k] H) (TensorProduct.assoc k V H H (s ⊗ₜ h)) =
          ((1 : H) ⊗ₜ[k] h) •
            (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).toLinearMap.rTensor V
              (TensorProduct.comm k V H s) := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
      | tmul v f => simp [TensorProduct.smul_tmul']
    have h2 (t : H ⊗[k] V) : TensorProduct.comm k V (H ⊗[k] H) (TensorProduct.assoc k V H H
        ((pointsCoact a).rTensor H (TensorProduct.comm k H V t))) =
        a (H ⊗[k] H) (Points.ofAlgHom k H Algebra.TensorProduct.includeLeft)
          ((Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap.rTensor V t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul h w =>
        have e : (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).toLinearMap.rTensor V
            (h ⊗ₜ w) = ((1 : H) ⊗ₜ[k] h) • ((1 : H ⊗[k] H) ⊗ₜ[k] w) := by
          simp [TensorProduct.smul_tmul']
        rw [e, map_smul, apply_ofAlgHom ha, ← h1]
        rfl
    have h3 := h2 (TensorProduct.comm k V H (pointsCoact a v))
    have h4 : TensorProduct.comm k H V (TensorProduct.comm k V H (pointsCoact a v)) =
        pointsCoact a v := (TensorProduct.comm k V H).symm_apply_apply _
    rw [h4, ← apply_ofAlgHom ha, ← Module.End.mul_apply, ← map_mul, ← ofAlgHom_comul,
      apply_ofAlgHom ha] at h3
    exact h3.trans (LinearMap.rTensor_comm ..)
  coact_counit := by
    refine LinearMap.ext fun v => ?_
    have h := apply_ofAlgHom ha (Bialgebra.counitAlgHom k H) v
    have h1 : Points.ofAlgHom k H (Bialgebra.counitAlgHom k H) = 1 :=
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => rfl))
    rw [h1, map_one, Module.End.one_apply, LinearMap.rTensor_comm] at h
    have h2 := congrArg (TensorProduct.lid k V) h
    rw [TensorProduct.lid_tmul, one_smul] at h2
    exact (TensorProduct.lid_comm _).symm.trans h2.symm

/-- The points act on the comodule as given. -/
theorem act_ofPoints {R : Type u} [CommRing R] [Algebra k R] (g : Points k H R) :
    act (ofPoints ha) R g = a R g := by
  refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
  have h : Points.ofAlgHom k H g.val.ofConv = g := Units.ext rfl
  have hr : r ⊗ₜ[k] v = r • ((1 : R) ⊗ₜ[k] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [act_tmul]
  refine Eq.trans ?_ ((congrArg (a R g) hr).trans (map_smul _ _ _)).symm
  refine congrArg (r • ·) ?_
  rw [← h, apply_ofAlgHom ha]
  exact (LinearMap.rTensor_comm ..).symm

end ComplementaryLemmas.ComodulePoints
