import Canon.AGS.ModuliAlgebra
import Canon.Hopf.FDRep.RibbonTwist
import Canon.Lemmas.Hopf.FDRepPartialTrace

/-!
# The q-trace for the representations of a ribbon Hopf algebra

Let `A` be a Hopf algebra with the universal R-matrix `R` and the ribbon element `v`.  A matrix
with entries in an algebra `L` is for every representation `V` of `A` a map from `V* ⊗ V` to `L`.
In a basis of `V` its entries are the values at the matrix units.

## Main results

* `AGS.quantumTrace_eq_sum_matrix`: the q-trace of a matrix `X` is `tr(X τ(g))`, where `τ(g)` is
  the matrix of the group-like element `g = u⁻¹ v` of `A`.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct Hopf BraidedCategory

noncomputable section

namespace AGS

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- In the canonical tensor of a basis an endomorphism can be moved to the other factor. -/
theorem sum_coord_comp_tmul {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {i : Type*} [Fintype i] (b : Module.Basis i k V) (T : Module.End k V)
    (f : V →ₗ[k] W) :
    ∑ p, (b.coord p ∘ₗ T) ⊗ₜ[k] f (b p) = ∑ p, b.coord p ⊗ₜ[k] f (T (b p)) := by
  classical
  have h : ∀ p, b.coord p ∘ₗ T = ∑ q, b.coord p (T (b q)) • b.coord q := fun p =>
    b.ext fun q => by simp [LinearMap.sum_apply, Finsupp.single_apply]
  have h' : ∀ q, f (T (b q)) = ∑ p, b.coord p (T (b q)) • f (b p) := fun q => by
    conv_lhs => rw [← b.sum_repr (T (b q)), map_sum]
    simp
  simp only [h, h', TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
  exact Finset.sum_comm

/-- A two-tensor and the flip on the canonical tensor of a representation and its dual. -/
theorem comm_tensorAction_sum_coord (V : FDRep k A) {i : Type*} [Fintype i]
    (b : Module.Basis i k V.V) {w : A} (hw : ∀ x, w * x = x * w) (t : A ⊗[k] A) :
    TensorProduct.comm k V.V (Module.Dual k V.V) (FDRep.tensorAction V (Vᘁ : FDRep k A) t
        (∑ p, V.ρ w (b p) ⊗ₜ[k] (b.coord p : Module.Dual k V.V))) =
      ∑ p, (b.coord p : Module.Dual k V.V) ⊗ₜ[k]
        V.ρ (LinearMap.mul' k A ((HopfAlgebra.antipode k).lTensor A t) * w) (b p) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, hs, ht, add_mul, TensorProduct.tmul_add,
      Finset.sum_add_distrib]
  | tmul x y =>
    have e : ∀ p, V.ρ (x * HopfAlgebra.antipode k y * w) (b p) =
        V.ρ (x * w) (V.ρ (HopfAlgebra.antipode k y) (b p)) := fun p => by
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_assoc, hw]
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, e]
    refine Eq.trans ?_ (sum_coord_comp_tmul b (V.ρ (HopfAlgebra.antipode k y)) (V.ρ (x * w)))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul]
    rfl

/-- For a universal R-matrix `∑ α ⊗ β` with the Drinfeld element `u` the sum `∑ α S(β)` is
`S(u)`. -/
theorem mul_lTensor_antipode_rMatrix (hR : IsUniversalRMatrix k R) :
    LinearMap.mul' k A ((HopfAlgebra.antipode k).lTensor A R) =
      HopfAlgebra.antipode k (drinfeldElement k R) := by
  have h : ∀ t : A ⊗[k] A, LinearMap.mul' k A ((HopfAlgebra.antipode k).lTensor A
      (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) t)) =
        HopfAlgebra.antipode k (drinfeldElement k t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp [drinfeldElement]
    | tmul x y => simp [drinfeldElement, HopfAlgebra.antipode_mul_antidistrib]
    | add s t hs ht =>
      simp only [drinfeldElement, map_add] at hs ht ⊢
      rw [hs, ht]
  rw [← h, hR.map_antipode]

/-- **The q-trace of Alekseev and Schomerus.**  Let `R` be the R-matrix and `v` the ribbon element
of a ribbon Hopf algebra, whose representations are braided by `R`, and let `θ` act as `v⁻¹`.  The
q-trace of a matrix `X` on the representation `τ` is `tr(X τ(g)) = ∑ X_{pq} τ(g)_{qp}`, where
`g = u⁻¹ v` and `u = ∑ S(β) α` for `R = ∑ α ⊗ β`.  The entry `X_{pq}` is the value of `X` at the
matrix unit `b_p^* ⊗ b_q`. -/
theorem quantumTrace_eq_sum_matrix (hv : IsRibbonElement k R v) [BraidedCategory (FDRep k A)]
    (hβ : ∀ V W : FDRep k A, (β_ V W).hom.1 =
      (TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W R)
    {θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)}
    (hθ : ∀ V : FDRep k A, (θ.hom.app V).1 = V.ρ (Ring.inverse v))
    {L : FDRep k A} (X : Monodromy L) (V : FDRep k A) {i : Type*} [Fintype i] [DecidableEq i]
    (b : Module.Basis i k V.V) :
    (quantumTrace θ X V).1 (1 : k) = ∑ p, ∑ q,
      LinearMap.toMatrix b b (V.ρ (Ring.inverse (drinfeldElement k R) * v)) q p •
        (X V).1 ((b.coord p : Module.Dual k V.V) ⊗ₜ[k] b q) := by
  have hw : ∀ x, Ring.inverse v * x = x * Ring.inverse v := fun x =>
    (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hv.isUnit_ribbon).2 (by
      rw [← mul_assoc, hv.central, mul_assoc, Ring.mul_inverse_cancel _ hv.isUnit_ribbon, mul_one])
  have hg : HopfAlgebra.antipode k (drinfeldElement k R) * Ring.inverse v =
      Ring.inverse (drinfeldElement k R) * v := by
    rw [← Ring.inverse_mul_cancel_left _ (HopfAlgebra.antipode k (drinfeldElement k R))
      hv.toIsUniversalRMatrix.isUnit_drinfeldElement, ← hv.sq, mul_assoc, mul_assoc,
      Ring.mul_inverse_cancel _ hv.isUnit_ribbon, mul_one]
  have h1 : (quantumTrace θ X V).1 (1 : k) = (X V).1 ((β_ V (Vᘁ : FDRep k A)).hom.1
      ((θ.hom.app V).1.rTensor (Module.Dual k V.V) (coevaluation k V.V 1))) := rfl
  have h2 := comm_tensorAction_sum_coord V b hw R
  rw [mul_lTensor_antipode_rMatrix hv.toIsUniversalRMatrix, hg] at h2
  have h3 : (β_ V (Vᘁ : FDRep k A)).hom.1
      ((θ.hom.app V).1.rTensor (Module.Dual k V.V) (coevaluation k V.V 1)) =
        ∑ p, (b.coord p : Module.Dual k V.V) ⊗ₜ[k]
          V.ρ (Ring.inverse (drinfeldElement k R) * v) (b p) := by
    rw [hβ, hθ, coevaluation_apply_one_eq_sum b, map_sum]
    exact h2
  rw [h1, h3, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_lhs => rw [← b.sum_repr (V.ρ (Ring.inverse (drinfeldElement k R) * v) (b p)),
    TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [TensorProduct.tmul_smul, map_smul, LinearMap.toMatrix_apply]

end AGS

end
