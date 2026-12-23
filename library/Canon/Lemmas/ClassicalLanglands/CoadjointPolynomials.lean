/-
Polynomials on the dual of the Lie algebra that are invariant under the group and its points.
-/
import Canon.ClassicalLanglands.CoadjointComodule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.Hopf.UnipotentPoints

/-!
# Invariant polynomials on the dual of the Lie algebra

A polynomial that the group scheme leaves invariant is fixed by its points.  Over an algebraically
closed field of characteristic zero the converse holds, so that nilpotency of coadjoint vectors can
be tested with the polynomials fixed by the points.
-/

noncomputable section

universe u w

open TensorProduct WithConv

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- At a point the coaction is the action of the point on linear polynomials. -/
theorem rid_lTensor_adjointPolynomialCoact_ι (g : H →ₐ[k] k) (ξ : PointDerivation k H) :
    Algebra.TensorProduct.rid k k (SymmetricAlgebra k (PointDerivation k H))
        (Algebra.TensorProduct.map (AlgHom.id k _) g
          (adjointPolynomialCoact k H (SymmetricAlgebra.ι k _ ξ))) =
      adjointOnPolynomials (toConv g) (SymmetricAlgebra.ι k _ ξ) := by
  simp only [adjointPolynomialCoact, adjointOnPolynomials, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply]
  rw [show lieAdjointRepresentation k H (toConv g) ξ =
    (adjointComodule k H).toRightComodule.convAction (toConv g.toLinearMap) ξ from
      (convAction_adjointComodule_point g ξ).symm]
  change Algebra.TensorProduct.rid k k _ (Algebra.TensorProduct.map (AlgHom.id k _) g
      ((SymmetricAlgebra.ι k (PointDerivation k H)).rTensor H
        (show PointDerivation k H ⊗[k] H from (adjointComodule k H).coact ξ))) =
    SymmetricAlgebra.ι k _ (TensorProduct.rid k _ (g.toLinearMap.lTensor _
      (show PointDerivation k H ⊗[k] H from (adjointComodule k H).coact ξ)))
  generalize (show PointDerivation k H ⊗[k] H from (adjointComodule k H).coact ξ) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul η a => simp

/-- At a point the coaction is the action of the point. -/
theorem rid_lTensor_adjointPolynomialCoact (g : H →ₐ[k] k)
    (f : SymmetricAlgebra k (PointDerivation k H)) :
    Algebra.TensorProduct.rid k k (SymmetricAlgebra k (PointDerivation k H))
        (Algebra.TensorProduct.map (AlgHom.id k _) g (adjointPolynomialCoact k H f)) =
      adjointOnPolynomials (toConv g) f := by
  have key : ((Algebra.TensorProduct.rid k k
    (SymmetricAlgebra k (PointDerivation k H))).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k _) g)).comp (adjointPolynomialCoact k H) =
        adjointOnPolynomials (toConv g) := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => ?_)
    exact rid_lTensor_adjointPolynomialCoact_ι g ξ
  exact DFunLike.congr_fun key f

/-- An invariant polynomial is fixed by all points. -/
theorem adjointOnPolynomials_eq_self {f : SymmetricAlgebra k (PointDerivation k H)}
    (hf : adjointPolynomialCoact k H f = f ⊗ₜ[k] 1) (g : WithConv (H →ₐ[k] k)) :
    adjointOnPolynomials g f = f := by
  rw [← toConv_ofConv g, ← rid_lTensor_adjointPolynomialCoact, hf]
  simp

/-- A polynomial that all points fix is invariant. -/
theorem adjointPolynomialCoact_eq_tmul_one [IsAlgClosed k] [CharZero k]
    {f : SymmetricAlgebra k (PointDerivation k H)}
    (hinv : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) :
    adjointPolynomialCoact k H f = f ⊗ₜ[k] 1 := by
  classical
  have : IsReduced H := isReduced_of_charZero (k := k)
  let b := Module.Free.chooseBasis k (SymmetricAlgebra k (PointDerivation k H))
  have key : ∀ (g : H →ₐ[k] k) (z : SymmetricAlgebra k (PointDerivation k H) ⊗[k] H) i,
      g (TensorProduct.equivFinsuppOfBasisLeft b z i) = b.repr (Algebra.TensorProduct.rid k k _
        (Algebra.TensorProduct.map (AlgHom.id k _) g z)) i := fun g z i => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a h => simp [mul_comm]
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  refine sub_eq_zero.1 (IsNilpotent.eq_zero
    (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k fun g => ?_))
  rw [map_sub, key, key, rid_lTensor_adjointPolynomialCoact, hinv]
  simp

/-- **Nilpotency is tested by the polynomials that the points fix.** -/
theorem isNilpotentCoadjoint_iff_points [IsAlgClosed k] [CharZero k] {A : Type w} [CommRing A]
    [Algebra k A] {s : A ⊗[k] Module.Dual k (PointDerivation k H)} :
    IsNilpotentCoadjoint s ↔ ∀ n : ℕ, 0 < n →
      ∀ f ∈ (LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H))) ^ n,
        (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
          SymmetricAlgebra.lift (coadjointValue s) f = 0 :=
  forall₄_congr fun _ _ _ _ ↦
    imp_congr_left ⟨adjointOnPolynomials_eq_self, adjointPolynomialCoact_eq_tmul_one⟩

end HopfAlgebra

end
