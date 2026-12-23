/-
The bialgebra structure of the FRT algebra.
-/
import Canon.Hopf.FRT.Algebra

/-!
# The bialgebra structure of `A(R)`

The comultiplication and counit of `FRTBialgebra R` take the matrix of generators `T` to its
entrywise product `T ⊗ T` and to the identity matrix: `Δ (t i j) = ∑ l, t i l ⊗ t l j`,
`ε (t i j) = δ i j`.
-/

open scoped TensorProduct

open Bialgebra.FRT

universe u

namespace FRTBialgebra

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
  (R : Matrix (ι × ι) (ι × ι) k)

/-- The matrix `∑ l, t i l ⊗ t l j` satisfies the relations of `A(R)`. -/
theorem isRTT_comul :
    IsRTT R (Matrix.of fun i j => ∑ l, gen R i l ⊗ₜ[k] gen R l j) := by
  have h := ((isRTT_gen R).map (Algebra.TensorProduct.includeLeft :
      FRTBialgebra R →ₐ[k] FRTBialgebra R ⊗[k] FRTBialgebra R)).mul
    ((isRTT_gen R).map (Algebra.TensorProduct.includeRight :
      FRTBialgebra R →ₐ[k] FRTBialgebra R ⊗[k] FRTBialgebra R))
    (fun a b c d => by simp [Commute, SemiconjBy])
  have e : (Matrix.of fun i j => ∑ l, gen R i l ⊗ₜ[k] gen R l j) =
      (gen R).map (Algebra.TensorProduct.includeLeft :
          FRTBialgebra R →ₐ[k] FRTBialgebra R ⊗[k] FRTBialgebra R) *
        (gen R).map (Algebra.TensorProduct.includeRight :
          FRTBialgebra R →ₐ[k] FRTBialgebra R ⊗[k] FRTBialgebra R) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [e]
  exact h

/-- The comultiplication: the homomorphism that sends `t i j` to `∑ l, t i l ⊗ t l j`. -/
noncomputable def comulHom : FRTBialgebra R →ₐ[k] FRTBialgebra R ⊗[k] FRTBialgebra R :=
  lift (Matrix.of fun i j => ∑ l, gen R i l ⊗ₜ[k] gen R l j) (isRTT_comul R)

theorem comulHom_gen (i j : ι) : comulHom R (gen R i j) = ∑ l, gen R i l ⊗ₜ[k] gen R l j :=
  lift_gen _ _ i j

/-- The counit: the homomorphism that sends `t i j` to `δ i j`. -/
noncomputable def counitHom : FRTBialgebra R →ₐ[k] k :=
  lift (Matrix.of fun i j => if i = j then 1 else 0) isRTT_one

theorem counitHom_gen (i j : ι) : counitHom R (gen R i j) = if i = j then 1 else 0 :=
  lift_gen _ _ i j

/-- The bialgebra structure of `A(R)`: `Δ (t i j) = ∑ l, t i l ⊗ t l j` and `ε (t i j) = δ i j`.

See more: douglas-quantum-traces-sl p.48
Convention: for any matrix R over a commutative ring. -/
noncomputable instance instBialgebra : Bialgebra k (FRTBialgebra R) :=
  Bialgebra.ofAlgHom (comulHom R) (counitHom R)
    (isUniversal.coalgebra_axioms _ _ (comulHom_gen R) (counitHom_gen R)).1
    (isUniversal.coalgebra_axioms _ _ (comulHom_gen R) (counitHom_gen R)).2.1
    (isUniversal.coalgebra_axioms _ _ (comulHom_gen R) (counitHom_gen R)).2.2

theorem comul_gen (i j : ι) :
    Coalgebra.comul (R := k) (gen R i j) = ∑ l, gen R i l ⊗ₜ[k] gen R l j :=
  comulHom_gen R i j

theorem counit_gen (i j : ι) :
    Coalgebra.counit (R := k) (gen R i j) = if i = j then 1 else 0 :=
  counitHom_gen R i j

end FRTBialgebra
