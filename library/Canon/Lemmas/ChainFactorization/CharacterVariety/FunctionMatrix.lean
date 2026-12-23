import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication

/-!
# Matrices with entries in the functions on a quantum group

The functions on a Hopf algebra `H` with values in a commutative algebra `B` are an algebra under
convolution.  A representation of `H` on `V` is an invertible matrix `U` with entries in it, and a
matrix `d` with entries in `B` has the conjugate `U⁻¹ d U`, whose value at `h` is `∑ S(h₁) d h₂`.

## Main definitions

* `ChainFactorization.ClassicalPoint.evalAt`: the value of a matrix of functions.
* `ChainFactorization.ClassicalPoint.repUnit`: the matrix of a representation.
* `ChainFactorization.ClassicalPoint.moved`: the conjugate `U⁻¹ d U`.

## Main results

* `ChainFactorization.ClassicalPoint.evalAt_moved`: the values of the conjugate.
-/

open TensorProduct QuantumGroup Coalgebra WithConv
open scoped RingTheory.LinearMap

noncomputable section

-- the tensor products with functions on the quantum group are semirings two classes deep
set_option maxSynthPendingDepth 3

namespace ChainFactorization.ClassicalPoint

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {B : Type*} [CommRing B] [Algebra ℂ B]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The value at `h` of a matrix with entries in the functions on `H`. -/
def evalAt (h : H) : Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B) →ₗ[ℂ] Module.End ℂ V ⊗[ℂ] B :=
  LinearMap.lTensor _
    { toFun := fun u => u.ofConv h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem evalAt_tmul (h : H) (e : Module.End ℂ V) (u : WithConv (H →ₗ[ℂ] B)) :
    evalAt h (e ⊗ₜ[ℂ] u) = e ⊗ₜ[ℂ] u.ofConv h :=
  rfl

theorem entriesOf_evalAt (h : H) (X : Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B))
    (ξ : Module.Dual ℂ (Module.End ℂ V)) :
    entriesOf (evalAt h X) ξ = (entriesOf X ξ).ofConv h := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e u => simp [evalAt_tmul, entriesOf_tmul]
  | add s t hs ht => simp [hs, ht]

theorem evalAt_mul (h : H) (X Y : Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B)) :
    evalAt h (X * Y) =
      ∑ i ∈ (ℛ ℂ h).index, evalAt ((ℛ ℂ h).left i) X * evalAt ((ℛ ℂ h).right i) Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [add_mul, map_add, hs, ht, Finset.sum_add_distrib]
  | tmul e u =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [mul_add, map_add, hs, ht, Finset.sum_add_distrib]
    | tmul e' u' =>
      simp [evalAt_tmul, (ℛ ℂ h).convMul_apply, TensorProduct.tmul_sum]

/-- A constant as a function on `H`. -/
def constFunction : B →ₐ[ℂ] WithConv (H →ₗ[ℂ] B) where
  toFun b := toConv ((Coalgebra.counit (R := ℂ) (A := H)).smulRight b)
  map_one' := by
    ext h
    show Coalgebra.counit (R := ℂ) h • (1 : B) = _
    rw [LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one]
  map_mul' a b := by
    ext h
    rw [(ℛ ℂ h).convMul_apply]
    simp only [LinearMap.smulRight_apply, smul_mul_smul_comm, ← Finset.sum_smul]
    congr 1
    have := congrArg (Coalgebra.counit (R := ℂ)) (Coalgebra.sum_counit_smul (ℛ ℂ h))
    simp only [map_sum, map_smul, smul_eq_mul] at this
    exact this.symm
  map_zero' := by ext h; simp
  map_add' a b := by ext h; simp [smul_add]
  commutes' c := by
    ext h
    show Coalgebra.counit (R := ℂ) h • algebraMap ℂ B c = _
    rw [LinearMap.convAlgebraMap_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_comm]

/-- A matrix with entries in `B` as one with constant entries. -/
def constMatrix : Module.End ℂ V ⊗[ℂ] B →ₐ[ℂ] Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) constFunction

theorem evalAt_constMatrix (h : H) (X : Module.End ℂ V ⊗[ℂ] B) :
    evalAt h (constMatrix X) = Coalgebra.counit (R := ℂ) h • X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => simp [constMatrix, evalAt_tmul, constFunction, TensorProduct.tmul_smul]
  | add s t hs ht => simp [hs, ht]

theorem evalAt_one (h : H) :
    evalAt h (1 : Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B)) = Coalgebra.counit (R := ℂ) h • 1 := by
  rw [← map_one (constMatrix (H := H) (B := B) (V := V)), evalAt_constMatrix]

theorem evalAt_constMatrix_mul (h : H) (d : Module.End ℂ V ⊗[ℂ] B)
    (X : Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B)) :
    evalAt h (constMatrix d * X) = d * evalAt h X ∧
      evalAt h (X * constMatrix d) = evalAt h X * d := by
  constructor <;> rw [evalAt_mul] <;> simp only [evalAt_constMatrix]
  · simp only [smul_mul_assoc, ← mul_smul_comm]
    rw [← Finset.mul_sum]
    congr 1
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ ℂ h)]
    simp only [evalAt]
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e u =>
      simp [TensorProduct.tmul_sum, TensorProduct.smul_tmul']
      rfl
    | add s t hs ht => simp only [map_add, smul_add, Finset.sum_add_distrib, hs, ht]
  · simp only [mul_smul_comm, ← smul_mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    have hh : ∑ i ∈ (ℛ ℂ h).index, Coalgebra.counit (R := ℂ) ((ℛ ℂ h).right i) • (ℛ ℂ h).left i =
        h := by
      have := congr(TensorProduct.rid ℂ H $(Coalgebra.sum_tmul_counit_eq (R := ℂ) (ℛ ℂ h)))
      simpa [-Coalgebra.sum_tmul_counit_eq, map_sum] using this
    conv_rhs => rw [← hh]
    simp only [evalAt]
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e u =>
      simp [TensorProduct.tmul_sum, TensorProduct.smul_tmul']
      rfl
    | add s t hs ht => simp only [map_add, smul_add, Finset.sum_add_distrib, hs, ht]

theorem ext_evalAt [Module.Finite ℂ V] [Module.Free ℂ V]
    {X Y : Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B)} (h : ∀ a, evalAt a X = evalAt a Y) :
    X = Y :=
  eq_of_entriesOf fun ξ => WithConv.ext (LinearMap.ext fun a => by
    rw [← entriesOf_evalAt, ← entriesOf_evalAt, h])

variable (B) in
/-- The matrix of a representation in the functions on `H`. -/
def repMatrix [Module.Finite ℂ V] [Module.Free ℂ V] (ρ : H →ₗ[ℂ] Module.End ℂ V) :
    Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B) :=
  ofEntries
    { toFun := fun ξ => toConv (Algebra.linearMap ℂ B ∘ₗ ξ ∘ₗ ρ)
      map_add' := fun a b => by ext h; simp
      map_smul' := fun c a => by ext h; simp [Algebra.algebraMap_eq_smul_one, mul_smul] }

theorem evalAt_repMatrix [Module.Finite ℂ V] [Module.Free ℂ V] (ρ : H →ₗ[ℂ] Module.End ℂ V)
    (h : H) : evalAt h (repMatrix B ρ) = ρ h ⊗ₜ[ℂ] (1 : B) :=
  eq_of_entriesOf fun ξ => by
    rw [entriesOf_evalAt, repMatrix, entriesOf_ofEntries, entriesOf_tmul]
    exact Algebra.algebraMap_eq_smul_one _

theorem isUnit_repMatrix [Module.Finite ℂ V] [Module.Free ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V) :
    repMatrix B ρ.toLinearMap * repMatrix B (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) = 1 ∧
      repMatrix B (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) * repMatrix B ρ.toLinearMap = 1 := by
  constructor <;> refine ext_evalAt fun h => ?_ <;>
    rw [evalAt_mul, evalAt_one] <;>
    simp only [evalAt_repMatrix, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      AlgHom.toLinearMap_apply, LinearMap.comp_apply, ← map_mul] <;>
    rw [← TensorProduct.sum_tmul, ← map_sum]
  · rw [HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
  · rw [HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']

/-- The matrix of a representation, as a unit. -/
def repUnit (B : Type*) [CommRing B] [Algebra ℂ B] [Module.Finite ℂ V] [Module.Free ℂ V]
    (ρ : H →ₐ[ℂ] Module.End ℂ V) : (Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B))ˣ :=
  ⟨repMatrix B ρ.toLinearMap, repMatrix B (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ),
    (isUnit_repMatrix ρ).1, (isUnit_repMatrix ρ).2⟩

/-- `U⁻¹ d U`: the matrix whose value at `h` is `∑ S(h₁) d h₂`. -/
def moved [Module.Finite ℂ V] [Module.Free ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V)
    (d : Module.End ℂ V ⊗[ℂ] B) : Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B) :=
  (repUnit B ρ)⁻¹.1 * constMatrix d * (repUnit B ρ).1

theorem evalAt_moved [Module.Finite ℂ V] [Module.Free ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V)
    (d : Module.End ℂ V ⊗[ℂ] B) (h : H) :
    evalAt h (moved ρ d) = (conjMap ρ h).rTensor B d := by
  rw [moved, mul_assoc, evalAt_mul]
  simp only [(evalAt_constMatrix_mul _ _ _).1]
  have e : ∀ a, evalAt a (repUnit B ρ).1 = ρ a ⊗ₜ[ℂ] (1 : B) :=
    fun a => evalAt_repMatrix _ a
  have e' : ∀ a, evalAt a (repUnit B ρ)⁻¹.1 = ρ (HopfAlgebra.antipode ℂ a) ⊗ₜ[ℂ] (1 : B) :=
    fun a => evalAt_repMatrix _ a
  simp only [e, e']
  induction d using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [add_mul, mul_add, Finset.sum_add_distrib, map_add, hs, ht]
  | tmul m b =>
    simp only [LinearMap.rTensor_tmul, conjMap_apply ρ _ _ _ (ℛ ℂ h).eq, TensorProduct.sum_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_assoc]

/-- The action on `V ⊗ W`, on the tensor product of the spaces. -/
abbrev tensorRho {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (V W : FreeLusztigRep G ℂ q) :
    RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
  (LusztigRep.tensorObj V.obj W.obj).ρ

end ChainFactorization.ClassicalPoint
