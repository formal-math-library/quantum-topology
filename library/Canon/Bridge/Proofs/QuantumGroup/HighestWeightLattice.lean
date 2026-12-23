/-
Tensor products of the modules of a weight lattice in the two parts of the library.
-/
import Canon.QuantumGroup.IntegrableTensor
import Canon.Bridge.Proofs.QuantumGroup.StandardVector
import Canon.Bridge.Proofs.QuantumGroup.TwistedShapovalov
import Canon.Lemmas.QuantumGroup.TorusTensor

/-!
# Tensor products of the modules of a weight lattice in the two parts of the library

For dominant weights `lam m` of a weight lattice the tensor product of the modules
`V(lam m)` is that of the other part of the library for the numbers `⟨h_i, lam m⟩`; the operators `E_i`,
`F_i`, the integral forms, the standard vectors and the Shapovalov forms correspond.

## Main definitions

* `QuantumGroup.IntegrableModule.ofOtherTensor`: the isomorphism.
* `QuantumGroup.IntegrableModule.ofOtherIntegralForm`: its restriction to the integral forms.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule

universe u v

variable {I : Type u} {C : CartanDatum I} {P : Type v} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The tensor product of the other part of the library is that of the modules of the weight lattice. -/
def ofOtherTensor :
    Canon.QuantumGroup.HighestWeightTensor C.toOther (fun m i => (W.coroot i (lam m)).toNat)
      ≃ₗ[RatFunc ℚ] ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m) :=
  RootForm.tensorOfOther C fun m => labels W (lam m)

/-- The value of the isomorphism on the spaces. -/
theorem ofOtherTensor_eq :
    ofOtherTensor W lam hlam = RootForm.tensorOfOther C fun m => labels W (lam m) :=
  rfl

/-- The highest weight vectors correspond. -/
theorem ofOtherTensor_highest :
    ofOtherTensor W lam hlam (Canon.QuantumGroup.HighestWeightTensor.highest C.toOther
        fun m i => (W.coroot i (lam m)).toNat) =
      PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m) :=
  RootForm.tensorOfOther_highest C fun m => labels W (lam m)

/-- The operators `F_i` correspond. -/
theorem ofOtherTensor_lowering (i : I)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther fun m i => (W.coroot i (lam m)).toNat) :
    ofOtherTensor W lam hlam (Canon.QuantumGroup.HighestWeightTensor.lowering C.toOther _ i v) =
      piTensorF W lam hlam i (ofOtherTensor W lam hlam v) := by
  rw [piTensorF_eq]
  exact RootForm.tensorOfOther_F_smul C (fun m => labels W (lam m)) i v

/-- The operators `E_i` correspond. -/
theorem ofOtherTensor_raising (i : I)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther fun m i => (W.coroot i (lam m)).toNat) :
    ofOtherTensor W lam hlam (Canon.QuantumGroup.HighestWeightTensor.raising C.toOther _ i v) =
      piTensorE W lam hlam i (ofOtherTensor W lam hlam v) := by
  rw [piTensorE_eq]
  exact RootForm.tensorOfOther_E_smul C (fun m => labels W (lam m)) i v

/-- A Laurent polynomial acts by its value at `q`. -/
theorem ofOtherTensor_laurent_smul (p : LaurentPolynomial ℤ)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther fun m i => (W.coroot i (lam m)).toNat) :
    ofOtherTensor W lam hlam (p • v) =
      Canon.integralLaurentHom p • ofOtherTensor W lam hlam v := by
  rw [Canon.QuantumGroup.HighestWeightTensor.laurent_smul_def, map_smul]

/-- The integral forms correspond. -/
theorem ofOtherTensor_mem_integralForm_iff
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther fun m i => (W.coroot i (lam m)).toNat) :
    ofOtherTensor W lam hlam v ∈ piTensorIntegralForm W lam hlam ↔
      v ∈ Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther _ :=
  RootForm.tensorOfOther_mem_integralForm_iff C (fun m => labels W (lam m)) v

/-- The isomorphism of the integral forms. -/
def ofOtherIntegralForm :
    Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther
        (fun m i => (W.coroot i (lam m)).toNat) ≃+ piTensorIntegralForm W lam hlam where
  toFun v := ⟨ofOtherTensor W lam hlam v, (ofOtherTensor_mem_integralForm_iff W lam hlam v).2 v.2⟩
  invFun z := ⟨(ofOtherTensor W lam hlam).symm z,
    (ofOtherTensor_mem_integralForm_iff W lam hlam _).1 (by simp)⟩
  left_inv v := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  map_add' v w := Subtype.ext (by simp)

/-- The value of the isomorphism of the integral forms. -/
@[simp]
theorem coe_ofOtherIntegralForm
    (v : Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther
      fun m i => (W.coroot i (lam m)).toNat) :
    (ofOtherIntegralForm W lam hlam v : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
      ofOtherTensor W lam hlam v :=
  rfl

/-- The standard vectors correspond. -/
theorem ofOtherTensor_standardVector {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν) :
    ofOtherTensor W lam hlam
        (Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther _ s.word) =
      standardVector W lam hlam s :=
  RootForm.tensorOfOther_standardVector C (fun m => labels W (lam m)) s

/-- The forms that are invariant for the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` correspond, with the
variables exchanged. -/
theorem twistedShapovalov_ofOtherIntegralForm
    (v w : Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther
      fun m i => (W.coroot i (lam m)).toNat) :
    Carrier.twistedShapovalov C (fun m => labels W (lam m)) (ofOtherIntegralForm W lam hlam v).1
        (ofOtherIntegralForm W lam hlam w).1 =
      Canon.QuantumGroup.HighestWeightTensor.twistedShapovalovForm C.toOther _ w.1 v.1 :=
  RootForm.twistedShapovalov_tensorOfOther C (fun m => labels W (lam m)) v.1 w.1

end IntegrableModule

end QuantumGroup

end
