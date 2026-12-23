/-
Tensor products of integrable highest weight modules of a quantum group.
-/
import Canon.Lemmas.Crystal.StringLattice
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.QuantumGroup.LusztigComul
import Canon.Lemmas.Crystal.HighestWeight
import Canon.Lemmas.Crystal.Loop.Polarization

/-!
# The tensor product `V(λ) ⊗ V(μ)`

Let `V(λ) = IntegrableModule.RootForm C n` and `V(μ) = IntegrableModule.RootForm C m` be integrable highest weight
modules of the quantum group of a Cartan datum.  The generators act on `V(λ) ⊗ V(μ)` by
Kashiwara's comultiplication

`Δ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i ⊗ F_i`, `Δ K_i = K_i ⊗ K_i`.

* `tensorE`, `tensorF`, `tensorK`, `tensorKInv`: these operators, with the relations of the
  quantum group (`tensorK_tensorE`, `tensorK_tensorF`, `tensorE_tensorF_of_ne`,
  `tensorE_tensorF_sub_eq`).
* `tensorMap C n m`: the map `Φ : V(λ + μ) → V(λ) ⊗ V(μ)` with `Φ v = v_λ ⊗ v_μ` that commutes
  with `F_i`, `E_i`, `K_i` (`tensorMap_vector`, `tensorMap_opF`, `tensorMap_opE`,
  `tensorMap_opK`).  It is built from Lusztig's comultiplication `r` of the negative part:
  `Φ (P • v)` is the image of `r (P)` under `P₁ ⊗ P₂ ↦ P₁ • v_λ ⊗ q ^ (|P₂|, λ) P₂ • v_μ`.
* `tensorProj C n m`: the map `S : V(λ) ⊗ V(μ) → V(λ)`, `x ⊗ y ↦ c (y) x` with `c (y)` the
  coefficient of `v_μ` in `y`; it commutes with `F_i` (`tensorProj_tensorF`).
* `weightProj C n m`: the composite `p = S ∘ Φ : V(λ + μ) → V(λ)`, which sends `P • v` to
  `P • v_λ` (`weightProj_smul_vector`).
* `tensorWeightSpace C n m ξ' ξ''`: the span of the `x ⊗ y` with `x` of weight `λ - ξ'` and `y`
  of weight `μ - ξ''`; `tensorTotalWeightSpace C n m ξ`: the sum of these spaces over
  `ξ' + ξ'' = ξ`, into which `Φ` maps the vectors of weight `λ + μ - ξ`
  (`tensorMap_mem_tensorTotalWeightSpace`).
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-!
## Relations between the generators on `V(λ)` for two indices
-/

/-- `K_i E_j = q ^ (i·j) E_j K_i` on `V(λ)`. -/
theorem opK_opE_pair (i j : I) (x : IntegrableModule.RootForm C n) :
    opK C n i (opE C n j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • opE C n j (opK C n i x) := by
  refine LinearMap.congr_fun (ext_weightSpace C n (f := opK C n i ∘ₗ opE C n j)
    (g := ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • (opE C n j ∘ₗ opK C n i))
    fun ν y hy => ?_) x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    opK_of_mem_weightSpace C n i hy, map_smul]
  by_cases hν : ν j = 0
  · rw [opE_eq_zero_of_mem_weightSpace C n j hy hν, map_zero, smul_zero, smul_zero]
  · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single j 1 :=
      ⟨_, LusztigAlgebraB.eq_tsub_add_single hν⟩
    rw [opK_of_mem_weightSpace C n i (opE_mem_weightSpace C n j hy), sum_pairing_add_single,
      smul_smul, ← zpow_add₀ RatFunc.X_ne_zero]
    congr 2
    ring

/-- `K_i⁻¹ F_j = q ^ (i·j) F_j K_i⁻¹` on `V(λ)`. -/
theorem opKInv_opF_pair (i j : I) (x : IntegrableModule.RootForm C n) :
    opKInv C n i (opF C n j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • opF C n j (opKInv C n i x) := by
  have h := opK_opF_general C n i j (opKInv C n i x)
  rw [opK_opKInv] at h
  have h2 := congrArg (opKInv C n i) h
  rw [map_smul, opKInv_opK] at h2
  rw [h2, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, one_smul]

/-- `K_i⁻¹ E_j = q ^ (-i·j) E_j K_i⁻¹` on `V(λ)`. -/
theorem opKInv_opE_pair (i j : I) (x : IntegrableModule.RootForm C n) :
    opKInv C n i (opE C n j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • opE C n j (opKInv C n i x) := by
  have h := opK_opE_pair C n i j (opKInv C n i x)
  rw [opK_opKInv] at h
  have h2 := congrArg (opKInv C n i) h
  rw [map_smul, opKInv_opK] at h2
  rw [h2, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul]

/-- The operators `K_i` on `V(λ)` commute. -/
theorem opK_comm (i j : I) (x : IntegrableModule.RootForm C n) :
    opK C n i (opK C n j x) = opK C n j (opK C n i x) := by
  refine LinearMap.congr_fun (ext_weightSpace C n (f := opK C n i ∘ₗ opK C n j)
    (g := opK C n j ∘ₗ opK C n i) fun ν y hy => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, opK_of_mem_weightSpace C n j hy,
    opK_of_mem_weightSpace C n i hy, map_smul, map_smul, opK_of_mem_weightSpace C n j hy,
    opK_of_mem_weightSpace C n i hy, smul_comm]

/-- The operators `K_i` and `K_j⁻¹` on `V(λ)` commute. -/
theorem opK_opKInv_comm (i j : I) (x : IntegrableModule.RootForm C n) :
    opK C n i (opKInv C n j x) = opKInv C n j (opK C n i x) := by
  refine LinearMap.congr_fun (ext_weightSpace C n (f := opK C n i ∘ₗ opKInv C n j)
    (g := opKInv C n j ∘ₗ opK C n i) fun ν y hy => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, opKInv_of_mem_weightSpace C n j hy,
    opK_of_mem_weightSpace C n i hy, map_smul, map_smul, opKInv_of_mem_weightSpace C n j hy,
    opK_of_mem_weightSpace C n i hy, smul_comm]

/-!
## The generators on a tensor product
-/

/-- The action of `E_i` on `V(λ) ⊗ V(μ)`: `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
noncomputable def tensorE (i : I) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Crystal.tensorRaise (opE C n i) (opKInv C m i) (opE C m i)

/-- The action of `F_i` on `V(λ) ⊗ V(μ)`: `F_i ⊗ 1 + K_i ⊗ F_i`. -/
noncomputable def tensorF (i : I) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Crystal.tensorLower (opF C n i) (opK C n i) (opF C m i)

/-- The action of `K_i` on `V(λ) ⊗ V(μ)`: `K_i ⊗ K_i`. -/
noncomputable def tensorK (i : I) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Crystal.tensorTorus (opK C n i) (opK C m i)

/-- The action of `K_i⁻¹` on `V(λ) ⊗ V(μ)`: `K_i⁻¹ ⊗ K_i⁻¹`. -/
noncomputable def tensorKInv (i : I) :
    Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Crystal.tensorTorus (opKInv C n i) (opKInv C m i)

/-- `E_i` on a pure tensor. -/
theorem tensorE_tmul (i : I) (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m) :
    tensorE C n m i (x ⊗ₜ[RatFunc ℚ] y) =
      opE C n i x ⊗ₜ[RatFunc ℚ] opKInv C m i y + x ⊗ₜ[RatFunc ℚ] opE C m i y :=
  Crystal.tensorRaise_tmul _ _ _ x y

/-- `F_i` on a pure tensor. -/
theorem tensorF_tmul (i : I) (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m) :
    tensorF C n m i (x ⊗ₜ[RatFunc ℚ] y) =
      opF C n i x ⊗ₜ[RatFunc ℚ] y + opK C n i x ⊗ₜ[RatFunc ℚ] opF C m i y :=
  Crystal.tensorLower_tmul _ _ _ x y

/-- `K_i` on a pure tensor. -/
theorem tensorK_tmul (i : I) (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m) :
    tensorK C n m i (x ⊗ₜ[RatFunc ℚ] y) = opK C n i x ⊗ₜ[RatFunc ℚ] opK C m i y :=
  Crystal.tensorTorus_tmul _ _ x y

/-- `K_i⁻¹` on a pure tensor. -/
theorem tensorKInv_tmul (i : I) (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m) :
    tensorKInv C n m i (x ⊗ₜ[RatFunc ℚ] y) = opKInv C n i x ⊗ₜ[RatFunc ℚ] opKInv C m i y :=
  Crystal.tensorTorus_tmul _ _ x y

/-- `K_i⁻¹ K_i = 1` on `V(λ) ⊗ V(μ)`. -/
theorem tensorKInv_tensorK (i : I)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorKInv C n m i (tensorK C n m i z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [tensorK_tmul, tensorKInv_tmul, opKInv_opK, opKInv_opK]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- `K_i K_i⁻¹ = 1` on `V(λ) ⊗ V(μ)`. -/
theorem tensorK_tensorKInv (i : I)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorK C n m i (tensorKInv C n m i z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [tensorKInv_tmul, tensorK_tmul, opK_opKInv, opK_opKInv]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- `K_i F_j = q ^ (-i·j) F_j K_i` on `V(λ) ⊗ V(μ)`. -/
theorem tensorK_tensorF (i j : I)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorK C n m i (tensorF C n m j z) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • tensorF C n m j (tensorK C n m i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [tensorF_tmul, map_add, tensorK_tmul, tensorK_tmul, tensorK_tmul, tensorF_tmul,
      opK_opF_general, opK_opF_general, opK_comm C n i j]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]

/-- `K_i E_j = q ^ (i·j) E_j K_i` on `V(λ) ⊗ V(μ)`. -/
theorem tensorK_tensorE (i j : I)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorK C n m i (tensorE C n m j z) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) • tensorE C n m j (tensorK C n m i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [tensorE_tmul, map_add, tensorK_tmul, tensorK_tmul, tensorK_tmul, tensorE_tmul,
      opK_opE_pair, opK_opE_pair, opK_opKInv_comm C m i j]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]

/-- `E_i` and `F_j` commute on `V(λ) ⊗ V(μ)` for `j ≠ i`. -/
theorem tensorE_tensorF_of_ne {i j : I} (h : j ≠ i)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorE C n m i (tensorF C n m j z) = tensorF C n m j (tensorE C n m i z) := by
  have hsymm : C.pairing j i = C.pairing i j := by
    unfold CartanDatum.pairing
    exact C.symm j i
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [tensorF_tmul, map_add, tensorE_tmul, tensorE_tmul, tensorE_tmul, map_add, tensorF_tmul,
      tensorF_tmul, opE_opF_of_ne C n h, opE_opF_of_ne C m h, opK_opE_pair C n j i,
      opKInv_opF_pair C m i j, hsymm]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- The commutator of `E_i` and `F_i` on `V(λ) ⊗ V(μ)` is `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`. -/
theorem tensorE_tensorF_sub_eq (i : I)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorE C n m i (tensorF C n m i z) - tensorF C n m i (tensorE C n m i z) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (tensorK C n m i z - tensorKInv C n m i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have h1 := opE_opF_sub_eq C n i x
    have h2 := opE_opF_sub_eq C m i y
    rw [sub_eq_iff_eq_add] at h1 h2
    rw [tensorF_tmul, map_add, tensorE_tmul, tensorE_tmul, tensorE_tmul, map_add, tensorF_tmul,
      tensorF_tmul, tensorK_tmul, tensorKInv_tmul, h1, h2, opK_opE_pair C n i i,
      opKInv_opF_pair C m i i]
    simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_sub]
    abel
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, map_add, map_add, add_sub_add_comm, ha, hb,
      add_sub_add_comm, smul_add]

/-!
## The map `Φ : V(λ + μ) → V(λ) ⊗ V(μ)`
-/

/-- The map `P ↦ P • v_λ` from the negative part `f` onto `V(λ)`. -/
noncomputable def toVector : LusztigAlgebraB C →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n where
  toFun P := P • vector C n
  map_add' P Q := add_smul P Q _
  map_smul' a P := smul_assoc a P _

/-- The value of `toVector`. -/
theorem toVector_apply (P : LusztigAlgebraB C) : toVector C n P = P • vector C n := rfl

/-- The operator of `V(μ)` that multiplies the vectors of weight `μ - ν` by `q ^ (ν, λ)`, where
`(α_j, λ) = d j * n j`: the action of `K_ν` on the highest weight vector of `V(λ)`. -/
noncomputable def weightTwist : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C m) :=
  diag C m fun ν => (RatFunc.X : RatFunc ℚ) ^ (ν.sum fun j a => C.d j * n j * a)

/-- The operator `weightTwist` on a vector of weight `μ - ν`. -/
theorem weightTwist_of_mem {ν : I →₀ ℕ} {y : IntegrableModule.RootForm C m}
    (hy : y ∈ weightSpace C m ν) :
    weightTwist C n m y = ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun j a => C.d j * n j * a)) • y :=
  diag_of_mem C m _ hy

/-- The operator `weightTwist` fixes the highest weight vector. -/
theorem weightTwist_vector : weightTwist C n m (vector C m) = vector C m := by
  rw [weightTwist_of_mem C n m (vector_mem_weightSpace C m), Finsupp.sum_zero_index, pow_zero,
    one_smul]

/-- `weightTwist F_i = q_i ^ (n i) F_i weightTwist`. -/
theorem weightTwist_opF (i : I) (y : IntegrableModule.RootForm C m) :
    weightTwist C n m (opF C m i y) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) • opF C m i (weightTwist C n m y) := by
  refine LinearMap.congr_fun (ext_weightSpace C m (f := weightTwist C n m ∘ₗ opF C m i)
    (g := ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) • (opF C m i ∘ₗ weightTwist C n m))
    fun ν y hy => ?_) y
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    weightTwist_of_mem C n m (opF_mem_weightSpace C m i hy), weightTwist_of_mem C n m hy,
    map_smul, smul_smul, ← pow_add,
    Finsupp.sum_add_index' (fun _ => by rw [mul_zero]) (fun _ _ _ => by rw [mul_add]),
    Finsupp.sum_single_index (by rw [mul_zero]), mul_one, add_comm]

/-- The linear map from `f` to `V(λ) ⊗ V(μ)` that induces `Φ`: the image of `r (P)` under
`P₁ ⊗ P₂ ↦ P₁ • v_λ ⊗ q ^ (|P₂|, λ) P₂ • v_μ`. -/
noncomputable def tensorMapAux :
    LusztigAlgebraB C →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m :=
  TensorProduct.map (toVector C n) (weightTwist C n m ∘ₗ toVector C m) ∘ₗ LusztigAlgebraB.comul C

/-- `K_i (P • v_λ) = q_i ^ (n i) (τ_i P) • v_λ`. -/
theorem opK_smul_vector_eq (i : I) (P : LusztigAlgebraB C) :
    opK C n i (P • vector C n) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) • (LusztigAlgebraB.twist C i P • vector C n) := by
  rw [opK_smul_vector, LusztigAlgebraB.vermaTorus_apply, smul_assoc]

/-- The recursion of `tensorMapAux`: left multiplication by `θ_i` becomes the action of `F_i` on
the tensor product. -/
theorem tensorMapAux_theta_mul (i : I) (P : LusztigAlgebraB C) :
    tensorMapAux C n m (LusztigAlgebraB.theta C i * P) =
      tensorF C n m i (tensorMapAux C n m P) := by
  obtain ⟨x, rfl⟩ := LusztigAlgebraB.mk_surjective C P
  have key1 : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.map (toVector C n) (weightTwist C n m ∘ₗ toVector C m)
        (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft (RatFunc ℚ) (FreeAlgebra.ι (RatFunc ℚ) i))
            LinearMap.id t)) =
      TensorProduct.map (opF C n i) LinearMap.id
        (TensorProduct.map (toVector C n) (weightTwist C n m ∘ₗ toVector C m)
          (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap
            (LusztigAlgebraB.mk C).toLinearMap t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        LinearMap.id_apply, map_mul, LusztigAlgebraB.mk_ι, toVector_apply, opF_apply, mul_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  have key2 : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.map (toVector C n) (weightTwist C n m ∘ₗ toVector C m)
        (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap
          (TensorProduct.map (LusztigFree.twist C i).toLinearMap
            (LinearMap.mulLeft (RatFunc ℚ) (FreeAlgebra.ι (RatFunc ℚ) i)) t)) =
      TensorProduct.map (opK C n i) (opF C m i)
        (TensorProduct.map (toVector C n) (weightTwist C n m ∘ₗ toVector C m)
          (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap
            (LusztigAlgebraB.mk C).toLinearMap t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        LinearMap.comp_apply, map_mul, LusztigAlgebraB.mk_ι, toVector_apply]
      rw [opK_smul_vector_eq, ← LusztigAlgebraB.twist_mk, mul_smul, ← opF_apply,
        weightTwist_opF, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add a b ha hb => simp only [map_add, ha, hb]
  have h1 : LusztigAlgebraB.theta C i * LusztigAlgebraB.mk C x =
      LusztigAlgebraB.mk C (FreeAlgebra.ι (RatFunc ℚ) i * x) := by
    rw [map_mul, LusztigAlgebraB.mk_ι]
  have h2 : ∀ y : FreeAlgebra (RatFunc ℚ) I, tensorMapAux C n m (LusztigAlgebraB.mk C y) =
      TensorProduct.map (toVector C n) (weightTwist C n m ∘ₗ toVector C m)
        (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap
          (LusztigFree.comul C y)) := fun _ => rfl
  rw [h1, h2, h2, LusztigFree.comul_ι_mul, map_add, map_add, key1, key2]
  rfl

/-- `tensorMapAux 1 = v_λ ⊗ v_μ`. -/
theorem tensorMapAux_one :
    tensorMapAux C n m 1 = vector C n ⊗ₜ[RatFunc ℚ] vector C m := by
  have h : tensorMapAux C n m (LusztigAlgebraB.mk C 1) =
      TensorProduct.map (toVector C n) (weightTwist C n m ∘ₗ toVector C m)
        (TensorProduct.map (LusztigAlgebraB.mk C).toLinearMap (LusztigAlgebraB.mk C).toLinearMap
          (LusztigFree.comul C 1)) := rfl
  rw [map_one] at h
  rw [h, LusztigFree.comul_one]
  simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.comp_apply,
    toVector_apply, one_smul, weightTwist_vector]

/-- Induction principle for `f`: a property that holds for `1` and is stable under left
multiplication by the generators `θ_i`, under sums and under scalar multiples holds everywhere. -/
theorem induction_theta {P : LusztigAlgebraB C → Prop} (h1 : P 1)
    (hθ : ∀ (i : I) (x : LusztigAlgebraB C), P x → P (LusztigAlgebraB.theta C i * x))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : RatFunc ℚ) x, P x → P (a • x))
    (x : LusztigAlgebraB C) : P x := by
  refine LusztigAlgebraB.induction_on C x fun a => ?_
  induction a using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => rwa [LusztigFree.word_nil, map_one]
    | cons i w ih =>
      rw [LusztigFree.word_cons, map_mul, LusztigAlgebraB.mk_ι]
      exact hθ i _ ih
  | hadd x y hx hy =>
    rw [map_add]
    exact hadd _ _ hx hy
  | hsmul a x hx =>
    rw [map_smul]
    exact hsmul a _ hx

/-- Induction principle for `V(λ)`: a property that holds for the highest weight vector and is
stable under the operators `F_i`, under sums and under scalar multiples holds everywhere. -/
theorem induction_opF {P : IntegrableModule.RootForm C n → Prop} (h1 : P (vector C n))
    (hF : ∀ (i : I) (x : IntegrableModule.RootForm C n), P x → P (opF C n i x))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : RatFunc ℚ) x, P x → P (a • x))
    (x : IntegrableModule.RootForm C n) : P x := by
  obtain ⟨Q, rfl⟩ := exists_smul_vector C n x
  induction Q using induction_theta C with
  | h1 => rwa [one_smul]
  | hθ i y ih =>
    rw [mul_smul]
    exact hF i _ ih
  | hadd y z hy hz =>
    rw [add_smul]
    exact hadd _ _ hy hz
  | hsmul a y hy =>
    rw [smul_assoc]
    exact hsmul a _ hy

/-- The kernel of `tensorMapAux` is a left ideal of `f`. -/
theorem tensorMapAux_mul_eq_zero {Q : LusztigAlgebraB C} (hQ : tensorMapAux C n m Q = 0)
    (P : LusztigAlgebraB C) : tensorMapAux C n m (P * Q) = 0 := by
  induction P using induction_theta C with
  | h1 => rwa [one_mul]
  | hθ i x ih => rw [mul_assoc, tensorMapAux_theta_mul, ih, map_zero]
  | hadd x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | hsmul a x hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]

/-- `tensorMapAux (θ_i ^ N)` is the image of `v_λ ⊗ v_μ` under the `N`-th power of `F_i`. -/
theorem tensorMapAux_theta_pow (i : I) (N : ℕ) :
    tensorMapAux C n m (LusztigAlgebraB.theta C i ^ N) =
      (tensorF C n m i ^ N) (vector C n ⊗ₜ[RatFunc ℚ] vector C m) := by
  induction N with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, tensorMapAux_one]
  | succ N ih => rw [pow_succ', tensorMapAux_theta_mul, ih, pow_succ', Module.End.mul_apply]

/-- `θ_i ^ a • v_λ = 0` for `a > n i`. -/
theorem theta_pow_smul_vector_eq_zero (i : I) {a : ℕ} (ha : n i < a) :
    LusztigAlgebraB.theta C i ^ a • vector C n = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + (n i + 1) := ⟨a - (n i + 1), by omega⟩
  rw [pow_add, mul_smul, (smul_vector_eq_zero_iff C n _).mpr (Submodule.subset_span ⟨i, rfl⟩),
    smul_zero]

/-- The `N`-th power of `F_i` maps `v_λ ⊗ v_μ` into the span of the vectors
`θ_i ^ a • v_λ ⊗ θ_i ^ b • v_μ` with `a + b = N`. -/
theorem tensorF_pow_vector_mem (i : I) (N : ℕ) :
    (tensorF C n m i ^ N) (vector C n ⊗ₜ[RatFunc ℚ] vector C m) ∈
      Submodule.span (RatFunc ℚ) {z | ∃ a b : ℕ, a + b = N ∧
        z = (LusztigAlgebraB.theta C i ^ a • vector C n) ⊗ₜ[RatFunc ℚ]
          (LusztigAlgebraB.theta C i ^ b • vector C m)} := by
  induction N with
  | zero =>
    refine Submodule.subset_span ⟨0, 0, rfl, ?_⟩
    rw [pow_zero, Module.End.one_apply, pow_zero, one_smul, one_smul]
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hle : Submodule.span (RatFunc ℚ) {z | ∃ a b : ℕ, a + b = N ∧
        z = (LusztigAlgebraB.theta C i ^ a • vector C n) ⊗ₜ[RatFunc ℚ]
          (LusztigAlgebraB.theta C i ^ b • vector C m)} ≤
        (Submodule.span (RatFunc ℚ) {z | ∃ a b : ℕ, a + b = N + 1 ∧
          z = (LusztigAlgebraB.theta C i ^ a • vector C n) ⊗ₜ[RatFunc ℚ]
            (LusztigAlgebraB.theta C i ^ b • vector C m)}).comap (tensorF C n m i) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, b, hab, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, tensorF_tmul, opF_apply, opF_apply,
        ← mul_smul, ← pow_succ', ← mul_smul, ← pow_succ', opK_smul_vector_eq,
        LusztigAlgebraB.twist_pow_theta, smul_assoc, smul_smul]
      refine add_mem (Submodule.subset_span ⟨a + 1, b, by omega, rfl⟩) ?_
      rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b + 1, by omega, rfl⟩)
    exact hle ih

/-- `F_i ^ (n i + m i + 1)` kills `v_λ ⊗ v_μ`. -/
theorem tensorF_pow_vector (i : I) :
    (tensorF C n m i ^ (n i + m i + 1)) (vector C n ⊗ₜ[RatFunc ℚ] vector C m) = 0 := by
  have h := tensorF_pow_vector_mem C n m i (n i + m i + 1)
  have hbot : Submodule.span (RatFunc ℚ) {z | ∃ a b : ℕ, a + b = n i + m i + 1 ∧
      z = (LusztigAlgebraB.theta C i ^ a • vector C n) ⊗ₜ[RatFunc ℚ]
        (LusztigAlgebraB.theta C i ^ b • vector C m)} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨a, b, hab, rfl⟩
    rcases Nat.lt_or_ge (n i) a with ha | ha
    · rw [theta_pow_smul_vector_eq_zero C n i ha, TensorProduct.zero_tmul]
    · rw [theta_pow_smul_vector_eq_zero C m i (a := b) (by omega), TensorProduct.tmul_zero]
  rw [hbot] at h
  exact (Submodule.mem_bot _).mp h

/-- `tensorMapAux` kills the left ideal generated by the `θ_i ^ (n i + m i + 1)`. -/
theorem tensorMapAux_eq_zero_of_mem_relations {P : LusztigAlgebraB C}
    (hP : P ∈ relations C (n + m)) : tensorMapAux C n m P = 0 := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [tensorMapAux_theta_pow]
    exact tensorF_pow_vector C n m i
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul b y _ hy =>
    rw [smul_eq_mul]
    exact tensorMapAux_mul_eq_zero C n m hy b

/-- The map `Φ : V(λ + μ) → V(λ) ⊗ V(μ)`: the linear map that sends the highest weight vector to
`v_λ ⊗ v_μ` and commutes with the operators `F_i`, hence also with the `E_i` and `K_i`; the
operators act on the tensor product by `tensorE`, `tensorF`, `tensorK`. -/
noncomputable def tensorMap : IntegrableModule.RootForm C (n + m) →ₗ[RatFunc ℚ]
    IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m :=
  ((relations C (n + m)).restrictScalars (RatFunc ℚ)).liftQ (tensorMapAux C n m)
      (fun _ hP => tensorMapAux_eq_zero_of_mem_relations C n m hP) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv (RatFunc ℚ) (relations C (n + m))).symm.toLinearMap

/-- `Φ (P • v) = tensorMapAux P`. -/
theorem tensorMap_smul_vector (P : LusztigAlgebraB C) :
    tensorMap C n m (P • vector C (n + m)) = tensorMapAux C n m P := by
  rw [← mk_eq_smul_vector]
  rfl

/-- `Φ` sends the highest weight vector to `v_λ ⊗ v_μ`. -/
theorem tensorMap_vector :
    tensorMap C n m (vector C (n + m)) = vector C n ⊗ₜ[RatFunc ℚ] vector C m := by
  have h := tensorMap_smul_vector C n m 1
  rwa [one_smul, tensorMapAux_one] at h

/-- `Φ` commutes with `F_i`. -/
theorem tensorMap_opF (i : I) (x : IntegrableModule.RootForm C (n + m)) :
    tensorMap C n m (opF C (n + m) i x) = tensorF C n m i (tensorMap C n m x) := by
  obtain ⟨P, rfl⟩ := exists_smul_vector C (n + m) x
  rw [opF_smul_vector, tensorMap_smul_vector, tensorMap_smul_vector, tensorMapAux_theta_mul]

/-- `Φ` commutes with `K_i`. -/
theorem tensorMap_opK (i : I) (x : IntegrableModule.RootForm C (n + m)) :
    tensorMap C n m (opK C (n + m) i x) = tensorK C n m i (tensorMap C n m x) := by
  induction x using induction_opF C (n + m) with
  | h1 =>
    rw [opK_vector, map_smul, tensorMap_vector, tensorK_tmul, opK_vector, opK_vector,
      TensorProduct.smul_tmul_smul, ← pow_add, Pi.add_apply, mul_add]
  | hF j x ih =>
    rw [opK_opF_general, map_smul, tensorMap_opF, ih, tensorMap_opF, tensorK_tensorF]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul a x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

/-- `Φ` commutes with `K_i⁻¹`. -/
theorem tensorMap_opKInv (i : I) (x : IntegrableModule.RootForm C (n + m)) :
    tensorMap C n m (opKInv C (n + m) i x) = tensorKInv C n m i (tensorMap C n m x) := by
  have h := tensorMap_opK C n m i (opKInv C (n + m) i x)
  rw [opK_opKInv] at h
  rw [h, tensorKInv_tensorK]

/-- `Φ` commutes with `E_i`. -/
theorem tensorMap_opE (i : I) (x : IntegrableModule.RootForm C (n + m)) :
    tensorMap C n m (opE C (n + m) i x) = tensorE C n m i (tensorMap C n m x) := by
  induction x using induction_opF C (n + m) with
  | h1 =>
    rw [opE_vector, map_zero, tensorMap_vector, tensorE_tmul, opE_vector, opE_vector,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | hF j x ih =>
    by_cases h : j = i
    · subst h
      have h1 := opE_opF_sub_eq C (n + m) j x
      rw [sub_eq_iff_eq_add] at h1
      have h2 := tensorE_tensorF_sub_eq C n m j (tensorMap C n m x)
      rw [sub_eq_iff_eq_add] at h2
      rw [h1, map_add, map_smul, map_sub, tensorMap_opK, tensorMap_opKInv, tensorMap_opF, ih,
        tensorMap_opF, h2]
    · rw [opE_opF_of_ne C (n + m) h, tensorMap_opF, ih, tensorMap_opF,
        tensorE_tensorF_of_ne C n m h]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | hsmul a x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

/-!
## The maps `S : V(λ) ⊗ V(μ) → V(λ)` and `p : V(λ + μ) → V(λ)`
-/

/-- The map `S : V(λ) ⊗ V(μ) → V(λ)` that sends `x ⊗ y` to `c • x`, where `c` is the coefficient
of the highest weight vector `v_μ` in `y`. -/
noncomputable def tensorProj :
    IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n :=
  (TensorProduct.rid (RatFunc ℚ) (IntegrableModule.RootForm C n)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (counit C m)

/-- `S (x ⊗ y) = c (y) • x`. -/
theorem tensorProj_tmul (x : IntegrableModule.RootForm C n) (y : IntegrableModule.RootForm C m) :
    tensorProj C n m (x ⊗ₜ[RatFunc ℚ] y) = counit C m y • x := by
  simp [tensorProj]

/-- `S` commutes with `F_i`. -/
theorem tensorProj_tensorF (i : I)
    (z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorProj C n m (tensorF C n m i z) = opF C n i (tensorProj C n m z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [tensorF_tmul, map_add, tensorProj_tmul, tensorProj_tmul, tensorProj_tmul,
      opF_apply C m, counit_theta_smul, zero_smul, add_zero, map_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- The projection `p : V(λ + μ) → V(λ)`, the composite of `Φ` and `S`; it sends `P • v` to
`P • v_λ`. -/
noncomputable def weightProj : IntegrableModule.RootForm C (n + m) →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n :=
  tensorProj C n m ∘ₗ tensorMap C n m

/-- `p` is the composite of `Φ` and `S`. -/
theorem weightProj_apply (x : IntegrableModule.RootForm C (n + m)) :
    weightProj C n m x = tensorProj C n m (tensorMap C n m x) := rfl

/-- `p` sends the highest weight vector to the highest weight vector. -/
theorem weightProj_vector : weightProj C n m (vector C (n + m)) = vector C n := by
  rw [weightProj_apply, tensorMap_vector, tensorProj_tmul, counit_vector, one_smul]

/-- `p` commutes with `F_i`. -/
theorem weightProj_opF (i : I) (x : IntegrableModule.RootForm C (n + m)) :
    weightProj C n m (opF C (n + m) i x) = opF C n i (weightProj C n m x) := by
  rw [weightProj_apply, tensorMap_opF, tensorProj_tensorF, weightProj_apply]

/-- `p` is linear over the negative part `f`. -/
theorem weightProj_smul (P : LusztigAlgebraB C) (x : IntegrableModule.RootForm C (n + m)) :
    weightProj C n m (P • x) = P • weightProj C n m x := by
  induction P using induction_theta C generalizing x with
  | h1 => rw [one_smul, one_smul]
  | hθ i Q ih => rw [mul_smul, ← opF_apply, weightProj_opF, ih, opF_apply, mul_smul]
  | hadd Q R hQ hR => rw [add_smul, map_add, hQ, hR, add_smul]
  | hsmul a Q hQ => rw [smul_assoc, map_smul, hQ, smul_assoc]

/-- `p (P • v) = P • v_λ`. -/
theorem weightProj_smul_vector (P : LusztigAlgebraB C) :
    weightProj C n m (P • vector C (n + m)) = P • vector C n := by
  rw [weightProj_smul, weightProj_vector]

/-- `p` maps the vectors of weight `λ + μ - ν` to vectors of weight `λ - ν`. -/
theorem weightProj_mem_weightSpace {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C (n + m)}
    (hx : x ∈ weightSpace C (n + m) ν) : weightProj C n m x ∈ weightSpace C n ν := by
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_weightSpace C (n + m) hx
  rw [weightProj_smul_vector]
  exact smul_vector_mem_weightSpace C n hP

/-!
## Weight spaces of the tensor product
-/

/-- `K_i⁻¹` preserves the weight spaces of `V(λ)`. -/
theorem opKInv_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) : opKInv C n i x ∈ weightSpace C n ν := by
  rw [opKInv_of_mem_weightSpace C n i hx]
  exact Submodule.smul_mem _ _ hx

/-- The vectors of `V(λ) ⊗ V(μ)` of weight `(λ - ξ', μ - ξ'')`: the span of the vectors `x ⊗ y`
with `x` of weight `λ - ξ'` and `y` of weight `μ - ξ''`. -/
noncomputable def tensorWeightSpace (ξ' ξ'' : I →₀ ℕ) :
    Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  Submodule.map₂ (TensorProduct.mk (RatFunc ℚ) (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m))
    (weightSpace C n ξ') (weightSpace C m ξ'')

variable {C n m}

/-- `x ⊗ y` has weight `(λ - ξ', μ - ξ'')` when `x` has weight `λ - ξ'` and `y` has weight
`μ - ξ''`. -/
theorem tmul_mem_tensorWeightSpace {ξ' ξ'' : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    {y : IntegrableModule.RootForm C m} (hx : x ∈ weightSpace C n ξ') (hy : y ∈ weightSpace C m ξ'') :
    x ⊗ₜ[RatFunc ℚ] y ∈ tensorWeightSpace C n m ξ' ξ'' :=
  Submodule.apply_mem_map₂ _ hx hy

/-- A submodule contains the vectors of weight `(λ - ξ', μ - ξ'')` as soon as it contains the
`x ⊗ y` with `x` of weight `λ - ξ'` and `y` of weight `μ - ξ''`. -/
theorem tensorWeightSpace_le {ξ' ξ'' : I →₀ ℕ}
    {N : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m)}
    (h : ∀ x ∈ weightSpace C n ξ', ∀ y ∈ weightSpace C m ξ'', x ⊗ₜ[RatFunc ℚ] y ∈ N) :
    tensorWeightSpace C n m ξ' ξ'' ≤ N :=
  Submodule.map₂_le.mpr h

variable (C n m)

/-- The weight spaces span `V(λ) ⊗ V(μ)`. -/
theorem iSup_tensorWeightSpace : ⨆ ξ', ⨆ ξ'', tensorWeightSpace C n m ξ' ξ'' = ⊤ := by
  simp_rw [tensorWeightSpace, ← Submodule.map₂_iSup_right, ← Submodule.map₂_iSup_left,
    iSup_weightSpace]
  exact TensorProduct.map₂_mk_top_top_eq_top _ _ _

/-- `K_i ⊗ K_i` multiplies the vectors of weight `(λ - ξ', μ - ξ'')` by
`q ^ (d_i (n_i + m_i) - i·(ξ' + ξ''))`. -/
theorem tensorK_of_mem_tensorWeightSpace (i : I) {ξ' ξ'' : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorWeightSpace C n m ξ' ξ'') :
    tensorK C n m i z =
      ((RatFunc.X : RatFunc ℚ) ^
        ((C.d i : ℤ) * (n + m) i - (ξ' + ξ'').sum fun j k => (k : ℤ) * C.pairing i j)) • z := by
  have hle : tensorWeightSpace C n m ξ' ξ'' ≤ LinearMap.ker (tensorK C n m i -
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (n + m) i -
        (ξ' + ξ'').sum fun j k => (k : ℤ) * C.pairing i j)) • LinearMap.id) := by
    refine tensorWeightSpace_le fun x hx y hy => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      tensorK_tmul, opK_of_mem_weightSpace C n i hx, opK_of_mem_weightSpace C m i hy,
      TensorProduct.smul_tmul_smul, ← zpow_add₀ RatFunc.X_ne_zero, sub_eq_zero,
      Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
        (fun _ _ _ => by rw [Nat.cast_add, add_mul]), Pi.add_apply, Nat.cast_add]
    congr 2
    ring
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hz))

/-- `F_i ⊗ 1 + K_i ⊗ F_i` maps the vectors of weight `(λ - ξ', μ - ξ'')` to sums of vectors of
weights `(λ - ξ' - α_i, μ - ξ'')` and `(λ - ξ', μ - ξ'' - α_i)`. -/
theorem tensorF_mem_tensorWeightSpace (i : I) {ξ' ξ'' : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorWeightSpace C n m ξ' ξ'') :
    tensorF C n m i z ∈ tensorWeightSpace C n m (ξ' + Finsupp.single i 1) ξ'' ⊔
      tensorWeightSpace C n m ξ' (ξ'' + Finsupp.single i 1) := by
  have hle : tensorWeightSpace C n m ξ' ξ'' ≤
      (tensorWeightSpace C n m (ξ' + Finsupp.single i 1) ξ'' ⊔
        tensorWeightSpace C n m ξ' (ξ'' + Finsupp.single i 1)).comap (tensorF C n m i) := by
    refine tensorWeightSpace_le fun x hx y hy => ?_
    rw [Submodule.mem_comap, tensorF_tmul]
    exact add_mem
      (Submodule.mem_sup_left (tmul_mem_tensorWeightSpace (opF_mem_weightSpace C n i hx) hy))
      (Submodule.mem_sup_right (tmul_mem_tensorWeightSpace (opK_mem_weightSpace C n i hx)
        (opF_mem_weightSpace C m i hy)))
  exact hle hz

/-- The vectors of `V(λ) ⊗ V(μ)` of weight `λ + μ - ξ`: the sums of vectors of weight
`(λ - ξ', μ - ξ'')` with `ξ' + ξ'' = ξ`. -/
noncomputable def tensorTotalWeightSpace (ξ : I →₀ ℕ) :
    Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :=
  ⨆ ξ', ⨆ ξ'', ⨆ (_ : ξ' + ξ'' = ξ), tensorWeightSpace C n m ξ' ξ''

variable {C n m}

/-- The vectors of weight `(λ - ξ', μ - ξ'')` have weight `λ + μ - (ξ' + ξ'')`. -/
theorem tensorWeightSpace_le_tensorTotalWeightSpace {ξ' ξ'' ξ : I →₀ ℕ} (h : ξ' + ξ'' = ξ) :
    tensorWeightSpace C n m ξ' ξ'' ≤ tensorTotalWeightSpace C n m ξ :=
  le_iSup_of_le ξ' (le_iSup_of_le ξ'' (le_iSup_of_le h le_rfl))

/-- A submodule contains the vectors of weight `λ + μ - ξ` as soon as it contains the `x ⊗ y`
with `x` of weight `λ - ξ'`, `y` of weight `μ - ξ''` and `ξ' + ξ'' = ξ`. -/
theorem tensorTotalWeightSpace_le {ξ : I →₀ ℕ}
    {N : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m)}
    (h : ∀ ξ' ξ'', ξ' + ξ'' = ξ → ∀ x ∈ weightSpace C n ξ', ∀ y ∈ weightSpace C m ξ'',
      x ⊗ₜ[RatFunc ℚ] y ∈ N) :
    tensorTotalWeightSpace C n m ξ ≤ N :=
  iSup_le fun ξ' => iSup_le fun ξ'' => iSup_le fun hξ => tensorWeightSpace_le (h ξ' ξ'' hξ)

variable (C n m)

/-- `v_λ ⊗ v_μ` has weight `λ + μ`. -/
theorem vector_tmul_vector_mem_tensorTotalWeightSpace :
    vector C n ⊗ₜ[RatFunc ℚ] vector C m ∈ tensorTotalWeightSpace C n m 0 :=
  tensorWeightSpace_le_tensorTotalWeightSpace (add_zero 0)
    (tmul_mem_tensorWeightSpace (vector_mem_weightSpace C n) (vector_mem_weightSpace C m))

/-- `K_i ⊗ K_i` multiplies the vectors of weight `λ + μ - ξ` by
`q ^ (d_i (n_i + m_i) - i·ξ)`. -/
theorem tensorK_of_mem_tensorTotalWeightSpace (i : I) {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m ξ) :
    tensorK C n m i z =
      ((RatFunc.X : RatFunc ℚ) ^
        ((C.d i : ℤ) * (n + m) i - ξ.sum fun j k => (k : ℤ) * C.pairing i j)) • z := by
  have hle : tensorTotalWeightSpace C n m ξ ≤ LinearMap.ker (tensorK C n m i -
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (n + m) i -
        ξ.sum fun j k => (k : ℤ) * C.pairing i j)) • LinearMap.id) := by
    refine tensorTotalWeightSpace_le fun ξ' ξ'' hξ x hx y hy => ?_
    subst hξ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      tensorK_of_mem_tensorWeightSpace C n m i (tmul_mem_tensorWeightSpace hx hy), sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hz))

/-- `F_i ⊗ 1 + K_i ⊗ F_i` maps the vectors of weight `λ + μ - ξ` to vectors of weight
`λ + μ - ξ - α_i`. -/
theorem tensorF_mem_tensorTotalWeightSpace (i : I) {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m ξ) :
    tensorF C n m i z ∈ tensorTotalWeightSpace C n m (ξ + Finsupp.single i 1) := by
  have hle : tensorTotalWeightSpace C n m ξ ≤
      (tensorTotalWeightSpace C n m (ξ + Finsupp.single i 1)).comap (tensorF C n m i) := by
    refine tensorTotalWeightSpace_le fun ξ' ξ'' hξ x hx y hy => ?_
    subst hξ
    rw [Submodule.mem_comap]
    refine (sup_le (tensorWeightSpace_le_tensorTotalWeightSpace ?_)
      (tensorWeightSpace_le_tensorTotalWeightSpace ?_))
        (tensorF_mem_tensorWeightSpace C n m i (tmul_mem_tensorWeightSpace hx hy))
    · rw [add_right_comm]
    · rw [add_assoc]
  exact hle hz

/-- `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i` maps the vectors of weight `λ + μ - ξ - α_i` to vectors of weight
`λ + μ - ξ`. -/
theorem tensorE_mem_tensorTotalWeightSpace (i : I) {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m (ξ + Finsupp.single i 1)) :
    tensorE C n m i z ∈ tensorTotalWeightSpace C n m ξ := by
  have hle : tensorTotalWeightSpace C n m (ξ + Finsupp.single i 1) ≤
      (tensorTotalWeightSpace C n m ξ).comap (tensorE C n m i) := by
    refine tensorTotalWeightSpace_le fun ξ' ξ'' hξ x hx y hy => ?_
    rw [Submodule.mem_comap, tensorE_tmul]
    refine add_mem ?_ ?_
    · by_cases h0 : ξ' i = 0
      · rw [opE_eq_zero_of_mem_weightSpace C n i hx h0, TensorProduct.zero_tmul]
        exact zero_mem _
      · rw [LusztigAlgebraB.eq_tsub_add_single h0] at hx hξ
        refine tensorWeightSpace_le_tensorTotalWeightSpace ?_
          (tmul_mem_tensorWeightSpace (opE_mem_weightSpace C n i hx)
            (opKInv_mem_weightSpace C m i hy))
        rw [add_right_comm] at hξ
        exact add_right_cancel hξ
    · by_cases h0 : ξ'' i = 0
      · rw [opE_eq_zero_of_mem_weightSpace C m i hy h0, TensorProduct.tmul_zero]
        exact zero_mem _
      · rw [LusztigAlgebraB.eq_tsub_add_single h0] at hy hξ
        refine tensorWeightSpace_le_tensorTotalWeightSpace ?_
          (tmul_mem_tensorWeightSpace hx (opE_mem_weightSpace C m i hy))
        rw [← add_assoc] at hξ
        exact add_right_cancel hξ
  exact hle hz

/-- `Φ` maps the vectors of weight `λ + μ - ξ` of `V(λ + μ)` to vectors of weight `λ + μ - ξ`
of `V(λ) ⊗ V(μ)`. -/
theorem tensorMap_mem_tensorTotalWeightSpace {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C (n + m)}
    (hx : x ∈ weightSpace C (n + m) ξ) :
    tensorMap C n m x ∈ tensorTotalWeightSpace C n m ξ := by
  have hw : ∀ w : List I, tensorMap C n m (wordVector C (n + m) w) ∈
      tensorTotalWeightSpace C n m (LusztigFree.weight w) := by
    intro w
    induction w with
    | nil =>
      rw [wordVector_nil, tensorMap_vector]
      exact vector_tmul_vector_mem_tensorTotalWeightSpace C n m
    | cons i w ih =>
      rw [wordVector_cons, tensorMap_opF, LusztigFree.weight_cons, add_comm]
      exact tensorF_mem_tensorTotalWeightSpace C n m i ih
  have hle : weightSpace C (n + m) ξ ≤
      (tensorTotalWeightSpace C n m ξ).comap (tensorMap C n m) := by
    refine (weightSpace_le_span_wordVector C (n + m) ξ).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, hw', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← hw']
    exact hw w
  exact hle hx

end IntegrableModule.RootForm

end QuantumGroup
