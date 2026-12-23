/-
Points of the moduli algebra of `SL₂` at `q = 1`.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.ClassicalPoint
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.DiagonalPoint
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Mathlib.Algebra.DualNumber

/-!
# Points of the moduli algebra of `SL₂` at `q = 1`

The trivial tuple gives a point at which every boundary matrix is `1`.  The tuple of a torus
element `t` and a tangent vector `1 + ε E` gives a point with values in the dual numbers at which
the boundary matrix of the torus is `1 + ε (E - t⁻¹ E t)`.

* `ChainFactorization.exists_point_momentMatrix_eq_one`: the trivial point.
* `ChainFactorization.exists_entriesOf_momentMatrix_sub_one_ne_zero`: the boundary matrix of one
  handle is not `1`.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra
open scoped DualNumber

noncomputable section

-- the tensor products with the dual numbers are semirings two classes deep
set_option maxSynthPendingDepth 3

namespace ChainFactorization

open QuantumGroup.ReductiveDatum (sl2)

/-- The data of `SL₂` at the root `1`. -/
abbrev slTwoClassical : RibbonDatum sl2 ℂ ((1 : ℂˣ) ^ 2) :=
  LusztigRep.sl2RibbonDatum ℂ (1 : ℂˣ)

theorem twistSqInv_slTwo_one (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) :
    twistSqInv slTwoClassical V = 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  have hd : drinfeldOperator slTwoClassical V = 1 := LinearMap.ext fun v => by
    apply (Module.evalEquiv ℂ V.obj.V).injective
    refine LinearMap.ext fun f => ?_
    rw [drinfeldOperator, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, rMatrix_slTwo_one]
    rfl
  have hs : (∑ᶠ x : ℤ, ((((slTwoClassical.bicharacter x sl2.twoRho)⁻¹ : ℂˣ) : ℂ)) • V.obj.proj x :
      Module.End ℂ V.obj.V) = 1 := by
    classical
    obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
    refine V.obj.linearMap_ext fun x v hv => ?_
    rw [finsum_eq_sum_of_support_subset _ (s := insert x S) fun y hy => ?_, LinearMap.sum_apply,
      Finset.sum_eq_single x, LinearMap.smul_apply, V.obj.proj_of_mem hv]
    · simp [LusztigRep.sl2RibbonDatum_bicharacter]
    · intro y _ hy
      rw [LinearMap.smul_apply, V.obj.proj_of_mem_of_ne hv (Ne.symm hy), smul_zero]
    · intro h
      simp at h
    · rw [Finset.mem_coe]
      by_contra hcon
      refine hy ?_
      dsimp only
      rw [V.obj.linearMap_ext_of_finset (f := V.obj.proj y) (g := 0) hS fun z hz u hu =>
        V.obj.proj_of_mem_of_ne hu fun e => hcon (Finset.mem_insert_of_mem (e ▸ hz)), smul_zero]
  rw [twistSqInv, hd, hs, one_mul, one_mul]

/-- The trivial tuple: a point at which every boundary matrix is `1`. -/
theorem exists_point_momentMatrix_eq_one (g : ℕ) :
    ∃ φ : moduliAlgebra slTwoClassical g →ₐ[ℂ] ℂ,
      ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (momentMatrix slTwoClassical g V) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_classicalPoint slTwoClassical (g := g) (B := ℂ) rMatrix_slTwo_one
    (fun _ _ => 1) (fun _ _ _ _ => rfl)
    (fun _ V W f => by
      rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul]
      rfl)
    (fun _ _ _ => by rw [map_one, map_one, mul_one]; rfl)
    (fun _ _ => mul_one 1)
  refine ⟨φ, fun V => ?_⟩
  rw [momentMatrix, map_list_prod]
  refine List.prod_eq_one fun M hM => ?_
  obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hM
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hN
  simp [handleMatrix, twistSqInv_slTwo_one, hφ, ← Algebra.TensorProduct.one_def]

/-- The divided power `E = E^(1)` of `SL₂`. -/
abbrev slTwoE : RestrictedUq sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2) :=
  RestrictedUq.E sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2) 0 1

/-- The torus element with values `2 ^ x`, to the power `n`. -/
def torusMatrix (n : ℤ) (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) :
    Module.End ℂ V.obj.V ⊗[ℂ] ℂ[ε] :=
  V.obj.degreeScale (fun x => (2 : ℂ) ^ (n * x)) ⊗ₜ[ℂ] 1

/-- The tangent vector `1 + c ε E`. -/
def tangentMatrix (c : ℂ) (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) :
    Module.End ℂ V.obj.V ⊗[ℂ] ℂ[ε] :=
  1 + (c • V.obj.ρ slTwoE) ⊗ₜ[ℂ] ε

/-- The values of the point. -/
def slTwoValue : SurfaceLoop 1 → ∀ V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2),
    Module.End ℂ V.obj.V ⊗[ℂ] ℂ[ε]
  | .a _ => torusMatrix 1
  | .aInv _ => torusMatrix (-1)
  | .b _ => tangentMatrix 1
  | .bInv _ => tangentMatrix (-1)

theorem torusMatrix_mul (m n : ℤ) (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) :
    torusMatrix m V * torusMatrix n V = torusMatrix (m + n) V := by
  rw [torusMatrix, torusMatrix, torusMatrix, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  congr 1
  refine V.obj.linearMap_ext fun x v hv => ?_
  rw [Module.End.mul_apply, V.obj.degreeScale_of_mem _ hv, map_smul,
    V.obj.degreeScale_of_mem _ hv, V.obj.degreeScale_of_mem _ hv, smul_smul,
    ← zpow_add₀ two_ne_zero, add_mul, add_comm]

theorem tangentMatrix_mul (c c' : ℂ) (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) :
    tangentMatrix c V * tangentMatrix c' V = tangentMatrix (c + c') V := by
  simp only [tangentMatrix, add_mul, mul_add, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero,
    add_zero, add_smul, TensorProduct.add_tmul]
  abel

theorem torusMatrix_zero (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) : torusMatrix 0 V = 1 := by
  rw [torusMatrix, Algebra.TensorProduct.one_def]
  congr 1
  refine V.obj.linearMap_ext fun x v hv => ?_
  rw [V.obj.degreeScale_of_mem _ hv]
  simp

theorem tangentMatrix_zero (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) : tangentMatrix 0 V = 1 := by
  simp [tangentMatrix]

theorem rho_K_eq_one (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) (μ : ℤ →+ ℤ) :
    V.obj.ρ (RestrictedUq.K sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2) μ) = 1 :=
  V.obj.linearMap_ext fun x v hv => by
    rw [V.obj.K_apply μ x v hv, Module.End.one_apply]
    simp

theorem rho_tensor_slTwoE (V W : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) :
    ClassicalPoint.tensorRho V W slTwoE =
      TensorProduct.map (V.obj.ρ slTwoE) 1 + TensorProduct.map 1 (W.obj.ρ slTwoE) := by
  have h := tensorObj_rho_apply V.obj W.obj slTwoE
  let T : RestrictedUq sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2) ⊗[ℂ]
      RestrictedUq sl2.latticeDatum ℂ ((1 : ℂˣ) ^ 2) →ₗ[ℂ]
      Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
    TensorProduct.lift <| LinearMap.compl₁₂ (TensorProduct.mapBilinear (RingHom.id ℂ) _ _ _ _)
      V.obj.ρ.toLinearMap W.obj.ρ.toLinearMap
  refine h.trans ((?_ : _ = T (Coalgebra.comul slTwoE)).trans ?_)
  · rw [← (ℛ ℂ slTwoE).eq, map_sum]
    rfl
  · rw [RestrictedUq.comul_E_one, map_add]
    change TensorProduct.map (V.obj.ρ _) (W.obj.ρ _) + TensorProduct.map (V.obj.ρ 1) (W.obj.ρ _) = _
    rw [rho_K_eq_one, map_one]

set_option maxHeartbeats 800000 in
-- the unfolding of the tensor product of two objects
theorem exists_point_slTwo :
    ∃ φ : moduliAlgebra slTwoClassical 1 →ₐ[ℂ] ℂ[ε], ∀ l V,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (loopMatrix slTwoClassical 1 l V) =
        slTwoValue l V := by
  refine exists_classicalPoint slTwoClassical rMatrix_slTwo_one slTwoValue ?_ ?_ ?_ ?_
  · intro l V hV hV₀
    have ht : ∀ n, torusMatrix n V = 1 := fun n => by
      rw [torusMatrix, Algebra.TensorProduct.one_def]
      congr 1
      refine LinearMap.ext fun v => ?_
      rw [V.obj.degreeScale_of_mem _ (hV₀.symm ▸ Submodule.mem_top : v ∈ V.obj.weight 0)]
      simp
    have hE : V.obj.ρ slTwoE = 0 := LinearMap.ext fun v => by
      rw [hV, RestrictedUq.counit_E]
      simp
    cases l <;> simp [slTwoValue, ht, tangentMatrix, hE]
  · intro l V W f
    have hc : ∀ c, (LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1).rTensor ℂ[ε]
        (tangentMatrix c V) =
        (LinearMap.lcomp ℂ W.obj.V f.hom.1).rTensor ℂ[ε] (tangentMatrix c W) := fun c => by
      simp only [tangentMatrix, Algebra.TensorProduct.one_def, map_add, LinearMap.rTensor_tmul]
      refine congrArg₂ (· + ·) rfl (congrArg (· ⊗ₜ[ℂ] (ε : ℂ[ε])) (LinearMap.ext fun v => ?_))
      exact (map_smul f.hom.1 c _).trans
        (congrArg (c • ·) (LinearMap.congr_fun (f.hom.2.1 slTwoE) v))
    have ht : ∀ n, (LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1).rTensor ℂ[ε]
        (torusMatrix n V) =
        (LinearMap.lcomp ℂ W.obj.V f.hom.1).rTensor ℂ[ε] (torusMatrix n W) := fun n => by
      simp only [torusMatrix, LinearMap.rTensor_tmul]
      congr 1
      refine V.obj.linearMap_ext fun x v hv => ?_
      change f.hom.1 (V.obj.degreeScale _ v) = W.obj.degreeScale _ (f.hom.1 v)
      rw [V.obj.degreeScale_of_mem _ hv, W.obj.degreeScale_of_mem _ (f.hom.2.2 x v hv), map_smul]
    cases l <;> first | exact hc _ | exact ht _
  · intro l V W
    have hc : ∀ c, (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] ℂ[ε] from
        tangentMatrix c (ModuliGenerators.tensorObj V W)) =
        leftFactor W.obj.V (tangentMatrix c V) * rightFactor V.obj.V (tangentMatrix c W) :=
      fun c => by
        change 1 + (c • ClassicalPoint.tensorRho V W slTwoE) ⊗ₜ[ℂ] (ε : ℂ[ε]) = _
        simp only [tangentMatrix, map_add, map_one, leftFactor, rightFactor,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, add_mul, mul_add, one_mul, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero,
          add_zero, rho_tensor_slTwoE, smul_add, TensorProduct.add_tmul, map_smul]
        rw [add_assoc]
        rfl
    have ht : ∀ n, (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] ℂ[ε] from
        torusMatrix n (ModuliGenerators.tensorObj V W)) =
        leftFactor W.obj.V (torusMatrix n V) * rightFactor V.obj.V (torusMatrix n W) := fun n => by
      simp only [torusMatrix, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 1
      refine tensor_ext_homogeneous fun x v hv y w hw => ?_
      refine ((LusztigRep.tensorObj V.obj W.obj).degreeScale_of_mem _
        (Submodule.tmul_mem_tensorGrading hv hw)).trans ?_
      change _ = (V.obj.degreeScale fun x => (2 : ℂ) ^ (n * x)) v ⊗ₜ[ℂ]
        (W.obj.degreeScale fun x => (2 : ℂ) ^ (n * x)) w
      rw [V.obj.degreeScale_of_mem _ hv, W.obj.degreeScale_of_mem _ hw,
        TensorProduct.smul_tmul_smul, ← zpow_add₀ two_ne_zero, mul_add]
      rfl
    cases l <;> first | exact hc _ | exact ht _
  · intro l V
    cases l <;> simp [slTwoValue, SurfaceLoop.inv, torusMatrix_mul, tangentMatrix_mul,
      torusMatrix_zero, tangentMatrix_zero]

/-- For `SL₂` at `q = 1` the boundary matrix of one handle is not `1`. -/
theorem exists_entriesOf_momentMatrix_sub_one_ne_zero :
    ∃ (V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2)) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
      entriesOf (momentMatrix slTwoClassical 1 V - 1) ξ ≠ 0 := by
  let V : FreeLusztigRep sl2 ℂ ((1 : ℂˣ) ^ 2) :=
    ⟨LusztigRep.sl2Vector ℂ ((1 : ℂˣ) ^ 2), inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)),
      inferInstanceAs (Module.Free ℂ (Fin 2 → ℂ))⟩
  let high : V.obj.V := (Pi.single 0 1 : Fin 2 → ℂ)
  let low : V.obj.V := (Pi.single 1 1 : Fin 2 → ℂ)
  let ξ : Module.Dual ℂ (Module.End ℂ V.obj.V) :=
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ LinearMap.applyₗ (R := ℂ) low
  refine ⟨V, ξ, fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_point_slTwo
  have h' := congrArg φ h
  rw [← entriesOf_map, map_sub, map_one, map_zero, momentMatrix] at h'
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, handleMatrix,
    twistSqInv_slTwo_one, map_mul, hφ, slTwoValue, ← Algebra.TensorProduct.one_def,
    one_mul] at h'
  simp only [tangentMatrix, torusMatrix, add_mul, mul_add, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero,
    add_zero, Algebra.TensorProduct.one_def, map_sub, map_add, entriesOf_tmul,
    LinearMap.sub_apply, LinearMap.add_apply] at h'
  have h2 := congrArg TrivSqZeroExt.snd h'
  have hh : high ∈ V.obj.weight (1 : ℤ) := LusztigRep.sl2Vector_single_zero_mem ℂ _ 1
  have hl : low ∈ V.obj.weight (-1 : ℤ) := LusztigRep.sl2Vector_single_one_mem ℂ _ 1
  have hEl : V.obj.ρ slTwoE low = high := LusztigRep.sl2Vector_E_single_one ℂ _ 0
  simp only [ξ, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, Module.End.mul_apply,
    one_smul, neg_smul, LinearMap.neg_apply, map_neg, hEl, map_smul,
    V.obj.degreeScale_of_mem _ hl, V.obj.degreeScale_of_mem _ hh] at h2
  simp [high, low] at h2
  norm_num at h2

end ChainFactorization

end
