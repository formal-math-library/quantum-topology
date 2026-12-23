import Canon.Algebra.Lie.Bialgebra.Quantization


noncomputable section

section FurtherChecks

open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)

local infixr:80 " ⊚ " => seriesComp
local infixr:85 " ⊠ " => seriesTensor
local notation "⌈" f "⌉" => seriesConst (LinearEquiv.toLinearMap f)
local notation "𝟙ₛ" => seriesConst LinearMap.id

variable {k : Type*} [CommRing k] {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

theorem FormalLinearMap.seriesConst_seriesComp_apply (f : W →ₗ[k] X) (g : ℕ → V →ₗ[k] W) (n : ℕ) :
    (seriesConst f ⊚ g) n = f ∘ₗ g n := by
  unfold seriesComp
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp [seriesConst]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hi : p.1 ≠ 0 := fun h => hne (Prod.ext h (by omega))
    simp [seriesConst, Pi.single_eq_of_ne hi]

theorem FormalLinearMap.seriesComp_seriesConst_apply (g : ℕ → W →ₗ[k] X) (f : V →ₗ[k] W) (n : ℕ) :
    (g ⊚ seriesConst f) n = g n ∘ₗ f := by
  unfold seriesComp
  rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp [seriesConst]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hj : p.2 ≠ 0 := fun h => hne (Prod.ext (by omega) h)
    simp [seriesConst, Pi.single_eq_of_ne hj]

theorem FormalLinearMap.seriesConst_seriesTensor_apply (f : V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W')
    (n : ℕ) : (seriesConst f ⊠ g) n = TensorProduct.map f (g n) := by
  unfold seriesTensor
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp [seriesConst]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hi : p.1 ≠ 0 := fun h => hne (Prod.ext h (by omega))
    simp [seriesConst, Pi.single_eq_of_ne hi]

theorem FormalLinearMap.seriesTensor_apply_tmul (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W') (n : ℕ)
    (v : V) (w : V') :
    (f ⊠ g) n (v ⊗ₜ w) = ∑ p ∈ Finset.antidiagonal n, f p.1 v ⊗ₜ g p.2 w := by
  simp [seriesTensor, LinearMap.sum_apply]

variable {g : Type*} [LieRing g] [LieAlgebra k g]

local notation "U" => UniversalEnvelopingAlgebra k g

theorem QuasiHopfQUEAlgebra.comul_comul_apply (A : QuasiHopfQUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k U)) (n : ℕ) (a : U) :
    ∑ p ∈ Finset.antidiagonal n, ((𝟙ₛ ⊠ A.comul) ⊚ A.comul) p.1 a * A.assoc p.2 1 =
      ∑ p ∈ Finset.antidiagonal n,
        A.assoc p.1 1 * TensorProduct.assoc k U U U (((A.comul ⊠ 𝟙ₛ) ⊚ A.comul) p.2 a) := by
  have hM : (seriesConst (LinearMap.mul' k U) ⊠
      ((seriesConst (LinearMap.mul' k U) ⊠ seriesConst (LinearMap.mul' k U)) ⊚
        ⌈TensorProduct.tensorTensorTensorComm k U U U U⌉)) ⊚
      ⌈TensorProduct.tensorTensorTensorComm k U (U ⊗[k] U) U (U ⊗[k] U)⌉ =
      seriesConst (LinearMap.mul' k (U ⊗[k] (U ⊗[k] U))) := by
    funext i
    rw [FormalLinearMap.seriesComp_seriesConst_apply, FormalLinearMap.seriesConst_seriesTensor_apply,
      FormalLinearMap.seriesComp_seriesConst_apply, FormalLinearMap.seriesConst_seriesTensor_apply]
    rcases i with _ | i
    · simp only [seriesConst, Pi.single_eq_same]
      ext a b c a' b' c'
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp only [seriesConst, Pi.single_eq_of_ne (Nat.succ_ne_zero i)]
      ext a b c a' b' c'
      simp
  have h := A.comul_comul
  simp only [hm] at h
  rw [hM] at h
  have h' := congrArg (fun F => F n a) h
  simp only [FormalLinearMap.seriesConst_seriesComp_apply, FormalLinearMap.seriesComp_seriesConst_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
    TensorProduct.lid_symm_apply, FormalLinearMap.seriesTensor_apply_tmul, map_sum,
    LinearMap.mul'_apply] at h'
  exact h'

end FurtherChecks
