import Canon.AlgebraicGeometry.Spectral.FormalGroup.TwistedPowerSeries
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower

open TensorProduct DirectSum

namespace TwistedPowerSeries

variable {R : Type*} [CommRing R] {ω ω'' M : Type*} [AddCommGroup ω] [Module R ω]
  [AddCommGroup ω''] [Module R ω''] [AddCommGroup M] [Module R M]

variable (R ω) in
/-- The coordinate `x`, as a map `ω → R[[ω]]`: `f₁ : ω ≅ ω^{⊗1}` and `fₙ = 0` for
`n ≠ 1`. -/
noncomputable def coordinateSeries : ∀ n : ℕ, ω →ₗ[R] ⨂[R]^n ω :=
  Pi.single (M := fun n : ℕ => ω →ₗ[R] ⨂[R]^n ω) 1
    (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => ω) 0).symm.toLinearMap

/-- The coordinate has no constant term. -/
theorem coordinateSeries_zero : coordinateSeries R ω 0 = 0 :=
  Pi.single_eq_of_ne (by decide) _

/-- In `⨁ₙ ω^{⊗n}`, the product of the degree-one elements `x₁, …, x_k` is
`x₁ ⊗ ⋯ ⊗ x_k` in degree `k`. -/
theorem list_prod_ofFn_of_one {k : ℕ} (x : Fin k → ω) :
    (List.ofFn fun i => of (fun m => ⨂[R]^m ω) 1 (PiTensorProduct.tprod R fun _ : Fin 1 => x i)).prod =
      of (fun m => ⨂[R]^m ω) k (PiTensorProduct.tprod R x) := by
  have h := TensorAlgebra.toDirectSum_tensorPower_tprod (R := R) x
  simpa [TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn, Function.comp_def,
    TensorAlgebra.toDirectSum_ι] using h

/-- Substitution preserves the constant term: for `f : ω → R[[ω]]` with `f₀ = 0` and
`g ∈ M[[ω]]`, the degree-zero component of `λ_M(g) = g ∘ f` is `g₀`.
Catalogue: ht-not-twisted-power-series-module-m-and-the-composition-map-of-pow. -/
theorem compositionMap_apply_zero (f : ∀ n : ℕ, ω →ₗ[R] ⨂[R]^n ω) (hf : f 0 = 0)
    (g : TwistedPowerSeries R ω M) : compositionMap f hf g 0 = g 0 := by
  have h : compositionComponent f 0 0 = LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [compositionComponent, LinearMap.compMultilinearMap_apply, LinearMap.coe_comp,
      Function.comp_apply, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
      MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_zero, List.prod_nil, LinearMap.id_coe, id_eq]
    have hx : x = Fin.elim0 := funext fun i => i.elim0
    subst hx
    exact DirectSum.component.lof_self (R := R) (ι := ℕ) (M := fun m => ⨂[R]^m ω) 0 _
  rw [show compositionMap f hf g 0 =
      ∑ k ∈ Finset.range 1, (compositionComponent f k 0).rTensor M (g k) by
    simp [compositionMap]]
  rw [Finset.sum_range_one, h, LinearMap.rTensor_id_apply]

/-- Substituting the coordinate, `g(x) ↦ g(x)`, is the identity: for `f₁ : ω ≅ ω^{⊗1}` and
`fₙ = 0` otherwise, `λ_M = id` on `M[[ω]]`.
Catalogue: ht-not-twisted-power-series-module-m-and-the-composition-map-of-pow. -/
theorem compositionMap_coordinateSeries (g : TwistedPowerSeries R ω M) :
    compositionMap (coordinateSeries R ω) coordinateSeries_zero g = g := by
  funext n
  have htr : ∀ N, 1 ≤ N → ∀ y : ω, truncation (coordinateSeries R ω) N y =
      of (fun m => ⨂[R]^m ω) 1 (PiTensorProduct.tprod R fun _ : Fin 1 => y) := by
    intro N hN y
    simp only [truncation, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply]
    rw [Finset.sum_eq_single 1]
    · have he : (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => ω) 0).symm y =
          PiTensorProduct.tprod R fun _ : Fin 1 => y :=
        (LinearEquiv.symm_apply_eq _).2 (by simp)
      simp only [coordinateSeries, Pi.single_eq_same, LinearEquiv.coe_coe, he, DirectSum.lof_eq_of]
    · intro b _ hb
      simp only [coordinateSeries, Pi.single_eq_of_ne hb, LinearMap.zero_apply, map_zero]
    · intro h
      exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hN⟩) h
  have hC : ∀ k, k ≤ n → ∀ x : Fin k → ω,
      compositionComponent (coordinateSeries R ω) k n (PiTensorProduct.tprod R x) =
        component R ℕ (fun m => ⨂[R]^m ω) n
          (lof R ℕ (fun m => ⨂[R]^m ω) k (PiTensorProduct.tprod R x)) := by
    intro k hk x
    simp only [compositionComponent, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply]
    have hfun : (fun i : Fin k => truncation (coordinateSeries R ω) n (x i)) =
        fun i => of (fun m => ⨂[R]^m ω) 1 (PiTensorProduct.tprod R fun _ : Fin 1 => x i) :=
      funext fun i => htr n (by have := i.isLt; omega) (x i)
    rw [hfun, list_prod_ofFn_of_one, DirectSum.lof_eq_of]
  have hid : compositionComponent (coordinateSeries R ω) n n = LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.id_coe, id_eq]
    rw [hC n le_rfl x, DirectSum.component.lof_self]
  have hzero : ∀ k < n, compositionComponent (coordinateSeries R ω) k n = 0 := by
    intro k hk
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
    rw [hC k hk.le x, DirectSum.component.of, dif_neg (by omega)]
  rw [show compositionMap (coordinateSeries R ω) coordinateSeries_zero g n =
      ∑ k ∈ Finset.range (n + 1), (compositionComponent (coordinateSeries R ω) k n).rTensor M (g k)
    by simp [compositionMap]]
  rw [Finset.sum_range_succ, hid, LinearMap.rTensor_id_apply, Finset.sum_eq_zero, zero_add]
  intro k hk
  rw [hzero k (Finset.mem_range.1 hk), LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- Substituting `f` into a series of degree one gives `f` back: if `gₖ = 0` for `k ≠ 1`, then
`λ_M(g)ₙ = (fₙ ⊗ id_M)(g₁)` for every `n` (with `ω''^{⊗1} = ω''`).
Catalogue: ht-not-twisted-power-series-module-m-and-the-composition-map-of-pow. -/
theorem compositionMap_of_degree_one (f : ∀ n : ℕ, ω'' →ₗ[R] ⨂[R]^n ω) (hf : f 0 = 0)
    (g : TwistedPowerSeries R ω'' M) (hg : ∀ k, k ≠ 1 → g k = 0) (n : ℕ) :
    compositionMap f hf g n =
      ((f n).comp (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => ω'')
        0).toLinearMap).rTensor M (g 1) := by
  rw [show compositionMap f hf g n =
      ∑ k ∈ Finset.range (n + 1), (compositionComponent f k n).rTensor M (g k) by
    simp [compositionMap]]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hf, LinearMap.zero_comp, LinearMap.rTensor_zero, LinearMap.zero_apply,
      Finset.sum_range_one, hg 0 (by decide), map_zero]
  · have hC : compositionComponent f 1 n = (f n).comp
        (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => ω'') 0).toLinearMap := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      simp only [compositionComponent, truncation, LinearMap.compMultilinearMap_apply,
        LinearMap.coe_comp, Function.comp_apply, PiTensorProduct.map_tprod,
        PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ,
        List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, LinearEquiv.coe_coe,
        PiTensorProduct.subsingletonEquiv_apply_tprod, LinearMap.sum_apply,
        map_sum]
      rw [Finset.sum_eq_single n]
      · rw [DirectSum.component.lof_self]
      · intro b _ hb
        rw [DirectSum.component.of, dif_neg hb]
      · intro h
        exact absurd (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) h
    rw [Finset.sum_eq_single 1, hC]
    · intro k _ hk
      rw [hg k hk, map_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h

end TwistedPowerSeries
