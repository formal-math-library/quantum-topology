/-
The adjoint of a morphism `V(ν) → V(λ) ⊗ V(μ)` commutes with Kashiwara's operators `f̃_i`.
-/
import Canon.Lemmas.Crystal.Loop.Adjoint
import Canon.Lemmas.Crystal.Loop.Consequences
import Canon.Lemmas.Crystal.Loop.TensorLattice

/-!
# The adjoint `Ψ` of `Φ` and Kashiwara's operators

Let `Φ : V(ν) → V(λ) ⊗ V(μ)` be a morphism and `Ψ_η` its adjoint at the weight `ν - η`
(`QuantumGroup.IntegrableModule.RootForm.tensorAdjoint`), defined when `V(ν)` has no singular vectors up
to `ξ` and `η ≤ ξ`.  The family `Ψ` commutes with `F_i`, `E_i`, `K_i` inside the range `η ≤ ξ`,
so it maps the `i`-string decomposition of a vector `t` of `V(λ) ⊗ V(μ)` to the `i`-string
decomposition of `Ψ_η t`, and therefore commutes with `f̃_i`.

## Main results

* `tensorAdjoint_dividedPowerInt`, `tensorAdjoint_dividedPowerInt_of_lt`:
  `Ψ_η (F_i^(j) w) = F_i^(j) Ψ_(η - j α_i) w` for `j ≤ η_i`, and `Ψ_η (F_i^(j) w) = 0` for
  `j > η_i`.
* `tensorAdjoint_mem_stringHead`: `Ψ_η` maps heads of `i`-strings to heads of `i`-strings.
* `tensorAdjoint_tensorKashiwaraF`: `Ψ_(η + α_i) (f̃_i t) = f̃_i (Ψ_η t)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped TensorProduct DirectSum

variable {I : Type*} {C : CartanDatum I} {n m k : I → ℕ}
  {Φ : IntegrableModule.RootForm C k →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}

/-! ### The adjoint and the powers of `F_i` -/

/-- `Ψ_η (F_i w) = 0` when `α_i` does not occur in `η`. -/
theorem tensorAdjoint_tensorF_of_eq_zero (hΦ : IsTensorMorphism C n m Φ) {ξ η : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) (hη : η ≤ ξ) (hi : η i = 0)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ η (tensorF C n m i w) = 0 := by
  refine (eq_tensorAdjoint h hη (zero_mem _) fun z hz => ?_).symm
  rw [map_zero, LinearMap.zero_apply, productForm_tensorF, ← hΦ.map_opE,
    opE_eq_zero_of_mem_weightSpace C k i hz hi, map_zero, map_zero, smul_zero, map_zero]

/-- `Ψ_η (F_i ^ j w) = F_i ^ j (Ψ_(η - j α_i) w)` for `j ≤ η_i`. -/
theorem tensorAdjoint_tensorF_pow (hΦ : IsTensorMorphism C n m Φ) {ξ : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) (j : ℕ) {η : I →₀ ℕ} (hη : η ≤ ξ) (hj : j ≤ η i)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ η ((tensorF C n m i ^ j) w) =
      (opF C k i ^ j) (tensorAdjoint C n m Φ (η - Finsupp.single i j) w) := by
  induction j generalizing η with
  | zero =>
    rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply, Finsupp.single_zero,
      tsub_zero]
  | succ j ih =>
    have e : η - Finsupp.single i 1 + Finsupp.single i 1 = η :=
      Finsupp.sub_add_single_one_cancel (by omega)
    have hj' : j ≤ (η - Finsupp.single i 1 : I →₀ ℕ) i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    have h1 := tensorAdjoint_tensorF hΦ h i (η := η - Finsupp.single i 1) (by rw [e]; exact hη)
      ((tensorF C n m i ^ j) w)
    rw [e] at h1
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, h1,
      ih (le_trans tsub_le_self hη) hj', tsub_tsub, ← Finsupp.single_add, add_comm 1 j]

/-- `Ψ_η (F_i ^ j w) = 0` for `j > η_i`. -/
theorem tensorAdjoint_tensorF_pow_of_lt (hΦ : IsTensorMorphism C n m Φ) {ξ : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) {j : ℕ} {η : I →₀ ℕ} (hη : η ≤ ξ) (hj : η i < j)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ η ((tensorF C n m i ^ j) w) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = η i + (d + 1) := ⟨j - η i - 1, by omega⟩
  rw [pow_add, Module.End.mul_apply, tensorAdjoint_tensorF_pow hΦ h i (η i) hη le_rfl, pow_succ',
    Module.End.mul_apply, tensorAdjoint_tensorF_of_eq_zero hΦ h i (le_trans tsub_le_self hη)
      (by rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_self]), map_zero]

/-- `Ψ_η (F_i^(j) w) = F_i^(j) (Ψ_(η - j α_i) w)` for `j ≤ η_i`. -/
theorem tensorAdjoint_dividedPowerInt (hΦ : IsTensorMorphism C n m Φ) {ξ : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) (j : ℕ) {η : I →₀ ℕ} (hη : η ≤ ξ) (hj : j ≤ η i)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ η
        (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (tensorF C n m i) (j : ℤ) w) =
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C k i) (j : ℤ) (tensorAdjoint C n m Φ (η - Finsupp.single i j) w) := by
  rw [Crystal.dividedPowerInt_natCast, Crystal.dividedPowerInt_natCast, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smul, tensorAdjoint_tensorF_pow hΦ h i j hη hj]

/-- `Ψ_η (F_i^(j) w) = 0` for `j > η_i`. -/
theorem tensorAdjoint_dividedPowerInt_of_lt (hΦ : IsTensorMorphism C n m Φ) {ξ : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) {j : ℕ} {η : I →₀ ℕ} (hη : η ≤ ξ) (hj : η i < j)
    (w : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ η
        (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (tensorF C n m i) (j : ℤ) w) = 0 := by
  rw [Crystal.dividedPowerInt_natCast, LinearMap.smul_apply, map_smul,
    tensorAdjoint_tensorF_pow_of_lt hΦ h i hη hj, smul_zero]

/-! ### The adjoint and the strings -/

/-- `Ψ_η` maps the heads of the `i`-strings of `V(λ) ⊗ V(μ)` of length at least `j` to heads of
`i`-strings of `V(ν)` of length at least `j`. -/
theorem tensorAdjoint_mem_stringHead (hΦ : IsTensorMorphism C n m Φ) {ξ η : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) (hη : η ≤ ξ) {j : ℕ}
    {x : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hx : x ∈ Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (tensorE C n m i) (tensorK C n m i) j) :
    tensorAdjoint C n m Φ η x ∈
      Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C k i) (opK C k i) j := by
  have hle : Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (tensorE C n m i) (tensorK C n m i) j ≤
      (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C k i) (opK C k i) j).comap (tensorAdjoint C n m Φ η) := by
    refine iSup_le fun a => iSup_le fun ha => ?_
    rintro y ⟨hy1, hy2⟩
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ⟨?_, ?_⟩)
    · change opE C k i (tensorAdjoint C n m Φ η y) = 0
      by_cases hi : η i = 0
      · exact opE_eq_zero_of_mem_weightSpace C k i (tensorAdjoint_mem_weightSpace η y) hi
      · have e : η - Finsupp.single i 1 + Finsupp.single i 1 = η :=
          Finsupp.sub_add_single_one_cancel (by omega)
        have h1 := tensorAdjoint_tensorE hΦ h i (η := η - Finsupp.single i 1)
          (by rw [e]; exact hη) y
        rw [e] at h1
        rw [← h1, show tensorE C n m i y = 0 from hy1, map_zero]
    · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hy2 ⊢
      rw [← tensorAdjoint_tensorK hΦ h i hη, hy2, map_smul]
  exact hle hx

/-- The adjoint commutes with Kashiwara's operators `f̃_i`:
`Ψ_(η + α_i) (f̃_i t) = f̃_i (Ψ_η t)`. -/
theorem tensorAdjoint_tensorKashiwaraF (hΦ : IsTensorMorphism C n m Φ) {ξ η : I →₀ ℕ}
    (h : NoSingular C k ξ) (i : I) (hη : η + Finsupp.single i 1 ≤ ξ)
    (t : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m) :
    tensorAdjoint C n m Φ (η + Finsupp.single i 1) (tensorKashiwaraF C n m i t) =
      kashiwaraF C k i (tensorAdjoint C n m Φ η t) := by
  classical
  have hbW := (tensor_isSl2 C n m i).bijective
  have hbV := (isSl2 C k i).bijective
  obtain ⟨s, rfl⟩ := hbW.2 t
  obtain ⟨N, hN⟩ : ∃ N, ∀ j, N ≤ j → s j = 0 :=
    ⟨(DFinsupp.support s).sup id + 1, fun j hj => by
      by_contra hne
      have h1 := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.mpr hne)
      rw [id] at h1
      omega⟩
  have hf : tensorKashiwaraF C n m i
      (Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (tensorE C n m i) (tensorK C n m i)) (tensorF C n m i) 0 s) =
      Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (tensorE C n m i) (tensorK C n m i)) (tensorF C n m i) 1 s :=
    LinearMap.congr_fun (Crystal.stringShift_comp_stringSum _ _ (tensorF C n m i) hbW 1) s
  rw [hf, Crystal.stringSum_eq_sum_range _ _ _ 1 s N hN,
    Crystal.stringSum_eq_sum_range _ _ _ 0 s N hN, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [add_zero, e1]
  have hη' : η ≤ ξ := le_trans le_self_add hη
  rcases Nat.lt_or_ge (η i) j with hlt | hge
  · rw [tensorAdjoint_dividedPowerInt_of_lt hΦ h i hη
        (by rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega),
      tensorAdjoint_dividedPowerInt_of_lt hΦ h i hη' hlt, map_zero]
  · rw [tensorAdjoint_dividedPowerInt hΦ h i (j + 1) hη
        (by rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega),
      add_single_sub_single_succ, tensorAdjoint_dividedPowerInt hΦ h i j hη' hge]
    have hu := tensorAdjoint_mem_stringHead hΦ h i (η := η - Finsupp.single i j)
      (le_trans tsub_le_self hη') (s j).2
    have h2 := Crystal.stringShift_apply _ _ (opF C k i) hbV 1 j hu
    rw [e1] at h2
    rw [IntegrableModule.RootForm.kashiwaraF_eq]
    exact h2.symm

end IntegrableModule.RootForm

end QuantumGroup
