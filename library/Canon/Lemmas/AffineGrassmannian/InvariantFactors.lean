/-
Invariant factors of a linear automorphism over Laurent series.
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Invariant factors over formal Laurent series

For finite free modules `M`, `N` of the same rank over `K⟦X⟧`, `K` a field, and an isomorphism
`β` of the modules they span over `K⸨X⸩`, there are bases in which `β` is diagonal with powers of
`X` on the diagonal, and the exponents, put in decreasing order, are unique.

* `InvariantFactors.exists_basis_single`: existence;
* `InvariantFactors.eq_of_basis_single`: uniqueness.
-/

open scoped LaurentSeries PowerSeries TensorProduct
open Module

noncomputable section

namespace InvariantFactors

variable {K : Type*} [Field K] {n : ℕ}

/-- An invertible matrix has no zero block with more than `n` rows and columns in total. -/
theorem card_add_card_le_of_isUnit_det (P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P.det)
    (A B : Finset (Fin n)) (h : ∀ i ∈ A, ∀ j ∈ B, P i j = 0) : A.card + B.card ≤ n := by
  classical
  let f : (B → K) →ₗ[K] (↥(Aᶜ) → K) :=
    Matrix.mulVecLin (P.submatrix (Subtype.val : ↥(Aᶜ) → Fin n) (Subtype.val : ↥B → Fin n))
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let y : Fin n → K := fun j => if hj : j ∈ B then x ⟨j, hj⟩ else 0
    have hy : P.mulVec y = 0 := by
      ext i
      have hsum : P.mulVec y i = ∑ j : B, P i j * x j := by
        simp only [Matrix.mulVec, dotProduct, y]
        rw [← Finset.sum_subset (Finset.subset_univ B) (fun j _ hj => by simp [hj]),
          ← Finset.sum_coe_sort B]
        simp
      rw [hsum]
      by_cases hi : i ∈ A
      · exact Finset.sum_eq_zero fun j _ => by rw [h i hi j j.2, zero_mul]
      · exact congr_fun hx ⟨i, Finset.mem_compl.2 hi⟩
    have : y = 0 := Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det P).2 hP) (hy.trans (Matrix.mulVec_zero P).symm)
    ext j
    simpa [y, j.2] using congr_fun this j
  have := LinearMap.finrank_le_finrank_of_injective hf
  simp only [finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin] at this
  have hA := A.card_le_univ
  rw [Fintype.card_fin] at hA
  omega

/-- Two decreasing tuples compare if their numbers of entries above each bound do. -/
theorem le_of_card_le {l m : Fin n → ℤ} (hl : Antitone l) (hm : Antitone m)
    (h : ∀ c, (Finset.univ.filter (c ≤ l ·)).card ≤ (Finset.univ.filter (c ≤ m ·)).card)
    (i : Fin n) : l i ≤ m i := by
  by_contra hi
  push Not at hi
  have h1 : (Finset.Iic i).card ≤ (Finset.univ.filter (l i ≤ l ·)).card :=
    Finset.card_le_card fun j hj => by simpa using hl (Finset.mem_Iic.1 hj)
  have h2 : (Finset.univ.filter (l i ≤ m ·)).card ≤ (Finset.Iio i).card :=
    Finset.card_le_card fun j hj => by
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hij
      exact absurd (hj.2.trans (hm (not_lt.1 hij))) (not_le.2 hi)
  have := h1.trans ((h (l i)).trans h2)
  simp at this

/-- A series that carries `t^a` to a multiple of a higher power of `t` vanishes at the origin. -/
theorem constantCoeff_eq_zero {p q : K⟦X⟧} {a b : ℤ} (hab : a < b)
    (h : (HahnSeries.single a (1 : K)) * algebraMap K⟦X⟧ K⸨X⸩ p =
      HahnSeries.single b 1 * algebraMap K⟦X⟧ K⸨X⸩ q) :
    PowerSeries.constantCoeff p = 0 := by
  have h' := congr_arg (fun f : K⸨X⸩ => f.coeff a) h
  simp only [LaurentSeries.coe_algebraMap] at h'
  have ha : (HahnSeries.ofPowerSeries ℤ K p).coeff 0 = PowerSeries.constantCoeff p := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
      LaurentSeries.coeff_coe_powerSeries (R := K) p 0
  have hq : (HahnSeries.ofPowerSeries ℤ K q).coeff (a - b) = 0 := by
    rw [HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨k, hk⟩
    simp at hk
    omega
  have hp' := HahnSeries.coeff_single_mul_add (r := (1 : K))
    (x := HahnSeries.ofPowerSeries ℤ K p) (a := 0) (b := a)
  have hq' := HahnSeries.coeff_single_mul_add (r := (1 : K))
    (x := HahnSeries.ofPowerSeries ℤ K q) (a := a - b) (b := b)
  rw [zero_add, one_mul] at hp'
  rw [sub_add_cancel, one_mul, hq] at hq'
  rw [hp', hq'] at h'
  rw [← ha]
  simpa using h'

variable {M N : Type*} [AddCommGroup M] [Module K⟦X⟧ M] [AddCommGroup N] [Module K⟦X⟧ N]

/-- `β` is diagonal in the bases `e`, `f`, with entries the powers `t^(l i)`. -/
def IsDiagonal (β : (K⸨X⸩ ⊗[K⟦X⟧] M) ≃ₗ[K⸨X⸩] (K⸨X⸩ ⊗[K⟦X⟧] N))
    (l : Fin n → ℤ) (e : Basis (Fin n) K⟦X⟧ M) (f : Basis (Fin n) K⟦X⟧ N) : Prop :=
  ∀ i, β ((1 : K⸨X⸩) ⊗ₜ e i) = HahnSeries.single (l i) (1 : K) • ((1 : K⸨X⸩) ⊗ₜ f i)

variable (β : (K⸨X⸩ ⊗[K⟦X⟧] M) ≃ₗ[K⸨X⸩] (K⸨X⸩ ⊗[K⟦X⟧] N))

/-- The two changes of bases between diagonal forms differ by the powers of `t`. -/
theorem toMatrix_relation {l m : Fin n → ℤ} {e e' : Basis (Fin n) K⟦X⟧ M}
    {f f' : Basis (Fin n) K⟦X⟧ N} (h : IsDiagonal β l e f) (h' : IsDiagonal β m e' f')
    (i j : Fin n) :
    HahnSeries.single (l j) (1 : K) * algebraMap K⟦X⟧ K⸨X⸩ (f'.toMatrix f i j) =
      HahnSeries.single (m i) 1 * algebraMap K⟦X⟧ K⸨X⸩ (e'.toMatrix e i j) := by
  let F := Algebra.TensorProduct.basis K⸨X⸩ f'
  have hj := congr_arg (fun x => F.repr x i) (h j)
  have he : (1 : K⸨X⸩) ⊗ₜ[K⟦X⟧] e j =
      ∑ k, algebraMap K⟦X⟧ K⸨X⸩ (e'.toMatrix e k j) • ((1 : K⸨X⸩) ⊗ₜ[K⟦X⟧] e' k) := by
    conv_lhs => rw [← e'.sum_repr (e j), TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.tmul_smul, algebraMap_smul]
    rfl
  have hb : ∀ k, β ((1 : K⸨X⸩) ⊗ₜ e' k) = HahnSeries.single (m k) (1 : K) • F k := fun k => by
    rw [h' k, Algebra.TensorProduct.basis_apply]
  simp only [he, map_sum, map_smul, hb, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self, smul_eq_mul] at hj
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Finsupp.single_eq_of_ne (Ne.symm hk)])
    (by simp), Finsupp.single_eq_same, mul_one, Algebra.TensorProduct.basis_repr_tmul] at hj
  rw [mul_comm (HahnSeries.single (m i) (1 : K)), hj]
  simp [Basis.toMatrix_apply]

/-- The decreasing exponents of a diagonal form are unique. -/
theorem eq_of_basis_single {l m : Fin n → ℤ} (hl : Antitone l) (hm : Antitone m)
    {e e' : Basis (Fin n) K⟦X⟧ M} {f f' : Basis (Fin n) K⟦X⟧ N}
    (h : IsDiagonal β l e f) (h' : IsDiagonal β m e' f') : l = m := by
  have key : ∀ {l m : Fin n → ℤ} {e e' : Basis (Fin n) K⟦X⟧ M} {f f' : Basis (Fin n) K⟦X⟧ N},
      IsDiagonal β l e f → IsDiagonal β m e' f' → ∀ c,
      (Finset.univ.filter (c ≤ m ·)).card ≤ (Finset.univ.filter (c ≤ l ·)).card := by
    intro l m e e' f f' h h' c
    let P := (PowerSeries.constantCoeff (R := K)).mapMatrix (f'.toMatrix f)
    have hP : IsUnit P.det := by
      rw [← RingHom.map_det]
      exact (Matrix.isUnit_det_of_right_inverse
        (f'.toMatrix_mul_toMatrix_flip f)).map _
    have := card_add_card_le_of_isUnit_det P hP (Finset.univ.filter (c ≤ m ·))
      (Finset.univ.filter (c ≤ l ·))ᶜ fun i hi j hj => by
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hi hj
        exact constantCoeff_eq_zero (hj.trans_le hi) (toMatrix_relation β h h' i j)
    rw [Finset.card_compl, Fintype.card_fin] at this
    have hc := (Finset.univ.filter (c ≤ l ·)).card_le_univ
    rw [Fintype.card_fin] at hc
    omega
  funext i
  exact le_antisymm (le_of_card_le hl hm (key h' h) i) (le_of_card_le hm hl (key h h') i)

/-- Diagonal bases with decreasing exponents exist. -/
theorem exists_basis_single [Module.Free K⟦X⟧ M] [Module.Finite K⟦X⟧ M]
    [Module.Free K⟦X⟧ N] [Module.Finite K⟦X⟧ N]
    (hM : finrank K⟦X⟧ M = n) (hN : finrank K⟦X⟧ N = n) :
    ∃ l : Fin n → ℤ, Antitone l ∧ ∃ e : Basis (Fin n) K⟦X⟧ M, ∃ f : Basis (Fin n) K⟦X⟧ N,
      IsDiagonal β l e f := by
  classical
  let e₀ : Basis (Fin n) K⟦X⟧ M := Module.finBasisOfFinrankEq _ _ hM
  let f₀ : Basis (Fin n) K⟦X⟧ N := Module.finBasisOfFinrankEq _ _ hN
  let F := Algebra.TensorProduct.basis K⸨X⸩ f₀
  obtain ⟨⟨b, k, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (PowerSeries.X : K⟦X⟧))
    (fun ij : Fin n × Fin n => F.repr (β ((1 : K⸨X⸩) ⊗ₜ e₀ ij.1)) ij.2)
  choose y hy using fun ij => hb ij
  let φ : M →ₗ[K⟦X⟧] N := e₀.constr K⟦X⟧ fun j => ∑ i, y (j, i) • f₀ i
  have hφ : ∀ x : M, (1 : K⸨X⸩) ⊗ₜ[K⟦X⟧] φ x =
      (PowerSeries.X : K⟦X⟧) ^ k • β ((1 : K⸨X⸩) ⊗ₜ x) := by
    let G : M →ₗ[K⟦X⟧] K⸨X⸩ ⊗[K⟦X⟧] N := (TensorProduct.mk K⟦X⟧ K⸨X⸩ N 1).comp φ
    let H : M →ₗ[K⟦X⟧] K⸨X⸩ ⊗[K⟦X⟧] N := (PowerSeries.X : K⟦X⟧) ^ k •
      (β.toLinearMap.restrictScalars K⟦X⟧).comp (TensorProduct.mk K⟦X⟧ K⸨X⸩ M 1)
    have : G = H := e₀.ext fun j => by
      apply F.repr.injective
      ext i
      simp only [G, H, φ, LinearMap.comp_apply, TensorProduct.mk_apply, Basis.constr_basis,
        LinearMap.smul_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
      rw [← IsScalarTower.algebraMap_smul K⸨X⸩ ((PowerSeries.X : K⟦X⟧) ^ k), map_smul,
        Finsupp.smul_apply, algebraMap_smul, ← hy (j, i), TensorProduct.tmul_sum]
      simp only [F, TensorProduct.tmul_smul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single i (fun a _ ha => ?_) (by simp)]
      · rw [← TensorProduct.tmul_smul, Algebra.TensorProduct.basis_repr_tmul]
        simp
      · rw [← TensorProduct.tmul_smul, Algebra.TensorProduct.basis_repr_tmul]
        simp [Finsupp.single_eq_of_ne (Ne.symm ha)]
    exact fun x => LinearMap.congr_fun this x
  have hX : algebraMap K⟦X⟧ K⸨X⸩ ((PowerSeries.X : K⟦X⟧) ^ k) =
      HahnSeries.single (k : ℤ) (1 : K) := by
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 := hφ x
    rw [hx, TensorProduct.tmul_zero, ← IsScalarTower.algebraMap_smul K⸨X⸩, hX, eq_comm,
      smul_eq_zero] at h0
    have h1 : β ((1 : K⸨X⸩) ⊗ₜ x) = 0 := h0.resolve_left (by simp)
    rw [β.map_eq_zero_iff] at h1
    apply e₀.repr.injective
    refine Finsupp.ext fun i => ?_
    have h2 := congr_arg (fun z => (Algebra.TensorProduct.basis K⸨X⸩ e₀).repr z i) h1
    simp only [Algebra.TensorProduct.basis_repr_tmul, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at h2
    simpa using HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
      ((show HahnSeries.ofPowerSeries ℤ K (e₀.repr x i) = 0 by
        simpa [Algebra.smul_def] using h2).trans (map_zero _).symm)
  let eqv := LinearEquiv.ofInjective φ hinj
  have hr : finrank K⟦X⟧ (LinearMap.range φ) = finrank K⟦X⟧ N := by
    rw [← eqv.finrank_eq, hM, hN]
  let top := Submodule.smithNormalFormTopBasis f₀ hr
  let bot := (Submodule.smithNormalFormBotBasis f₀ hr).map eqv.symm
  let a := Submodule.smithNormalFormCoeffs f₀ hr
  choose d u hdu using fun i => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (Submodule.smithNormalFormCoeffs_ne_zero f₀ hr i) PowerSeries.X_irreducible
  let f₁ := top.unitsSMul u
  have hd : IsDiagonal β (fun i => (d i : ℤ) - k) bot f₁ := fun i => by
    have hbot : φ (bot i) = a i • top i := by
      rw [← Submodule.smithNormalFormBotBasis_def f₀ hr i]
      simp only [bot, Basis.map_apply]
      exact congr_arg Subtype.val (eqv.apply_symm_apply _)
    have h1 := hφ (bot i)
    rw [hbot, show a i = (u i : K⟦X⟧) * PowerSeries.X ^ d i from hdu i, mul_comm, mul_smul,
      show (u i : K⟦X⟧) • top i = f₁ i from (Basis.unitsSMul_apply i).symm,
      TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K⸨X⸩,
      ← IsScalarTower.algebraMap_smul K⸨X⸩ ((PowerSeries.X : K⟦X⟧) ^ k), hX] at h1
    have h2 := congr_arg (HahnSeries.single (-(k : ℤ)) (1 : K) • ·) h1
    simp only [smul_smul, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow,
      HahnSeries.single_mul_single, one_mul, neg_add_cancel] at h2
    rw [show HahnSeries.single (0 : ℤ) (1 : K) = 1 from rfl, one_smul] at h2
    rw [← h2, neg_add_eq_sub]
  let σ := Tuple.sort (fun i => OrderDual.toDual ((d i : ℤ) - k))
  refine ⟨fun i => (d (σ i) : ℤ) - k, fun i j hij => ?_, bot.reindex σ.symm,
    f₁.reindex σ.symm, fun i => ?_⟩
  · exact Tuple.monotone_sort (fun i => OrderDual.toDual ((d i : ℤ) - k)) hij
  · simpa using hd (σ i)

end InvariantFactors
