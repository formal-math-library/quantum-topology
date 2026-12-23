/-
Segal-Sugawara operators of formal vector fields on the disc.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.Virasoro
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Derivation.Lie

/-!
# The Segal–Sugawara operators of formal vector fields

The vector fields on the formal disc are the series `f ∂ₜ`, `f = ∑ fⱼ tʲ`, and `Lₙ = -tⁿ⁺¹ ∂ₜ`.  On
smooth currents the operator `T n` kills a given vector once `n` is large, so the Segal–Sugawara
operator of `f ∂ₜ` can be defined as the sum `-∑ fⱼ T (j - 1) / 2`, which is finite on every
vector.  No central term appears in the commutators of such operators.

## Main definitions

* `ComplementaryLemmas.Sugawara.vectorFieldOperator`: the unnormalised Segal–Sugawara operator of `f ∂ₜ`.

## Main results

* `ComplementaryLemmas.Sugawara.vectorFieldOperator_commutator`: the commutator of two such operators.
-/

open Module Finset PowerSeries

noncomputable section

namespace ComplementaryLemmas.Sugawara

/-- A double sum of terms vanishing far from the origin is the sum over the antidiagonals. -/
theorem sum_antidiagonal_eq {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) (A : ℕ)
    (hG : ∀ i j, A ≤ i + j → G i j = 0) :
    ∑ m ∈ range A, ∑ p ∈ antidiagonal m, G p.1 p.2 = ∑ i ∈ range A, ∑ j ∈ range A, G i j := by
  have h1 : ∑ p ∈ (range A ×ˢ range A).filter (fun p => p.1 + p.2 < A), G p.1 p.2 =
      ∑ p ∈ range A ×ˢ range A, G p.1 p.2 :=
    Finset.sum_filter_of_ne fun p _ hp => not_le.1 fun h => hp (hG _ _ h)
  have h2 := Finset.sum_fiberwise_of_maps_to
    (s := (range A ×ˢ range A).filter fun p => p.1 + p.2 < A) (t := range A)
    (g := fun p => p.1 + p.2) (fun p hp => mem_range.2 (mem_filter.1 hp).2) fun p => G p.1 p.2
  rw [← Finset.sum_product' (f := G), ← h1, ← h2]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_antidiagonal, mem_filter, mem_product, mem_range] at hm ⊢
  omega

/-- The coefficients of `f f₁`, where `f₁` is the derivative of `f'`, against a sequence. -/
theorem sum_coeff_mul_derivative {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (f f' : k⟦X⟧) (t : ℤ → M) (A : ℕ) (ht : ∀ i : ℤ, A - 2 ≤ i → t i = 0) :
    ∑ m ∈ range A, coeff m (f * PowerSeries.derivative k f') • t ((m : ℤ) - 1) =
      ∑ i ∈ range A, ∑ j ∈ range A,
        ((j : k) * (coeff i f * coeff j f')) • t ((i : ℤ) + j - 2) := by
  let G (i j : ℕ) : M := (((j + 1 : ℕ) : k) * (coeff i f * coeff (j + 1) f')) •
    t ((i : ℤ) + (j + 1 : ℕ) - 2)
  have h1 : ∀ m ∈ range A, coeff m (f * PowerSeries.derivative k f') • t ((m : ℤ) - 1) =
      ∑ p ∈ antidiagonal m, G p.1 p.2 := fun m _ => by
    rw [coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [PowerSeries.coeff_derivative, ← mem_antidiagonal.1 hp]
    dsimp only [G]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring
  rw [Finset.sum_congr rfl h1, sum_antidiagonal_eq G A fun i j hij => by
    dsimp only [G]
    rw [ht _ (by push_cast; omega), smul_zero]]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := Finset.sum_range_succ' (fun j : ℕ => ((j : k) * (coeff i f * coeff j f')) •
    t ((i : ℤ) + j - 2)) A
  rw [Finset.sum_range_succ, ht _ (by omega), smul_zero, add_zero] at h2
  rw [h2]
  simp only [G, Nat.cast_zero, zero_mul, zero_smul, add_zero]

open LieAlgebra Currents

variable {k g M : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [AddCommGroup M]
  [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k} (J : Currents κ ℓ M)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate) (b : Basis ι k g) (hs : κ.IsSymm)

/-- The operator `T n` kills a vector killed by the modes of index at least `N` when
`n ≥ 2 N - 1`. -/
theorem sugawaraSum_apply_eq_zero {v : M} {N n : ℤ} (hN : 0 ≤ N)
    (hv : ∀ m, N ≤ m → ∀ x, J.mode m x v = 0) (hn : 2 * N - 1 ≤ n) :
    J.sugawaraSum hκ b hs n v = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun p =>
    J.orderedPair_apply_eq_zero hκ b hs hN hv (by omega)

/-- Only finitely many of the operators `T (j - 1)` are non-zero on a vector. -/
theorem finite_support_sugawaraSum (v : M) :
    (Function.support fun j : ℕ => J.sugawaraSum hκ b hs ((j : ℤ) - 1) v).Finite := by
  obtain ⟨N, hN, hv⟩ := J.exists_bound v
  refine (Set.finite_Iio (2 * N).toNat).subset fun j hj => ?_
  by_contra h
  rw [Set.mem_Iio, not_lt] at h
  exact hj (sugawaraSum_apply_eq_zero J hκ b hs hN hv (by omega))

/-- The sum defining the operator of `f ∂ₜ` is finite on every vector. -/
theorem finite_support_smul_sugawaraSum (f : k⟦X⟧) (v : M) : (Function.support fun j : ℕ =>
    coeff j f • J.sugawaraSum hκ b hs ((j : ℤ) - 1) v).Finite :=
  (finite_support_sugawaraSum J hκ b hs v).subset (Function.support_smul_subset_right _ _)

/-- The unnormalised Segal–Sugawara operator `-∑ fⱼ T (j - 1) / 2` of the vector field `f ∂ₜ`. -/
def vectorFieldOperator (f : k⟦X⟧) : Module.End k M where
  toFun v := (-(2 : k)⁻¹) • ∑ᶠ j : ℕ, coeff j f • J.sugawaraSum hκ b hs ((j : ℤ) - 1) v
  map_add' v w := by
    rw [← smul_add, ← finsum_add_distrib (finite_support_smul_sugawaraSum J hκ b hs f v)
      (finite_support_smul_sugawaraSum J hκ b hs f w)]
    simp only [map_add, smul_add]
  map_smul' c v := by
    have h (j : ℕ) : coeff j f • J.sugawaraSum hκ b hs ((j : ℤ) - 1) (c • v) =
        c • coeff j f • J.sugawaraSum hκ b hs ((j : ℤ) - 1) v := by
      rw [map_smul, smul_comm]
    simp only [h, RingHom.id_apply]
    rw [← smul_finsum, smul_comm]

theorem vectorFieldOperator_apply (f : k⟦X⟧) (v : M) : vectorFieldOperator J hκ b hs f v =
    (-(2 : k)⁻¹) • ∑ᶠ j : ℕ, coeff j f • J.sugawaraSum hκ b hs ((j : ℤ) - 1) v :=
  rfl

/-- The operator of `f ∂ₜ` is a sum over any range that is long enough. -/
theorem vectorFieldOperator_apply_eq_sum (f : k⟦X⟧) {v : M} {N : ℤ} (hN : 0 ≤ N)
    (hv : ∀ m, N ≤ m → ∀ x, J.mode m x v = 0) {A : ℕ} (hA : 2 * N ≤ A) :
    vectorFieldOperator J hκ b hs f v =
      (-(2 : k)⁻¹) • ∑ j ∈ range A, coeff j f • J.sugawaraSum hκ b hs ((j : ℤ) - 1) v := by
  rw [vectorFieldOperator_apply]
  congr 1
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  by_contra h
  rw [coe_range, Set.mem_Iio, not_lt] at h
  refine hj ?_
  dsimp only
  rw [sugawaraSum_apply_eq_zero J hκ b hs hN hv (by omega), smul_zero]

/-- The operator of `f ∂ₜ` is linear in `f`. -/
def vectorFieldSum : k⟦X⟧ →ₗ[k] Module.End k M where
  toFun := vectorFieldOperator J hκ b hs
  map_add' f f' := LinearMap.ext fun v => by
    obtain ⟨N, hN, hv⟩ := J.exists_bound v
    have hA : 2 * N ≤ ((2 * N).toNat : ℤ) := Int.self_le_toNat _
    simp only [LinearMap.add_apply, vectorFieldOperator_apply_eq_sum J hκ b hs _ hN hv hA,
      map_add, add_smul, sum_add_distrib, smul_add]
  map_smul' c f := LinearMap.ext fun v => by
    obtain ⟨N, hN, hv⟩ := J.exists_bound v
    have hA : 2 * N ≤ ((2 * N).toNat : ℤ) := Int.self_le_toNat _
    simp only [LinearMap.smul_apply, vectorFieldOperator_apply_eq_sum J hκ b hs _ hN hv hA,
      map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, ← smul_sum]
    rw [smul_comm]

theorem vectorFieldSum_apply (f : k⟦X⟧) :
    vectorFieldSum J hκ b hs f = vectorFieldOperator J hκ b hs f :=
  rfl

/-- A linear map that intertwines the modes of two families of currents intertwines their
operators `T n`. -/
theorem map_sugawaraSum {N : Type*} [AddCommGroup N] [Module k N] {J' : Currents κ ℓ N}
    (φ : M →ₗ[k] N) (hφ : ∀ m x v, φ (J.mode m x v) = J'.mode m x (φ v)) (n : ℤ) (v : M) :
    φ (J.sugawaraSum hκ b hs n v) = J'.sugawaraSum hκ b hs n (φ v) := by
  obtain ⟨B, hB, hv⟩ := J.exists_bound v
  have hv' : ∀ m, B ≤ m → ∀ x, J'.mode m x (φ v) = 0 := fun m hm x => by
    rw [← hφ, hv m hm, map_zero]
  rw [J.sugawaraSum_apply_eq_sum hκ b hs n hB hv (a := n - B) (c := B) le_rfl le_rfl,
    J'.sugawaraSum_apply_eq_sum hκ b hs n hB hv' (a := n - B) (c := B) le_rfl le_rfl, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [orderedPair, pairMode, LinearMap.sub_apply, LinearMap.sum_apply,
    Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_sum, map_smul,
    hφ]

/-- A linear map that intertwines the modes of two families of currents intertwines the operators
of the vector fields. -/
theorem map_vectorFieldOperator {N : Type*} [AddCommGroup N] [Module k N] {J' : Currents κ ℓ N}
    (φ : M →ₗ[k] N) (hφ : ∀ m x v, φ (J.mode m x v) = J'.mode m x (φ v)) (f : k⟦X⟧) (v : M) :
    φ (vectorFieldOperator J hκ b hs f v) = vectorFieldOperator J' hκ b hs f (φ v) := by
  obtain ⟨B, hB, hv⟩ := J.exists_bound v
  have hv' : ∀ m, B ≤ m → ∀ x, J'.mode m x (φ v) = 0 := fun m hm x => by
    rw [← hφ, hv m hm, map_zero]
  have hA : 2 * B ≤ ((2 * B).toNat : ℤ) := Int.self_le_toNat _
  rw [vectorFieldOperator_apply_eq_sum J hκ b hs f hB hv hA,
    vectorFieldOperator_apply_eq_sum J' hκ b hs f hB hv' hA, map_smul, map_sum]
  simp only [map_smul, map_sugawaraSum J hκ b hs φ hφ]

/-- The operators of the vector fields on the disc kill a vector killed by the modes of
non-negative index. -/
theorem vectorFieldOperator_apply_eq_zero (f : k⟦X⟧) {v : M}
    (hv : ∀ m, 0 ≤ m → ∀ x, J.mode m x v = 0) : vectorFieldOperator J hκ b hs f v = 0 := by
  rw [vectorFieldOperator_apply_eq_sum J hκ b hs f le_rfl hv (A := 0) (by simp), range_zero,
    sum_empty, smul_zero]

/-- The commutator of two of the operators `T (i - 1)`, `i ≥ 0`: there is no central term. -/
theorem sugawaraSum_commutator_pred (hi : κ.lieInvariant g) {h : k}
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκ b i, y⁆⁆ = (2 * h) • y) (i j : ℕ) (v : M) :
    J.sugawaraSum hκ b hs ((i : ℤ) - 1) (J.sugawaraSum hκ b hs ((j : ℤ) - 1) v) -
        J.sugawaraSum hκ b hs ((j : ℤ) - 1) (J.sugawaraSum hκ b hs ((i : ℤ) - 1) v) =
      (2 * (ℓ + h) * ((i : k) - j)) • J.sugawaraSum hκ b hs ((i : ℤ) + j - 2) v := by
  have key := LinearMap.congr_fun (J.sugawaraSum_commutator_sugawaraSum hκ b hs hi hcas
    ((i : ℤ) - 1) ((j : ℤ) - 1)) v
  have h0 : (if (i : ℤ) - 1 + (j - 1) = 0 then
      ℓ * Fintype.card ι * ((((i : ℤ) - 1) ^ 3 - (i - 1) : ℤ) : k) / 6 else 0) = 0 := by
    split_ifs with hij
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    · rfl
  rw [h0, zero_smul, add_zero, show (i : ℤ) - 1 + (j - 1) = i + j - 2 by ring,
    show (i : ℤ) - 1 - (j - 1) = i - j by ring, smul_smul] at key
  push_cast at key
  exact key

/-- **The commutator of the operators of two vector fields** is `ℓ + h` times the operator of
their bracket `[f ∂ₜ, f' ∂ₜ] = (f ∂ₜf' - f' ∂ₜf) ∂ₜ`. -/
theorem vectorFieldOperator_commutator (hi : κ.lieInvariant g) {h : k}
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκ b i, y⁆⁆ = (2 * h) • y) (f f' : k⟦X⟧) :
    vectorFieldOperator J hκ b hs f * vectorFieldOperator J hκ b hs f' -
        vectorFieldOperator J hκ b hs f' * vectorFieldOperator J hκ b hs f =
      (ℓ + h) • vectorFieldOperator J hκ b hs
        (f * PowerSeries.derivative k f' - f' * PowerSeries.derivative k f) := by
  refine LinearMap.ext fun v => ?_
  set T : ℤ → Module.End k M := J.sugawaraSum hκ b hs with hT
  obtain ⟨N₁, hN₁, hv₁⟩ := J.exists_bound v
  obtain ⟨N₂, -, hv₂⟩ := J.exists_bound (vectorFieldOperator J hκ b hs f v)
  obtain ⟨N₃, -, hv₃⟩ := J.exists_bound (vectorFieldOperator J hκ b hs f' v)
  set N := max N₁ (max N₂ N₃)
  have hN : 0 ≤ N := hN₁.trans (le_max_left _ _)
  replace hv₁ : ∀ m, N ≤ m → ∀ x, J.mode m x v = 0 := fun m hm => hv₁ m (by omega)
  replace hv₂ : ∀ m, N ≤ m → ∀ x, J.mode m x (vectorFieldOperator J hκ b hs f v) = 0 :=
    fun m hm => hv₂ m (by omega)
  replace hv₃ : ∀ m, N ≤ m → ∀ x, J.mode m x (vectorFieldOperator J hκ b hs f' v) = 0 :=
    fun m hm => hv₃ m (by omega)
  set A := (2 * N + 2).toNat
  have hA : 2 * N + 2 ≤ (A : ℤ) := Int.self_le_toNat _
  have ht : ∀ i : ℤ, (A : ℤ) - 2 ≤ i → T i v = 0 := fun i hi =>
    sugawaraSum_apply_eq_zero J hκ b hs hN hv₁ (by omega)
  have hcomm : ∀ i j : ℕ, T ((i : ℤ) - 1) (T ((j : ℤ) - 1) v) =
      T ((j : ℤ) - 1) (T ((i : ℤ) - 1) v) +
        (2 * (ℓ + h) * ((i : k) - j)) • T ((i : ℤ) + j - 2) v := fun i j => by
    rw [← sugawaraSum_commutator_pred J hκ b hs hi hcas i j v, add_sub_cancel]
  have e1 := vectorFieldOperator_apply_eq_sum J hκ b hs f hN hv₁ (A := A) (by omega)
  have e2 := vectorFieldOperator_apply_eq_sum J hκ b hs f' hN hv₁ (A := A) (by omega)
  have e3 := vectorFieldOperator_apply_eq_sum J hκ b hs f hN hv₃ (A := A) (by omega)
  have e4 := vectorFieldOperator_apply_eq_sum J hκ b hs f' hN hv₂ (A := A) (by omega)
  have e5 := vectorFieldOperator_apply_eq_sum J hκ b hs
    (f * PowerSeries.derivative k f' - f' * PowerSeries.derivative k f) hN hv₁ (A := A) (by omega)
  simp only [← hT] at e1 e2 e3 e4 e5
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply, e3,
    e4, e5, e1, e2]
  simp only [map_sub, sub_smul, Finset.sum_sub_distrib]
  rw [sum_coeff_mul_derivative f f' (fun i => T i v) A ht,
    sum_coeff_mul_derivative f' f (fun i => T i v) A ht,
    Finset.sum_comm (s := range A) (t := range A)
      (f := fun i j => ((j : k) * (coeff i f' * coeff j f)) • T ((i : ℤ) + j - 2) v)]
  simp only [map_smul, map_sum, smul_sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := range A) (t := range A)
      (f := fun i j => -(2 : k)⁻¹ • coeff i f' • -(2 : k)⁻¹ • coeff j f •
        T ((i : ℤ) - 1) (T ((j : ℤ) - 1) v)), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcomm i j, add_comm (j : ℤ) i]
  module

end ComplementaryLemmas.Sugawara
