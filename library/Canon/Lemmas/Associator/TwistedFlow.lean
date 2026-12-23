import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Flows of twisted derivations

Let `θ` be a derivation of an algebra `S` and `u`, `v` two elements.  The twisted derivation
`x ↦ θ x + x u - v x` composes along products: the one of `(t, v)` at `x y` is the one of `(u, v)`
at `x` times `y` plus `x` times the one of `(t, u)` at `y`.  Its flow, the exponential of its
product with `T ^ n` on power series in a central variable `T`, is hence multiplicative along
such chains.  These flows are the infinitesimal action of the graded Grothendieck–Teichmüller
group on the values of associators.

## Main definitions

* `Associator.twist θ u v`: the twisted derivation.
* `Associator.flow n N`: the exponential of `T ^ n N` on power series.

## Main statements

* `Associator.twist_mul`, `Associator.flow_mul`: compatibility with products.
* `Associator.map_twist`: algebra maps between twisted derivations.
-/

open PowerSeries

namespace Associator

variable {k : Type*} [CommRing k] {S S' : Type*} [Ring S] [Algebra k S] [Ring S'] [Algebra k S']

/-- The twisted derivation `x ↦ θ x + x u - v x`. -/
def twist (θ : S →ₗ[k] S) (u v : S) : S →ₗ[k] S :=
  θ + LinearMap.mulRight k u - LinearMap.mulLeft k v

/-- The value of a twisted derivation. -/
theorem twist_apply (θ : S →ₗ[k] S) (u v x : S) : twist θ u v x = θ x + x * u - v * x :=
  rfl

/-- Twisted derivations compose along products. -/
theorem twist_mul {θ : S →ₗ[k] S} (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y) (t u v x y : S) :
    twist θ t v (x * y) = twist θ u v x * y + x * twist θ t u y := by
  simp only [twist_apply, hθ, sub_mul, add_mul, mul_sub, mul_add, ← mul_assoc]
  abel

/-- A map with the Leibniz rule kills `1`. -/
theorem leibniz_map_one {θ : S →ₗ[k] S} (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y) :
    θ 1 = 0 := by
  have h := hθ 1 1
  rw [one_mul, one_mul, mul_one] at h
  exact left_eq_add.mp h

/-- The twisted derivation with equal twists at `1`. -/
theorem twist_one {θ : S →ₗ[k] S} (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y) (u v : S) :
    twist θ u v 1 = u - v := by
  rw [twist_apply, leibniz_map_one hθ, one_mul, mul_one, zero_add]

/-- A twisted derivation with equal twists that kills `a` kills its powers. -/
theorem twist_pow_eq_zero {θ : S →ₗ[k] S} (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y) {w a : S}
    (ha : θ a = w * a - a * w) (i : ℕ) : twist θ w w (a ^ i) = 0 := by
  induction i with
  | zero => rw [pow_zero, twist_one hθ, sub_self]
  | succ i ih =>
    rw [pow_succ, twist_mul hθ w w w, ih, twist_apply θ w w a, ha]
    simp

/-- An algebra map out of the free algebra that sends the values of a derivation at the variables
to those of a derivation corrected by an inner one intertwines the twisted derivations. -/
theorem map_twist {X : Type*} {d : FreeAlgebra k X →ₗ[k] FreeAlgebra k X}
    (hd : ∀ x y, d (x * y) = d x * y + x * d y) {θ : S →ₗ[k] S}
    (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y) (h : FreeAlgebra k X →ₐ[k] S)
    (ψ : FreeAlgebra k X) {w : S}
    (hι : ∀ i, θ (h (FreeAlgebra.ι k i)) =
      h (d (FreeAlgebra.ι k i)) + (w * h (FreeAlgebra.ι k i) - h (FreeAlgebra.ι k i) * w))
    (x : FreeAlgebra k X) :
    h (twist d ψ 0 x) = twist θ (h ψ + w) w (h x) := by
  have key : θ (h x) = h (d x) + (w * h x - h x * w) := by
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, leibniz_map_one hθ,
        Algebra.algebraMap_eq_smul_one, map_smul, leibniz_map_one hd]
      simp
    | grade1 i => exact hι i
    | mul a b ha hb =>
      rw [map_mul, hθ, ha, hb, hd, map_add, map_mul, map_mul]
      simp only [add_mul, mul_add, sub_mul, mul_sub, ← mul_assoc]
      abel
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, map_add, map_add, mul_add, add_mul]
      abel
  rw [twist_apply, twist_apply, key, map_sub, map_add, map_mul, zero_mul, map_zero, mul_add]
  abel

/-- Multiplication by `T ^ n` after applying a linear map to the coefficients. -/
noncomputable def shiftMap (n : ℕ) (N : S →ₗ[k] S) : PowerSeries S →ₗ[k] PowerSeries S where
  toFun f := PowerSeries.X ^ n * PowerSeries.mk fun j => N (coeff j f)
  map_add' f g := by
    rw [← mul_add]
    congr 1
    ext j
    simp
  map_smul' r f := by
    rw [RingHom.id_apply, ← mul_smul_comm]
    congr 1
    ext j
    simp

/-- The value of `shiftMap`. -/
theorem shiftMap_apply (n : ℕ) (N : S →ₗ[k] S) (f : PowerSeries S) :
    shiftMap n N f = PowerSeries.X ^ n * PowerSeries.mk fun j => N (coeff j f) :=
  rfl

/-- The coefficients of the iterates of `shiftMap`. -/
theorem coeff_shiftMap_pow (n : ℕ) (N : S →ₗ[k] S) (i : ℕ) (f : PowerSeries S) (j : ℕ) :
    coeff j ((shiftMap n N ^ i) f) = if n * i ≤ j then (N ^ i) (coeff (j - n * i) f) else 0 := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, shiftMap_apply, coeff_X_pow_mul']
    by_cases hn : n ≤ j
    · rw [if_pos hn, coeff_mk, ih]
      by_cases hi : n * i ≤ j - n
      · rw [if_pos hi, if_pos (by rw [Nat.mul_succ]; omega), pow_succ', Module.End.mul_apply]
        rw [show j - n - n * i = j - n * (i + 1) by rw [Nat.mul_succ]; omega]
      · rw [if_neg hi, if_neg (by rw [Nat.mul_succ]; omega), map_zero]
    · rw [if_neg hn, if_neg (by rw [Nat.mul_succ]; omega)]

/-- The iterates of `shiftMap` have no terms of low degree. -/
theorem coeff_shiftMap_pow_eq_zero {n : ℕ} (hn : 1 ≤ n) (N : S →ₗ[k] S) {i j : ℕ} (h : j < i)
    (f : PowerSeries S) : coeff j ((shiftMap n N ^ i) f) = 0 := by
  rw [coeff_shiftMap_pow, if_neg]
  have : i ≤ n * i := Nat.le_mul_of_pos_left i hn
  omega

/-- The Leibniz rule passes to `shiftMap`. -/
theorem shiftMap_mul (n : ℕ) {N N₁ N₂ : S →ₗ[k] S}
    (h : ∀ x y, N (x * y) = N₁ x * y + x * N₂ y) (f g : PowerSeries S) :
    shiftMap n N (f * g) = shiftMap n N₁ f * g + f * shiftMap n N₂ g := by
  simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc f, (commute_X_pow f n).eq, mul_assoc, mul_assoc, ← mul_add]
  congr 1
  ext j
  simp only [coeff_mk, map_add, coeff_mul, map_sum, h, Finset.sum_add_distrib]

/-- The iterated Leibniz rule. -/
theorem shiftMap_pow_mul (n : ℕ) {N N₁ N₂ : S →ₗ[k] S}
    (h : ∀ x y, N (x * y) = N₁ x * y + x * N₂ y) (f g : PowerSeries S) (i : ℕ) :
    (shiftMap n N ^ i) (f * g) = ∑ p ∈ Finset.antidiagonal i,
      i.choose p.1 • ((shiftMap n N₁ ^ p.1) f * (shiftMap n N₂ ^ p.2) g) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun a b => (shiftMap n N₁ ^ a) f * (shiftMap n N₂ ^ b) g) i, pow_succ',
      Module.End.mul_apply, ih, map_sum]
    simp only [map_nsmul, shiftMap_mul n h, smul_add, Finset.sum_add_distrib]
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun p hp => ?_)
    · rw [pow_succ', Module.End.mul_apply]
    · rw [pow_succ', Module.End.mul_apply, Nat.choose_symm_of_eq_add
        (Finset.mem_antidiagonal.1 hp).symm]

variable [Algebra ℚ k]

/-- The flow `exp (T ^ n N)` on power series. -/
noncomputable def flow (n : ℕ) (N : S →ₗ[k] S) (f : PowerSeries S) : PowerSeries S :=
  PowerSeries.mk fun j => ∑ i ∈ Finset.range (j + 1),
    algebraMap ℚ k (i.factorial : ℚ)⁻¹ • coeff j ((shiftMap n N ^ i) f)

/-- The coefficient of degree `j` of a flow is computed by any partial sum beyond `j`. -/
theorem coeff_flow {n : ℕ} (hn : 1 ≤ n) (N : S →ₗ[k] S) (f : PowerSeries S) {j m : ℕ}
    (hm : j < m) : coeff j (flow n N f) = coeff j (∑ i ∈ Finset.range m,
      algebraMap ℚ k (i.factorial : ℚ)⁻¹ • (shiftMap n N ^ i) f) := by
  rw [flow, coeff_mk, map_sum]
  simp only [coeff_smul]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
  rw [coeff_shiftMap_pow_eq_zero hn N (by rw [Finset.mem_range] at hi; omega), smul_zero]

/-- The terms of degree less than `n` are fixed by the flow. -/
theorem coeff_flow_of_lt {n : ℕ} (N : S →ₗ[k] S) (f : PowerSeries S) {j : ℕ} (hj : j < n) :
    coeff j (flow n N f) = coeff j f := by
  rw [flow, coeff_mk, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [coeff_shiftMap_pow, if_neg, smul_zero]
    have : n ≤ n * i := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hi)
    omega
  · simp

/-- The term of degree `n` moves by the value at the constant term. -/
theorem coeff_flow_self {n : ℕ} (hn : 1 ≤ n) (N : S →ₗ[k] S) (f : PowerSeries S) :
    coeff n (flow n N f) = coeff n f + N (coeff 0 f) := by
  rw [flow, coeff_mk, Finset.sum_eq_add (0 : ℕ) 1]
  · rw [coeff_shiftMap_pow, coeff_shiftMap_pow]
    simp
  · omega
  · intro i _ hi
    rw [coeff_shiftMap_pow, if_neg, smul_zero]
    have : n * 2 ≤ n * i := Nat.mul_le_mul_left n (by omega)
    omega
  · simp
  · intro h
    rw [Finset.mem_range] at h
    omega

/-- A series killed coefficientwise is fixed by the flow. -/
theorem flow_eq_self (n : ℕ) {N : S →ₗ[k] S} {f : PowerSeries S}
    (h : ∀ j, N (coeff j f) = 0) : flow n N f = f := by
  ext j
  rw [flow, coeff_mk, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [coeff_shiftMap_pow, pow_succ, Module.End.mul_apply, h, map_zero, ite_self, smul_zero]
  · simp

/-- The flow of a twisted derivation with equal twists fixes `1`. -/
theorem flow_one (n : ℕ) {θ : S →ₗ[k] S} (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y) (w : S) :
    flow n (twist θ w w) (1 : PowerSeries S) = 1 := by
  refine flow_eq_self n fun j => ?_
  rw [coeff_one]
  split_ifs
  · rw [twist_one hθ, sub_self]
  · rw [map_zero]

/-- Flows commute with maps that intertwine the operators. -/
theorem map_flow (n : ℕ) {N : S →ₗ[k] S} {N' : S' →ₗ[k] S'} (h : S →ₐ[k] S')
    (hN : ∀ x, h (N x) = N' (h x)) (f : PowerSeries S) :
    PowerSeries.map h.toRingHom (flow n N f) = flow n N' (PowerSeries.map h.toRingHom f) := by
  have hpow : ∀ i x, h ((N ^ i) x) = (N' ^ i) (h x) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hN, ih]
  ext j
  rw [coeff_map, flow, flow, coeff_mk, coeff_mk]
  change h _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, coeff_shiftMap_pow, coeff_shiftMap_pow, coeff_map]
  split_ifs
  · rw [hpow]
    rfl
  · rw [map_zero]

/-- The flow is multiplicative along a chain of operators with the Leibniz rule. -/
theorem flow_mul {n : ℕ} (hn : 1 ≤ n) {N N₁ N₂ : S →ₗ[k] S}
    (h : ∀ x y, N (x * y) = N₁ x * y + x * N₂ y) (f g : PowerSeries S) :
    flow n N (f * g) = flow n N₁ f * flow n N₂ g := by
  ext j
  set q : ℕ → k := fun i => algebraMap ℚ k (i.factorial : ℚ)⁻¹
  have hq : ∀ i (p : ℕ × ℕ), p ∈ Finset.antidiagonal i →
      q i * (i.choose p.1 : k) = q p.1 * q p.2 := by
    rintro i ⟨a, b⟩ hp
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    simp only [q, ← map_natCast (algebraMap ℚ k), ← map_mul]
    congr 1
    have e : ((a + b).choose a : ℚ) * a.factorial * b.factorial = (a + b).factorial := by
      have := Nat.add_choose_mul_factorial_mul_factorial b a
      rw [add_comm b a] at this
      exact_mod_cast (by linarith : (a + b).choose a * a.factorial * b.factorial =
        (a + b).factorial)
    field_simp
    linear_combination e
  -- the double sum without its terms of degree beyond `j`
  have hzero : ∀ a b, j < a + b →
      coeff j ((shiftMap n N₁ ^ a) f * (shiftMap n N₂ ^ b) g) = 0 := by
    intro a b hab
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases lt_or_ge p.1 a with h1 | h1
    · rw [coeff_shiftMap_pow_eq_zero hn N₁ h1, zero_mul]
    · rw [coeff_shiftMap_pow_eq_zero hn N₂ (by omega), mul_zero]
  have hR : coeff j (flow n N₁ f * flow n N₂ g) = ∑ a ∈ Finset.range (j + 1),
      ∑ b ∈ Finset.range (j + 1),
        (q a * q b) • coeff j ((shiftMap n N₁ ^ a) f * (shiftMap n N₂ ^ b) g) := by
    have e : coeff j (flow n N₁ f * flow n N₂ g) = coeff j
        ((∑ a ∈ Finset.range (j + 1), q a • (shiftMap n N₁ ^ a) f) *
          ∑ b ∈ Finset.range (j + 1), q b • (shiftMap n N₂ ^ b) g) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_flow hn N₁ f (m := j + 1) (by omega), coeff_flow hn N₂ g (m := j + 1) (by omega)]
    rw [e, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm, coeff_smul]
  rw [hR, flow, coeff_mk, ← Finset.sum_product']
  rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 + p.2 < j + 1) (fun p _ hp => by
    by_contra hlt
    exact hp (by rw [hzero p.1 p.2 (by omega), smul_zero]))]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (j + 1)) (g := fun p : ℕ × ℕ => p.1 + p.2)
    (fun p hp => Finset.mem_range.2 (Finset.mem_filter.1 hp).2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [shiftMap_pow_mul n h, map_sum, Finset.smul_sum]
  refine Finset.sum_congr ?_ fun p hp => ?_
  · ext p
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
    omega
  · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul k, smul_smul]
    have hp' : p ∈ Finset.antidiagonal i := by
      rw [Finset.mem_antidiagonal]
      exact (Finset.mem_filter.1 hp).2
    exact congrArg (· • _) (hq i p hp')

/-- The flow of a twisted derivation of a product. -/
theorem flow_twist_mul {n : ℕ} (hn : 1 ≤ n) {θ : S →ₗ[k] S}
    (hθ : ∀ x y, θ (x * y) = θ x * y + x * θ y) (t u v : S) (f g : PowerSeries S) :
    flow n (twist θ t v) (f * g) = flow n (twist θ u v) f * flow n (twist θ t u) g :=
  flow_mul hn (twist_mul hθ t u v) f g

end Associator
