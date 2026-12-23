/-
Orthogonal families in Lusztig's algebra `f`, the integral form and the global basis.
-/
import Canon.Lemmas.Crystal.Global.Integrality
import Canon.Lemmas.Crystal.Global.NormOne
import Canon.Lemmas.Crystal.Global.StringIntegral
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# Orthogonal families, the integral form and the global basis

Let `f = QuantumGroup.LusztigAlgebraB C`, with Lusztig's form `( , )`, integral form `A_f` over
`ℤ[q, q⁻¹]` and lower global basis.  This file relates them to a set `P` of elements of `f`
that is orthonormal at `q = 0`, such as the ordered monomials in the root vectors of a reduced
word in finite type.

## Main results

* `Crystal.exists_sub_or_add_mem_span_X_smul`: a combination `x` with coefficients in
  `ℤ[q, q⁻¹]` of a family orthonormal at `q = 0`, of square length `1` at `q = 0`, is congruent
  to a member of the family, or to its opposite, modulo the `q ℤ[q]`-span of the family.
* `QuantumGroup.LusztigAlgebraB.form_div_form_dividedPower_mul_map_mem`: the inductive step for
  the coefficients `(x, p) / (p, p)`, `x ∈ A_f`, along a map `τ` that sends the kernel of `r_i`
  isometrically into the kernel of `e'_i`: integrality passes from `p'` to `θ_i^(c) τ(p')`.
* `QuantumGroup.LusztigAlgebraB.mem_span_int_of_form_div_mem`: if `P` is orthogonal, spans `f`
  over `ℚ(q)` and all `(x, p) / (p, p)`, `x ∈ A_f`, lie in `ℤ[q, q⁻¹]`, then `A_f` lies in the
  `ℤ[q, q⁻¹]`-span of `P`.
* `QuantumGroup.LusztigAlgebraB.exists_sub_mem_span_X_smul_of_smul_vector`: if moreover `P` is
  orthonormal at `q = 0` and the vectors `p • v_λ`, `p ∈ P`, have classes in `B(λ) ∪ {0}` for
  all `λ`, every member of the lower global basis is congruent to a member of `P` modulo the
  `q ℤ[q]`-span of `P`.
-/

namespace QuantumGroup

open Crystal (regularAtZero evalZero)

/-- The product of an element of `ℤ[q, q⁻¹]` and a suitable power of `q` lies in `ℤ[q]`. -/
theorem exists_pow_mul_mem_adjoin_X {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    ∃ N : ℕ, (RatFunc.X : RatFunc ℚ) ^ N * a ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)} := by
  have hX : (RatFunc.X : RatFunc ℚ) ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)} :=
    Algebra.subset_adjoin rfl
  unfold laurentSubalgebra at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hX⟩
    · refine ⟨1, ?_⟩
      rw [pow_one, Units.val_inv_eq_inv_val]
      change (RatFunc.X : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ)⁻¹ ∈ _
      rw [mul_inv_cancel₀ RatFunc.X_ne_zero]
      exact one_mem _
  | algebraMap z => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ z⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have h : (RatFunc.X : RatFunc ℚ) ^ (N + M) * (x + y) =
        RatFunc.X ^ M * (RatFunc.X ^ N * x) + RatFunc.X ^ N * (RatFunc.X ^ M * y) := by ring
    rw [h]
    exact add_mem (mul_mem (pow_mem hX M) hN) (mul_mem (pow_mem hX N) hM)
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have h : (RatFunc.X : RatFunc ℚ) ^ (N + M) * (x * y) =
        (RatFunc.X ^ N * x) * (RatFunc.X ^ M * y) := by ring
    rw [h]
    exact mul_mem hN hM

/-- An element of `ℤ[q]` is an integer plus `q` times an element of `ℤ[q]`. -/
theorem exists_eq_intCast_add_X_mul {a : RatFunc ℚ}
    (ha : a ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)}) :
    ∃ (z : ℤ) (c : RatFunc ℚ), c ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)} ∧
      a = (z : RatFunc ℚ) + RatFunc.X * c := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, 1, one_mem _, by rw [Int.cast_zero, zero_add, mul_one]⟩
  | algebraMap z =>
    exact ⟨z, 0, zero_mem _, by rw [mul_zero, add_zero, eq_intCast]⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, c, hc, rfl⟩ := hx
    obtain ⟨z', c', hc', rfl⟩ := hy
    exact ⟨z + z', c + c', add_mem hc hc', by push_cast; ring⟩
  | mul x y _ hy' hx hy =>
    obtain ⟨z, c, hc, rfl⟩ := hx
    obtain ⟨z', c', hc', rfl⟩ := hy
    refine ⟨z * z', (z : RatFunc ℚ) * c' + c * ((z' : RatFunc ℚ) + RatFunc.X * c'),
      add_mem (mul_mem (intCast_mem _ z) hc') (mul_mem hc hy'), by push_cast; ring⟩

/-- The elements of `ℤ[q]` are regular at `q = 0`. -/
theorem mem_regularAtZero_of_mem_adjoin_X {a : RatFunc ℚ}
    (ha : a ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)}) : a ∈ regularAtZero := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Crystal.X_mem_regularAtZero
  | algebraMap z =>
    rw [eq_intCast]
    exact intCast_mem _ z
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The value at `q = 0` of an integer. -/
theorem evalZero_intCast (z : ℤ) : evalZero ((z : ℤ) : RatFunc ℚ) = z := by
  have h := Crystal.evalZero_algebraMap (z : ℚ)
  rwa [eq_ratCast, Rat.cast_intCast] at h

/-- The value at `q = 0` of `z + q c`, `z` an integer and `c` in `ℤ[q]`. -/
theorem evalZero_intCast_add_X_mul (z : ℤ) {c : RatFunc ℚ}
    (hc : c ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)}) :
    evalZero ((z : RatFunc ℚ) + RatFunc.X * c) = z := by
  have hc' := mem_regularAtZero_of_mem_adjoin_X hc
  rw [Crystal.evalZero_add (intCast_mem _ z) (mul_mem Crystal.X_mem_regularAtZero hc'),
    Crystal.evalZero_X_mul hc', add_zero, evalZero_intCast]

end QuantumGroup

namespace Crystal

open QuantumGroup

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- **Square length one.**  Let `G` be a family whose Gram matrix for the form `B` is regular at
`q = 0` with value the identity, and `x` a combination of the `G j` with coefficients in
`ℤ[q, q⁻¹]` whose square length is regular at `q = 0` with value `1`.  Then, for one `j`,
`x - G j` or `x + G j` lies in the `ℤ[q]`-span of the vectors `q G j'`. -/
theorem exists_sub_or_add_mem_span_X_smul (B : V →ₗ[RatFunc ℚ] V →ₗ[RatFunc ℚ] RatFunc ℚ)
    {J : Type*} (G : J → V) (hG0 : ∀ j j', B (G j) (G j') ∈ regularAtZero)
    (hG1 : ∀ j j', evalZero (B (G j) (G j')) = open Classical in if j = j' then 1 else 0)
    {x : V} (hx : x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range G))
    (hx0 : B x x ∈ regularAtZero) (hx1 : evalZero (B x x) = 1) :
    ∃ j, x - G j ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
          (Set.range fun j => (RatFunc.X : RatFunc ℚ) • G j) ∨
        x + G j ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
          (Set.range fun j => (RatFunc.X : RatFunc ℚ) • G j) := by
  classical
  have hXadj : (RatFunc.X : RatFunc ℚ) ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)} :=
    Algebra.subset_adjoin rfl
  -- a finite combination
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  set s := c.support with hs
  set a : J → RatFunc ℚ := fun j => ((c j : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) with ha
  have hsum : (c.sum fun j r => r • G j) = ∑ j ∈ s, a j • G j := rfl
  rw [hsum] at hx0 hx1 ⊢
  -- the least power of `q` that clears the denominators
  have hex : ∃ N : ℕ, ∀ j ∈ s,
      (RatFunc.X : RatFunc ℚ) ^ N * a j ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)} := by
    choose n hn using fun j => exists_pow_mul_mem_adjoin_X (c j).2
    refine ⟨s.sup n, fun j hj => ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hj)
    rw [hk, pow_add, mul_comm (RatFunc.X ^ n j), mul_assoc]
    exact mul_mem (pow_mem hXadj k) (hn j)
  have key : ∀ (b : J → RatFunc ℚ),
      (∀ j ∈ s, b j ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)}) →
      B (∑ j ∈ s, b j • G j) (∑ j ∈ s, b j • G j) ∈ regularAtZero ∧
        evalZero (B (∑ j ∈ s, b j • G j) (∑ j ∈ s, b j • G j)) =
          ∑ j ∈ s, evalZero (b j) ^ 2 := fun b hb =>
    evalZero_bilin_sum_smul_self B G hG0 (fun j j' => by rw [hG1]) s b
      fun j hj => mem_regularAtZero_of_mem_adjoin_X (hb j hj)
  have hN0 : Nat.find hex = 0 := by
    by_contra hne
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hP := Nat.find_spec hex
    rw [hM] at hP
    refine Nat.find_min hex (m := M) (by omega) fun j hj => ?_
    have h1 := (key (fun j => (RatFunc.X : RatFunc ℚ) ^ (M + 1) * a j) hP).2
    have h2 : ∑ j ∈ s, ((RatFunc.X : RatFunc ℚ) ^ (M + 1) * a j) • G j =
        (RatFunc.X : RatFunc ℚ) ^ (M + 1) • ∑ j ∈ s, a j • G j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
    have h3 : (RatFunc.X : RatFunc ℚ) ^ (M + 1) * ((RatFunc.X : RatFunc ℚ) ^ (M + 1) *
        B (∑ j ∈ s, a j • G j) (∑ j ∈ s, a j • G j)) = RatFunc.X *
          (RatFunc.X ^ M * (RatFunc.X ^ (M + 1) *
            B (∑ j ∈ s, a j • G j) (∑ j ∈ s, a j • G j))) := by ring
    rw [h2] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [h3, evalZero_X_mul (mul_mem (pow_mem X_mem_regularAtZero M)
      (mul_mem (pow_mem X_mem_regularAtZero (M + 1)) hx0))] at h1
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h1.symm j hj
    obtain ⟨z, d, hd, hzd⟩ := exists_eq_intCast_add_X_mul (hP j hj)
    have h5 : (z : ℚ) = 0 := by
      rw [← evalZero_intCast_add_X_mul z hd, ← hzd]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h4
    have h6 : (RatFunc.X : RatFunc ℚ) ^ M * a j = d := by
      have h7 : (z : RatFunc ℚ) = 0 := by
        rw [Int.cast_eq_zero]
        exact_mod_cast h5
      rw [h7, zero_add, pow_succ', mul_assoc] at hzd
      exact mul_left_cancel₀ RatFunc.X_ne_zero hzd
    rw [h6]
    exact hd
  have hP := Nat.find_spec hex
  rw [hN0] at hP
  simp only [pow_zero, one_mul] at hP
  -- the constant terms
  choose z d hd hzd using fun j : s => exists_eq_intCast_add_X_mul (hP j.1 j.2)
  have hev : ∀ j : s, evalZero (a j) = z j := fun j => by
    rw [hzd j, evalZero_intCast_add_X_mul (z j) (hd j)]
  have h1 := (key a hP).2
  rw [hx1, ← Finset.sum_coe_sort] at h1
  have h2 : ∑ j : s, (z j) ^ 2 = 1 := by
    have h3 : ((∑ j : s, (z j) ^ 2 : ℤ) : ℚ) = 1 := by
      rw [h1]
      push_cast
      exact Finset.sum_congr rfl fun j _ => by rw [hev j]
    exact_mod_cast h3
  have h3 : ∃ j₀ : s, z j₀ ≠ 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    rw [Finset.sum_eq_zero fun j _ => by rw [not_not.mp (hcon j)]; rfl] at h2
    exact zero_ne_one h2
  obtain ⟨j₀, hj₀⟩ := h3
  have h4 : ∀ j : s, j ≠ j₀ → z j = 0 := by
    intro j hj
    by_contra hzj
    have h5 : (z j₀) ^ 2 + (z j) ^ 2 ≤ ∑ k : s, (z k) ^ 2 := by
      have h6 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : s => (z k) ^ 2)
        (Finset.subset_univ {j₀, j}) fun k _ _ => sq_nonneg _
      rwa [Finset.sum_pair (Ne.symm hj)] at h6
    have h7 : 0 < (z j₀) ^ 2 := by positivity
    have h8 : 0 < (z j) ^ 2 := by positivity
    linarith
  have h5 : (z j₀) ^ 2 = 1 := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [h4 j hj]; rfl)
      (fun h => absurd (Finset.mem_univ _) h)] at h2
    exact h2
  -- the combination
  have hcomb : ∀ ε : RatFunc ℚ, (z j₀ : RatFunc ℚ) = ε →
      ∑ j ∈ s, a j • G j - ε • G j₀ ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
        (Set.range fun j => (RatFunc.X : RatFunc ℚ) • G j) := by
    intro ε hε
    have h6 : ∑ j ∈ s, a j • G j - ε • G j₀ =
        ∑ j : s, (⟨d j, hd j⟩ : Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)}) •
          ((RatFunc.X : RatFunc ℚ) • G j) := by
      rw [← Finset.sum_coe_sort s, sub_eq_iff_eq_add,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
        ← Finset.sum_erase_add (f := fun j : s => (⟨d j, hd j⟩ :
          Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)}) • ((RatFunc.X : RatFunc ℚ) • G j)) _
          (Finset.mem_univ j₀), add_assoc]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hz := h4 j (Finset.ne_of_mem_erase hj)
        change a j • G j = d j • ((RatFunc.X : RatFunc ℚ) • G j)
        rw [hzd j, hz, Int.cast_zero, zero_add, smul_smul, mul_comm]
      · change a j₀ • G j₀ = d j₀ • ((RatFunc.X : RatFunc ℚ) • G j₀) + ε • G j₀
        rw [hzd j₀, hε, add_smul, smul_smul, mul_comm, add_comm]
    rw [h6]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨j₀, ?_⟩
  rcases sq_eq_one_iff.mp h5 with h | h
  · left
    have := hcomb 1 (by rw [h, Int.cast_one])
    rwa [one_smul] at this
  · right
    have := hcomb (-1) (by rw [h, Int.cast_neg, Int.cast_one])
    rwa [neg_smul, one_smul, sub_neg_eq_add] at this

/-- Two members of a set of vectors that are linearly independent over `ℚ` do not add up to
zero. -/
theorem add_ne_zero_of_linearIndependent {M : Type*} [AddCommGroup M] [Module ℚ M] {B : Set M}
    (hB : LinearIndependent ℚ (fun b : B => (b : M))) {x y : M} (hx : x ∈ B) (hy : y ∈ B) :
    x + y ≠ 0 := by
  classical
  intro h0
  rw [linearIndependent_iff'] at hB
  by_cases hxy : x = y
  · subst hxy
    have h1 := hB {⟨x, hx⟩} (fun _ => (2 : ℚ)) (by
      rw [Finset.sum_singleton, two_smul]
      exact h0) ⟨x, hx⟩ (Finset.mem_singleton_self _)
    exact two_ne_zero h1
  · have h1 := hB {⟨x, hx⟩, ⟨y, hy⟩} (fun _ => (1 : ℚ)) (by
      rw [Finset.sum_pair fun hc => hxy (congrArg Subtype.val hc), one_smul, one_smul]
      exact h0) ⟨x, hx⟩ (Finset.mem_insert_self _ _)
    exact one_ne_zero h1

end Crystal

namespace QuantumGroup

namespace LusztigAlgebraB

open scoped Pointwise

open Crystal (regularAtZero evalZero)

section Dual

variable {I : Type*} (C : CartanDatum I)

/-- The square length of the divided power `θ_i^(c)` is not zero. -/
theorem form_dividedPower_theta_ne_zero (i : I) (c : ℕ) :
    form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c) ≠ 0 := by
  intro h0
  have h1 := evalZero_form_kashiwaraF_pow_one C i c
  rw [kashiwaraF_pow_one, h0, Crystal.evalZero_zero] at h1
  exact zero_ne_one h1

section Step

variable (i : I) (τ : LusztigAlgebraB C → LusztigAlgebraB C)
  (hτder : ∀ x, derRight C i x = 0 → der C i (τ x) = 0)
  (hτform : ∀ x y, derRight C i x = 0 → derRight C i y = 0 → form C (τ x) (τ y) = form C x y)

include hτder hτform in
/-- Let `τ` map the kernel of `r_i` isometrically into the kernel of `e'_i`.  Then, for `p`, `p'`
killed by `r_i`, `(θ_i^(c) τ(p), θ_i^(c') τ(p')) = δ_cc' (θ_i^(c), θ_i^(c)) (p, p')`. -/
theorem form_dividedPower_mul_map {p p' : LusztigAlgebraB C} (hp : derRight C i p = 0)
    (hp' : derRight C i p' = 0) (c c' : ℕ) :
    form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c * τ p)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c' * τ p') =
      if c = c' then
        form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) c)
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (theta C i) c) * form C p p'
      else 0 := by
  rw [form_dividedPower_mul_dividedPower_mul C i c c' (hτder p hp) (hτder p' hp'),
    hτform p p' hp hp']

include hτder hτform in
/-- **The inductive step of the dual lattice.**  Let `τ` map the kernel of `r_i` isometrically
into the kernel of `e'_i`, in such a way that every element of `A_f` killed by `e'_i` is the
image of an element of `A_f` killed by `r_i`.  If `p'` is killed by `r_i` and
`(x, p') / (p', p') ∈ ℤ[q, q⁻¹]` for all `x ∈ A_f`, then
`(x, θ_i^(c) τ(p')) / (θ_i^(c) τ(p'), θ_i^(c) τ(p')) ∈ ℤ[q, q⁻¹]` for all `x ∈ A_f`. -/
theorem form_div_form_dividedPower_mul_map_mem
    (hτsurj : ∀ y ∈ integralForm C, der C i y = 0 →
      ∃ y' ∈ integralForm C, derRight C i y' = 0 ∧ τ y' = y)
    {p' : LusztigAlgebraB C} (hp' : derRight C i p' = 0)
    (hint : ∀ x ∈ integralForm C, form C x p' / form C p' p' ∈ laurentSubalgebra ℤ ℚ)
    (c : ℕ) {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) :
    form C x (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c * τ p') /
      form C (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) c * τ p')
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) c * τ p') ∈ laurentSubalgebra ℤ ℚ := by
  classical
  obtain ⟨M, u, hu, huA, rfl⟩ := exists_eq_sum_dividedPower_mul C (laurentSubalgebra ℤ ℚ)
    (X_mem_laurentSubalgebra ℤ) (inv_X_mem_laurentSubalgebra ℤ) i hx
  have hden := form_dividedPower_mul_map C i τ hτder hτform hp' hp' c c
  rw [if_pos rfl] at hden
  rw [hden, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun a _ =>
    form_dividedPower_mul_dividedPower_mul C i a c (hu a) (hτder p' hp'), Finset.sum_ite_eq']
  split_ifs with hc
  · obtain ⟨y', hy'A, hy', hy'u⟩ := hτsurj (u c) (huA c) (hu c)
    rw [mul_div_mul_left _ _ (form_dividedPower_theta_ne_zero C i c), ← hy'u,
      hτform y' p' hy' hp']
    exact hint y' hy'A
  · rw [zero_div]
    exact zero_mem _

end Step

/-- **The integral form inside the span of an orthogonal family.**  Let `P` be a set of pairwise
orthogonal elements of `f`, of nonzero square length, that spans `f` over `ℚ(q)`.  If
`(x, p) / (p, p) ∈ ℤ[q, q⁻¹]` for all `x ∈ A_f` and `p ∈ P`, then `A_f` lies in the
`ℤ[q, q⁻¹]`-span of `P`. -/
theorem mem_span_int_of_form_div_mem {P : Set (LusztigAlgebraB C)}
    (horth : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → form C p p' = 0)
    (hnorm : ∀ p ∈ P, form C p p ≠ 0)
    (hspan : Submodule.span (RatFunc ℚ) P = ⊤)
    (hint : ∀ x ∈ integralForm C, ∀ p ∈ P, form C x p / form C p p ∈ laurentSubalgebra ℤ ℚ)
    {x : LusztigAlgebraB C} (hx : x ∈ integralForm C) :
    x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) P := by
  classical
  have hxP : x ∈ Submodule.span (RatFunc ℚ) P := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨l, hl⟩ := (Finsupp.mem_span_iff_linearCombination _ _ _).mp hxP
  have hsum : ∑ p ∈ l.support, l p • (p : LusztigAlgebraB C) = x := by
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
  have hcoeff : ∀ p₀ ∈ l.support, l p₀ = form C x p₀ / form C (p₀ : LusztigAlgebraB C) p₀ := by
    intro p₀ hp₀
    rw [eq_div_iff (hnorm p₀ p₀.2), ← hsum, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_single p₀]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    · intro p _ hpp
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
        horth p p.2 p₀ p₀.2 fun hc => hpp (Subtype.ext hc), mul_zero]
    · exact fun hc => absurd hp₀ hc
  rw [← hsum]
  refine sum_mem fun p hp => ?_
  exact Submodule.smul_mem _ (⟨l p, by rw [hcoeff p hp]; exact hint x hx p p.2⟩ :
    laurentSubalgebra ℤ ℚ) (Submodule.subset_span p.2)

end Dual

section Congruence

variable {I : Type*} {C : CartanDatum I}

/-- The `ℤ[q]`-span of `q P`, for a set `P` of elements of `L(∞)`, lies in `q L(∞)`. -/
theorem span_X_smul_le_X_smul_crystalLattice {P : Set (LusztigAlgebraB C)}
    (hP : ∀ p ∈ P, p ∈ crystalLattice C) {x : LusztigAlgebraB C}
    (hx : x ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
      ((fun y => (RatFunc.X : RatFunc ℚ) • y) '' P)) :
    x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, rfl⟩ := hy
    exact Submodule.smul_mem_pointwise_smul _ _ _ (hP p hp)
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy =>
    exact Submodule.smul_mem _ (⟨a, mem_regularAtZero_of_mem_adjoin_X a.2⟩ : regularAtZero) hy

/-- Let `P` be a set of elements of `f` whose Gram matrix for Lusztig's form is regular at
`q = 0` with value the identity and whose `ℤ[q, q⁻¹]`-span contains the integral form `A_f`.
Then every member `b` of the lower global basis is congruent to `p` or to `-p`, for one `p ∈ P`,
modulo the `q ℤ[q]`-span of `P`; the second case is excluded when no `b + p` lies in
`q L(∞)`. -/
theorem exists_sub_mem_span_X_smul_of_add_notMem (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {P : Set (LusztigAlgebraB C)}
    (hP0 : ∀ p ∈ P, ∀ p' ∈ P, form C p p' ∈ regularAtZero)
    (hP1 : ∀ p ∈ P, ∀ p' ∈ P, evalZero (form C p p') = open Classical in if p = p' then 1 else 0)
    (hspan : ∀ x ∈ integralForm C, x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) P)
    {b : LusztigAlgebraB C} (hb : b ∈ globalBasis C)
    (hsign : ∀ p ∈ P, b + p ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :
    ∃ p ∈ P, b - p ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
      ((fun y => (RatFunc.X : RatFunc ℚ) • y) '' P) := by
  classical
  have hbP : b ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun p : P => (p : LusztigAlgebraB C)) := by
    rw [Subtype.range_coe]
    exact hspan b (mem_integralForm_of_mem_globalBasis h hf hb)
  have hb1 := evalZero_form_of_mem_globalBasis h hf hb hb
  rw [if_pos rfl] at hb1
  obtain ⟨p, hp⟩ := Crystal.exists_sub_or_add_mem_span_X_smul (form C)
    (fun p : P => (p : LusztigAlgebraB C))
    (fun p p' => hP0 p p.2 p' p'.2)
    (fun p p' => by
      rw [hP1 p p.2 p' p'.2]
      by_cases hpp : p = p'
      · rw [if_pos hpp, if_pos (congrArg Subtype.val hpp)]
      · rw [if_neg hpp, if_neg fun hc => hpp (Subtype.ext hc)])
    hbP (h.form_mem_regularAtZero hb.2.1 hb.2.1) hb1
  have hrange : (Set.range fun j : P => (RatFunc.X : RatFunc ℚ) • (j : LusztigAlgebraB C)) =
      (fun y => (RatFunc.X : RatFunc ℚ) • y) '' P := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  rw [hrange] at hp
  have hPL : ∀ p' ∈ P, p' ∈ crystalLattice C := fun p' hp' =>
    (h.mem_crystalLattice_iff_form_mem p').mpr (hP0 p' hp' p' hp')
  exact ⟨p, p.2, hp.resolve_right fun hadd =>
    hsign p p.2 (span_X_smul_le_X_smul_crystalLattice hPL hadd)⟩

/-- **The congruence, with the classes taken in the modules `V(λ)`.**  Let `P` be a set of
elements of `f` whose Gram matrix for Lusztig's form is regular at `q = 0` with value the
identity, whose `ℤ[q, q⁻¹]`-span contains the integral form `A_f`, and such that every vector
`p • v_λ`, `p ∈ P`, has its class modulo `q L(λ)` in `B(λ) ∪ {0}`.  Then every member `b` of the
lower global basis is congruent to one `p ∈ P` modulo the `q ℤ[q]`-span of `P`. -/
theorem exists_sub_mem_span_X_smul_of_smul_vector (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {P : Set (LusztigAlgebraB C)}
    (hP0 : ∀ p ∈ P, ∀ p' ∈ P, form C p p' ∈ regularAtZero)
    (hP1 : ∀ p ∈ P, ∀ p' ∈ P, evalZero (form C p p') = open Classical in if p = p' then 1 else 0)
    (hspan : ∀ x ∈ integralForm C, x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) P)
    (hsign : ∀ p ∈ P, ∀ n : I → ℕ,
      (Submodule.Quotient.mk (p • IntegrableModule.RootForm.vector C n) : IntegrableModule.RootForm C n ⧸
          (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) ∈
            IntegrableModule.RootForm.crystalImage C n ∨
        (Submodule.Quotient.mk (p • IntegrableModule.RootForm.vector C n) : IntegrableModule.RootForm C n ⧸
          (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) = 0)
    {b : LusztigAlgebraB C} (hb : b ∈ globalBasis C) :
    ∃ p ∈ P, b - p ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
      ((fun y => (RatFunc.X : RatFunc ℚ) • y) '' P) := by
  refine exists_sub_mem_span_X_smul_of_add_notMem h hf hP0 hP1 hspan hb fun p hp h1 => ?_
  obtain ⟨hb0, -⟩ := (mk_mem_crystalImage_iff C).mp (mk_mem_crystalImage_of_mem_globalBasis hb)
  obtain ⟨ξ, hbξ⟩ := exists_mem_weightSpace_of_mem_globalBasis h hf hb
  -- a highest weight on which `b` survives
  have hbv : b • IntegrableModule.RootForm.vector C (fun j => ξ j) ∉
      (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C (fun j => ξ j) := fun hc =>
    hb0 (h.mem_X_smul_crystalLattice_of_smul_vector_mem hbξ (fun _ => le_rfl) hc)
  have h2 := h.smul_vector_mem_X_smul h1 (fun j => ξ j)
  rw [add_smul] at h2
  rcases hsign p hp (fun j => ξ j) with h3 | h3
  · have h4 := (h.mk_smul_vector_mem_or (fun j => ξ j)
      (mk_mem_crystalImage_of_mem_globalBasis hb)).resolve_right fun hc =>
      hbv ((Submodule.Quotient.mk_eq_zero _).mp hc)
    refine Crystal.add_ne_zero_of_linearIndependent (h.basis (fun j => ξ j)).basis_indep h4 h3 ?_
    rw [← Submodule.Quotient.mk_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h2
  · have h4 := sub_mem h2 ((Submodule.Quotient.mk_eq_zero _).mp h3)
    rw [add_sub_cancel_right] at h4
    exact hbv h4

end Congruence

end LusztigAlgebraB

end QuantumGroup
