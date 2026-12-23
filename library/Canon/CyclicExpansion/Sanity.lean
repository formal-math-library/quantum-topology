/-
Tests for cyclic expansions.
-/
import Canon.CyclicExpansion
import Canon.Lemmas.CyclicExpansion.SumNorm
import Canon.Lemmas.CyclicExpansion.NonUnit
import Canon.Lemmas.CyclicExpansion.Bump
import Canon.Lemmas.CyclicExpansion.Piecewise
import Canon.Lemmas.CyclicExpansion.Reindex
import Canon.WRT.LinkTrace.Sanity

/-!
# Tests for `classC`, `coeffNorm`, `HasCyclicExpansion` and `polynomial`

* `classC`: the hat map is a member; the class is closed under sums, scalar multiples and
  products; a constant, the indicator of an interval and a rational bump are not members (one
  test for each of the three clauses); a polynomial map is a member only if it is zero.
* `coeffNorm`: every element has a representation, so the infimum is over a non-empty set; it
  is a norm on `ℝ[A]/(φ_{2p}(A))` for `p ≠ 0` (non-negative, definite, homogeneous, subadditive);
  it bounds the evaluations at the roots of unity; multiplication by `A` is an isometry; `1` and
  the powers of `A` have norm `1`; values at `p = 1` and `p = 2`.
* `cyclicSum`, the sums over `ℤ` of a cyclic expansion: values at `p = 2`; the sum of a narrow
  hat map is not `O(1/p)`, though the sums always have coefficients that are all `O(1/p)`.
* `HasCyclicExpansionWith`, the expansions with a given polynomial: the sequences `1`, `A`,
  `-A ^ 2 - A ^ (-2)` and `1/p` have the expected polynomials; the sequence `hatSeq` has an
  expansion with polynomial `0` whose sums over `ℤ` cannot be dropped; the sequence `p` has no
  expansion; the polynomial is unique, and an expansion by maps with jumps would have the same one;
  only large even `p` matter, and a bound for large `p`
  amounts to a bound for all `p`; the evaluations at the roots of unity tend to the values of
  the polynomial (Theorem 1.1 of Marché and Santharoubane), and exceed `1` somewhere when the
  polynomial is neither zero nor a unit (the analytic half of their Theorem 1.6).
* `HasCyclicExpansion`: the sequences `1`, `A`, `-A ^ 2 - A ^ (-2)`, `1/p` and `hatSeq` have a
  cyclic expansion, the sequence `p` has none; only large even `p` matter.
* `polynomial`: it is the polynomial of a cyclic expansion when there is one, and the only one
  (`hasCyclicExpansionWith_iff_polynomial_eq`); values `1`, `A`, `-A ^ 2 - A ^ (-2)`, `0` and `0`
  on the sequences above, and the value `0` on the sequence `p`, which has no cyclic expansion; it
  depends on the values at large even `p` only.
* Stability (Proposition 2.1 of Marché and Santharoubane): multiplication by a power of `A` is an
  isometry and moves the maps `f_α` of the sums over `ℤ` to other offsets `α`, up to `O(1/p)`; the
  sums with `β` are sums with any multiple of `β`, up to `O(1/p)`; hence cyclic expansions are
  stable under multiplication by `A` and `A⁻¹` and under sums, with the polynomials `T P`,
  `T⁻¹ P` and `P + Q`, and `polynomial` satisfies the Kauffman relation
  `polynomial (A x + A⁻¹ y) = T polynomial x + T⁻¹ polynomial y`; value `-T ^ 3` on a kink.
* Rates (Proposition 1.4 (1), (2) and Theorem 1.1 of Marché and Santharoubane): the sums over
  `ℤ` satisfy `(1 - A ^ (2β)) H_p(β, f) = O(1/p)`, so that their evaluations at a primitive
  `2p`-th root of unity `ζ` are bounded by `C / (p ‖1 - ζ ^ (2β)‖)`; the evaluations of a sequence
  with a cyclic expansion are within `C / (p ‖1 - ζ ^ m‖)` of the values of its polynomial.
* The offset `α`: the sequence `A hatSeq` has the cyclic expansion with `f_0 = 0` and `f_1` the
  narrow hat map; a value of the sum over `ℤ` at `p = 2` with `f_0 = 0`.
* Traces of banded links in `S¹ × S²`: the traces of the empty banded link have the polynomial
  `1`, those of an unknot in a ball the polynomial `-T ^ 2 - T ^ (-2)`, its Kauffman bracket.
-/

namespace CyclicExpansion

open Polynomial

section ClassC

/-- Example: the hat map `t ↦ max 0 (1 - |t|)`, with break points `-1, 0, 1`, is in `classC`. -/
theorem hat_mem_classC : (fun t : ℝ => max 0 (1 - |t|)) ∈ classC := by
  refine ⟨by fun_prop, ?_, {-1, 0, 1}, fun a b hS => ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => ?_
    rw [Set.mem_Icc, not_and_or] at ht
    refine max_eq_left ?_
    rcases ht with h | h
    · have := neg_le_abs t
      linarith
    · have := le_abs_self t
      linarith
  · have h1 := hS (-1) (by simp)
    have h2 := hS 0 (by simp)
    have h3 := hS 1 (by simp)
    simp only [Set.mem_Ioo, not_and_or, not_lt] at h1 h2 h3
    by_cases ha1 : a < -1
    · refine ⟨0, fun t ht => ?_⟩
      have hb : b ≤ -1 := by rcases h1 with h | h <;> linarith
      rw [eval_zero]
      refine max_eq_left ?_
      have := neg_le_abs t
      linarith [ht.2]
    · by_cases ha0 : a < 0
      · refine ⟨1 + X, fun t ht => ?_⟩
        have hb : b ≤ 0 := by rcases h2 with h | h <;> linarith
        have ht0 : t < 0 := by linarith [ht.2]
        have ht1 : -1 < t := by linarith [ht.1]
        rw [eval_add, eval_one, eval_X]
        show max 0 (1 - |t|) = 1 + t
        rw [abs_of_neg ht0]
        exact (max_eq_right (by linarith)).trans (by ring)
      · by_cases ha2 : a < 1
        · refine ⟨1 - X, fun t ht => ?_⟩
          have hb : b ≤ 1 := by rcases h3 with h | h <;> linarith
          have ht0 : 0 < t := by linarith [ht.1]
          have ht1 : t < 1 := by linarith [ht.2]
          rw [eval_sub, eval_one, eval_X]
          show max 0 (1 - |t|) = 1 - t
          rw [abs_of_pos ht0]
          exact max_eq_right (by linarith)
        · refine ⟨0, fun t ht => ?_⟩
          rw [eval_zero]
          refine max_eq_left ?_
          have := le_abs_self t
          linarith [ht.1]

/-- The zero map is in `classC`. -/
theorem zero_mem_classC : (0 : ℝ → ℝ) ∈ classC :=
  ⟨continuous_zero, HasCompactSupport.zero, ∅, fun _ _ _ => ⟨0, fun t _ => by simp⟩⟩

/-- `classC` is closed under addition. -/
theorem add_mem_classC {f g : ℝ → ℝ} (hf : f ∈ classC) (hg : g ∈ classC) : f + g ∈ classC := by
  classical
  obtain ⟨hf1, hf2, S, hS⟩ := hf
  obtain ⟨hg1, hg2, S', hS'⟩ := hg
  refine ⟨hf1.add hg1, hf2.add hg2, S ∪ S', fun a b hab => ?_⟩
  obtain ⟨q, hq⟩ := hS a b fun s hs => hab s (Finset.mem_union_left _ hs)
  obtain ⟨q', hq'⟩ := hS' a b fun s hs => hab s (Finset.mem_union_right _ hs)
  exact ⟨q + q', fun t ht => by rw [Pi.add_apply, hq t ht, hq' t ht, eval_add]⟩

/-- `classC` is closed under multiplication by real numbers: with the two tests above, it is a
vector space of maps. -/
theorem smul_mem_classC (c : ℝ) {f : ℝ → ℝ} (hf : f ∈ classC) : c • f ∈ classC := by
  obtain ⟨hf1, hf2, S, hS⟩ := hf
  refine ⟨hf1.const_smul c, hf2.smul_left, S, fun a b hab => ?_⟩
  obtain ⟨q, hq⟩ := hS a b hab
  exact ⟨C c * q, fun t ht => by rw [Pi.smul_apply, hq t ht, eval_mul, eval_C, smul_eq_mul]⟩

/-- `classC` is closed under multiplication. -/
theorem mul_mem_classC {f g : ℝ → ℝ} (hf : f ∈ classC) (hg : g ∈ classC) : f * g ∈ classC := by
  classical
  obtain ⟨hf1, hf2, S, hS⟩ := hf
  obtain ⟨hg1, hg2, S', hS'⟩ := hg
  refine ⟨hf1.mul hg1, hf2.mul_right, S ∪ S', fun a b hab => ?_⟩
  obtain ⟨q, hq⟩ := hS a b fun s hs => hab s (Finset.mem_union_left _ hs)
  obtain ⟨q', hq'⟩ := hS' a b fun s hs => hab s (Finset.mem_union_right _ hs)
  exact ⟨q * q', fun t ht => by rw [Pi.mul_apply, hq t ht, hq' t ht, eval_mul]⟩

/-- A member of `classC` is bounded and vanishes outside a bounded interval. -/
theorem exists_bound_of_mem_classC {f : ℝ → ℝ} (hf : f ∈ classC) :
    ∃ (B : ℝ) (R : ℕ), 0 ≤ B ∧ (∀ t, |f t| ≤ B) ∧ ∀ t, (R : ℝ) < |t| → f t = 0 :=
  exists_bound_of_hasCompactSupport hf.1 hf.2.1

/-- Non-example: a non-zero constant is continuous and polynomial but has no compact support. -/
theorem one_notMem_classC : (fun _ : ℝ => (1 : ℝ)) ∉ classC := by
  intro h
  obtain ⟨B, R, -, -, hR⟩ := exists_bound_of_mem_classC h
  have := hR (R + 1) (by rw [abs_of_nonneg (by positivity)]; linarith)
  norm_num at this

/-- A polynomial map is in `classC` only if it is zero. -/
theorem eval_mem_classC_iff (q : ℝ[X]) : (fun t : ℝ => q.eval t) ∈ classC ↔ q = 0 := by
  constructor
  · intro h
    obtain ⟨B, R, -, -, hR⟩ := exists_bound_of_mem_classC h
    refine Polynomial.eq_zero_of_infinite_isRoot q ?_
    refine Set.Infinite.mono (s := Set.Ioi (R : ℝ)) (fun t ht => ?_) (Set.Ioi_infinite _)
    exact hR t (lt_of_lt_of_le ht (le_abs_self t))
  · rintro rfl
    have h : (fun t : ℝ => (0 : ℝ[X]).eval t) = 0 := funext fun t => eval_zero
    rw [h]
    exact zero_mem_classC

/-- Non-example: the indicator of `[0, 1]` has compact support and is piecewise polynomial, but
is not continuous. -/
theorem indicator_notMem_classC : (Set.indicator (Set.Icc (0 : ℝ) 1) 1 : ℝ → ℝ) ∉ classC := by
  intro h
  have hc := h.1
  have h0 : Filter.Tendsto (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℝ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℝ) 0)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℝ) 0 = 1 := by simp
  have h2 : Filter.Tendsto (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℝ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.indicator_of_notMem]
    exact fun hmem => absurd hmem.1 (not_le.mpr ht)
  rw [h1] at h0
  exact zero_ne_one (tendsto_nhds_unique h2 h0)

/-- Non-example: `t ↦ max 0 (1 - |t|) / (1 + t ^ 2)` is continuous with compact support, but it is
a polynomial on no interval inside `(0, 1)`, so it is not piecewise polynomial. -/
theorem hat_div_notMem_classC : (fun t : ℝ => max 0 (1 - |t|) / (1 + t ^ 2)) ∉ classC := by
  rintro ⟨-, -, S, hS⟩
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 \ (S : Set ℝ)) :=
    isOpen_Ioo.sdiff S.finite_toSet.isClosed
  obtain ⟨t₀, ht₀⟩ : (Set.Ioo (0 : ℝ) 1 \ (S : Set ℝ)).Nonempty :=
    ((Set.Ioo_infinite zero_lt_one).sdiff S.finite_toSet).nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
  have hsub : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), t ∈ Set.Ioo (0 : ℝ) 1 \ (S : Set ℝ) := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨q, hq⟩ := hS (t₀ - ε) (t₀ + ε) fun s hs hmem => (hsub s hmem).2 hs
  have hpoly : (1 + X ^ 2) * q = 1 - X := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := Set.Ioo (t₀ - ε) (t₀ + ε)) (fun t ht => ?_)
      (Set.Ioo_infinite (by linarith))
    have h01 := (hsub t ht).1
    have h := hq t ht
    simp only [abs_of_pos h01.1, max_eq_right (sub_nonneg.mpr h01.2.le)] at h
    rw [Set.mem_ofPred_eq, eval_mul, eval_add, eval_one, eval_pow, eval_X, eval_sub, eval_one,
      eval_X, ← h]
    field_simp
  have h := congrArg (aeval Complex.I) hpoly
  simp only [map_mul, map_add, map_one, map_pow, aeval_X, Complex.I_sq, map_sub] at h
  have h2 := congrArg Complex.im h
  simp at h2

end ClassC

section CoeffNorm

/-- The infimum defining `coeffNorm` is over a non-empty set, for every `p`: each element of
`ℝ[A]/(φ_{2p}(A))` is `∑_{n ≤ p} c_n A ^ n` for some real `c_n` (for `p = 0` the ring is zero). -/
theorem exists_repr_root_pow (p : ℕ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    ∃ c : Fin (p + 1) → ℝ, ∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = y := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := subsingleton_adjoinRoot_cyclotomic_zero
    exact ⟨0, Subsingleton.elim _ _⟩
  · exact exists_repr p (by omega) y

/-- The norm of an element is non-negative. -/
theorem coeffNorm_nonneg (p : ℕ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) : 0 ≤ coeffNorm p y :=
  sInf_sum_abs_nonneg _ y

/-- A representation bounds the norm by the sum of the absolute values of its coefficients. -/
theorem coeffNorm_le_of_repr (p : ℕ) (c : Fin (p + 1) → ℝ) :
    coeffNorm p (∑ n, c n • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ)) ≤ ∑ n, |c n| :=
  sInf_sum_abs_le _ c rfl

/-- The norm of `0` is `0`. -/
theorem coeffNorm_zero (p : ℕ) : coeffNorm p 0 = 0 := by
  refine le_antisymm ?_ (coeffNorm_nonneg p 0)
  have h := coeffNorm_le_of_repr p (fun _ => 0)
  simpa using h

/-- For `p = 0` the ring is zero and every norm is `0`: the index `p = 0` imposes no condition
in the definition of a cyclic expansion. -/
theorem coeffNorm_index_zero (y : AdjoinRoot (cyclotomic (2 * 0) ℝ)) : coeffNorm 0 y = 0 := by
  have := subsingleton_adjoinRoot_cyclotomic_zero
  rw [Subsingleton.elim y 0, coeffNorm_zero]

/-- Triangle inequality for the norm. -/
theorem coeffNorm_add_le (p : ℕ) (hp : p ≠ 0) (y z : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (y + z) ≤ coeffNorm p y + coeffNorm p z :=
  sInf_sum_abs_add_le _ (exists_repr p hp y) (exists_repr p hp z)

/-- The norm is absolutely homogeneous. -/
theorem coeffNorm_smul (p : ℕ) (t : ℝ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (t • y) = |t| * coeffNorm p y :=
  sInf_sum_abs_smul _ t y

/-- The norm is even. -/
theorem coeffNorm_neg (p : ℕ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (-y) = coeffNorm p y := by
  have h := coeffNorm_smul p (-1) y
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- Triangle inequality for differences. -/
theorem coeffNorm_sub_le (p : ℕ) (hp : p ≠ 0) (y z : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (y - z) ≤ coeffNorm p y + coeffNorm p z := by
  rw [sub_eq_add_neg, ← coeffNorm_neg p z]
  exact coeffNorm_add_le p hp y (-z)

/-- A real linear functional which is bounded by `B` on the powers `1, A, …, A ^ p` is bounded by
`B` times the norm. -/
theorem abs_apply_le_coeffNorm (p : ℕ) (hp : p ≠ 0)
    (L : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₗ[ℝ] ℝ) {B : ℝ}
    (hB : ∀ n : Fin (p + 1), |L (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ))| ≤ B)
    (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) : |L y| ≤ B * coeffNorm p y :=
  norm_map_le_mul_sInf_sum_abs _ L hB (exists_repr p hp y)

/-- The norm is definite: only `0` has norm `0`.  With the tests above it is a norm on
`ℝ[A]/(φ_{2p}(A))` for `p ≠ 0`. -/
theorem coeffNorm_eq_zero_iff (p : ℕ) (hp : p ≠ 0) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p y = 0 ↔ y = 0 := by
  constructor
  · intro h
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro L
    have := abs_apply_le_coeffNorm p hp L
      (B := ∑ n : Fin (p + 1), |L (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ))|)
      (fun n => Finset.single_le_sum
        (f := fun n : Fin (p + 1) => |L (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ n)) y
    rw [h, mul_zero] at this
    exact abs_nonpos_iff.mp this
  · rintro rfl
    exact coeffNorm_zero p

/-- The norm bounds the evaluations at the roots of unity: every `ℝ`-algebra map
`φ : ℝ[A]/(φ_{2p}(A)) → ℂ`, which sends `A` to a primitive `2p`-th root of unity, satisfies
`‖φ y‖ ≤ ‖y‖_p`. -/
theorem norm_algHom_le_coeffNorm (p : ℕ) (hp : p ≠ 0)
    (φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    ‖φ y‖ ≤ coeffNorm p y :=
  norm_algHom_le_sInf_sum_abs p hp φ y

/-- The evaluations are those at the primitive `2p`-th roots of unity: each of these roots is
the image of `A` under an `ℝ`-algebra map, and no other number is. -/
theorem exists_algHom_root_eq_iff (p : ℕ) (hp : p ≠ 0) (ζ : ℂ) :
    (∃ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
      φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) = ζ) ↔ IsPrimitiveRoot ζ (2 * p) :=
  ⟨fun ⟨φ, hφ⟩ => hφ ▸ isPrimitiveRoot_algHom_root p hp φ, exists_algHom_root_eq p hp⟩

/-- Multiplication by `A` is an isometry. -/
theorem coeffNorm_root_mul (p : ℕ) (hp : p ≠ 0) (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (AdjoinRoot.root (cyclotomic (2 * p) ℝ) * y) = coeffNorm p y :=
  sInf_sum_abs_root_mul p hp y

/-- Value: for `p ≠ 0` the norm of `1` is `1`; the representation `1 = 1/2 - (1/2) A ^ p`, whose
largest coefficient is `1/2`, does not make it smaller. -/
theorem coeffNorm_one (p : ℕ) (hp : p ≠ 0) : coeffNorm p 1 = 1 := by
  refine le_antisymm ?_ ?_
  · have h := coeffNorm_le_of_repr p (fun n : Fin (p + 1) => if n = 0 then 1 else 0)
    have h1 : ∑ n : Fin (p + 1), (if n = 0 then (1 : ℝ) else 0) •
        AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (n : ℕ) = 1 := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg hb, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, Fin.val_zero, pow_zero, one_smul]
    have h2 : ∑ n : Fin (p + 1), |(if n = 0 then (1 : ℝ) else 0)| = 1 := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg hb, abs_zero])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, abs_one]
    rw [h1, h2] at h
    exact h
  · obtain ⟨φ, -⟩ := exists_algHom_complex p hp
    have h := norm_algHom_le_coeffNorm p hp φ 1
    rwa [map_one, norm_one] at h

/-- Value: for `p ≠ 0` every power of `A` has norm `1`. -/
theorem coeffNorm_root_pow (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    coeffNorm p (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ n) = 1 := by
  induction n with
  | zero => rw [pow_zero, coeffNorm_one p hp]
  | succ n ih => rw [pow_succ', coeffNorm_root_mul p hp, ih]

/-- Value: for `p ≠ 0` a real number `t`, as an element of `ℝ[A]/(φ_{2p}(A))`, has norm `|t|`. -/
theorem coeffNorm_algebraMap (p : ℕ) (hp : p ≠ 0) (t : ℝ) :
    coeffNorm p (algebraMap ℝ (AdjoinRoot (cyclotomic (2 * p) ℝ)) t) = |t| := by
  rw [Algebra.algebraMap_eq_smul_one, coeffNorm_smul, coeffNorm_one p hp, mul_one]

/-- Value at `p = 1`, where `ℝ[A]/(A + 1) = ℝ` and `A = -1`: the norm of `1 + A` is `0`, although
the coefficients `1, 1` have the sum `2`; the infimum is over all representations. -/
theorem coeffNorm_one_one_add_root :
    coeffNorm 1 (1 + AdjoinRoot.root (cyclotomic (2 * 1) ℝ)) = 0 := by
  have h := root_pow_eq_neg_one 1 one_ne_zero
  rw [pow_one] at h
  rw [h, add_neg_cancel, coeffNorm_zero]

/-- Value at `p = 2`, where `ℝ[A]/(A ^ 2 + 1) = ℂ` and `A = i`: the norm of `1 + A` is `2`, the sum
of the absolute values of its coordinates, and neither their maximum `1` nor `√2`. -/
theorem coeffNorm_two_one_add_root :
    coeffNorm 2 (1 + AdjoinRoot.root (cyclotomic (2 * 2) ℝ)) = 2 := by
  refine le_antisymm ?_ ?_
  · have hA := coeffNorm_root_pow 2 (by norm_num) 1
    rw [pow_one] at hA
    have h := coeffNorm_add_le 2 (by norm_num) 1 (AdjoinRoot.root (cyclotomic (2 * 2) ℝ))
    rw [coeffNorm_one 2 (by norm_num), hA, one_add_one_eq_two] at h
    exact h
  · obtain ⟨L₀, hL₀⟩ : ∃ L : AdjoinRoot (cyclotomic (2 * 2) ℝ) →ₗ[ℝ] ℝ, ∀ n : ℕ, n < 2 →
        L (AdjoinRoot.root (cyclotomic (2 * 2) ℝ) ^ n) = if n = 0 then 1 else 0 := by
      obtain ⟨L, hL, -⟩ := exists_coeffFunctional 1 0 (by norm_num)
      exact ⟨L, hL⟩
    obtain ⟨L₁, hL₁⟩ : ∃ L : AdjoinRoot (cyclotomic (2 * 2) ℝ) →ₗ[ℝ] ℝ, ∀ n : ℕ, n < 2 →
        L (AdjoinRoot.root (cyclotomic (2 * 2) ℝ) ^ n) = if n = 1 then 1 else 0 := by
      obtain ⟨L, hL, -⟩ := exists_coeffFunctional 1 1 (by norm_num)
      exact ⟨L, hL⟩
    have h00 : L₀ 1 = 1 := by simpa using hL₀ 0 (by norm_num)
    have h01 : L₀ (AdjoinRoot.root (cyclotomic (2 * 2) ℝ)) = 0 := by
      simpa using hL₀ 1 (by norm_num)
    have h10 : L₁ 1 = 0 := by simpa using hL₁ 0 (by norm_num)
    have h11 : L₁ (AdjoinRoot.root (cyclotomic (2 * 2) ℝ)) = 1 := by
      simpa using hL₁ 1 (by norm_num)
    have hsq : AdjoinRoot.root (cyclotomic (2 * 2) ℝ) ^ 2 = -1 :=
      root_pow_eq_neg_one 2 (by norm_num)
    have hB : ∀ n : Fin (2 + 1),
        |(L₀ + L₁) (AdjoinRoot.root (cyclotomic (2 * 2) ℝ) ^ (n : ℕ))| ≤ 1 := by
      intro n
      fin_cases n
      · show |(L₀ + L₁) (AdjoinRoot.root (cyclotomic (2 * 2) ℝ) ^ 0)| ≤ 1
        rw [pow_zero, LinearMap.add_apply, h00, h10]
        norm_num
      · show |(L₀ + L₁) (AdjoinRoot.root (cyclotomic (2 * 2) ℝ) ^ 1)| ≤ 1
        rw [pow_one, LinearMap.add_apply, h01, h11]
        norm_num
      · show |(L₀ + L₁) (AdjoinRoot.root (cyclotomic (2 * 2) ℝ) ^ 2)| ≤ 1
        rw [hsq, map_neg, LinearMap.add_apply, h00, h10]
        norm_num
    have h := abs_apply_le_coeffNorm 2 (by norm_num) (L₀ + L₁) hB
      (1 + AdjoinRoot.root (cyclotomic (2 * 2) ℝ))
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h00, h10, h01, h11, one_mul] at h
    norm_num at h
    exact h

end CoeffNorm

section CyclicSum

/-- The sums over `ℤ` in the definition of a cyclic expansion have finitely many non-zero
terms, for every `p`: a map in `classC` vanishes at `n / p` for all but finitely many `n` when
`p ≠ 0`, and for `p = 0` the ring is zero. -/
theorem finite_support_smul_zpow (p : ℕ) {f : ℝ → ℝ} (hf : f ∈ classC) (a b : ℤ) :
    (Function.support fun n : ℤ => f (n / p) •
      ((rootUnit p ^ (a * n + b) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ))).Finite := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := subsingleton_adjoinRoot_cyclotomic_zero
    convert Set.finite_empty
    ext n
    simp only [Function.mem_support, ne_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact Subsingleton.elim _ _
  · exact finite_support_smul_of_hasCompactSupport hf.1 hf.2.1 p (by omega) _

/-- With no map, `β = 0`, the sum is `0`. -/
theorem cyclicSum_zero (p : ℕ) (f : Fin (2 * 0) → ℝ → ℝ) : cyclicSum p 0 f = 0 := by
  have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
  unfold cyclicSum
  rw [Finset.sum_of_isEmpty, smul_zero]

/-- With `β = 1` and `f_1 = 0` the sum is `(1/p) ∑_{n ∈ ℤ} f_0(n/p) A ^ (2n)`. -/
theorem cyclicSum_one_ite (p : ℕ) (g : ℝ → ℝ) :
    cyclicSum p 1 (fun α t => if (α : ℕ) = 0 then g t else 0) =
      (1 / (p : ℝ)) • ∑ᶠ n : ℤ, g (n / p) •
        ((rootUnit p ^ (2 * n) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
          AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
  unfold cyclicSum
  rw [sum_fin_two_ite_finsum (fun n : ℤ => g (n / p))]
  congr 1
  refine finsum_congr fun n => ?_
  congr 3
  push_cast
  ring

/-- Example: the narrow hat map `t ↦ max 0 (1 - |8t|)`, a rescaling of the hat map, is in
`classC`; more generally `classC` is stable under the rescalings `t ↦ ct`, `c > 0`. -/
theorem comp_mul_mem_classC {f : ℝ → ℝ} (hf : f ∈ classC) {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ => f (c * t)) ∈ classC := by
  classical
  obtain ⟨hf1, hf2, S, hS⟩ := hf
  refine ⟨hf1.comp (continuous_const.mul continuous_id), ?_, S.image (fun s => s / c),
    fun a b hab => ?_⟩
  · exact hf2.comp_homeomorph (Homeomorph.mulLeft₀ c hc.ne')
  · obtain ⟨q, hq⟩ := hS (c * a) (c * b) fun s hs hmem => by
      refine hab (s / c) (Finset.mem_image_of_mem _ hs) ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hc]
        linarith [hmem.1]
      · rw [div_lt_iff₀ hc]
        linarith [hmem.2]
    refine ⟨q.comp (C c * X), fun t ht => ?_⟩
    rw [eval_comp, eval_mul, eval_C, eval_X]
    exact hq (c * t) ⟨mul_lt_mul_of_pos_left ht.1 hc, mul_lt_mul_of_pos_left ht.2 hc⟩

/-- The maps `f_0 = ` narrow hat, `f_1 = 0` used below are in `classC`. -/
theorem ite_narrowHat_mem_classC (α : Fin (2 * 1)) :
    (fun t : ℝ => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0) ∈ classC := by
  by_cases h : (α : ℕ) = 0
  · simp only [h, if_true]
    exact comp_mul_mem_classC hat_mem_classC (by norm_num)
  · simp only [h, if_false]
    exact zero_mem_classC

/-- `classC` is stable under translations. -/
theorem comp_add_mem_classC {f : ℝ → ℝ} (hf : f ∈ classC) (d : ℝ) :
    (fun t : ℝ => f (t + d)) ∈ classC := by
  classical
  obtain ⟨hf1, hf2, S, hS⟩ := hf
  refine ⟨hf1.comp (continuous_id.add continuous_const), ?_, S.image (fun s => s - d),
    fun a b hab => ?_⟩
  · exact hf2.comp_homeomorph (Homeomorph.addRight d)
  · obtain ⟨q, hq⟩ := hS (a + d) (b + d) fun s hs hmem => by
      refine hab (s - d) (Finset.mem_image_of_mem _ hs) ⟨?_, ?_⟩
      · linarith [hmem.1]
      · linarith [hmem.2]
    refine ⟨q.comp (X + C d), fun t ht => ?_⟩
    rw [eval_comp, eval_add, eval_X, eval_C]
    exact hq (t + d) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Example and value at `p = 2`, where `ℝ[A]/(A ^ 2 + 1) = ℂ` and `A = i`: the maps `f_0`, the
hat map centred at `1/2`, and `f_1 = 0` are in `classC`, and for `β = 1` the only non-zero term
of their sum over `ℤ` is `f_0(1/2) A ^ 2`, so that the sum is `-1/2`. -/
theorem cyclicSum_two_hat :
    (∀ α : Fin (2 * 1),
      (fun t : ℝ => if (α : ℕ) = 0 then max 0 (1 - |2 * t - 1|) else 0) ∈ classC) ∧
    cyclicSum 2 1 (fun α t => if (α : ℕ) = 0 then max 0 (1 - |2 * t - 1|) else 0) =
      -((1 / 2 : ℝ) • (1 : AdjoinRoot (cyclotomic (2 * 2) ℝ))) := by
  refine ⟨fun α => ?_, ?_⟩
  · by_cases h : (α : ℕ) = 0
    · simp only [h, if_true]
      simpa only [sub_eq_add_neg] using
        comp_mul_mem_classC (comp_add_mem_classC hat_mem_classC (-1)) (by norm_num : (0 : ℝ) < 2)
    · simp only [h, if_false]
      exact zero_mem_classC
  · rw [cyclicSum_one_ite]
    have hterm : ∀ n : ℤ, n ≠ 1 → max (0 : ℝ) (1 - |2 * ((n : ℝ) / (2 : ℕ)) - 1|) = 0 := by
      intro n hn
      refine max_eq_left ?_
      have h1 : (1 : ℝ) ≤ |(n : ℝ) - 1| := by
        have : (1 : ℤ) ≤ |n - 1| := Int.one_le_abs (sub_ne_zero.mpr hn)
        exact_mod_cast this
      have h2 : 2 * ((n : ℝ) / (2 : ℕ)) - 1 = (n : ℝ) - 1 := by push_cast; ring
      rw [h2]
      linarith
    rw [finsum_eq_single _ (1 : ℤ) fun n hn => by rw [hterm n hn, zero_smul]]
    have h1 : max (0 : ℝ) (1 - |2 * (((1 : ℤ) : ℝ) / (2 : ℕ)) - 1|) = 1 := by norm_num
    have h2 : ((rootUnit 2 ^ (2 * (1 : ℤ)) : (AdjoinRoot (cyclotomic (2 * 2) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * 2) ℝ)) = -1 := by
      rw [mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val]
      exact root_pow_eq_neg_one 2 (by norm_num)
    rw [h1, h2, one_smul, smul_neg]
    norm_num

/-- The sums over `ℤ` of a cyclic expansion are not absorbed in the remainder: for `β = 1`, `f_0`
the narrow hat map and `f_1 = 0` the sum has norm at least `1/64` for every `p ≠ 0`, its value at
the root of unity `exp(iπ/p)` being a Riemann sum of `f_0(t) cos(2πt)`. -/
theorem one_div_le_coeffNorm_cyclicSum (p : ℕ) (hp : p ≠ 0) :
    1 / 64 ≤ coeffNorm p
      (cyclicSum p 1 (fun α t => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0)) := by
  have h2p : 2 * p ≠ 0 := by omega
  obtain ⟨φ, hφ⟩ := exists_algHom_root_eq p hp (Complex.isPrimitiveRoot_exp (2 * p) h2p)
  have hval : φ (cyclicSum p 1 (fun α t => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0)) =
      (1 / (p : ℝ)) • ∑ᶠ n : ℤ, max (0 : ℝ) (1 - |8 * ((n : ℝ) / p)|) •
        Complex.exp (2 * Real.pi * Complex.I / (2 * p : ℕ)) ^ (2 * n) := by
    unfold cyclicSum
    rw [algHom_smul_sum_finsum_zpow p hp φ (rootUnit p) rfl (2 * ((1 : ℕ) : ℤ))
      (fun α : Fin (2 * 1) => ((α : ℕ) : ℤ))
      (fun α t => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0)
      (fun α => ⟨(ite_narrowHat_mem_classC α).1, (ite_narrowHat_mem_classC α).2.1⟩), hφ,
      sum_fin_two_ite_finsum (fun n : ℤ => max (0 : ℝ) (1 - |8 * ((n : ℝ) / p)|))]
    congr 1
    refine finsum_congr fun n => ?_
    congr 2
    push_cast
    ring
  have hre := one_div_le_re_finsum_smul_exp (f := fun t : ℝ => max 0 (1 - |8 * t|))
    (fun t => le_max_left _ _)
    (fun t ht => max_eq_left (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith))
    (fun t h0 h16 => le_max_of_le_right (by
      rw [abs_of_nonneg (by positivity)]
      linarith)) p hp
  calc (1 : ℝ) / 64 ≤ _ := hre
    _ ≤ ‖(1 / (p : ℝ)) • ∑ᶠ n : ℤ, max (0 : ℝ) (1 - |8 * ((n : ℝ) / p)|) •
        Complex.exp (2 * Real.pi * Complex.I / (2 * p : ℕ)) ^ (2 * n)‖ := Complex.re_le_norm _
    _ = ‖φ (cyclicSum p 1 (fun α t => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0))‖ := by
      rw [hval]
    _ ≤ _ := norm_algHom_le_coeffNorm p hp φ _

/-- The sums over `ℤ` of a cyclic expansion are not `O(1/p)`. -/
theorem not_exists_coeffNorm_cyclicSum_le :
    ¬ ∃ (C : ℝ) (p₀ : ℕ), ∀ p : ℕ, p₀ ≤ p → Even p → coeffNorm p
      (cyclicSum p 1 (fun α t => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0)) ≤ C / p := by
  rintro ⟨C, p₀, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (64 * |C|)
  set p : ℕ := 2 * (p₀ + m + 1) with hp
  have hp0 : p ≠ 0 := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have h1 := (one_div_le_coeffNorm_cyclicSum p hp0).trans (h p (by omega) (even_two_mul _))
  have h2 : C / p ≤ |C| / p := div_le_div_of_nonneg_right (le_abs_self C) hpR.le
  have h3 : (1 : ℝ) / 64 ≤ |C| / p := h1.trans h2
  rw [le_div_iff₀ hpR] at h3
  have h4 : (m : ℝ) < p := by
    rw [hp]
    push_cast
    have : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  linarith

end CyclicSum

section HasCyclicExpansionWith

/-- Why the remainder is not measured by the largest coefficient: in any cyclic expansion the
sums over `ℤ` are combinations of `1, A, …, A ^ p` with every coefficient `O(1/p)`, so that norm
would make them remainders. -/
theorem exists_repr_cyclicSum_abs_le (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) :
    ∃ C : ℝ, ∀ p : ℕ, p ≠ 0 → ∃ c : Fin (p + 1) → ℝ,
      ∑ i, c i • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (i : ℕ) = cyclicSum p β f ∧
        ∀ i, |c i| ≤ C / p := by
  choose B R hB hfB hfR using fun α => exists_bound_of_mem_classC (hf α)
  let R₀ : ℕ := Finset.univ.sup R
  let B₀ : ℝ := ∑ α, B α
  let M : ℤ := 2 * β * R₀ + 2 * β
  refine ⟨(Finset.Icc (-M) M).card * B₀, fun p hp => ?_⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  let N : ℤ := R₀ * p
  let s : Finset (Fin (2 * β) × ℤ) := Finset.univ ×ˢ Finset.Icc (-N) N
  let e : Fin (2 * β) × ℤ → ℤ := fun x => 2 * β * x.2 + (x.1 : ℕ)
  let r : Fin (2 * β) × ℤ → Fin (p + 1) := fun x =>
    ⟨(e x % p).toNat, by have := Int.emod_lt_of_pos (e x) hp0; omega⟩
  let w : Fin (2 * β) × ℤ → ℝ := fun x => (-1) ^ (e x / p) * f x.1 (x.2 / p) / p
  refine ⟨fun i => ∑ x ∈ s with r x = i, w x, ?_, fun i => ?_⟩
  · have hpow : ∀ x, ((rootUnit p ^ e x : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) =
          ((-1 : ℝ) ^ (e x / p)) • AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (r x : ℕ) := by
      intro x
      have h1 : rootUnit p ^ (p : ℤ) = -1 := by
        apply Units.ext
        rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        exact root_pow_eq_neg_one p hp
      conv_lhs => rw [← Int.emod_add_mul_ediv (e x) p, zpow_add, zpow_mul, h1]
      have h2 : e x % p = ((r x : ℕ) : ℤ) :=
        (Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')).symm
      have h5 : ((rootUnit p : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
          AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _ := rfl
      rw [h2, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, h5]
      rcases Int.even_or_odd (e x / p) with h | h <;> simp [h.neg_one_zpow]
    have hfin : ∀ α, (∑ᶠ n : ℤ, f α (n / p) •
        ((rootUnit p ^ (2 * β * n + α) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
          AdjoinRoot (cyclotomic (2 * p) ℝ))) = ∑ n ∈ Finset.Icc (-N) N, f α (n / p) •
        ((rootUnit p ^ (2 * β * n + α) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
          AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
      intro α
      refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
      by_contra hnot
      refine hn ?_
      have hlt : (R α : ℝ) < |(n : ℝ) / p| := by
        have h3 : R α ≤ R₀ := Finset.le_sup (Finset.mem_univ α)
        have h4 : N < |n| := by
          simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs n)
          · exact lt_of_lt_of_le h (le_abs_self n)
        have h5 : ((R₀ : ℝ) * p) < |(n : ℝ)| := by exact_mod_cast h4
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
        rw [abs_div, abs_of_pos hpR, lt_div_iff₀ hpR]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hpR.le) h5
      simp [hfR α _ hlt]
    rw [cyclicSum, Finset.sum_congr rfl fun α _ => hfin α, ← Finset.sum_product', Finset.smul_sum]
    simp_rw [Finset.sum_smul]
    rw [← Finset.sum_fiberwise s r]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hx
    rw [hpow x, smul_smul, smul_smul]
    congr 1
    simp only [w]
    ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hw : ∀ x, |w x| ≤ B₀ / p := fun x => by
      have h1 : |(-1 : ℝ) ^ (e x / p)| = 1 := by simp
      simp only [w, abs_div, abs_mul, h1, one_mul, Nat.abs_cast]
      gcongr
      exact (hfB x.1 _).trans (Finset.single_le_sum (fun α _ => hB α) (Finset.mem_univ _))
    have hcard : (s.filter fun x => r x = i).card ≤ (Finset.Icc (-M) M).card := by
      refine Finset.card_le_card_of_injOn (fun x => e x / p) (fun x hx => ?_) fun x hx y hy h => ?_
      · simp only [s, Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_Icc, Set.mem_ofPred_eq] at hx
        simp only [Finset.coe_Icc, Set.mem_Icc]
        have hb : ((x.1 : ℕ) : ℤ) < 2 * β := by exact_mod_cast x.1.isLt
        have hlo : -(M * p) ≤ e x := by
          simp only [e, M, N] at hx ⊢
          nlinarith
        have hhi : e x ≤ M * p := by
          simp only [e, M, N] at hx ⊢
          nlinarith
        exact ⟨(Int.le_ediv_iff_mul_le hp0).2 (by linarith),
          Int.ediv_le_of_le_mul hp0 hhi⟩
      · simp only [s, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        have h2 : e x % p = e y % p := by
          have := congrArg Fin.val (hx.2.trans hy.2.symm)
          have := Int.emod_nonneg (e x) hp0.ne'
          have := Int.emod_nonneg (e y) hp0.ne'
          simp only [r] at *
          omega
        have he : e x = e y := by
          rw [← Int.emod_add_mul_ediv (e x) p, ← Int.emod_add_mul_ediv (e y) p, h2]
          simp only at h
          rw [h]
        have h3 : ((x.1 : ℕ) : ℤ) = ((y.1 : ℕ) : ℤ) := by
          have hx' : ((x.1 : ℕ) : ℤ) < 2 * β := by exact_mod_cast x.1.isLt
          have hy' : ((y.1 : ℕ) : ℤ) < 2 * β := by exact_mod_cast y.1.isLt
          have := congrArg (· % (2 * (β : ℤ))) he
          simpa [e, Int.add_emod, Int.emod_eq_of_lt (Int.natCast_nonneg _) hx',
            Int.emod_eq_of_lt (Int.natCast_nonneg _) hy'] using this
        have hβ : (2 * (β : ℤ)) ≠ 0 := by
          have := x.1.isLt
          omega
        refine Prod.ext (Fin.ext (by exact_mod_cast h3)) ?_
        exact mul_left_cancel₀ hβ (by simpa [e, h3] using he)
    calc ∑ x ∈ s with r x = i, |w x| ≤ ∑ _x ∈ s with r _x = i, B₀ / p :=
          Finset.sum_le_sum fun x _ => hw x
      _ = ((s.filter fun x => r x = i).card : ℝ) * (B₀ / p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Finset.Icc (-M) M).card * (B₀ / p) := by
          have : 0 ≤ B₀ / (p : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun α _ => hB α) (Nat.cast_nonneg p)
          gcongr
      _ = (Finset.Icc (-M) M).card * B₀ / p := (mul_div_assoc _ _ _).symm

/-- Formula (1) of the source with zero remainder: a sequence that equals
`P(A) + (1/p) ∑_α ∑_n f_α(n/p) A ^ (2βn + α)` for all large even `p` has a cyclic expansion with
polynomial `P`. -/
theorem hasCyclicExpansionWith_of_eq (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (P : LaurentPolynomial ℤ) (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (hf : ∀ α, f α ∈ classC) (p₀ : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p → toReal p (x p) =
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P +
        (1 / (p : ℝ)) • ∑ α : Fin (2 * β), ∑ᶠ n : ℤ,
          f α (n / p) • ((rootUnit p ^ (2 * β * n + α) : (AdjoinRoot _)ˣ) : AdjoinRoot _)) :
    HasCyclicExpansionWith x P := by
  refine ⟨β, f, 0, p₀, hf, fun p hp hev => ?_⟩
  rw [h p hp hev, add_sub_cancel_left]
  unfold cyclicSum
  rw [sub_self, coeffNorm_zero, zero_div]

/-- An expansion without sums over `ℤ`: a sequence within `C / p` of the values `P(A)`, for all
large even `p`, has a cyclic expansion with polynomial `P`. -/
theorem hasCyclicExpansionWith_of_coeffNorm_le (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (P : LaurentPolynomial ℤ) (C : ℝ) (p₀ : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p →
      coeffNorm p (toReal p (x p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)
        ≤ C / p) :
    HasCyclicExpansionWith x P := by
  refine ⟨0, fun α => α.elim0, C, p₀, fun α => α.elim0, fun p hp hev => ?_⟩
  rw [cyclicSum_zero, sub_zero]
  exact h p hp hev

/-- A sequence given by the values `P(A)` of a Laurent polynomial, for all large even `p`, has a
cyclic expansion with polynomial `P`. -/
theorem hasCyclicExpansionWith_of_toReal_eq (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (P : LaurentPolynomial ℤ) (p₀ : ℕ)
    (h : ∀ p : ℕ, p₀ ≤ p → Even p → toReal p (x p) =
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P) :
    HasCyclicExpansionWith x P :=
  hasCyclicExpansionWith_of_coeffNorm_le x P 0 p₀ fun p hp hev => by
    rw [h p hp hev, sub_self, coeffNorm_zero, zero_div]

/-- The rank `p₀` is immaterial: a bound `C / p` for the large even `p` amounts to a bound
`C' / p` for all even `p`, the norms being finite. -/
theorem hasCyclicExpansionWith_iff_forall_even (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ))
    (P : LaurentPolynomial ℤ) :
    HasCyclicExpansionWith x P ↔
      ∃ (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ) (C : ℝ), (∀ α, f α ∈ classC) ∧
        ∀ p : ℕ, Even p →
          coeffNorm p (toReal p (x p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P
            - cyclicSum p β f) ≤ C / p := by
  constructor
  · rintro ⟨β, f, C, p₀, hf, h⟩
    set N : ℕ → ℝ := fun p => coeffNorm p (toReal p (x p) -
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P - cyclicSum p β f) with hN
    have hsum : ∀ p ∈ Finset.range p₀, (p : ℝ) * N p ≤ ∑ q ∈ Finset.range p₀, (q : ℝ) * N q :=
      fun p hp => Finset.single_le_sum (f := fun q : ℕ => (q : ℝ) * N q)
        (fun q _ => mul_nonneg (Nat.cast_nonneg q) (coeffNorm_nonneg q _)) hp
    have hnonneg : 0 ≤ ∑ q ∈ Finset.range p₀, (q : ℝ) * N q :=
      Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg q) (coeffNorm_nonneg q _)
    refine ⟨β, f, |C| + ∑ q ∈ Finset.range p₀, (q : ℝ) * N q, hf, fun p hev => ?_⟩
    by_cases hp : p₀ ≤ p
    · refine (h p hp hev).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p))
      linarith [le_abs_self C]
    · rcases Nat.eq_zero_or_pos p with rfl | hpos
      · rw [coeffNorm_index_zero]
        simp
      · have hpR : (0 : ℝ) < p := by exact_mod_cast hpos
        rw [le_div_iff₀ hpR]
        have h1 := hsum p (Finset.mem_range.mpr (not_le.mp hp))
        have h2 : N p * p = p * N p := mul_comm _ _
        have h3 : N p * p ≤ |C| + ∑ q ∈ Finset.range p₀, (q : ℝ) * N q := by
          rw [h2]
          linarith [abs_nonneg C]
        exact h3
  · rintro ⟨β, f, C, hf, h⟩
    exact ⟨β, f, C, 0, hf, fun p _ hev => h p hev⟩

/-- Example: the constant sequence `1` has a cyclic expansion with polynomial `1`. -/
theorem hasCyclicExpansionWith_one : HasCyclicExpansionWith (fun _ => 1) 1 :=
  hasCyclicExpansionWith_of_toReal_eq _ _ 0 fun p _ _ => by rw [map_one, map_one]

/-- Example: the sequence `A ∈ ℚ[A]/(φ_{2p}(A))` has a cyclic expansion with polynomial `T`. -/
theorem hasCyclicExpansionWith_root :
    HasCyclicExpansionWith (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ))
      (LaurentPolynomial.T 1) :=
  hasCyclicExpansionWith_of_toReal_eq _ _ 0 fun p _ _ => by
    rw [LaurentPolynomial.eval₂_T, zpow_one]
    exact AdjoinRoot.map_root _ _ _ _

/-- Example: the sequence `-A ^ 2 - A ^ (-2)`, the value of a trivial loop, written with
`A ^ (-2) = A ^ (2p - 2)`, has a cyclic expansion with polynomial `-T ^ 2 - T ^ (-2)`. -/
theorem hasCyclicExpansionWith_loop :
    HasCyclicExpansionWith (fun p => -(AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ 2 +
      AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 2)))
      (-(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2))) :=
  hasCyclicExpansionWith_of_toReal_eq _ _ 1 fun p hp _ => by
    have hroot : toReal p (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) =
        AdjoinRoot.root (cyclotomic (2 * p) ℝ) := AdjoinRoot.map_root _ _ _ _
    have hinv : ((rootUnit p ^ (-2 : ℤ) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) =
        AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (2 * p - 2) := by
      have h1 : ((rootUnit p)⁻¹ : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ).val =
          -AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (p - 1) := rfl
      rw [zpow_neg, ← inv_zpow, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
        Units.val_pow_eq_pow_val, h1, neg_sq, ← pow_mul]
      congr 1
      omega
    have h2 : ((rootUnit p ^ (2 : ℤ) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ 2 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val]
      rfl
    rw [map_neg, map_add, map_pow, map_pow, hroot, map_neg, map_add, LaurentPolynomial.eval₂_T,
      LaurentPolynomial.eval₂_T, hinv, h2]

/-- Example of the rate: the sequence `1/p` has a cyclic expansion with polynomial `0`. -/
theorem hasCyclicExpansionWith_inv_natCast :
    HasCyclicExpansionWith (fun p => AdjoinRoot.of (cyclotomic (2 * p) ℚ) (1 / (p : ℚ))) 0 := by
  refine hasCyclicExpansionWith_of_coeffNorm_le _ _ 1 1 fun p hp _ => ?_
  have hp0 : p ≠ 0 := by omega
  have h1 : toReal p (AdjoinRoot.of (cyclotomic (2 * p) ℚ) (1 / (p : ℚ))) =
      (1 / (p : ℝ)) • (1 : AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
    rw [toReal, AdjoinRoot.map_of, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
    congr 1
    simp
  rw [map_zero, sub_zero, h1, coeffNorm_smul, coeffNorm_one p hp0, mul_one,
    abs_of_pos (by positivity)]

/-- The sequence `(1/p) ∑_{|n| ≤ p} h(n/p) A ^ (2n)` of `ℚ[A]/(φ_{2p}(A))`, for the narrow hat map
`h(t) = max 0 (1 - |8t|)`, written with `A ^ (2n) = A ^ (2n + 2p)`. -/
noncomputable def hatSeq (p : ℕ) : AdjoinRoot (cyclotomic (2 * p) ℚ) :=
  ∑ n ∈ Finset.Icc (-(p : ℤ)) p,
    AdjoinRoot.of (cyclotomic (2 * p) ℚ) ((1 / p : ℚ) * max 0 (1 - |8 * ((n : ℚ) / p)|)) *
      AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * n + 2 * p).toNat

/-- In `ℝ[A]/(φ_{2p}(A))` the sequence `hatSeq` is the sum over `ℤ` of a cyclic expansion with
`β = 1`, `f_0` the narrow hat map and `f_1 = 0`. -/
theorem toReal_hatSeq (p : ℕ) (hp : p ≠ 0) :
    toReal p (hatSeq p) =
      cyclicSum p 1 (fun α t => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hroot : toReal p (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) =
      AdjoinRoot.root (cyclotomic (2 * p) ℝ) := AdjoinRoot.map_root _ _ _ _
  have hone : rootUnit p ^ (2 * (p : ℤ)) = 1 := by
    apply Units.ext
    rw [show (2 * (p : ℤ)) = ((p * 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_one, pow_mul]
    have h1 : ((rootUnit p : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _ := rfl
    rw [h1, root_pow_eq_neg_one p hp]
    norm_num
  rw [cyclicSum_one_ite]
  have hsupp : (Function.support fun n : ℤ => max (0 : ℝ) (1 - |8 * ((n : ℝ) / p)|) •
      ((rootUnit p ^ (2 * n) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ))) ⊆ Finset.Icc (-(p : ℤ)) p := by
    intro n hn
    rw [Function.mem_support] at hn
    by_contra hnI
    apply hn
    have hbig : (1 : ℝ) ≤ |(n : ℝ) / p| := by
      rw [abs_div, abs_of_pos hpR, le_div_iff₀ hpR, one_mul]
      have h1 : (p : ℤ) < |n| := by
        rw [Finset.coe_Icc, Set.mem_Icc, not_and_or] at hnI
        rcases hnI with h | h
        · have := neg_le_abs n
          omega
        · have := le_abs_self n
          omega
      have h2 : (p : ℝ) < |(n : ℝ)| := by exact_mod_cast h1
      exact h2.le
    have h0 : max (0 : ℝ) (1 - |8 * ((n : ℝ) / p)|) = 0 := by
      refine max_eq_left ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    rw [h0, zero_smul]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.smul_sum, hatSeq, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hexp : rootUnit p ^ (2 * n) = rootUnit p ^ (((2 * n + 2 * p).toNat : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega), zpow_add, hone, mul_one]
  rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, map_mul, map_pow, hroot, toReal,
    AdjoinRoot.map_of, smul_smul, Algebra.smul_def, AdjoinRoot.algebraMap_eq]
  congr 2
  rw [eq_ratCast]
  push_cast
  rfl

/-- Example with sums over `ℤ`: the sequence `hatSeq` has a cyclic expansion with polynomial `0`,
with `β = 1`, `f_0` the narrow hat map and `f_1 = 0`. -/
theorem hasCyclicExpansionWith_hatSeq : HasCyclicExpansionWith hatSeq 0 :=
  ⟨1, fun α t => if (α : ℕ) = 0 then max 0 (1 - |8 * t|) else 0, 0, 1, ite_narrowHat_mem_classC,
    fun p hp _ => by
      rw [toReal_hatSeq p (by omega), map_zero, sub_zero, sub_self, coeffNorm_zero, zero_div]⟩

/-- The polynomial of a cyclic expansion is unique. -/
theorem HasCyclicExpansionWith.unique {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P Q : LaurentPolynomial ℤ} (hP : HasCyclicExpansionWith x P)
    (hQ : HasCyclicExpansionWith x Q) : P = Q := by
  obtain ⟨β, f, C, p₀, hf, h⟩ := hP
  obtain ⟨γ, g, C', p₀', hg, h'⟩ := hQ
  exact laurent_eq_of_sInf_sum_abs_sub_finsum_le (fun p => toReal p (x p)) rootUnit
    (fun _ => rfl) β γ f g (fun α => ⟨(hf α).1, (hf α).2.1⟩) (fun α => ⟨(hg α).1, (hg α).2.1⟩)
    C C' p₀ p₀' h h'

/-- The continuity of the maps `f_α` has no influence on the polynomial: if a sequence has a cyclic
expansion with the polynomial `P`, and an expansion with the polynomial `Q` whose maps are only
piecewise polynomial with compact support, such as the indicator of an interval, then `P = Q`. -/
theorem HasCyclicExpansionWith.eq_of_piecewise_eval
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} {P Q : LaurentPolynomial ℤ}
    (hP : HasCyclicExpansionWith x P) {β : ℕ} {f : Fin (2 * β) → ℝ → ℝ}
    (hf : ∀ α, HasCompactSupport (f α) ∧
      ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
        ∃ q : ℝ[X], ∀ t ∈ Set.Ioo a b, f α t = q.eval t) {C : ℝ} {p₀ : ℕ}
    (hQ : ∀ p : ℕ, p₀ ≤ p → Even p →
      coeffNorm p (toReal p (x p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) Q
        - cyclicSum p β f) ≤ C / p) : P = Q := by
  obtain ⟨γ, g, D, p₁, hg, hP⟩ := hP
  obtain ⟨E, hE⟩ := exists_sInf_sub_laurent_le_of_bound (fun p => toReal p (x p)) rootUnit
    (fun _ => rfl) P γ g (fun α => exists_bound_of_piecewise_eval (hg α).2.1 (hg α).2.2) D p₁ hP
  obtain ⟨F, hF⟩ := exists_sInf_sub_laurent_le_of_bound (fun p => toReal p (x p)) rootUnit
    (fun _ => rfl) Q β f (fun α => exists_bound_of_piecewise_eval (hf α).1 (hf α).2) C p₀ hQ
  exact laurent_eq_of_sInf_sub_le _ rootUnit (fun _ => rfl) E F _ _ hE hF

/-- The sums over `ℤ` cannot be dropped: the sequence `hatSeq`, which has a cyclic expansion, is
within `O(1/p)` of the values `P(A)` of no Laurent polynomial `P`. -/
theorem not_exists_coeffNorm_hatSeq_sub_le :
    ¬ ∃ (P : LaurentPolynomial ℤ) (C : ℝ) (p₀ : ℕ), ∀ p : ℕ, p₀ ≤ p → Even p →
      coeffNorm p (toReal p (hatSeq p) -
        LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P) ≤ C / p := by
  rintro ⟨P, C, p₀, h⟩
  obtain rfl : P = 0 :=
    (hasCyclicExpansionWith_of_coeffNorm_le hatSeq P C p₀ h).unique hasCyclicExpansionWith_hatSeq
  refine not_exists_coeffNorm_cyclicSum_le ⟨C, max p₀ 1, fun p hp hev => ?_⟩
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp
    omega
  have h1 := h p (le_of_max_le_left hp) hev
  rwa [map_zero, sub_zero, toReal_hatSeq p hp0] at h1

/-- Non-example: the constant sequence `1` has no cyclic expansion with polynomial `0`. -/
theorem not_hasCyclicExpansionWith_one_zero : ¬ HasCyclicExpansionWith (fun _ => 1) 0 := fun h =>
  one_ne_zero (hasCyclicExpansionWith_one.unique h)

/-- Non-example: the constant sequence `1` has no cyclic expansion with polynomial `-1`; the sign
of the polynomial counts. -/
theorem not_hasCyclicExpansionWith_one_neg_one :
    ¬ HasCyclicExpansionWith (fun _ => 1) (-1) := fun h => by
  have h1 : (1 : LaurentPolynomial ℤ) = -1 := hasCyclicExpansionWith_one.unique h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (1 : ℚˣ)) h1
  rw [map_neg, map_one] at h2
  norm_num at h2

/-- Non-example: the sequence `A` has no cyclic expansion with polynomial `T⁻¹`; the polynomial is
evaluated at `A`, not at `A⁻¹`. -/
theorem not_hasCyclicExpansionWith_root_T_neg_one :
    ¬ HasCyclicExpansionWith (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ))
      (LaurentPolynomial.T (-1)) := fun h => by
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) :=
    hasCyclicExpansionWith_root.unique h
  have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h1
  rw [LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T] at h2
  norm_num at h2

/-- Only the values at large even `p` matter. -/
theorem hasCyclicExpansionWith_congr {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (P : LaurentPolynomial ℤ) (p₁ : ℕ) (hxy : ∀ p : ℕ, p₁ ≤ p → Even p → x p = y p) :
    HasCyclicExpansionWith x P ↔ HasCyclicExpansionWith y P := by
  have key : ∀ x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ),
      (∀ p : ℕ, p₁ ≤ p → Even p → x p = y p) → HasCyclicExpansionWith x P →
        HasCyclicExpansionWith y P := by
    rintro x y hxy ⟨β, f, C, p₀, hf, h⟩
    refine ⟨β, f, C, max p₀ p₁, hf, fun p hp hev => ?_⟩
    rw [← hxy p (le_of_max_le_right hp) hev]
    exact h p (le_of_max_le_left hp) hev
  exact ⟨key x y hxy, key y x fun p hp hev => (hxy p hp hev).symm⟩

/-- Example: the values at odd `p` are free: the sequence equal to `1` at even `p` and to `p` at
odd `p` has a cyclic expansion with polynomial `1`. -/
theorem hasCyclicExpansionWith_ite :
    HasCyclicExpansionWith
      (fun p => if Even p then 1 else (p : AdjoinRoot (cyclotomic (2 * p) ℚ))) 1 :=
  (hasCyclicExpansionWith_congr 1 0 fun p _ hev => by rw [if_pos hev]).mpr
    hasCyclicExpansionWith_one

/-- The evaluations of a cyclic expansion at the roots of unity: there are an integer `m ≠ 0`
and a constant `C` such that, for every large even `p` and every `ℝ`-algebra map
`φ : ℝ[A]/(φ_{2p}(A)) → ℂ`, an evaluation at a primitive `2p`-th root of unity `ζ = φ(A)`,

`‖1 - ζ ^ m‖ ‖φ(x p) - φ(P(A))‖ ≤ C / p`. -/
theorem HasCyclicExpansionWith.exists_norm_algHom_sub_le
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} {P : LaurentPolynomial ℤ}
    (h : HasCyclicExpansionWith x P) :
    ∃ (m : ℕ) (C : ℝ) (p₀ : ℕ), m ≠ 0 ∧ ∀ p : ℕ, p₀ ≤ p → Even p →
      ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
        ‖1 - φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) ^ m‖ * ‖φ (toReal p (x p)) -
          φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)‖ ≤ C / p := by
  obtain ⟨β, f, C, p₀, hf, hb⟩ := h
  obtain ⟨C', -, hC'⟩ := exists_norm_one_sub_pow_mul_algHom_le (fun p => toReal p (x p)) rootUnit
    (fun _ => rfl) P β f hf C p₀ hb 1
  refine ⟨max (2 * β) 1, C', max p₀ 1, by omega, fun p hp hev φ => ?_⟩
  have h1 := hC' p hp hev φ
  rwa [mul_one, norm_mul, map_sub] at h1

/-- Theorem 1.1 of Marché and Santharoubane for a sequence with a cyclic expansion: there is a
finite set `Ω` such that, for every `u` of modulus one outside `Ω`, the evaluations of `x p` at
the primitive `2p`-th roots of unity `φ(A)` tend to `P(u)` as `p` tends to infinity along the even
integers and `φ(A)` tends to `u`. -/
theorem HasCyclicExpansionWith.exists_forall_norm_algHom_sub_lt
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} {P : LaurentPolynomial ℤ}
    (h : HasCyclicExpansionWith x P) :
    ∃ Ω : Finset ℂ, ∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 → (u : ℂ) ∉ Ω → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
        ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
          ‖φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) - u‖ < δ →
            ‖φ (toReal p (x p)) - LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P‖ < ε := by
  obtain ⟨β, f, C, p₀, hf, hb⟩ := h
  refine ⟨nthRootsFinset (max (2 * β) 1) (1 : ℂ), fun u hu hΩ ε hε => ?_⟩
  have hum : (u : ℂ) ^ max (2 * β) 1 ≠ 1 := fun h1 =>
    hΩ ((mem_nthRootsFinset (by omega) (1 : ℂ)).mpr h1)
  have hval : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u P =
      ∑ e ∈ P.coeff.support, (P.coeff e : ℂ) * (u : ℂ) ^ e := by
    rw [laurent_eval₂_eq_sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun e _ => by rw [Units.val_zpow_eq_zpow_val]
  rw [hval]
  exact _root_.CyclicExpansion.exists_forall_norm_algHom_sub_lt (fun p => toReal p (x p)) rootUnit
    (fun _ => rfl) P β f hf C p₀ hb hu hum hε

/-- The analytic half of Theorem 1.6 of Marché and Santharoubane: if the polynomial of a cyclic
expansion of `x` is neither zero nor a unit, then for every large even `p` some evaluation of
`x p` at a primitive `2p`-th root of unity has modulus greater than `1`. -/
theorem HasCyclicExpansionWith.exists_one_lt_norm_algHom
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} {P : LaurentPolynomial ℤ}
    (h : HasCyclicExpansionWith x P) (hP0 : P ≠ 0) (hPu : ¬ IsUnit P) :
    ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
      ∃ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ, 1 < ‖φ (toReal p (x p))‖ := by
  obtain ⟨β, f, C, p₀, hf, hb⟩ := h
  exact _root_.CyclicExpansion.exists_one_lt_norm_algHom (fun p => toReal p (x p)) rootUnit
    (fun _ => rfl) hP0 hPu β f hf C p₀ hb

/-- Example for the test above: the sequence `1 + A` has the polynomial `1 + T`, which is neither
zero nor a unit, so some evaluation of `1 + A` at a primitive `2p`-th root of unity has modulus
greater than `1`, for every large even `p`. -/
theorem exists_one_lt_norm_algHom_one_add_root :
    ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
      ∃ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
        1 < ‖φ (1 + AdjoinRoot.root (cyclotomic (2 * p) ℝ))‖ := by
  have hx : HasCyclicExpansionWith (fun p => 1 + AdjoinRoot.root (cyclotomic (2 * p) ℚ))
      (1 + LaurentPolynomial.T 1) :=
    hasCyclicExpansionWith_of_toReal_eq _ _ 0 fun p _ _ => by
      rw [map_add, map_add, map_one, map_one, LaurentPolynomial.eval₂_T, zpow_one]
      congr 1
      exact AdjoinRoot.map_root _ _ _ _
  have h0 : (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ≠ 0 := fun h => by
    have h2 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (1 : ℚˣ)) h
    rw [map_add, map_one, LaurentPolynomial.eval₂_T, map_zero] at h2
    norm_num at h2
  have hu : ¬ IsUnit (1 + LaurentPolynomial.T 1 : LaurentPolynomial ℤ) := fun h => by
    have h2 := h.map (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ))
    rw [map_add, map_one, LaurentPolynomial.eval₂_T] at h2
    norm_num at h2
  obtain ⟨p₁, hp₁⟩ := hx.exists_one_lt_norm_algHom h0 hu
  refine ⟨p₁, fun p hp hev => ?_⟩
  obtain ⟨φ, hφ⟩ := hp₁ p hp hev
  refine ⟨φ, ?_⟩
  have h3 : toReal p (1 + AdjoinRoot.root (cyclotomic (2 * p) ℚ)) =
      1 + AdjoinRoot.root (cyclotomic (2 * p) ℝ) := by
    rw [map_add, map_one]
    congr 1
    exact AdjoinRoot.map_root _ _ _ _
  rwa [h3] at hφ

/-- The hypothesis that the polynomial is not a unit cannot be dropped in the test above: the
sequence `A`, with polynomial `T`, has all its evaluations of modulus `1`. -/
theorem norm_algHom_toReal_root (p : ℕ) (hp : p ≠ 0)
    (φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ) :
    ‖φ (toReal p (AdjoinRoot.root (cyclotomic (2 * p) ℚ)))‖ = 1 := by
  have hroot : toReal p (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) =
      AdjoinRoot.root (cyclotomic (2 * p) ℝ) := AdjoinRoot.map_root _ _ _ _
  rw [hroot, norm_algHom_root p hp φ]

/-- Non-example: the sequence `p ∈ ℚ[A]/(φ_{2p}(A))` has no cyclic expansion, whatever the
polynomial: its evaluations at the roots of unity are unbounded. -/
theorem not_hasCyclicExpansionWith_natCast (P : LaurentPolynomial ℤ) :
    ¬ HasCyclicExpansionWith (fun p => (p : AdjoinRoot (cyclotomic (2 * p) ℚ))) P := by
  rintro ⟨β, f, C, p₀, hf, h⟩
  obtain ⟨K, -, hK⟩ := exists_norm_smul_sum_finsum_zpow_le (2 * (β : ℤ))
    (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f fun α => ⟨(hf α).1, (hf α).2.1⟩
  set S : ℝ := ∑ e ∈ P.coeff.support, |(P.coeff e : ℝ)| with hS
  obtain ⟨k, hk⟩ := exists_nat_gt (S + K + |C|)
  set p : ℕ := 2 * (p₀ + k + 1) with hp
  have hp0 : p ≠ 0 := by omega
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0
  obtain ⟨φ, -⟩ := exists_algHom_complex p hp0
  have hroot := norm_algHom_root p hp0 φ
  have h1 := (norm_algHom_le_coeffNorm p hp0 φ _).trans (h p (by omega) (even_two_mul _))
  have h2 : ‖φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)‖ ≤ S :=
    norm_algHom_laurent_eval₂_le φ (rootUnit p) hroot P
  have h3 : ‖φ (cyclicSum p β f)‖ ≤ K := by
    unfold cyclicSum
    rw [algHom_smul_sum_finsum_zpow p hp0 φ (rootUnit p) rfl (2 * (β : ℤ))
      (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f fun α => ⟨(hf α).1, (hf α).2.1⟩]
    exact hK p hp0 _ hroot
  rw [map_sub, map_sub, map_natCast, map_natCast] at h1
  have h4 : (p : ℝ) ≤ ‖(p : ℂ) - φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P) -
      φ (cyclicSum p β f)‖ + ‖φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)‖ +
      ‖φ (cyclicSum p β f)‖ := by
    have e1 := norm_sub_norm_le ((p : ℂ) -
      φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)) (φ (cyclicSum p β f))
    have e2 := norm_sub_norm_le (p : ℂ)
      (φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P))
    rw [Complex.norm_natCast] at e2
    linarith
  have h5 : C / p ≤ |C| := by
    refine (div_le_div_of_nonneg_right (le_abs_self C) (by linarith)).trans ?_
    exact div_le_self (abs_nonneg C) hpR
  have h6 : (k : ℝ) < p := by
    rw [hp]
    push_cast
    have : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  linarith

/-- Non-example: the values at even `p` are what counts: the sequence equal to `p` at even `p`
and to `1` at odd `p` has no cyclic expansion. -/
theorem not_hasCyclicExpansionWith_ite_natCast (P : LaurentPolynomial ℤ) :
    ¬ HasCyclicExpansionWith
      (fun p => if Even p then (p : AdjoinRoot (cyclotomic (2 * p) ℚ)) else 1) P := fun h =>
  not_hasCyclicExpansionWith_natCast P
    ((hasCyclicExpansionWith_congr P 0 fun p _ hev => by rw [if_pos hev]).mp h)

end HasCyclicExpansionWith

section HasCyclicExpansion

/-- Example: the constant sequence `1` has a cyclic expansion. -/
theorem hasCyclicExpansion_one : HasCyclicExpansion (fun _ => 1) :=
  ⟨1, hasCyclicExpansionWith_one⟩

/-- Example: the sequence `A ∈ ℚ[A]/(φ_{2p}(A))` has a cyclic expansion. -/
theorem hasCyclicExpansion_root :
    HasCyclicExpansion (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ)) :=
  ⟨_, hasCyclicExpansionWith_root⟩

/-- Example: the sequence `-A ^ 2 - A ^ (-2)`, the value of a trivial loop, has a cyclic
expansion. -/
theorem hasCyclicExpansion_loop :
    HasCyclicExpansion (fun p => -(AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ 2 +
      AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 2))) :=
  ⟨_, hasCyclicExpansionWith_loop⟩

/-- Example: the sequence `1/p` has a cyclic expansion. -/
theorem hasCyclicExpansion_inv_natCast :
    HasCyclicExpansion (fun p => AdjoinRoot.of (cyclotomic (2 * p) ℚ) (1 / (p : ℚ))) :=
  ⟨0, hasCyclicExpansionWith_inv_natCast⟩

/-- Example with sums over `ℤ`: the sequence `hatSeq` has a cyclic expansion. -/
theorem hasCyclicExpansion_hatSeq : HasCyclicExpansion hatSeq :=
  ⟨0, hasCyclicExpansionWith_hatSeq⟩

/-- Non-example: the sequence `p ∈ ℚ[A]/(φ_{2p}(A))` has no cyclic expansion: its evaluations at
the roots of unity are unbounded. -/
theorem not_hasCyclicExpansion_natCast :
    ¬ HasCyclicExpansion (fun p => (p : AdjoinRoot (cyclotomic (2 * p) ℚ))) := fun ⟨P, h⟩ =>
  not_hasCyclicExpansionWith_natCast P h

/-- Non-example: the values at even `p` are what counts: the sequence equal to `p` at even `p`
and to `1` at odd `p` has no cyclic expansion. -/
theorem not_hasCyclicExpansion_ite_natCast :
    ¬ HasCyclicExpansion
      (fun p => if Even p then (p : AdjoinRoot (cyclotomic (2 * p) ℚ)) else 1) := fun ⟨P, h⟩ =>
  not_hasCyclicExpansionWith_ite_natCast P h

/-- Example: the values at odd `p` are free: the sequence equal to `1` at even `p` and to `p` at
odd `p` has a cyclic expansion. -/
theorem hasCyclicExpansion_ite :
    HasCyclicExpansion (fun p => if Even p then 1 else (p : AdjoinRoot (cyclotomic (2 * p) ℚ))) :=
  ⟨1, hasCyclicExpansionWith_ite⟩

/-- Only the values at large even `p` matter. -/
theorem hasCyclicExpansion_congr {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (p₁ : ℕ)
    (hxy : ∀ p : ℕ, p₁ ≤ p → Even p → x p = y p) :
    HasCyclicExpansion x ↔ HasCyclicExpansion y :=
  exists_congr fun P => hasCyclicExpansionWith_congr P p₁ hxy

/-- A sequence with a cyclic expansion is bounded at the roots of unity: there is a constant `B`
with `‖φ (x p)‖ ≤ B` for every large even `p` and every evaluation `φ` at a primitive `2p`-th
root of unity. -/
theorem HasCyclicExpansion.exists_norm_algHom_le
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (h : HasCyclicExpansion x) :
    ∃ (B : ℝ) (p₀ : ℕ), ∀ p : ℕ, p₀ ≤ p → Even p →
      ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ, ‖φ (toReal p (x p))‖ ≤ B := by
  obtain ⟨P, β, f, C, p₀, hf, h⟩ := h
  obtain ⟨K, -, hK⟩ := exists_norm_smul_sum_finsum_zpow_le (2 * (β : ℤ))
    (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f fun α => ⟨(hf α).1, (hf α).2.1⟩
  refine ⟨|C| + ∑ e ∈ P.coeff.support, |(P.coeff e : ℝ)| + K, max p₀ 1, fun p hp hev φ => ?_⟩
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp
    omega
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp0
  have hroot := norm_algHom_root p hp0 φ
  have h1 := (norm_algHom_le_coeffNorm p hp0 φ _).trans (h p (le_of_max_le_left hp) hev)
  have h2 : ‖φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)‖ ≤
      ∑ e ∈ P.coeff.support, |(P.coeff e : ℝ)| :=
    norm_algHom_laurent_eval₂_le φ (rootUnit p) hroot P
  have h3 : ‖φ (cyclicSum p β f)‖ ≤ K := by
    unfold cyclicSum
    rw [algHom_smul_sum_finsum_zpow p hp0 φ (rootUnit p) rfl (2 * (β : ℤ))
      (fun α : Fin (2 * β) => ((α : ℕ) : ℤ)) f fun α => ⟨(hf α).1, (hf α).2.1⟩]
    exact hK p hp0 _ hroot
  rw [map_sub, map_sub] at h1
  have h4 : ‖φ (toReal p (x p))‖ ≤ ‖φ (toReal p (x p)) -
      φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P) - φ (cyclicSum p β f)‖ +
      ‖φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)‖ +
      ‖φ (cyclicSum p β f)‖ := by
    have e1 := norm_sub_norm_le (φ (toReal p (x p)) -
      φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P)) (φ (cyclicSum p β f))
    have e2 := norm_sub_norm_le (φ (toReal p (x p)))
      (φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P))
    linarith
  have h5 : C / p ≤ |C| := by
    refine (div_le_div_of_nonneg_right (le_abs_self C) (by linarith)).trans ?_
    exact div_le_self (abs_nonneg C) hpR
  linarith

end HasCyclicExpansion

section PolynomialOfExpansion

/-- The polynomial of a sequence with a cyclic expansion is the polynomial of a cyclic expansion
of the sequence. -/
theorem HasCyclicExpansion.hasCyclicExpansionWith_polynomial
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (h : HasCyclicExpansion x) :
    HasCyclicExpansionWith x (polynomial x) := by
  unfold polynomial
  rw [dif_pos h]
  exact h.choose_spec

/-- The polynomial of a sequence is the polynomial of each of its cyclic expansions: the
polynomial taken in the definition is the only one. -/
theorem HasCyclicExpansionWith.polynomial_eq {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P : LaurentPolynomial ℤ} (h : HasCyclicExpansionWith x P) : polynomial x = P :=
  (HasCyclicExpansion.hasCyclicExpansionWith_polynomial ⟨P, h⟩).unique h

/-- A sequence has a cyclic expansion whose polynomial is `P` exactly when it has a cyclic
expansion and its polynomial is `P`. -/
theorem hasCyclicExpansionWith_iff_polynomial_eq
    (x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)) (P : LaurentPolynomial ℤ) :
    HasCyclicExpansionWith x P ↔ HasCyclicExpansion x ∧ polynomial x = P :=
  ⟨fun h => ⟨⟨P, h⟩, h.polynomial_eq⟩, fun ⟨h, hP⟩ => hP ▸ h.hasCyclicExpansionWith_polynomial⟩

/-- The polynomial of a sequence without cyclic expansion is `0`. -/
theorem polynomial_of_not_hasCyclicExpansion {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (h : ¬ HasCyclicExpansion x) : polynomial x = 0 := by
  unfold polynomial
  rw [dif_neg h]

/-- Value: the polynomial of the constant sequence `1` is `1`. -/
theorem polynomial_one : polynomial (fun _ => 1) = 1 :=
  hasCyclicExpansionWith_one.polynomial_eq

/-- Value: the polynomial of the sequence `A ∈ ℚ[A]/(φ_{2p}(A))` is `T`. -/
theorem polynomial_root :
    polynomial (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ)) = LaurentPolynomial.T 1 :=
  hasCyclicExpansionWith_root.polynomial_eq

/-- Value: the polynomial of the sequence `-A ^ 2 - A ^ (-2)`, the value of a trivial loop,
written with `A ^ (-2) = A ^ (2p - 2)`, is `-T ^ 2 - T ^ (-2)`. -/
theorem polynomial_loop :
    polynomial (fun p => -(AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ 2 +
      AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 2))) =
      -(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) :=
  hasCyclicExpansionWith_loop.polynomial_eq

/-- Value: the polynomial of the sequence `1/p` is `0`. -/
theorem polynomial_inv_natCast :
    polynomial (fun p => AdjoinRoot.of (cyclotomic (2 * p) ℚ) (1 / (p : ℚ))) = 0 :=
  hasCyclicExpansionWith_inv_natCast.polynomial_eq

/-- Value: the polynomial of the sequence `hatSeq`, whose cyclic expansion consists of a sum over
`ℤ`, is `0`. -/
theorem polynomial_hatSeq : polynomial hatSeq = 0 :=
  hasCyclicExpansionWith_hatSeq.polynomial_eq

/-- Value outside the domain: the sequence `p`, which has no cyclic expansion, gets the
polynomial `0`. -/
theorem polynomial_natCast :
    polynomial (fun p => (p : AdjoinRoot (cyclotomic (2 * p) ℚ))) = 0 :=
  polynomial_of_not_hasCyclicExpansion not_hasCyclicExpansion_natCast

/-- Non-value: the polynomial of the constant sequence `1` is not `-1`; the sign counts. -/
theorem polynomial_one_ne_neg_one : polynomial (fun _ => 1) ≠ -1 := fun h =>
  not_hasCyclicExpansionWith_one_neg_one
    (h ▸ hasCyclicExpansion_one.hasCyclicExpansionWith_polynomial)

/-- Non-value: the polynomial of the sequence `A` is not `T⁻¹`; the polynomial is evaluated at
`A`, not at `A⁻¹`. -/
theorem polynomial_root_ne_T_neg_one :
    polynomial (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ)) ≠ LaurentPolynomial.T (-1) :=
  fun h => not_hasCyclicExpansionWith_root_T_neg_one
    (h ▸ hasCyclicExpansion_root.hasCyclicExpansionWith_polynomial)

/-- The polynomial depends on the values at large even `p` only. -/
theorem polynomial_congr {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (p₁ : ℕ)
    (hxy : ∀ p : ℕ, p₁ ≤ p → Even p → x p = y p) : polynomial x = polynomial y := by
  by_cases hx : HasCyclicExpansion x
  · exact (((hasCyclicExpansionWith_congr _ p₁ hxy).mp
      hx.hasCyclicExpansionWith_polynomial).polynomial_eq).symm
  · rw [polynomial_of_not_hasCyclicExpansion hx, polynomial_of_not_hasCyclicExpansion
      fun hy => hx ((hasCyclicExpansion_congr p₁ hxy).mpr hy)]

/-- The polynomial of a sequence gives the limits of its evaluations at the roots of unity
(Theorem 1.1 of Marché and Santharoubane): for a sequence `x` with a cyclic expansion there is a
finite set `Ω` such that, for every `u` of modulus one outside `Ω`, the evaluations of `x p` at the
primitive `2p`-th roots of unity `φ(A)` tend to the value at `u` of the polynomial of `x`, as `p`
tends to infinity along the even integers and `φ(A)` tends to `u`. -/
theorem HasCyclicExpansion.exists_forall_norm_algHom_sub_polynomial_lt
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (h : HasCyclicExpansion x) :
    ∃ Ω : Finset ℂ, ∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 → (u : ℂ) ∉ Ω → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
        ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
          ‖φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) - u‖ < δ →
            ‖φ (toReal p (x p)) -
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u (polynomial x)‖ < ε :=
  h.hasCyclicExpansionWith_polynomial.exists_forall_norm_algHom_sub_lt

/-- The analytic half of Theorem 1.6 of Marché and Santharoubane: if the polynomial of a sequence
`x` with a cyclic expansion is neither zero nor a unit of `ℤ[A, A⁻¹]`, then for every large even
`p` some evaluation of `x p` at a primitive `2p`-th root of unity has modulus greater than `1`. -/
theorem HasCyclicExpansion.exists_one_lt_norm_algHom
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (h : HasCyclicExpansion x)
    (h0 : polynomial x ≠ 0) (hu : ¬ IsUnit (polynomial x)) :
    ∃ p₁ : ℕ, ∀ p : ℕ, p₁ ≤ p → Even p →
      ∃ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ, 1 < ‖φ (toReal p (x p))‖ :=
  h.hasCyclicExpansionWith_polynomial.exists_one_lt_norm_algHom h0 hu

end PolynomialOfExpansion

section Closure

/-- Multiplication by an integer power of `A` is an isometry. -/
theorem coeffNorm_zpow_mul (p : ℕ) (hp : p ≠ 0) (s : ℤ)
    (y : AdjoinRoot (cyclotomic (2 * p) ℝ)) :
    coeffNorm p (((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) * y) = coeffNorm p y := by
  have hpow : ∀ n : ℕ,
      coeffNorm p (AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ n * y) = coeffNorm p y := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, coeffNorm_root_mul p hp, ih]
  rw [coe_zpow_of_coe_eq_root p hp (rootUnit p) rfl s, smul_mul_assoc, coeffNorm_smul, hpow,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Value: for `p ≠ 0` every integer power of `A` has norm `1`. -/
theorem coeffNorm_zpow (p : ℕ) (hp : p ≠ 0) (s : ℤ) :
    coeffNorm p ((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) = 1 := by
  have h := coeffNorm_zpow_mul p hp s 1
  rwa [mul_one, coeffNorm_one p hp] at h

/-- The sums over `ℤ` are additive in the maps `f_α`. -/
theorem cyclicSum_add (p β : ℕ) (f g : Fin (2 * β) → ℝ → ℝ) (hf : ∀ α, f α ∈ classC)
    (hg : ∀ α, g α ∈ classC) :
    cyclicSum p β (fun α t => f α t + g α t) = cyclicSum p β f + cyclicSum p β g := by
  unfold cyclicSum
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← finsum_add_distrib (finite_support_smul_zpow p (hf α) _ _)
    (finite_support_smul_zpow p (hg α) _ _)]
  exact finsum_congr fun n => add_smul _ _ _

/-- The sums over `ℤ` of the zero maps are `0`. -/
theorem cyclicSum_zero_fun (p β : ℕ) : cyclicSum p β (fun _ _ => 0) = 0 := by
  simp [cyclicSum]

/-- The sums over `ℤ` of a cyclic expansion, multiplied by `A ^ s`, as one sum over the
exponents: for `β ≠ 0` an exponent `k = 2βn + α + s` determines `n = (k - s) / 2β` and
`α = (k - s) % 2β`, so that the product is
`(1/p) ∑_{k ∈ ℤ} f_{(k - s) % 2β}(((k - s) / 2β)/p) A ^ k`. -/
theorem zpow_mul_cyclicSum_eq_finsum (p β : ℕ) [NeZero (2 * β)] (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) (s : ℤ) :
    ((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * cyclicSum p β f =
      (1 / (p : ℝ)) • ∑ᶠ k : ℤ,
        f (Int.divModEquiv (2 * β) (k - s)).2 ((((k - s) / ((2 * β : ℕ) : ℤ) : ℤ) : ℝ) / p) •
          ((rootUnit p ^ k : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
            AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
  unfold cyclicSum
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  have h1 : ∀ α : Fin (2 * β),
      ((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * ∑ᶠ n : ℤ, f α (n / p) •
          ((rootUnit p ^ (2 * β * n + α) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
            AdjoinRoot (cyclotomic (2 * p) ℝ)) =
      ∑ᶠ n : ℤ, f α (n / p) •
          ((rootUnit p ^ (2 * β * n + α + s) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
            AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
    intro α
    rw [mul_finsum' _ _ (finite_support_smul_zpow p (hf α) _ _)]
    refine finsum_congr fun n => ?_
    rw [mul_smul_comm, ← Units.val_mul, ← zpow_add, add_comm s]
  simp_rw [h1]
  rw [sum_finsum_eq_finsum_divMod (2 * β) (fun α n => f α (n / p) •
      ((rootUnit p ^ (2 * β * n + α + s) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)))
    (fun α => by
      have h := finite_support_smul_zpow p (hf α) (2 * β) (α + s)
      simpa only [add_assoc] using h),
    ← finsum_comp_equiv (Equiv.subRight s)]
  refine finsum_congr fun k => ?_
  have hk : 2 * (β : ℤ) * (Int.divModEquiv (2 * β) (k - s)).1 +
      (((Int.divModEquiv (2 * β) (k - s)).2 : ℕ) : ℤ) + s = k := by
    rw [coe_divModEquiv_snd]
    have h2 := Int.mul_ediv_add_emod (k - s) ((2 * β : ℕ) : ℤ)
    have h3 : (Int.divModEquiv (2 * β) (k - s)).1 = (k - s) / ((2 * β : ℕ) : ℤ) := rfl
    rw [h3]
    push_cast at h2 ⊢
    linarith
  show f (Int.divModEquiv (2 * β) (k - s)).2 (((Int.divModEquiv (2 * β) (k - s)).1 : ℝ) / p) •
      ((rootUnit p ^ (2 * (β : ℤ) * (Int.divModEquiv (2 * β) (k - s)).1 +
        (((Int.divModEquiv (2 * β) (k - s)).2 : ℕ) : ℤ) + s) :
          (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) : AdjoinRoot (cyclotomic (2 * p) ℝ)) = _
  rw [hk]
  rfl

/-- The sums over `ℤ` of a cyclic expansion as one sum over the exponents: for `β ≠ 0` the
exponent `k = 2βn + α` determines `n = k / 2β` and `α = k % 2β`, so that the sum is
`(1/p) ∑_{k ∈ ℤ} f_{k % 2β}((k / 2β)/p) A ^ k`. -/
theorem cyclicSum_eq_finsum (p β : ℕ) [NeZero (2 * β)] (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) :
    cyclicSum p β f = (1 / (p : ℝ)) • ∑ᶠ k : ℤ,
      f (Int.divModEquiv (2 * β) k).2 (((k / ((2 * β : ℕ) : ℤ) : ℤ) : ℝ) / p) •
        ((rootUnit p ^ k : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
          AdjoinRoot (cyclotomic (2 * p) ℝ)) := by
  have h := zpow_mul_cyclicSum_eq_finsum p β f hf 0
  simpa only [zpow_zero, Units.val_one, one_mul, sub_zero] using h

/-- Multiplication by a power of `A` (Proposition 2.1 of Marché and Santharoubane, proof): for
maps `f_α` in `classC` and an integer `s`, the sums over `ℤ` multiplied by `A ^ s` are, up to
`O(1/p)`, the sums for the maps `g_α = f_{α - s}`, the index being read modulo `2β`. -/
theorem exists_coeffNorm_zpow_mul_cyclicSum_sub_le (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) (s : ℤ) :
    ∃ (g : Fin (2 * β) → ℝ → ℝ) (C : ℝ), (∀ α, g α ∈ classC) ∧ ∀ p : ℕ, p ≠ 0 →
      coeffNorm p (((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * cyclicSum p β f - cyclicSum p β g) ≤ C / p := by
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · exact ⟨f, 0, hf, fun p _ => by
      rw [cyclicSum_zero, mul_zero, sub_zero, coeffNorm_zero, zero_div]⟩
  have : NeZero (2 * β) := ⟨by omega⟩
  have hm : 2 * β ≠ 0 := by omega
  obtain ⟨L, R, hL0, hL, hR⟩ := exists_lipschitz_bound_of_piecewise_eval f hf
  refine ⟨fun α => f (Int.divModEquiv (2 * β) (((α : ℕ) : ℤ) - s)).2,
    (2 * (2 * β * (R + 1) + s.natAbs) + 1 : ℕ) * (L * s.natAbs), fun α => hf _, fun p hp => ?_⟩
  rw [zpow_mul_cyclicSum_eq_finsum p β f hf s, cyclicSum_eq_finsum p β _ (fun α => hf _)]
  have hidx : ∀ k : ℤ, (Int.divModEquiv (2 * β)
      ((((Int.divModEquiv (2 * β) k).2 : ℕ) : ℤ) - s)).2 = (Int.divModEquiv (2 * β) (k - s)).2 :=
    fun k => divModEquiv_snd_eq (2 * β) (by rw [coe_divModEquiv_snd, Int.emod_sub_emod])
  simp_rw [hidx]
  refine apply_smul_finsum_sub_le (coeffNorm p) (coeffNorm_zero p) (coeffNorm_add_le p hp)
    (coeffNorm_smul p) _ (fun k => (coeffNorm_zpow p hp k).le) f hL0 hL hR p hp
    (fun k => (Int.divModEquiv (2 * β) (k - s)).2) (fun k => (k - s) / ((2 * β : ℕ) : ℤ))
    (fun k => k / ((2 * β : ℕ) : ℤ)) s.natAbs (2 * β) s.natAbs (fun k => ?_) (fun k hk => ?_)
    (fun k hk => ?_)
  · rw [Int.natCast_natAbs]
    exact abs_sub_ediv_sub_ediv_le hm k s
  · have h1 := abs_le_of_abs_ediv_le hm (a := k - s) (B := R * p) (by exact_mod_cast hk)
    have h2 : |k| ≤ |k - s| + |s| := by
      have := abs_add_le (k - s) s
      rwa [sub_add_cancel] at this
    rw [Int.natCast_natAbs]
    push_cast at h1 ⊢
    linarith
  · have h1 := abs_le_of_abs_ediv_le hm (a := k) (B := R * p) (by exact_mod_cast hk)
    have h2 : (0 : ℤ) ≤ |s| := abs_nonneg s
    push_cast at h1 ⊢
    linarith

/-- Change of `β` (Proposition 2.1 of Marché and Santharoubane, proof): for maps `f_α` in
`classC`, the sums over `ℤ` with `β` are, up to `O(1/p)`, sums over `ℤ` with any non-zero multiple
`β'` of `β`, for the maps `g_{α'}(t) = f_{α' % 2β}((β'/β) t)`; for `β = 0` the sums are `0`. -/
theorem exists_coeffNorm_cyclicSum_sub_cyclicSum_le (β β' : ℕ) (h : β = 0 ∨ (β ∣ β' ∧ β' ≠ 0))
    (f : Fin (2 * β) → ℝ → ℝ) (hf : ∀ α, f α ∈ classC) :
    ∃ (g : Fin (2 * β') → ℝ → ℝ) (C : ℝ), (∀ α, g α ∈ classC) ∧ ∀ p : ℕ, p ≠ 0 →
      coeffNorm p (cyclicSum p β f - cyclicSum p β' g) ≤ C / p := by
  rcases h with rfl | ⟨⟨δ, rfl⟩, hβ'⟩
  · exact ⟨fun _ _ => 0, 0, fun _ => zero_mem_classC, fun p _ => by
      rw [cyclicSum_zero, cyclicSum_zero_fun, sub_zero, coeffNorm_zero, zero_div]⟩
  have hβ : β ≠ 0 := fun h0 => hβ' (by rw [h0, zero_mul])
  have hδ : δ ≠ 0 := fun h0 => hβ' (by rw [h0, mul_zero])
  have hδR : (0 : ℝ) < δ := by exact_mod_cast Nat.pos_of_ne_zero hδ
  have : NeZero (2 * β) := ⟨by omega⟩
  have : NeZero (2 * (β * δ)) := ⟨by omega⟩
  have hm : 2 * β ≠ 0 := by omega
  have hm' : 2 * (β * δ) ≠ 0 := by omega
  have hcast : ((2 * (β * δ) : ℕ) : ℤ) = ((2 * β : ℕ) : ℤ) * (δ : ℤ) := by push_cast; ring
  obtain ⟨L, R, hL0, hL, hR⟩ := exists_lipschitz_bound_of_piecewise_eval f hf
  have hg : ∀ α : Fin (2 * (β * δ)),
      (fun t : ℝ => f (Int.divModEquiv (2 * β) ((α : ℕ) : ℤ)).2 (δ * t)) ∈ classC :=
    fun α => comp_mul_mem_classC (hf _) hδR
  refine ⟨fun α t => f (Int.divModEquiv (2 * β) ((α : ℕ) : ℤ)).2 (δ * t),
    (2 * (2 * (β * δ) * (R + 1) + 0) + 1 : ℕ) * (L * δ), hg, fun p hp => ?_⟩
  rw [cyclicSum_eq_finsum p β f hf, cyclicSum_eq_finsum p (β * δ) _ hg]
  have hidx : ∀ k : ℤ, (Int.divModEquiv (2 * β)
      (((Int.divModEquiv (2 * (β * δ)) k).2 : ℕ) : ℤ)).2 = (Int.divModEquiv (2 * β) k).2 :=
    fun k => divModEquiv_snd_eq (2 * β) (by
      rw [coe_divModEquiv_snd, hcast]
      exact Int.emod_emod_of_dvd k (dvd_mul_right _ _))
  have harg : ∀ k : ℤ, (δ : ℝ) * (((k / ((2 * (β * δ) : ℕ) : ℤ) : ℤ) : ℝ) / p) =
      (((δ : ℤ) * (k / ((2 * (β * δ) : ℕ) : ℤ)) : ℤ) : ℝ) / p := by
    intro k
    push_cast
    ring
  simp_rw [hidx, harg]
  refine apply_smul_finsum_sub_le (coeffNorm p) (coeffNorm_zero p) (coeffNorm_add_le p hp)
    (coeffNorm_smul p) _ (fun k => (coeffNorm_zpow p hp k).le) f hL0 hL hR p hp
    (fun k => (Int.divModEquiv (2 * β) k).2) (fun k => k / ((2 * β : ℕ) : ℤ))
    (fun k => (δ : ℤ) * (k / ((2 * (β * δ) : ℕ) : ℤ))) δ (2 * (β * δ)) 0 (fun k => ?_)
    (fun k hk => ?_) (fun k hk => ?_)
  · rw [hcast]
    exact abs_ediv_sub_mul_ediv_le hδ k
  · have h1 := abs_le_of_abs_ediv_le hm (a := k) (B := R * p) (by exact_mod_cast hk)
    have h2 : ((2 * β : ℕ) : ℤ) * ((R * p : ℕ) + 1) ≤
        ((2 * (β * δ) : ℕ) : ℤ) * ((R * p : ℕ) + 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 2 * β ≤ 2 * (β * δ) := by
        have := Nat.le_mul_of_pos_right β (Nat.pos_of_ne_zero hδ)
        omega
      exact_mod_cast this
    push_cast at h1 h2 ⊢
    linarith
  · have h0 : |k / ((2 * (β * δ) : ℕ) : ℤ)| ≤ ((R * p : ℕ) : ℤ) := by
      have h3 : |k / ((2 * (β * δ) : ℕ) : ℤ)| ≤ |(δ : ℤ) * (k / ((2 * (β * δ) : ℕ) : ℤ))| := by
        rw [abs_mul, Nat.abs_cast]
        have h4 : (1 : ℤ) ≤ δ := by exact_mod_cast Nat.pos_of_ne_zero hδ
        exact le_mul_of_one_le_left (abs_nonneg _) h4
      exact h3.trans (by exact_mod_cast hk)
    have h1 := abs_le_of_abs_ediv_le hm' (a := k) (B := R * p) h0
    push_cast at h1 ⊢
    linarith

/-- The power `A ^ (2p)` is `1` in `ℝ[A]/(φ_{2p}(A))`, for `p ≠ 0`. -/
theorem rootUnit_zpow_two_mul (p : ℕ) (hp : p ≠ 0) : rootUnit p ^ (2 * (p : ℤ)) = 1 := by
  apply Units.ext
  rw [show (2 * (p : ℤ)) = ((p * 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_one, pow_mul]
  have h1 : ((rootUnit p : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root _ := rfl
  rw [h1, root_pow_eq_neg_one p hp]
  norm_num

/-- Cyclic expansions are stable under multiplication by the powers of `A`: if `x` has a cyclic
expansion with polynomial `P`, a sequence `y` with `y p = A ^ s x p` in `ℝ[A]/(φ_{2p}(A))`, for
all large even `p`, has a cyclic expansion with polynomial `T ^ s P`. -/
theorem HasCyclicExpansionWith.of_toReal_eq_zpow_mul
    {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} {P : LaurentPolynomial ℤ}
    (h : HasCyclicExpansionWith x P) (s : ℤ) (p₁ : ℕ)
    (hy : ∀ p : ℕ, p₁ ≤ p → Even p → toReal p (y p) =
      ((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * toReal p (x p)) :
    HasCyclicExpansionWith y (LaurentPolynomial.T s * P) := by
  obtain ⟨β, f, C, p₀, hf, hb⟩ := h
  obtain ⟨g, C₁, hg, hs⟩ := exists_coeffNorm_zpow_mul_cyclicSum_sub_le β f hf s
  refine ⟨β, g, C + C₁, max (max p₀ p₁) 1, hg, fun p hp hev => ?_⟩
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp
    omega
  have hp₀ : p₀ ≤ p := le_trans (le_max_left _ _) (le_of_max_le_left hp)
  have hp₁ : p₁ ≤ p := le_trans (le_max_right _ _) (le_of_max_le_left hp)
  have heq : toReal p (y p) -
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) (LaurentPolynomial.T s * P) -
        cyclicSum p β g =
      ((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * (toReal p (x p) -
          LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P - cyclicSum p β f) +
      (((rootUnit p ^ s : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ)) * cyclicSum p β f - cyclicSum p β g) := by
    rw [hy p hp₁ hev, map_mul, LaurentPolynomial.eval₂_T]
    ring
  rw [heq, add_div]
  refine (coeffNorm_add_le p hp0 _ _).trans (add_le_add ?_ (hs p hp0))
  rw [coeffNorm_zpow_mul p hp0]
  exact hb p hp₀ hev

/-- Cyclic expansions are stable under multiplication by `A` (Proposition 2.1 of Marché and
Santharoubane, proof): if `x` has a cyclic expansion with polynomial `P`, the sequence `A x` has
one with polynomial `T P`; the maps `f_α` move to the next offset `α`. -/
theorem HasCyclicExpansionWith.root_mul {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P : LaurentPolynomial ℤ} (h : HasCyclicExpansionWith x P) :
    HasCyclicExpansionWith (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) * x p)
      (LaurentPolynomial.T 1 * P) :=
  h.of_toReal_eq_zpow_mul 1 0 fun p _ _ => by
    rw [map_mul, zpow_one]
    congr 1
    exact AdjoinRoot.map_root _ _ _ _

/-- Cyclic expansions are stable under multiplication by `A⁻¹`, written `A ^ (2p - 1)`
(Proposition 2.1 of Marché and Santharoubane, proof): if `x` has a cyclic expansion with
polynomial `P`, the sequence `A⁻¹ x` has one with polynomial `T⁻¹ P`. -/
theorem HasCyclicExpansionWith.root_pow_mul {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P : LaurentPolynomial ℤ} (h : HasCyclicExpansionWith x P) :
    HasCyclicExpansionWith
      (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 1) * x p)
      (LaurentPolynomial.T (-1) * P) :=
  h.of_toReal_eq_zpow_mul (-1) 1 fun p hp _ => by
    have hp0 : p ≠ 0 := by omega
    have hroot : toReal p (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) =
        AdjoinRoot.root (cyclotomic (2 * p) ℝ) := AdjoinRoot.map_root _ _ _ _
    have hinv : rootUnit p ^ (-1 : ℤ) = rootUnit p ^ (((2 * p - 1 : ℕ) : ℕ) : ℤ) := by
      have h1 : (((2 * p - 1 : ℕ) : ℕ) : ℤ) = -1 + 2 * (p : ℤ) := by omega
      rw [h1, zpow_add, rootUnit_zpow_two_mul p hp0, mul_one]
    rw [map_mul, map_pow, hroot, hinv, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl

/-- Cyclic expansions are stable under sums (Proposition 2.1 of Marché and Santharoubane, proof):
if `x` and `y` have cyclic expansions with polynomials `P` and `Q`, the sequence `x + y` has one
with polynomial `P + Q`; the two expansions are first written with a common `β`. -/
theorem HasCyclicExpansionWith.add {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P Q : LaurentPolynomial ℤ} (hx : HasCyclicExpansionWith x P)
    (hy : HasCyclicExpansionWith y Q) : HasCyclicExpansionWith (fun p => x p + y p) (P + Q) := by
  obtain ⟨β₁, f₁, C₁, p₁, hf₁, hb₁⟩ := hx
  obtain ⟨β₂, f₂, C₂, p₂, hf₂, hb₂⟩ := hy
  have hβ' : max β₁ 1 * max β₂ 1 ≠ 0 :=
    Nat.mul_ne_zero (by have := le_max_right β₁ 1; omega) (by have := le_max_right β₂ 1; omega)
  obtain ⟨g₁, D₁, hg₁, hd₁⟩ := exists_coeffNorm_cyclicSum_sub_cyclicSum_le β₁
    (max β₁ 1 * max β₂ 1) (by
      by_cases h : β₁ = 0
      · exact Or.inl h
      · refine Or.inr ⟨?_, hβ'⟩
        rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr h)]
        exact dvd_mul_right _ _) f₁ hf₁
  obtain ⟨g₂, D₂, hg₂, hd₂⟩ := exists_coeffNorm_cyclicSum_sub_cyclicSum_le β₂
    (max β₁ 1 * max β₂ 1) (by
      by_cases h : β₂ = 0
      · exact Or.inl h
      · refine Or.inr ⟨?_, hβ'⟩
        rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr h)]
        exact dvd_mul_left _ _) f₂ hf₂
  refine ⟨max β₁ 1 * max β₂ 1, fun α t => g₁ α t + g₂ α t, C₁ + C₂ + D₁ + D₂,
    max (max p₁ p₂) 1, fun α => add_mem_classC (hg₁ α) (hg₂ α), fun p hp hev => ?_⟩
  have hp0 : p ≠ 0 := by
    have := le_of_max_le_right hp
    omega
  have hp₁ : p₁ ≤ p := le_trans (le_max_left _ _) (le_of_max_le_left hp)
  have hp₂ : p₂ ≤ p := le_trans (le_max_right _ _) (le_of_max_le_left hp)
  have heq : toReal p (x p + y p) -
      LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) (P + Q) -
        cyclicSum p (max β₁ 1 * max β₂ 1) (fun α t => g₁ α t + g₂ α t) =
      (toReal p (x p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) P -
          cyclicSum p β₁ f₁) +
        (toReal p (y p) - LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) Q -
          cyclicSum p β₂ f₂) +
        (cyclicSum p β₁ f₁ - cyclicSum p (max β₁ 1 * max β₂ 1) g₁) +
        (cyclicSum p β₂ f₂ - cyclicSum p (max β₁ 1 * max β₂ 1) g₂) := by
    rw [cyclicSum_add p _ g₁ g₂ hg₁ hg₂, map_add, map_add]
    abel
  rw [heq, add_div, add_div, add_div]
  refine (coeffNorm_add_le p hp0 _ _).trans (add_le_add ?_ (hd₂ p hp0))
  refine (coeffNorm_add_le p hp0 _ _).trans (add_le_add ?_ (hd₁ p hp0))
  exact (coeffNorm_add_le p hp0 _ _).trans (add_le_add (hb₁ p hp₁ hev) (hb₂ p hp₂ hev))

/-- The Kauffman relation for cyclic expansions (Proposition 2.1 of Marché and Santharoubane):
if `x` and `y` have cyclic expansions with polynomials `P` and `Q`, the sequence `A x + A⁻¹ y`,
with `A⁻¹` written `A ^ (2p - 1)`, has a cyclic expansion with polynomial `T P + T⁻¹ Q`. -/
theorem HasCyclicExpansionWith.root_mul_add_root_pow_mul
    {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} {P Q : LaurentPolynomial ℤ}
    (hx : HasCyclicExpansionWith x P) (hy : HasCyclicExpansionWith y Q) :
    HasCyclicExpansionWith
      (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) * x p +
        AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 1) * y p)
      (LaurentPolynomial.T 1 * P + LaurentPolynomial.T (-1) * Q) :=
  hx.root_mul.add hy.root_pow_mul

/-- A sequence with a cyclic expansion, multiplied by `A`, has a cyclic expansion. -/
theorem HasCyclicExpansion.root_mul {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (h : HasCyclicExpansion x) :
    HasCyclicExpansion (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) * x p) :=
  let ⟨_, hP⟩ := h
  ⟨_, hP.root_mul⟩

/-- A sequence with a cyclic expansion, multiplied by `A⁻¹ = A ^ (2p - 1)`, has a cyclic
expansion. -/
theorem HasCyclicExpansion.root_pow_mul {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (h : HasCyclicExpansion x) :
    HasCyclicExpansion (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 1) * x p) :=
  let ⟨_, hP⟩ := h
  ⟨_, hP.root_pow_mul⟩

/-- The sum of two sequences with cyclic expansions has a cyclic expansion. -/
theorem HasCyclicExpansion.add {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (hx : HasCyclicExpansion x) (hy : HasCyclicExpansion y) :
    HasCyclicExpansion (fun p => x p + y p) :=
  let ⟨_, hP⟩ := hx
  let ⟨_, hQ⟩ := hy
  ⟨_, hP.add hQ⟩

/-- The polynomial of `A x` is `T` times the polynomial of `x`, for a sequence `x` with a cyclic
expansion. -/
theorem polynomial_root_mul {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (h : HasCyclicExpansion x) :
    polynomial (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) * x p) =
      LaurentPolynomial.T 1 * polynomial x :=
  h.hasCyclicExpansionWith_polynomial.root_mul.polynomial_eq

/-- The polynomial of `A⁻¹ x`, with `A⁻¹` written `A ^ (2p - 1)`, is `T⁻¹` times the polynomial
of `x`, for a sequence `x` with a cyclic expansion. -/
theorem polynomial_root_pow_mul {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (h : HasCyclicExpansion x) :
    polynomial (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 1) * x p) =
      LaurentPolynomial.T (-1) * polynomial x :=
  h.hasCyclicExpansionWith_polynomial.root_pow_mul.polynomial_eq

/-- The polynomial is additive on the sequences with cyclic expansions. -/
theorem polynomial_add {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (hx : HasCyclicExpansion x) (hy : HasCyclicExpansion y) :
    polynomial (fun p => x p + y p) = polynomial x + polynomial y :=
  (hx.hasCyclicExpansionWith_polynomial.add hy.hasCyclicExpansionWith_polynomial).polynomial_eq

/-- The Kauffman relation `P_{L×} = A P_{L∞} + A⁻¹ P_{L0}` (Proposition 2.1 of Marché and
Santharoubane): for sequences `x` and `y` with cyclic expansions, the polynomial of
`A x + A⁻¹ y`, with `A⁻¹` written `A ^ (2p - 1)`, is `T` times the polynomial of `x` plus `T⁻¹`
times the polynomial of `y`. -/
theorem polynomial_root_mul_add_root_pow_mul
    {x y : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (hx : HasCyclicExpansion x)
    (hy : HasCyclicExpansion y) :
    polynomial (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) * x p +
        AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 1) * y p) =
      LaurentPolynomial.T 1 * polynomial x + LaurentPolynomial.T (-1) * polynomial y :=
  (hx.hasCyclicExpansionWith_polynomial.root_mul_add_root_pow_mul
    hy.hasCyclicExpansionWith_polynomial).polynomial_eq

/-- Value of the Kauffman relation on a kink: for `x` the value `-A ^ 2 - A ^ (-2)` of a trivial
loop and `y = 1`, the sequence `A x + A⁻¹ y` has the polynomial `-T ^ 3`, the factor of a twist
of the band. -/
theorem polynomial_kink :
    polynomial (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) *
        -(AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ 2 +
          AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 2)) +
        AdjoinRoot.root (cyclotomic (2 * p) ℚ) ^ (2 * p - 1) * 1) = -LaurentPolynomial.T 3 := by
  rw [polynomial_root_mul_add_root_pow_mul hasCyclicExpansion_loop hasCyclicExpansion_one,
    polynomial_loop, polynomial_one, mul_one, mul_neg, mul_add, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add]
  norm_num

/-- Example with the offset `α = 1`: the maps `f_0 = 0` and `f_1`, the narrow hat map, are in
`classC`, and in `ℝ[A]/(φ_{2p}(A))` the sequence `A hatSeq` is their sum over `ℤ` with `β = 1`,
whose terms are `f_1(n/p) A ^ (2n + 1)`. -/
theorem toReal_root_mul_hatSeq :
    (∀ α : Fin (2 * 1),
      (fun t : ℝ => if (α : ℕ) = 1 then max 0 (1 - |8 * t|) else 0) ∈ classC) ∧
    ∀ p : ℕ, p ≠ 0 → toReal p (AdjoinRoot.root (cyclotomic (2 * p) ℚ) * hatSeq p) =
      cyclicSum p 1 (fun α t => if (α : ℕ) = 1 then max 0 (1 - |8 * t|) else 0) := by
  refine ⟨fun α => ?_, fun p hp => ?_⟩
  · by_cases h : (α : ℕ) = 1
    · simp only [h, if_true]
      exact comp_mul_mem_classC hat_mem_classC (by norm_num)
    · simp only [h, if_false]
      exact zero_mem_classC
  have hroot : toReal p (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) =
      AdjoinRoot.root (cyclotomic (2 * p) ℝ) := AdjoinRoot.map_root _ _ _ _
  have hfin : (Function.support fun n : ℤ => max (0 : ℝ) (1 - |8 * ((n : ℝ) / p)|) •
      ((rootUnit p ^ (2 * n) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ))).Finite := by
    have h := finite_support_smul_zpow p
      (comp_mul_mem_classC hat_mem_classC (by norm_num : (0 : ℝ) < 8)) 2 0
    simpa only [add_zero] using h
  rw [map_mul, hroot, toReal_hatSeq p hp, cyclicSum_one_ite]
  unfold cyclicSum
  rw [sum_fin_two_ite_one_finsum (fun n : ℤ => max (0 : ℝ) (1 - |8 * ((n : ℝ) / p)|)),
    mul_smul_comm, mul_finsum' _ _ hfin]
  congr 1
  refine finsum_congr fun n => ?_
  rw [mul_smul_comm]
  congr 1
  show ((rootUnit p : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) * _ = _
  rw [← Units.val_mul, ← zpow_one_add]
  congr 2
  push_cast
  ring

/-- Example with the offset `α = 1`: the sequence `A hatSeq` has a cyclic expansion with
polynomial `0`, with `β = 1`, `f_0 = 0` and `f_1` the narrow hat map. -/
theorem hasCyclicExpansionWith_root_mul_hatSeq :
    HasCyclicExpansionWith (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) * hatSeq p) 0 :=
  ⟨1, fun α t => if (α : ℕ) = 1 then max 0 (1 - |8 * t|) else 0, 0, 1,
    toReal_root_mul_hatSeq.1, fun p hp _ => by
      rw [toReal_root_mul_hatSeq.2 p (by omega), map_zero, sub_zero, sub_self, coeffNorm_zero,
        zero_div]⟩

/-- Example with the offset `α = 1`: the sequence `A hatSeq` has a cyclic expansion. -/
theorem hasCyclicExpansion_root_mul_hatSeq :
    HasCyclicExpansion (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) * hatSeq p) :=
  ⟨0, hasCyclicExpansionWith_root_mul_hatSeq⟩

/-- Value: the polynomial of the sequence `A hatSeq` is `0`. -/
theorem polynomial_root_mul_hatSeq :
    polynomial (fun p => AdjoinRoot.root (cyclotomic (2 * p) ℚ) * hatSeq p) = 0 :=
  hasCyclicExpansionWith_root_mul_hatSeq.polynomial_eq

/-- Example and value at `p = 2` with the offset `α = 1`, where `ℝ[A]/(A ^ 2 + 1) = ℂ` and
`A = i`: the maps `f_0 = 0` and `f_1`, the hat map centred at `1/2`, are in `classC`, and for
`β = 1` the only non-zero term of their sum over `ℤ` is `f_1(1/2) A ^ (2 + 1)`, so that the sum is
`(1/2) A ^ 3 = -(1/2) A`. -/
theorem cyclicSum_two_hat_offset :
    (∀ α : Fin (2 * 1),
      (fun t : ℝ => if (α : ℕ) = 1 then max 0 (1 - |2 * t - 1|) else 0) ∈ classC) ∧
    cyclicSum 2 1 (fun α t => if (α : ℕ) = 1 then max 0 (1 - |2 * t - 1|) else 0) =
      -((1 / 2 : ℝ) • AdjoinRoot.root (cyclotomic (2 * 2) ℝ)) := by
  refine ⟨fun α => ?_, ?_⟩
  · by_cases h : (α : ℕ) = 1
    · simp only [h, if_true]
      simpa only [sub_eq_add_neg] using
        comp_mul_mem_classC (comp_add_mem_classC hat_mem_classC (-1)) (by norm_num : (0 : ℝ) < 2)
    · simp only [h, if_false]
      exact zero_mem_classC
  · unfold cyclicSum
    rw [sum_fin_two_ite_one_finsum (fun n : ℤ => max (0 : ℝ) (1 - |2 * ((n : ℝ) / (2 : ℕ)) - 1|))]
    have hterm : ∀ n : ℤ, n ≠ 1 → max (0 : ℝ) (1 - |2 * ((n : ℝ) / (2 : ℕ)) - 1|) = 0 := by
      intro n hn
      refine max_eq_left ?_
      have h1 : (1 : ℝ) ≤ |(n : ℝ) - 1| := by
        have : (1 : ℤ) ≤ |n - 1| := Int.one_le_abs (sub_ne_zero.mpr hn)
        exact_mod_cast this
      have h2 : 2 * ((n : ℝ) / (2 : ℕ)) - 1 = (n : ℝ) - 1 := by push_cast; ring
      rw [h2]
      linarith
    rw [finsum_eq_single _ (1 : ℤ) fun n hn => by rw [hterm n hn, zero_smul]]
    have h1 : max (0 : ℝ) (1 - |2 * (((1 : ℤ) : ℝ) / (2 : ℕ)) - 1|) = 1 := by norm_num
    have h2 : ((rootUnit 2 ^ (2 * ((1 : ℕ) : ℤ) * (1 : ℤ) +
        (((⟨1, by norm_num⟩ : Fin (2 * 1)) : ℕ) : ℤ)) : (AdjoinRoot (cyclotomic (2 * 2) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * 2) ℝ)) = -AdjoinRoot.root (cyclotomic (2 * 2) ℝ) := by
      have he : (2 * ((1 : ℕ) : ℤ) * (1 : ℤ) + (((⟨1, by norm_num⟩ : Fin (2 * 1)) : ℕ) : ℤ)) =
          ((3 : ℕ) : ℤ) := by norm_num
      rw [he, zpow_natCast, Units.val_pow_eq_pow_val]
      show AdjoinRoot.root (cyclotomic (2 * 2) ℝ) ^ 3 = _
      rw [pow_succ, root_pow_eq_neg_one 2 (by norm_num), neg_one_mul]
    rw [h1, h2, one_smul, smul_neg]
    norm_num

end Closure

section Rates

/-- The estimate behind the stability under multiplication by `A` (Proposition 2.1 of Marché and
Santharoubane, proof): for maps `f_α` in `classC` the sums over `ℤ` satisfy
`(1 - A ^ (2β)) H_p(β, f) = O(1/p)`. -/
theorem exists_coeffNorm_one_sub_zpow_mul_cyclicSum_le (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) :
    ∃ C : ℝ, ∀ p : ℕ, p ≠ 0 →
      coeffNorm p ((1 - ((rootUnit p ^ (2 * (β : ℤ)) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
        AdjoinRoot (cyclotomic (2 * p) ℝ))) * cyclicSum p β f) ≤ C / p := by
  rcases Nat.eq_zero_or_pos β with rfl | hβ
  · exact ⟨0, fun p _ => by rw [cyclicSum_zero, mul_zero, coeffNorm_zero, zero_div]⟩
  have : NeZero (2 * β) := ⟨by omega⟩
  have hm : 2 * β ≠ 0 := by omega
  have hcast : (2 * (β : ℤ)) = ((2 * β : ℕ) : ℤ) := by push_cast; ring
  obtain ⟨L, R, hL0, hL, hR⟩ := exists_lipschitz_bound_of_piecewise_eval f hf
  refine ⟨(2 * (2 * β * (R + 1) + 2 * β) + 1 : ℕ) * (L * (2 * β : ℕ)), fun p hp => ?_⟩
  rw [sub_mul, one_mul, zpow_mul_cyclicSum_eq_finsum p β f hf (2 * (β : ℤ)),
    cyclicSum_eq_finsum p β f hf]
  have hidx : ∀ k : ℤ, (Int.divModEquiv (2 * β) (k - 2 * (β : ℤ))).2 =
      (Int.divModEquiv (2 * β) k).2 :=
    fun k => divModEquiv_snd_eq (2 * β) (by rw [hcast, Int.sub_emod_right])
  simp_rw [hidx]
  refine apply_smul_finsum_sub_le (coeffNorm p) (coeffNorm_zero p) (coeffNorm_add_le p hp)
    (coeffNorm_smul p) _ (fun k => (coeffNorm_zpow p hp k).le) f hL0 hL hR p hp
    (fun k => (Int.divModEquiv (2 * β) k).2) (fun k => k / ((2 * β : ℕ) : ℤ))
    (fun k => (k - 2 * (β : ℤ)) / ((2 * β : ℕ) : ℤ)) (2 * β) (2 * β) (2 * β) (fun k => ?_)
    (fun k hk => ?_) (fun k hk => ?_)
  · have h := abs_sub_ediv_sub_ediv_le hm k (2 * (β : ℤ))
    rw [abs_sub_comm] at h
    refine h.trans (le_of_eq ?_)
    rw [hcast, Nat.abs_cast]
  · have h1 := abs_le_of_abs_ediv_le hm (a := k) (B := R * p) (by exact_mod_cast hk)
    push_cast at h1 ⊢
    have h2 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
    linarith
  · have h1 := abs_le_of_abs_ediv_le hm (a := k - 2 * (β : ℤ)) (B := R * p)
      (by exact_mod_cast hk)
    have h2 : |k| ≤ |k - 2 * (β : ℤ)| + |2 * (β : ℤ)| := by
      have := abs_add_le (k - 2 * (β : ℤ)) (2 * (β : ℤ))
      rwa [sub_add_cancel] at this
    have h3 : |2 * (β : ℤ)| = 2 * (β : ℤ) := abs_of_nonneg (by positivity)
    push_cast at h1 ⊢
    linarith

/-- Proposition 1.4 (1), (2) of Marché and Santharoubane, for all the offsets at once: for maps
`f_α` in `classC` there is a constant `C` such that, for every `p ≠ 0` and every evaluation `φ` at
a primitive `2p`-th root of unity `ζ = φ(A)`, the sum over `ℤ` satisfies
`‖1 - ζ ^ (2β)‖ ‖φ(H_p(β, f))‖ ≤ C / p`: the evaluations of the sums are `O(1/p)` while `ζ` stays
away from the `2β`-th roots of unity, and `O(1/(pθ))` at distance `θ` from them. -/
theorem exists_norm_one_sub_pow_mul_algHom_cyclicSum_le (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, f α ∈ classC) :
    ∃ C : ℝ, ∀ p : ℕ, p ≠ 0 → ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
      ‖1 - φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) ^ (2 * β)‖ * ‖φ (cyclicSum p β f)‖ ≤
        C / p := by
  obtain ⟨C, hC⟩ := exists_coeffNorm_one_sub_zpow_mul_cyclicSum_le β f hf
  refine ⟨C, fun p hp φ => ?_⟩
  have h1 := (norm_algHom_le_coeffNorm p hp φ _).trans (hC p hp)
  have h2 : ((rootUnit p ^ (2 * (β : ℤ)) : (AdjoinRoot (cyclotomic (2 * p) ℝ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℝ)) = AdjoinRoot.root (cyclotomic (2 * p) ℝ) ^ (2 * β) := by
    rw [show (2 * (β : ℤ)) = ((2 * β : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val]
    rfl
  rwa [h2, map_mul, map_sub, map_one, map_pow, norm_mul] at h1

/-- The rate of convergence of the evaluations (Theorem 1.1 and Proposition 1.4 of Marché and
Santharoubane): for a sequence `x` with a cyclic expansion there are an integer `m ≠ 0` and a
constant `C` such that, for every large even `p` and every evaluation `φ` at a primitive `2p`-th
root of unity `ζ = φ(A)`, `‖1 - ζ ^ m‖ ‖φ(x p) - φ(P(A))‖ ≤ C / p`, where `P` is the polynomial of
`x`: the evaluations of `x` are within `O(1/p)` of the values of its polynomial while `ζ` stays
away from the `m`-th roots of unity. -/
theorem HasCyclicExpansion.exists_norm_algHom_sub_polynomial_le
    {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (h : HasCyclicExpansion x) :
    ∃ (m : ℕ) (C : ℝ) (p₀ : ℕ), m ≠ 0 ∧ ∀ p : ℕ, p₀ ≤ p → Even p →
      ∀ φ : AdjoinRoot (cyclotomic (2 * p) ℝ) →ₐ[ℝ] ℂ,
        ‖1 - φ (AdjoinRoot.root (cyclotomic (2 * p) ℝ)) ^ m‖ * ‖φ (toReal p (x p)) -
          φ (LaurentPolynomial.eval₂ (Int.castRingHom _) (rootUnit p) (polynomial x))‖ ≤
            C / p :=
  h.hasCyclicExpansionWith_polynomial.exists_norm_algHom_sub_le

end Rates

section LinkSequences

open scoped Manifold ContDiff
open Metric

/-- The polynomial of the traces of the empty banded link: in `S¹ × S²`, the product of a closed
surface and a circle as in the source, every sequence `tr` whose terms at the even `p = 2r ≥ 6`
are normalised traces of the empty banded link has a cyclic expansion, and its polynomial is
`1`. -/
theorem polynomial_of_isColouredLinkTrace_fin_zero :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (_ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (K : Knot.Link (𝓡 3) M 0) (TK : Knot.Tube K) (c : Fin 0 → ℕ)
      (tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)),
      (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
        (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
        WRT.IsColouredLinkTrace A r o TK c (tr (2 * r))) →
      HasCyclicExpansion tr ∧ polynomial tr = 1 := by
  intro M _ _ _ o φ K TK c tr htr
  have hone : ∀ p : ℕ, 6 ≤ p → Even p → tr p = 1 := by
    intro p hp hev
    obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r := ⟨p / 2, by obtain ⟨m, rfl⟩ := hev; omega⟩
    have hr : 3 ≤ r := by omega
    have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
      ⟨cyclotomic.irreducible_rat (by omega)⟩
    set A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ :=
      Units.mkOfMulEqOne (AdjoinRoot.root _) (-AdjoinRoot.root _ ^ (2 * r - 1)) (by
        rw [mul_neg, ← pow_succ', Nat.sub_add_cancel (by omega),
          root_pow_eq_neg_one_rat (2 * r) (by omega), neg_neg]) with hA
    have hprim : IsPrimitiveRoot (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) (4 * r) := by
      rw [show 4 * r = 2 * (2 * r) by ring]
      exact isPrimitiveRoot_root_rat (2 * r) (by omega)
    exact (WRT.LinkTraceSanity.isColouredLinkTrace_circle_prod_sphere_fin_zero_iff _ A r
      (by omega) hprim M o φ K TK c _).mp (htr r hr A rfl)
  have h := (hasCyclicExpansionWith_congr 1 6 hone).mpr hasCyclicExpansionWith_one
  exact ⟨⟨1, h⟩, h.polynomial_eq⟩

/-- The polynomial of a link in a ball is its Kauffman bracket: in `S¹ × S²`, for every oriented
3-manifold `(M, o)` with a diffeomorphism `φ` onto `S¹ × S²`, there are a banded knot of `M`, an
unknot which `φ` carries into the open ball `(S¹ ∖ {1}) × (S² ∖ {v})`, and a sequence `tr` of its
normalised traces at the even `p = 2r ≥ 6`, for the usual colour, such that `tr` has a cyclic
expansion with polynomial `-T ^ 2 - T ^ (-2)`. -/
theorem exists_polynomial_of_isColouredLinkTrace_ball :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)),
        (∀ p, (φ (TK 0 p)).1 ≠ 1 ∧ (φ (TK 0 p)).2 ≠ v) ∧
        (∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
          (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
          WRT.IsColouredLinkTrace A r o TK (fun _ => 2) (tr (2 * r))) ∧
        HasCyclicExpansion tr ∧
          polynomial tr = -(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) := by
  intro M _ _ _ o φ
  obtain ⟨K, TK, v, hball, htr⟩ := WRT.LinkTraceSanity.isLinkTrace_circle_prod_sphere_ball M o φ
  refine ⟨K, TK, v, _, hball, fun r hr A hA => ?_, ⟨_, hasCyclicExpansionWith_loop⟩,
    hasCyclicExpansionWith_loop.polynomial_eq⟩
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  have hprim : IsPrimitiveRoot (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) (4 * r) := by
    rw [hA, show 4 * r = 2 * (2 * r) by ring]
    exact isPrimitiveRoot_root_rat (2 * r) (by omega)
  have h := (htr (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) A r (by omega) hprim).2
  rw [coe_inv_sq_of_coe_eq_root (2 * r) (by omega) A hA, Units.val_pow_eq_pow_val, hA,
    ← neg_add'] at h
  exact h

end LinkSequences

end CyclicExpansion
