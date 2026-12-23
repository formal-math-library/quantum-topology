import Canon.Hecke.LevelStar
import Canon.Hecke.Star.Sanity
import Canon.Hecke.MarkovTrace.Sanity
import Canon.Hecke.LevelBraidQuotient.Sanity
import Canon.Lemmas.Hecke.LevelRoots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Tests for the star structure on the Hecke algebras at the root of unity `q = e^{2πi/(K+N)}`.

* The root of unity: `q` is a primitive `(K+N)`-th root of unity, the `2N`-th power of the chosen
  root `e^{2πi/(2N(K+N))}`; `q = i` for `N = K = 2`; `(1 + q)² = 4 cos²(π/(K+N)) q`, so that the
  coefficient `q / (1 + q)²` of the relation (H1) is `1 / (4 cos²(π/(K+N)))` for `K + N ≥ 3`,
  which is `1/2` for `N = K = 2`.
* The idempotent generators `e_i = (q - g_i) / (q + 1)` at this `q`, for `K + N ≥ 3`: they are
  idempotents, they satisfy the relations (H1) and (H2), they generate the algebra, and in the
  algebra of braids modulo the relation of the source they are `(q - q^{(N+1)/2N} σ_i) / (q + 1)`.
* The star structure: it exists and is unique for `K + N ≥ 3`; it conjugates scalars, sends `g_i`
  to `conj q - (1 + conj q) e_i`, which is the inverse of `g_i`, sends every product of generators
  to its inverse, and reverses the products of the idempotent generators; on three strands it
  does not preserve products.
* Non-examples: the identity, the zero map, and every map that is linear over `ℂ`.
* Outside the source's range: `q = 1` for `N = K = 0`, and `q = -1` with `e_i = 0` for
  `N = K = 1`.
-/

namespace HeckeAlgebraB.Sanity.LevelStar

open scoped ComplexConjugate

open IsLevelStarStructure (levelRoot)

/-! ### The root of unity -/

/-- `q = e^{2πi/(K+N)}` is a primitive `(K+N)`-th root of unity. -/
theorem isPrimitiveRoot_levelRoot (N K : ℕ) (h : K + N ≠ 0) :
    IsPrimitiveRoot (levelRoot N K) (K + N) := by
  have h1 := Complex.isPrimitiveRoot_exp (K + N) h
  rwa [Nat.cast_add] at h1

/-- For `N ≥ 1` the parameter `q` is the `2N`-th power of the chosen root
`q^{1/2N} = e^{2πi/(2N(K+N))}`. -/
theorem exp_pow_two_mul_eq_levelRoot (N K : ℕ) (hN : N ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I / (2 * N * (K + N))) ^ (2 * N) = levelRoot N K :=
  Hecke.exp_levelRoot_pow_two_mul N K hN

/-- For `N = 2` and `K = 1` the parameter `q` is a cube root of unity. -/
theorem levelRoot_two_one_pow : levelRoot 2 1 ^ 3 = 1 :=
  (isPrimitiveRoot_levelRoot 2 1 (by norm_num)).pow_eq_one

/-- For `N = 2` and `K = 1` the parameter `q` is not `1`. -/
theorem levelRoot_two_one_ne_one : levelRoot 2 1 ≠ 1 :=
  (isPrimitiveRoot_levelRoot 2 1 (by norm_num)).ne_one (by norm_num)

/-- The parameter `q` has modulus one. -/
theorem norm_levelRoot (N K : ℕ) : ‖levelRoot N K‖ = 1 := by
  rcases Nat.eq_zero_or_pos (K + N) with h | h
  · have h0 : ((K : ℂ) + N) = 0 := by exact_mod_cast h
    rw [levelRoot, h0, div_zero, Complex.exp_zero, norm_one]
  · exact (isPrimitiveRoot_levelRoot N K h.ne').norm'_eq_one h.ne'

/-- For `N = K = 0`, outside the source's range, the parameter `q` takes the default value `1`. -/
theorem levelRoot_zero_zero : levelRoot 0 0 = 1 := by
  simp [levelRoot]

/-- For `N = K = 1`, outside the source's range, the parameter `q` is `-1`. -/
theorem levelRoot_one_one : levelRoot 1 1 = -1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / ((1 : ℕ) + (1 : ℕ))) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [levelRoot, h, Complex.exp_pi_mul_I]

/-- For `N = 2` and `K = 2` the parameter `q` is the imaginary unit. -/
theorem levelRoot_two_two : levelRoot 2 2 = Complex.I := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) + (2 : ℕ))) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [levelRoot, h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- For `N = K = 2` the coefficient `q / (1 + q)²` of the relation (H1) is `1/2`. -/
theorem levelRoot_two_two_div : levelRoot 2 2 / (1 + levelRoot 2 2) ^ 2 = 1 / 2 := by
  have h : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    rw [add_sq, Complex.I_sq]
    ring
  rw [levelRoot_two_two, h, div_eq_div_iff (by simp) (by norm_num)]
  ring

/-- The square of `1 + q` is `4 cos²(π/(K+N)) q`. -/
theorem one_add_levelRoot_sq (N K : ℕ) :
    (1 + levelRoot N K) ^ 2 =
      4 * (Real.cos (Real.pi / (K + N)) : ℂ) ^ 2 * levelRoot N K := by
  have hq : levelRoot N K = Complex.exp ((Real.pi / (K + N) : ℝ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul, levelRoot]
    congr 1
    push_cast
    ring
  have hc := Complex.cos_sq_add_sin_sq ((Real.pi / (K + N) : ℝ) : ℂ)
  have h1 : 1 + (Complex.cos ((Real.pi / (K + N) : ℝ) : ℂ) +
      Complex.sin ((Real.pi / (K + N) : ℝ) : ℂ) * Complex.I) ^ 2 =
        2 * Complex.cos ((Real.pi / (K + N) : ℝ) : ℂ) *
          (Complex.cos ((Real.pi / (K + N) : ℝ) : ℂ) +
            Complex.sin ((Real.pi / (K + N) : ℝ) : ℂ) * Complex.I) := by
    linear_combination (-1 : ℂ) * hc +
      Complex.sin ((Real.pi / (K + N) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  rw [hq, Complex.exp_mul_I, h1, Complex.ofReal_cos]
  ring

/-- For `K + N ≥ 3` the coefficient `q / (1 + q)²` of the relation (H1) is the real number
`1 / (4 cos²(π/(K+N)))`. -/
theorem levelRoot_div_one_add_sq {N K : ℕ} (h : 3 ≤ K + N) :
    levelRoot N K / (1 + levelRoot N K) ^ 2 =
      1 / (4 * (Real.cos (Real.pi / (K + N)) : ℂ) ^ 2) := by
  have hm : (3 : ℝ) ≤ (K : ℝ) + N := by exact_mod_cast h
  have hpos : 0 < Real.cos (Real.pi / (K + N)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi / ((K : ℝ) + N) := div_pos Real.pi_pos (by linarith)
      linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hc : (Real.cos (Real.pi / (K + N)) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hq : levelRoot N K ≠ 0 := Complex.exp_ne_zero _
  rw [one_add_levelRoot_sq]
  field_simp

/-- For `K + N ≥ 3`, as in the source, the parameter `q` is not `-1`. -/
theorem levelRoot_ne_neg_one {N K : ℕ} (h : 3 ≤ K + N) : levelRoot N K ≠ -1 := by
  intro e
  have hp := isPrimitiveRoot_levelRoot N K (by omega)
  have h2 : levelRoot N K ^ 2 = 1 := by rw [e]; norm_num
  have := Nat.le_of_dvd (by norm_num) ((hp.pow_eq_one_iff_dvd 2).1 h2)
  omega

/-- For `K + N ≥ 3` the denominator `1 + q` of the idempotent generators is not zero. -/
theorem one_add_levelRoot_ne_zero {N K : ℕ} (h : 3 ≤ K + N) : 1 + levelRoot N K ≠ 0 :=
  fun e => levelRoot_ne_neg_one h (eq_neg_of_add_eq_zero_right e)

/-! ### The idempotent generators at the root of unity -/

section Idempotents

variable {N K n : ℕ}

/-- The element `e_i` is `(q - g_i) / (q + 1)`. -/
theorem idem_levelRoot_eq (i : Fin (n - 1)) :
    idem (levelRoot N K) i =
      (levelRoot N K + 1)⁻¹ • (levelRoot N K • (1 : HeckeAlgebraB ℂ (levelRoot N K - 1)
        (levelRoot N K) n) - T (levelRoot N K - 1) (levelRoot N K) i) := by
  rw [idem, add_comm]

/-- For `N = K = 1`, outside the source's range, where `q = -1`, the elements `e_i` are `0`. -/
theorem idem_levelRoot_one_one (i : Fin (n - 1)) : idem (levelRoot 1 1) i = 0 := by
  have h : (1 + levelRoot 1 1)⁻¹ = 0 := by
    rw [levelRoot_one_one]
    norm_num
  rw [idem, h, zero_smul]

/-- For `K + N ≥ 3` the elements `e_i` are idempotents. -/
theorem idem_levelRoot_mul_self (h : 3 ≤ K + N) (i : Fin (n - 1)) :
    idem (levelRoot N K) i * idem (levelRoot N K) i = idem (levelRoot N K) i :=
  MarkovTrace.idem_mul_self _ (one_add_levelRoot_ne_zero h) i

/-- The relation (H2): idempotent generators at distance at least two commute. -/
theorem idem_levelRoot_comm (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    idem (levelRoot N K) i * idem (levelRoot N K) j =
      idem (levelRoot N K) j * idem (levelRoot N K) i :=
  MarkovTrace.idem_mul_idem_comm _ i j hij

/-- The relation (H1), for `K + N ≥ 3`: neighbouring idempotent generators satisfy
`e_i e_j e_i - q / (1 + q)² e_i = e_j e_i e_j - q / (1 + q)² e_j`. -/
theorem idem_levelRoot_braid (h : 3 ≤ K + N) (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    idem (levelRoot N K) i * idem (levelRoot N K) j * idem (levelRoot N K) i -
        (levelRoot N K / (1 + levelRoot N K) ^ 2) • idem (levelRoot N K) i =
      idem (levelRoot N K) j * idem (levelRoot N K) i * idem (levelRoot N K) j -
        (levelRoot N K / (1 + levelRoot N K) ^ 2) • idem (levelRoot N K) j :=
  MarkovTrace.idem_braid _ (one_add_levelRoot_ne_zero h) i j hij

/-- For `K + N ≥ 3` the elements `e_i` generate the Hecke algebra. -/
theorem adjoin_range_idem_levelRoot (h : 3 ≤ K + N) (n : ℕ) :
    Algebra.adjoin ℂ (Set.range (idem (levelRoot N K) :
      Fin (n - 1) → HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n)) = ⊤ :=
  MarkovTrace.adjoin_range_idem _ (one_add_levelRoot_ne_zero h) n

/-- For `K + N ≥ 3` the generator is recovered from its idempotent: `g_i = q - (1 + q) e_i`. -/
theorem T_eq_levelRoot_smul_one_sub (h : 3 ≤ K + N) (i : Fin (n - 1)) :
    T (levelRoot N K - 1) (levelRoot N K) i =
      levelRoot N K • (1 : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n) -
        (1 + levelRoot N K) • idem (levelRoot N K) i :=
  MarkovTrace.T_eq_smul_one_sub_smul_idem _ (one_add_levelRoot_ne_zero h) i

/-- The Hecke algebra at `q = e^{2πi/(K+N)}` is the algebra of braids modulo the relation of
the source, `Hecke.LevelBraidQuotient N K n`, and there the element `e_i` is
`(q - q^{(N+1)/2N} σ_i) / (q + 1)`, with `q^{(N+1)/2N} = (e^{2πi/(2N(K+N))})^{N+1}`. -/
theorem exists_algEquiv_levelBraidQuotient (N K : ℕ) (hN : N ≠ 0) (n : ℕ) :
    ∃ e : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n ≃ₐ[ℂ]
        Hecke.LevelBraidQuotient N K n,
      ∀ i : Fin (n - 1),
        e (idem (levelRoot N K) i) =
          (levelRoot N K + 1)⁻¹ • (levelRoot N K • (1 : Hecke.LevelBraidQuotient N K n) -
            Complex.exp (2 * Real.pi * Complex.I / (2 * N * (K + N))) ^ (N + 1) •
              Hecke.LevelBraidQuotient.ofBraid N K (Braid.BraidGroup.σ i)) := by
  obtain ⟨e, he⟩ : ∃ e : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n ≃ₐ[ℂ]
      Hecke.LevelBraidQuotient N K n, ∀ i : Fin (n - 1),
        e (T (levelRoot N K - 1) (levelRoot N K) i) =
          Complex.exp (2 * Real.pi * Complex.I / (2 * N * (K + N))) ^ (N + 1) •
            Hecke.LevelBraidQuotient.ofBraid N K (Braid.BraidGroup.σ i) :=
    Hecke.LevelBraidQuotientSanity.exists_algEquiv_iwahoriHecke N K hN n
  refine ⟨e, fun i => ?_⟩
  rw [idem_levelRoot_eq, map_smul, map_sub, map_smul, map_one, he i]

end Idempotents

/-! ### The star structure -/

/-- The notion is the star structure of the complex Hecke algebras at the parameter
`q = e^{2πi/(K+N)}`. -/
theorem isLevelStarStructure_iff {N K n : ℕ}
    {s : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n →
      HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n} :
    IsLevelStarStructure N K s ↔ IsStarStructure (levelRoot N K) s :=
  Iff.rfl

/-- For `K + N ≥ 3` the star structure exists on every `H_n`. -/
theorem exists_isLevelStarStructure (N K : ℕ) (h : 3 ≤ K + N) (n : ℕ) :
    ∃ s : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n →
      HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n, IsLevelStarStructure N K s :=
  Sanity.Star.exists_isStarStructure_of_norm_eq_one _ (norm_levelRoot N K)
    (levelRoot_ne_neg_one h) n

section Properties

variable {N K n : ℕ} {s : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n →
  HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n}

/-- For `K + N ≥ 3` the star structure is determined by `e_i* = e_i`: there is at most one. -/
theorem isLevelStarStructure_unique (h : 3 ≤ K + N)
    {s' : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n →
      HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n}
    (hs : IsLevelStarStructure N K s) (hs' : IsLevelStarStructure N K s') : s = s' :=
  Sanity.Star.isStarStructure_unique (one_add_levelRoot_ne_zero h) hs hs'

/-- The star structure fixes the idempotent generators: `e_i* = e_i`. -/
theorem map_idem (hs : IsLevelStarStructure N K s) (i : Fin (n - 1)) :
    s (idem (levelRoot N K) i) = idem (levelRoot N K) i :=
  hs.2.2.2.2 i

/-- The star structure reverses the products of the idempotent generators:
`(e_i e_j)* = e_j e_i`. -/
theorem map_idem_mul_idem (hs : IsLevelStarStructure N K s) (i j : Fin (n - 1)) :
    s (idem (levelRoot N K) i * idem (levelRoot N K) j) =
      idem (levelRoot N K) j * idem (levelRoot N K) i := by
  rw [hs.2.2.1, map_idem hs, map_idem hs]

/-- The star structure conjugates scalars. -/
theorem map_algebraMap (hs : IsLevelStarStructure N K s) (c : ℂ) :
    s (algebraMap ℂ (HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n) c) =
      algebraMap ℂ (HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n) (conj c) :=
  Sanity.Star.map_algebraMap hs c

/-- For `K + N ≥ 3` the star structure sends the generator `g_i` to
`conj q - (1 + conj q) e_i`. -/
theorem map_T (h : 3 ≤ K + N) (hs : IsLevelStarStructure N K s) (i : Fin (n - 1)) :
    s (T (levelRoot N K - 1) (levelRoot N K) i) =
      conj (levelRoot N K) • (1 : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n) -
        (1 + conj (levelRoot N K)) • idem (levelRoot N K) i :=
  Sanity.Star.map_T (one_add_levelRoot_ne_zero h) hs i

/-- For `K + N ≥ 3` the star structure sends every generator `g_i` to its inverse. -/
theorem map_T_mul (h : 3 ≤ K + N) (hs : IsLevelStarStructure N K s) (i : Fin (n - 1)) :
    s (T (levelRoot N K - 1) (levelRoot N K) i) * T (levelRoot N K - 1) (levelRoot N K) i = 1 :=
  Sanity.Star.map_T_mul_of_unitary (one_add_levelRoot_ne_zero h)
    (by rw [Complex.mul_conj', norm_levelRoot]; simp) hs i

/-- For `K + N ≥ 3` the star structure sends every product of generators to its inverse: the
braids act by unitary elements. -/
theorem map_prod_T_mul (h : 3 ≤ K + N) (hs : IsLevelStarStructure N K s)
    (l : List (Fin (n - 1))) :
    s (l.map (T (levelRoot N K - 1) (levelRoot N K))).prod *
      (l.map (T (levelRoot N K - 1) (levelRoot N K))).prod = 1 := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, Sanity.Star.map_one hs, one_mul]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, hs.2.2.1, mul_assoc, ← mul_assoc (s _) (T _ _ i),
      map_T_mul h hs, one_mul, ih]

end Properties

/-- For `N = 2` and `K = 1`, where `q` is a primitive cube root of unity, the star structure
sends the scalar `q` to its conjugate `q²`. -/
theorem map_algebraMap_levelRoot_two_one {n : ℕ}
    {s : HeckeAlgebraB ℂ (levelRoot 2 1 - 1) (levelRoot 2 1) n →
      HeckeAlgebraB ℂ (levelRoot 2 1 - 1) (levelRoot 2 1) n} (hs : IsLevelStarStructure 2 1 s) :
    s (algebraMap ℂ (HeckeAlgebraB ℂ (levelRoot 2 1 - 1) (levelRoot 2 1) n) (levelRoot 2 1)) =
      algebraMap ℂ (HeckeAlgebraB ℂ (levelRoot 2 1 - 1) (levelRoot 2 1) n) (levelRoot 2 1 ^ 2) := by
  have h1 : levelRoot 2 1 * conj (levelRoot 2 1) = 1 := by
    rw [Complex.mul_conj', norm_levelRoot]
    simp
  have h2 : conj (levelRoot 2 1) = levelRoot 2 1 ^ 2 := by
    calc conj (levelRoot 2 1) = levelRoot 2 1 ^ 3 * conj (levelRoot 2 1) := by
          rw [levelRoot_two_one_pow, one_mul]
      _ = levelRoot 2 1 ^ 2 * (levelRoot 2 1 * conj (levelRoot 2 1)) := by ring
      _ = levelRoot 2 1 ^ 2 := by rw [h1, mul_one]
  rw [Sanity.Star.map_algebraMap hs, h2]

/-- For `N = K = 2`, where `q = i`, the star structure sends the generator `g_i` to
`-i - (1 - i) e_i`. -/
theorem map_T_levelRoot_two_two {n : ℕ}
    {s : HeckeAlgebraB ℂ (levelRoot 2 2 - 1) (levelRoot 2 2) n →
      HeckeAlgebraB ℂ (levelRoot 2 2 - 1) (levelRoot 2 2) n} (hs : IsLevelStarStructure 2 2 s)
    (i : Fin (n - 1)) :
    s (T (levelRoot 2 2 - 1) (levelRoot 2 2) i) =
      (-Complex.I) • (1 : HeckeAlgebraB ℂ (levelRoot 2 2 - 1) (levelRoot 2 2) n) -
        (1 - Complex.I) • idem (levelRoot 2 2) i := by
  rw [map_T (by norm_num) hs, levelRoot_two_two, Complex.conj_I, ← sub_eq_add_neg]

/-! ### The star structure reverses products -/

/-- The two generators of the Hecke algebra on three strands do not commute: the reduced Burau
matrices, with the sign changed, tell the two products apart. -/
theorem T_mul_T_ne (N K : ℕ) :
    T (levelRoot N K - 1) (levelRoot N K) (0 : Fin (3 - 1)) *
        T (levelRoot N K - 1) (levelRoot N K) (1 : Fin (3 - 1)) ≠
      T (levelRoot N K - 1) (levelRoot N K) (1 : Fin (3 - 1)) *
        T (levelRoot N K - 1) (levelRoot N K) (0 : Fin (3 - 1)) := by
  set q := levelRoot N K with hq0
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  let M : Fin (3 - 1) → Matrix (Fin 2) (Fin 2) ℂ := ![!![q, -1; 0, -1], !![-1, 0; -q, q]]
  have hM : ∀ i, M i * M i = (q - 1) • M i + algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) q := by
    intro i
    fin_cases i <;>
      (ext a b
       fin_cases a <;> fin_cases b <;>
         simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] <;> ring)
  have hb : ∀ i j : Fin (3 - 1), j.val = Nat.succ i.val → M i * M j * M i = M j * M i * M j := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact absurd h (by decide)
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hc : ∀ i j : Fin (3 - 1), i.val + 2 ≤ j.val → M i * M j = M j * M i := by
    intro i j h
    have := j.2
    omega
  intro h
  have h' := congrArg (lift (q - 1) q M hM hb hc) h
  rw [map_mul, map_mul, lift_T, lift_T] at h'
  have h00 := congrFun (congrFun h' 0) 0
  simp [M, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact hq h00

/-- On three strands the star structure does not preserve products: it reverses them, and the
two generators do not commute. -/
theorem not_map_mul (N K : ℕ)
    {s : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) 3 →
      HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) 3} (hs : IsLevelStarStructure N K s) :
    ¬ ∀ a b, s (a * b) = s a * s b := by
  intro hm
  apply T_mul_T_ne N K
  have h1 := hm (s (T (levelRoot N K - 1) (levelRoot N K) (1 : Fin (3 - 1))))
    (s (T (levelRoot N K - 1) (levelRoot N K) (0 : Fin (3 - 1))))
  rw [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.1] at h1
  exact h1

/-! ### Non-examples -/

/-- The identity map is not the star structure: it fixes the idempotent generators and is an
involution, but it is not conjugate-linear. -/
theorem not_isLevelStarStructure_id (N K n : ℕ) :
    ¬ IsLevelStarStructure N K
      (id : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n →
        HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n) :=
  Sanity.Star.not_isStarStructure_id _ n

/-- The zero map is not the star structure: it is not an involution. -/
theorem not_isLevelStarStructure_zero (N K n : ℕ) :
    ¬ IsLevelStarStructure N K
      (fun _ => 0 : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n →
        HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n) :=
  Sanity.Star.not_isStarStructure_zero _ n

/-- A map that is linear over `ℂ` is not the star structure. -/
theorem not_isLevelStarStructure_of_linear (N K n : ℕ)
    (s : HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n →ₗ[ℂ]
      HeckeAlgebraB ℂ (levelRoot N K - 1) (levelRoot N K) n) :
    ¬ IsLevelStarStructure N K s := by
  intro hs
  have h1 := map_algebraMap hs Complex.I
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Sanity.Star.map_one hs,
    ← Algebra.algebraMap_eq_smul_one, Complex.conj_I] at h1
  have h2 := congrArg Complex.im (algebraMap_injective _ _ n h1)
  simp only [Complex.I_im, Complex.neg_im] at h2
  norm_num at h2

end HeckeAlgebraB.Sanity.LevelStar
