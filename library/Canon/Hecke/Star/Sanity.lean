import Canon.Hecke.Star
import Canon.Lemmas.Hecke.ConjAnti
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Hecke.TowerInjective

/-!
# Tests for star structures on the complex Hecke algebras

Examples: for every parameter `q ≠ -1` that is real or of modulus one (in particular for `q` a
root of unity, such as `q = i`, and for real `q > 0`) the conjugate-linear anti-automorphism
fixing the idempotent generators is a star structure.  Non-examples: the identity map and the
zero map; and on three or more strands no map is a star structure when `q / (1 + q) ^ 2` is not
real, for instance at `q = 2 i`.  Properties: a star structure fixes `1`, conjugates scalars, is
bijective, is determined by `q`, and its value on a generator `g_i` is
`conj q - (1 + conj q) e_i`: the generator itself for real `q`, its inverse for `q` of modulus
one, and never the generator when `q` is not real.  A star structure is the star operation of a
star ring structure of Mathlib that conjugates the scalars, and the star operation of such a
structure is a star structure as soon as it fixes the idempotent generators.  The star
structures commute with the tower maps, so they induce one map on the inductive limit of the
tower.
-/

namespace HeckeAlgebraB.Sanity.Star

open scoped ComplexConjugate

/-! ### Examples -/

/-- For `q ≠ -1` real or of modulus one, the conjugate-linear anti-automorphism that fixes the
idempotent generators is a star structure. -/
theorem isStarStructure_starAnti (q : ℂ) (hq : 1 + q ≠ 0)
    (hβ : conj q = q ∨ q * conj q = 1) (n : ℕ) : IsStarStructure q (starAnti q hq hβ n) :=
  ⟨starAnti_add hq hβ, starAnti_smul hq hβ, starAnti_mul hq hβ, starAnti_starAnti hq hβ,
    starAnti_idem hq hβ⟩

/-- For a real parameter, the conjugate-linear anti-automorphism that fixes every generator is a
star structure. -/
theorem isStarStructure_conjAnti (q : ℝ) (n : ℕ) : IsStarStructure (q : ℂ) (conjAnti q n) :=
  ⟨conjAnti_add q, conjAnti_smul q, conjAnti_mul q, conjAnti_conjAnti q, conjAnti_idem q⟩

/-- A star structure exists at the primitive fourth root of unity `q = i`. -/
theorem exists_isStarStructure_I (n : ℕ) :
    ∃ s : HeckeAlgebraB ℂ (Complex.I - 1) Complex.I n → HeckeAlgebraB ℂ (Complex.I - 1) Complex.I n,
      IsStarStructure Complex.I s := by
  have h1 : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  exact ⟨_, isStarStructure_starAnti Complex.I h1 (Or.inr (by simp)) n⟩

/-- A star structure exists for every `q ≠ -1` of modulus one, in particular for every root of
unity other than `-1`. -/
theorem exists_isStarStructure_of_norm_eq_one (q : ℂ) (hq : ‖q‖ = 1) (hq1 : q ≠ -1) (n : ℕ) :
    ∃ s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n, IsStarStructure q s := by
  have h1 : 1 + q ≠ 0 := fun h => hq1 (eq_neg_of_add_eq_zero_right h)
  have h2 : q * conj q = 1 := by
    rw [Complex.mul_conj', hq]
    simp
  exact ⟨_, isStarStructure_starAnti q h1 (Or.inr h2) n⟩

/-! ### Non-examples -/

/-- The identity map is not a star structure: it is not conjugate-linear. -/
theorem not_isStarStructure_id (q : ℂ) (n : ℕ) :
    ¬ IsStarStructure q (id : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n) := by
  rintro ⟨-, h, -⟩
  have h1 := h Complex.I 1
  rw [id, id, Complex.conj_I, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one] at h1
  have h2 := algebraMap_injective (q - 1) q n h1
  have h3 := congrArg Complex.im h2
  simp only [Complex.I_im, Complex.neg_im] at h3
  norm_num at h3

/-- The zero map is not a star structure: it is not an involution. -/
theorem not_isStarStructure_zero (q : ℂ) (n : ℕ) :
    ¬ IsStarStructure q (fun _ => 0 : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n) := by
  rintro ⟨-, -, -, h, -⟩
  have h1 : (0 : HeckeAlgebraB ℂ (q - 1) q n) = 1 := h 1
  rw [← map_one (algebraMap ℂ (HeckeAlgebraB ℂ (q - 1) q n)),
    ← map_zero (algebraMap ℂ (HeckeAlgebraB ℂ (q - 1) q n))] at h1
  exact zero_ne_one (algebraMap_injective (q - 1) q n h1)

/-! ### Properties -/

section Properties

variable {q : ℂ} {n : ℕ} {s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n}

/-- A star structure is bijective, so it is an anti-automorphism. -/
theorem bijective (h : IsStarStructure q s) : Function.Bijective s :=
  h.2.2.2.1.bijective

/-- A star structure fixes the unit. -/
theorem map_one (h : IsStarStructure q s) : s 1 = 1 := by
  have h1 := h.2.2.1 (s 1) 1
  rw [mul_one, h.2.2.2.1 1, mul_one] at h1
  exact h1.symm

/-- A star structure sends zero to zero. -/
theorem map_zero (h : IsStarStructure q s) : s 0 = 0 := by
  have h1 := h.1 0 0
  rw [add_zero] at h1
  exact left_eq_add.mp h1

/-- A star structure is compatible with subtraction. -/
theorem map_sub (h : IsStarStructure q s) (a b : HeckeAlgebraB ℂ (q - 1) q n) :
    s (a - b) = s a - s b := by
  have h1 := h.1 (a - b) b
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

/-- A star structure conjugates scalars. -/
theorem map_algebraMap (h : IsStarStructure q s) (c : ℂ) :
    s (algebraMap ℂ (HeckeAlgebraB ℂ (q - 1) q n) c) =
      algebraMap ℂ (HeckeAlgebraB ℂ (q - 1) q n) (conj c) := by
  rw [Algebra.algebraMap_eq_smul_one, h.2.1, map_one h, ← Algebra.algebraMap_eq_smul_one]

/-- The value of a star structure on a generator `g_i`, for `q ≠ -1`: it is
`conj q - (1 + conj q) e_i`. -/
theorem map_T (hq : 1 + q ≠ 0) (h : IsStarStructure q s) (i : Fin (n - 1)) :
    s (T (q - 1) q i) =
      conj q • (1 : HeckeAlgebraB ℂ (q - 1) q n) - (1 + conj q) • idem q i := by
  have hT : T (q - 1) q i = q • (1 : HeckeAlgebraB ℂ (q - 1) q n) - (1 + q) • idem q i :=
    Quadratic.eq_sub_smul_idemOf hq (T (q - 1) q i)
  conv_lhs => rw [hT]
  rw [map_sub h, h.2.1, h.2.1, map_one h, h.2.2.2.2, _root_.map_add, _root_.map_one]

/-- For `q ≠ -1` of modulus one, a star structure sends every generator to its inverse. -/
theorem map_T_mul_of_unitary (hq : 1 + q ≠ 0) (h1 : q * conj q = 1) (h : IsStarStructure q s)
    (i : Fin (n - 1)) : s (T (q - 1) q i) * T (q - 1) q i = 1 := by
  rw [map_T hq h, ← starGen_eq q hq, starGen_mul_T q hq h1]

/-- For `q ≠ -1` that is not real, a star structure does not fix any generator. -/
theorem map_T_ne_self (hq : 1 + q ≠ 0) (hq' : conj q ≠ q) (h : IsStarStructure q s)
    (i : Fin (n - 1)) : s (T (q - 1) q i) ≠ T (q - 1) q i := by
  intro e
  have h1 := congrArg (character (q - 1) q q (by ring) n) e
  rw [map_T hq h, idem, _root_.map_sub, _root_.map_smul, _root_.map_smul, _root_.map_smul,
    _root_.map_sub, _root_.map_smul, _root_.map_one, character_T, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_self, mul_zero, mul_zero, sub_zero] at h1
  exact hq' h1

/-- For `q ≠ -1` there is at most one star structure. -/
theorem isStarStructure_unique (hq : 1 + q ≠ 0)
    {s' : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n} (h : IsStarStructure q s)
    (h' : IsStarStructure q s') : s = s' := by
  funext x
  induction x using Induced.induction_left with
  | h1 => rw [map_one h, map_one h']
  | hadd x y hx hy => rw [h.1, h'.1, hx, hy]
  | hsmul r x hx => rw [h.2.1, h'.2.1, hx]
  | hmul i x hx => rw [h.2.2.1, h'.2.2.1, hx, map_T hq h, map_T hq h']

end Properties

/-- For a real parameter `q ≠ -1`, a star structure fixes the generators. -/
theorem map_T_of_real {q : ℝ} (hq : 1 + (q : ℂ) ≠ 0) {n : ℕ}
    {s : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n → HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n}
    (h : IsStarStructure (q : ℂ) s) (i : Fin (n - 1)) :
    s (T ((q : ℂ) - 1) (q : ℂ) i) = T ((q : ℂ) - 1) (q : ℂ) i := by
  rw [map_T hq h, Complex.conj_ofReal]
  exact (Quadratic.eq_sub_smul_idemOf hq (T ((q : ℂ) - 1) (q : ℂ) i)).symm

/-- For a real parameter `q ≠ -1`, the star structure is the conjugate-linear anti-automorphism
that fixes every generator. -/
theorem eq_conjAnti {q : ℝ} (hq : 1 + (q : ℂ) ≠ 0) {n : ℕ}
    {s : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n → HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n}
    (h : IsStarStructure (q : ℂ) s) : s = conjAnti q n :=
  isStarStructure_unique hq h (isStarStructure_conjAnti q n)

/-! ### The link with Mathlib's star rings -/

section StarRing

variable {q : ℂ} {n : ℕ} {s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n}

/-- A star structure is the star operation of a star ring structure on the Hecke algebra, in the
sense of Mathlib's `StarRing`, for which the scalars are conjugated (`StarModule`). -/
theorem exists_starRing (h : IsStarStructure q s) :
    ∃ inst : StarRing (HeckeAlgebraB ℂ (q - 1) q n),
      (∀ a, @star _ inst.toStar a = s a) ∧
        @StarModule ℂ (HeckeAlgebraB ℂ (q - 1) q n) _ inst.toStar _ :=
  ⟨{ star := s, star_involutive := h.2.2.2.1, star_mul := h.2.2.1, star_add := h.1 },
    fun _ => rfl, @StarModule.mk ℂ (HeckeAlgebraB ℂ (q - 1) q n) _ ⟨s⟩ _ h.2.1⟩

/-- Conversely, the star operation of a star ring structure on the Hecke algebra that conjugates
the scalars and fixes the idempotent generators is a star structure. -/
theorem isStarStructure_star [StarRing (HeckeAlgebraB ℂ (q - 1) q n)]
    [StarModule ℂ (HeckeAlgebraB ℂ (q - 1) q n)]
    (hfix : ∀ i : Fin (n - 1), star (idem q i) = idem q i) :
    IsStarStructure q (star : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n) :=
  ⟨star_add, fun c a => star_smul c a, star_mul, star_involutive, hfix⟩

end StarRing

/-! ### Parameters without a star structure -/

/-- The two generators of the Hecke algebra on three strands are different: the reduced Burau
matrices, with the sign changed, tell them apart. -/
theorem T_zero_ne_T_one (q : ℂ) :
    T (q - 1) q (0 : Fin (3 - 1)) ≠ T (q - 1) q (1 : Fin (3 - 1)) := by
  let M : Fin (3 - 1) → Matrix (Fin 2) (Fin 2) ℂ := ![!![q, -1; 0, -1], !![-1, 0; -q, q]]
  have hq : ∀ i, M i * M i = (q - 1) • M i + algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) q := by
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
  have h' := congrArg (lift (q - 1) q M hq hb hc) h
  rw [lift_T, lift_T] at h'
  have h01 := congrFun (congrFun h' 0) 1
  simp [M] at h01

/-- For `q ≠ -1` with `q / (1 + q) ^ 2` not real, the Hecke algebra on three or more strands has
no star structure: applied to the relation
`e_1 e_2 e_1 - q / (1 + q) ^ 2 • e_1 = e_2 e_1 e_2 - q / (1 + q) ^ 2 • e_2` of the idempotents, it
would give `e_1 = e_2`. -/
theorem not_isStarStructure_of_conj_ne {q : ℂ} (hq : 1 + q ≠ 0)
    (hβ : conj (q / (1 + q) ^ 2) ≠ q / (1 + q) ^ 2) {n : ℕ} (hn : 3 ≤ n)
    (s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n) : ¬ IsStarStructure q s := by
  intro h
  have h3 : 3 - 1 ≤ n - 1 := Nat.sub_le_sub_right hn 1
  let i : Fin (n - 1) := Fin.castLE h3 0
  let j : Fin (n - 1) := Fin.castLE h3 1
  have hbr : idem q i * idem q j * idem q i - (q / (1 + q) ^ 2) • idem q i =
      idem q j * idem q i * idem q j - (q / (1 + q) ^ 2) • idem q j :=
    Quadratic.idemOf_braid hq (T_mul_self (q - 1) q i) (T_mul_self (q - 1) q j)
      (T_braid (q - 1) q i j rfl)
  have hs := congrArg s hbr
  rw [map_sub h, map_sub h, h.2.1, h.2.1, h.2.2.1, h.2.2.1, h.2.2.1, h.2.2.1, h.2.2.2.2,
    h.2.2.2.2, ← mul_assoc, ← mul_assoc] at hs
  have key : (conj (q / (1 + q) ^ 2) - q / (1 + q) ^ 2) • idem q i =
      (conj (q / (1 + q) ^ 2) - q / (1 + q) ^ 2) • idem q j := by
    rw [sub_smul, sub_smul]
    have h1 : conj (q / (1 + q) ^ 2) • idem q i - (q / (1 + q) ^ 2) • idem q i =
        (idem q i * idem q j * idem q i - (q / (1 + q) ^ 2) • idem q i) -
          (idem q i * idem q j * idem q i - conj (q / (1 + q) ^ 2) • idem q i) := by
      abel
    have h2 : conj (q / (1 + q) ^ 2) • idem q j - (q / (1 + q) ^ 2) • idem q j =
        (idem q j * idem q i * idem q j - (q / (1 + q) ^ 2) • idem q j) -
          (idem q j * idem q i * idem q j - conj (q / (1 + q) ^ 2) • idem q j) := by
      abel
    rw [h1, h2, hbr, hs]
  have he : idem q i = idem q j := smul_right_injective _ (sub_ne_zero.mpr hβ) key
  have hT : T (q - 1) q i = T (q - 1) q j := by
    rw [Quadratic.eq_sub_smul_idemOf hq (T (q - 1) q i),
      Quadratic.eq_sub_smul_idemOf hq (T (q - 1) q j)]
    exact congrArg (fun e => q • (1 : HeckeAlgebraB ℂ (q - 1) q n) - (1 + q) • e) he
  apply T_zero_ne_T_one q
  apply incl_injective (q - 1) q hn
  rw [incl_T, incl_T]
  exact hT

/-- There is no star structure on three strands at `q = 2 i`, where `q / (1 + q) ^ 2` is
`(8 - 6 i) / 25`. -/
theorem not_isStarStructure_two_mul_I
    (s : HeckeAlgebraB ℂ (2 * Complex.I - 1) (2 * Complex.I) 3 →
      HeckeAlgebraB ℂ (2 * Complex.I - 1) (2 * Complex.I) 3) :
    ¬ IsStarStructure (2 * Complex.I) s := by
  have h1 : (1 : ℂ) + 2 * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  refine not_isStarStructure_of_conj_ne h1 ?_ le_rfl s
  have hval : 2 * Complex.I / (1 + 2 * Complex.I) ^ 2 = (⟨8 / 25, -6 / 25⟩ : ℂ) := by
    rw [div_eq_iff (pow_ne_zero 2 h1)]
    apply Complex.ext <;> simp [pow_two] <;> norm_num
  rw [hval, Ne, Complex.conj_eq_iff_im]
  norm_num

/-! ### The tower and its limit -/

/-- For `q ≠ -1`, star structures on two stages of the tower commute with the tower map. -/
theorem apply_incl {q : ℂ} (hq : 1 + q ≠ 0) {m n : ℕ} (hmn : m ≤ n)
    {s : HeckeAlgebraB ℂ (q - 1) q m → HeckeAlgebraB ℂ (q - 1) q m}
    {s' : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n} (h : IsStarStructure q s)
    (h' : IsStarStructure q s') (x : HeckeAlgebraB ℂ (q - 1) q m) :
    s' (incl (q - 1) q hmn x) = incl (q - 1) q hmn (s x) := by
  induction x using Induced.induction_left with
  | h1 => rw [_root_.map_one, map_one h, map_one h', _root_.map_one]
  | hadd x y hx hy => rw [_root_.map_add, h'.1, h.1, hx, hy, _root_.map_add]
  | hsmul r x hx => rw [_root_.map_smul, h'.2.1, h.2.1, hx, _root_.map_smul]
  | hmul i x hx =>
    rw [_root_.map_mul, h'.2.2.1, h.2.2.1, hx, _root_.map_mul, incl_T, map_T hq h', map_T hq h]
    congr 1
    rw [idem, idem, _root_.map_sub, _root_.map_smul, _root_.map_smul, _root_.map_smul,
      _root_.map_sub, _root_.map_smul, _root_.map_one, incl_T]

/-- For `q ≠ -1` real or of modulus one, the star structures of the stages induce exactly one
map on the inductive limit of the tower. -/
theorem existsUnique_limit (q : ℂ) (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1) :
    ∃! S : Limit ℂ (q - 1) q → Limit ℂ (q - 1) q,
      ∀ (n : ℕ) (s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n),
        IsStarStructure q s → ∀ x, S (toLimit (q - 1) q n x) = toLimit (q - 1) q n (s x) := by
  refine ⟨limitStarAnti q hq hβ, fun n s h x => ?_, fun S hS => ?_⟩
  · rw [limitStarAnti_toLimit, isStarStructure_unique hq h (isStarStructure_starAnti q hq hβ n)]
  · funext u
    obtain ⟨n, x, rfl⟩ := exists_toLimit_eq (q - 1) q u
    rw [hS n _ (isStarStructure_starAnti q hq hβ n), limitStarAnti_toLimit]

/-- For a real parameter `q ≠ -1`, the map on the inductive limit induced by the star structures
is conjugate-linear, reverses products and is an involution. -/
theorem limit_star_of_real (q : ℝ) (hq : 1 + (q : ℂ) ≠ 0) :
    ∃ S : Limit ℂ ((q : ℂ) - 1) (q : ℂ) → Limit ℂ ((q : ℂ) - 1) (q : ℂ),
      (∀ (n : ℕ)
          (s : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n → HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n),
        IsStarStructure (q : ℂ) s →
          ∀ x, S (toLimit ((q : ℂ) - 1) (q : ℂ) n x) = toLimit ((q : ℂ) - 1) (q : ℂ) n (s x)) ∧
      (∀ (c : ℂ) u, S (c • u) = conj c • S u) ∧ (∀ u v, S (u * v) = S v * S u) ∧
        ∀ u, S (S u) = u :=
  ⟨limitConjAnti q, fun n s h x => by rw [limitConjAnti_toLimit, eq_conjAnti hq h],
    limitConjAnti_smul q, limitConjAnti_mul q, limitConjAnti_limitConjAnti q⟩

end HeckeAlgebraB.Sanity.Star
