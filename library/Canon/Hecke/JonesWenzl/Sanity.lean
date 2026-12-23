import Canon.Braid.ExponentSum
import Canon.Braid.Perm
import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Hecke.LevelRoots
import Canon.Lemmas.Hecke.SkeinSymmetrizer
import Canon.Lemmas.Homfly.SkeinCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the Jones-Wenzl idempotents of the Hecke algebra at a root of unity

The positive braid of a permutation: independence of the word, its permutation, its number of
crossings, first values.  The quantum factorial at `q^{1/2}`: the quotient form of the quantum
integers and the range `n < K + N` in which `[n]!` is invertible.  The pair
`jonesWenzlIdempotents N K n`, whose two elements are `g_n` and `f_n`: the sums over any words of
least length for the permutations; the cases `n ≤ 2`, with `g_2 = e_1`; the eigenvector
equations for the generators on both sides; idempotency; the products `f_n g_n = g_n f_n = 0`;
the values of the two characters of the algebra, by which `f_n` and `g_n` are nonzero and
different; and the value `0` where `[n]! = 0`.
-/

namespace Hecke.JonesWenzlSanity

open Braid.BraidGroup Complex

open LevelBraidQuotient (jonesWenzlIdempotents)

/-! ### The positive braid and the length of a permutation -/

/-- The positive braid of a permutation `π` is the product of the generators along every word
of `π` in the transpositions of neighbours whose length is the number of inversions of `π`: it
does not depend on the word. -/
theorem positivePermBraid_eq_prod {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (w : List (Fin m))
    (hw : (w.map fun i => Equiv.swap i.castSucc i.succ).prod = π)
    (hl : w.length = Garside.Perm.invCount π) :
    positivePermBraid π = (w.map fun i : Fin m => σ (n := m + 1) i).prod := by
  subst hw
  exact Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hl.symm

/-- No word of a permutation in the transpositions of neighbours is shorter than its number of
inversions. -/
theorem invCount_le_length {m : ℕ} (w : List (Fin m)) :
    Garside.Perm.invCount (w.map fun i => Equiv.swap i.castSucc i.succ).prod ≤ w.length :=
  Garside.Perm.invCount_wordPerm_le w

/-- Every permutation has a word in the transpositions of neighbours whose length is its number
of inversions: the number of inversions is the length of the permutation. -/
theorem exists_word_length_eq_invCount {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    ∃ w : List (Fin m), (w.map fun i => Equiv.swap i.castSucc i.succ).prod = π ∧
      w.length = Garside.Perm.invCount π := by
  obtain ⟨w, hw, hr⟩ := Garside.Perm.exists_isReduced π
  exact ⟨w, hw, by rw [← hw]; exact hr.symm⟩

/-- The permutation of the positive braid of `π` is `π`. -/
theorem toPerm_positivePermBraid {n : ℕ} (π : Equiv.Perm (Fin n)) :
    toPerm n (positivePermBraid π) = π := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    obtain ⟨w, rfl, hr⟩ := Garside.Perm.exists_isReduced π
    have h : positivePermBraid (Garside.Perm.wordPerm w) =
        (w.map fun i : Fin m => σ (n := m + 1) i).prod :=
      Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hr
    rw [h, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    exact toPerm_σ (n := m + 1) i

/-- The number of crossings of the positive braid of `π`, its exponent sum, is the number of
inversions of `π`. -/
theorem exponentSum_positivePermBraid {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Multiplicative.toAdd (exponentSum n (positivePermBraid π)) = Garside.Perm.invCount π := by
  cases n with
  | zero =>
    have h : Garside.Perm.invCount π = 0 := by
      simp [Garside.Perm.invCount, Garside.Perm.inversions]
    rw [h]
    show Multiplicative.toAdd (exponentSum 0 1) = _
    simp
  | succ m =>
    obtain ⟨w, rfl, hr⟩ := Garside.Perm.exists_isReduced π
    have h : positivePermBraid (Garside.Perm.wordPerm w) =
        (w.map fun i : Fin m => σ (n := m + 1) i).prod :=
      Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hr
    rw [h, hr]
    clear h hr
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, toAdd_mul, ih, exponentSum_σ]
      simp
      ring

/-- The positive braid of the identity is the trivial braid. -/
theorem positivePermBraid_one {n : ℕ} : positivePermBraid (1 : Equiv.Perm (Fin n)) = 1 := by
  cases n with
  | zero => rfl
  | succ m => exact Garside.Perm.permBraid_one (Braid.braidRel_σ m)

/-- The positive braid of the transposition of `i` and `i + 1` is the generator `σ i`. -/
theorem positivePermBraid_swap {m : ℕ} (i : Fin m) :
    positivePermBraid (Equiv.swap i.castSucc i.succ) = σ (n := m + 1) i :=
  Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ m) i

/-- The transposition of two neighbours has one inversion. -/
theorem invCount_swap {m : ℕ} (i : Fin m) :
    Garside.Perm.invCount (Equiv.swap i.castSucc i.succ) = 1 :=
  Garside.Perm.invCount_adjSwap i

/-- The permutation of three points that reverses their order has three inversions. -/
theorem invCount_revPerm_three : Garside.Perm.invCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 3 := by
  decide

/-- The positive braid of the order reversing permutation of three points is `σ₀ σ₁ σ₀`. -/
theorem positivePermBraid_revPerm_three :
    positivePermBraid (Fin.revPerm : Equiv.Perm (Fin 3)) =
      σ (n := 3) 0 * σ (n := 3) 1 * σ (n := 3) 0 := by
  rw [positivePermBraid_eq_prod (m := 2) Fin.revPerm [0, 1, 0] (by decide)
    (by rw [invCount_revPerm_three]; rfl)]
  simp [mul_assoc]

/-! ### The roots and the quantum factorial -/

/-- For `N ≥ 1` the root `q^{1/2}` is the `N`-th power of the root `q^{1/2N}`. -/
theorem levelRoot_pow (N K : ℕ) (hN : N ≠ 0) : levelRoot N K ^ N = (levelSqrt N K : ℂ) :=
  exp_levelRoot_pow N K hN

/-- The square of the root `q^{1/2}` is `q = e^{2πi/(K+N)}`. -/
theorem levelSqrt_sq (N K : ℕ) :
    (levelSqrt N K : ℂ) ^ 2 = exp (2 * Real.pi * I / (K + N)) :=
  exp_levelRoot_sq N K

/-- The quantum integers at `q^{1/2}` are the quotients
`[j] = (q^{j/2} - q^{-j/2})/(q^{1/2} - q^{-1/2})`, where the denominator is not zero. -/
theorem qInt_levelSqrt (N K : ℕ) (h : (levelSqrt N K : ℂ) - (levelSqrt N K : ℂ)⁻¹ ≠ 0) (j : ℕ) :
    QuantumGroup.qInt (levelSqrt N K) j =
      ((levelSqrt N K : ℂ) ^ j - (levelSqrt N K : ℂ)⁻¹ ^ j) /
        ((levelSqrt N K : ℂ) - (levelSqrt N K : ℂ)⁻¹) := by
  rw [QuantumGroup.qInt_eq_div _ h, zpow_neg, zpow_natCast, inv_pow]

/-- The quantum factorial `[2]!` at `q^{1/2}` is `q^{1/2} + q^{-1/2}`. -/
theorem qFactorial_levelSqrt_two (N K : ℕ) :
    QuantumGroup.qFactorial (levelSqrt N K) 2 =
      (levelSqrt N K : ℂ) + (levelSqrt N K : ℂ)⁻¹ := by
  rw [QuantumGroup.qFactorial_two, Units.val_inv_eq_inv_val]

/-- For `K + N ≥ 2` the quantum factorial `[n]!` at `q^{1/2}` is invertible exactly when
`n < K + N`. -/
theorem qFactorial_levelSqrt_ne_zero_iff (N K : ℕ) (h : 2 ≤ K + N) (n : ℕ) :
    QuantumGroup.qFactorial (levelSqrt N K) n ≠ 0 ↔ n < K + N :=
  QuantumGroup.qFactorial_ne_zero_iff_lt h
    (by rw [levelSqrt_sq]; exact isPrimitiveRoot_exp_level N K (by omega)) n

/-! ### The two elements of the pair -/

/-- The first element of the pair is the quantum antisymmetrizer `g_n`. -/
theorem fst_jonesWenzlIdempotents (N K n : ℕ) :
    (jonesWenzlIdempotents N K n).1 = LevelBraidQuotient.qAntisymmetrizer N K n :=
  rfl

/-- The second element of the pair is the quantum symmetrizer `f_n`. -/
theorem snd_jonesWenzlIdempotents (N K n : ℕ) :
    (jonesWenzlIdempotents N K n).2 = LevelBraidQuotient.qSymmetrizer N K n :=
  rfl

/-- The pair does not depend on the words chosen for the positive braids: with any word `w π`
of least length for each permutation `π` of the `n = m + 1` strands, in the transpositions of
neighbours, `g_n` and `f_n` are the normalised sums of the classes of the products of the
generators along the words `w π`, with the weights `(-x^{1-N})^{ℓ}` and `(x^{1+N})^{ℓ}` for
the length `ℓ` of `w π`. -/
theorem jonesWenzlIdempotents_eq_sum_words (N K : ℕ) {m : ℕ}
    (w : Equiv.Perm (Fin (m + 1)) → List (Fin m))
    (hw : ∀ π, ((w π).map fun i => Equiv.swap i.castSucc i.succ).prod = π)
    (hl : ∀ π, (w π).length = Garside.Perm.invCount π) :
    jonesWenzlIdempotents N K (m + 1) =
      (((QuantumGroup.qFactorial (levelSqrt N K) (m + 1))⁻¹ *
            (levelSqrt N K : ℂ) ^ (m + 1).choose 2) •
          ∑ π : Equiv.Perm (Fin (m + 1)), (-(levelRoot N K ^ (1 - (N : ℤ)))) ^ (w π).length •
            LevelBraidQuotient.ofBraid N K ((w π).map fun i : Fin m => σ (n := m + 1) i).prod,
        ((QuantumGroup.qFactorial (levelSqrt N K) (m + 1))⁻¹ *
            (levelSqrt N K : ℂ)⁻¹ ^ (m + 1).choose 2) •
          ∑ π : Equiv.Perm (Fin (m + 1)), (levelRoot N K ^ (1 + N)) ^ (w π).length •
            LevelBraidQuotient.ofBraid N K ((w π).map fun i : Fin m => σ (n := m + 1) i).prod) := by
  have h : ∀ π : Equiv.Perm (Fin (m + 1)),
      positivePermBraid π = ((w π).map fun i : Fin m => σ (n := m + 1) i).prod :=
    fun π => positivePermBraid_eq_prod π (w π) (hw π) (hl π)
  simp only [LevelBraidQuotient.jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer,
    LevelBraidQuotient.qSymmetrizer, LevelBraidQuotient.permBraidSum, h, hl,
    Units.val_inv_eq_inv_val]

/-! ### At most two strands -/

/-- On no strand `g_0` is `1`. -/
theorem antisymmetrizer_zero (N K : ℕ) : (jonesWenzlIdempotents N K 0).1 = 1 := by
  have h : LevelBraidQuotient.permBraidSum N K 0 (-(levelRoot N K ^ (1 - (N : ℤ)))) = 1 := by
    unfold LevelBraidQuotient.permBraidSum
    rw [Fintype.sum_unique]
    simp [positivePermBraid, Garside.Perm.invCount, Garside.Perm.inversions]
  rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer,
    h, QuantumGroup.qFactorial_zero]
  simp

/-- On no strand `f_0` is `1`. -/
theorem symmetrizer_zero (N K : ℕ) : (jonesWenzlIdempotents N K 0).2 = 1 := by
  have h : LevelBraidQuotient.permBraidSum N K 0 (levelRoot N K ^ (1 + N)) = 1 := by
    unfold LevelBraidQuotient.permBraidSum
    rw [Fintype.sum_unique]
    simp [positivePermBraid, Garside.Perm.invCount, Garside.Perm.inversions]
  rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer, h, QuantumGroup.qFactorial_zero]
  simp

/-- On one strand `g_1` is `1`. -/
theorem antisymmetrizer_one (N K : ℕ) : (jonesWenzlIdempotents N K 1).1 = 1 := by
  have h : LevelBraidQuotient.permBraidSum N K 1 (-(levelRoot N K ^ (1 - (N : ℤ)))) = 1 :=
    Homfly.SkeinAlgebra.braidSum_one_strand _ _ _
  rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer, h,
    QuantumGroup.qFactorial_one]
  simp

/-- On one strand `f_1` is `1`. -/
theorem symmetrizer_one (N K : ℕ) : (jonesWenzlIdempotents N K 1).2 = 1 := by
  have h : LevelBraidQuotient.permBraidSum N K 1 (levelRoot N K ^ (1 + N)) = 1 :=
    Homfly.SkeinAlgebra.braidSum_one_strand _ _ _
  rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer, h, QuantumGroup.qFactorial_one]
  simp

/-- For `N ≥ 1` the weight `-x^{1-N}` of `g_n` is `-(x q^{-1/2})`. -/
theorem neg_levelRoot_zpow (N K : ℕ) (hN : N ≠ 0) :
    -(levelRoot N K ^ (1 - (N : ℤ))) = -(levelRoot N K * (levelSqrt N K : ℂ)⁻¹) := by
  have hξ : levelRoot N K ≠ 0 := exp_ne_zero _
  rw [zpow_sub₀ hξ, zpow_one, zpow_natCast, levelRoot_pow N K hN, div_eq_mul_inv]

/-- For `N ≥ 1` the weight `x^{1+N}` of `f_n` is `x q^{1/2}`. -/
theorem levelRoot_pow_one_add (N K : ℕ) (hN : N ≠ 0) :
    levelRoot N K ^ (1 + N) = levelRoot N K * (levelSqrt N K : ℂ) := by
  rw [pow_add, pow_one, levelRoot_pow N K hN]

/-- On two strands `g_2` is the idempotent `e_1 = (q - q^{(N+1)/2N} σ_1)/(q + 1)` of Jones and
Wenzl, for `N ≥ 1`, where `q = e^{2πi/(K+N)}` and `q^{(N+1)/2N} = x^{N+1}`. -/
theorem antisymmetrizer_two (N K : ℕ) (hN : N ≠ 0) :
    (jonesWenzlIdempotents N K 2).1 =
      (exp (2 * Real.pi * I / (K + N)) + 1)⁻¹ •
        (exp (2 * Real.pi * I / (K + N)) • (1 : LevelBraidQuotient N K 2) -
          levelRoot N K ^ (N + 1) • LevelBraidQuotient.ofBraid N K (σ 0)) := by
  have hs : (levelSqrt N K : ℂ) ≠ 0 := (levelSqrt N K).ne_zero
  have h : LevelBraidQuotient.permBraidSum N K 2 (-(levelRoot N K ^ (1 - (N : ℤ)))) =
      1 + (-(levelRoot N K ^ (1 - (N : ℤ)))) • LevelBraidQuotient.ofBraid N K (σ 0) :=
    Homfly.SkeinAlgebra.braidSum_two_strands _ _ _
  have e1 : (levelSqrt N K : ℂ) + (levelSqrt N K : ℂ)⁻¹ =
      ((levelSqrt N K : ℂ) ^ 2 + 1) * (levelSqrt N K : ℂ)⁻¹ := by
    field_simp
  rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer, h, neg_levelRoot_zpow N K hN,
    qFactorial_levelSqrt_two, ← levelSqrt_sq N K, e1, mul_inv, inv_inv, add_comm N 1,
    levelRoot_pow_one_add N K hN]
  simp only [Nat.choose_self, pow_one]
  match_scalars <;> field_simp

/-- On two strands `f_2` is `(1 + x^{N+1} σ_1)/(q + 1)`, where `x^{N+1}` is `q^{(N+1)/2N}`. -/
theorem symmetrizer_two (N K : ℕ) :
    (jonesWenzlIdempotents N K 2).2 =
      (exp (2 * Real.pi * I / (K + N)) + 1)⁻¹ •
        ((1 : LevelBraidQuotient N K 2) +
          levelRoot N K ^ (N + 1) • LevelBraidQuotient.ofBraid N K (σ 0)) := by
  have hs : (levelSqrt N K : ℂ) ≠ 0 := (levelSqrt N K).ne_zero
  have h : LevelBraidQuotient.permBraidSum N K 2 (levelRoot N K ^ (1 + N)) =
      1 + (levelRoot N K ^ (1 + N)) • LevelBraidQuotient.ofBraid N K (σ 0) :=
    Homfly.SkeinAlgebra.braidSum_two_strands _ _ _
  have e1 : (levelSqrt N K : ℂ) + (levelSqrt N K : ℂ)⁻¹ =
      ((levelSqrt N K : ℂ) ^ 2 + 1) * (levelSqrt N K : ℂ)⁻¹ := by
    field_simp
  rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer,
    h, qFactorial_levelSqrt_two, ← levelSqrt_sq N K, e1,
    mul_inv, inv_inv, add_comm N 1]
  simp only [Nat.choose_self, pow_one, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp

/-- On two strands, where `q ≠ -1`, the two idempotents add up to `1`. -/
theorem symmetrizer_two_add_antisymmetrizer_two (N K : ℕ) (hN : N ≠ 0)
    (h : exp (2 * Real.pi * I / (K + N)) + 1 ≠ 0) :
    (jonesWenzlIdempotents N K 2).2 + (jonesWenzlIdempotents N K 2).1 = 1 := by
  rw [symmetrizer_two N K, antisymmetrizer_two N K hN]
  match_scalars <;> field_simp <;> ring

/-! ### The eigenvector equations -/

/-- For `N ≥ 1` the product of a generator and `f_n` is `q^{1/2} x⁻¹ f_n`. -/
theorem generator_mul_symmetrizer (N K : ℕ) (hN : N ≠ 0) {m : ℕ} (i : Fin m) :
    LevelBraidQuotient.ofBraid N K (σ (n := m + 1) i) *
        (jonesWenzlIdempotents N K (m + 1)).2 =
      ((levelSqrt N K : ℂ) * (levelRoot N K)⁻¹) • (jonesWenzlIdempotents N K (m + 1)).2 := by
  have h : LevelBraidQuotient.ofBraid N K (σ (n := m + 1) i) *
      LevelBraidQuotient.permBraidSum N K (m + 1) (levelRoot N K * (levelSqrt N K : ℂ)) =
      ((levelSqrt N K : ℂ) * (levelRoot N K)⁻¹) •
        LevelBraidQuotient.permBraidSum N K (m + 1) (levelRoot N K * (levelSqrt N K : ℂ)) :=
    Homfly.SkeinAlgebra.ofBraid_σ_mul_braidSum_weight (exp_ne_zero _) (levelSqrt N K).ne_zero i
  rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer,
    levelRoot_pow_one_add N K hN, mul_smul_comm, h, smul_comm]

/-- For `N ≥ 1` the product of `f_n` and a generator is `q^{1/2} x⁻¹ f_n`. -/
theorem symmetrizer_mul_generator (N K : ℕ) (hN : N ≠ 0) {m : ℕ} (i : Fin m) :
    (jonesWenzlIdempotents N K (m + 1)).2 *
        LevelBraidQuotient.ofBraid N K (σ (n := m + 1) i) =
      ((levelSqrt N K : ℂ) * (levelRoot N K)⁻¹) • (jonesWenzlIdempotents N K (m + 1)).2 := by
  have h : LevelBraidQuotient.permBraidSum N K (m + 1) (levelRoot N K * (levelSqrt N K : ℂ)) *
      LevelBraidQuotient.ofBraid N K (σ (n := m + 1) i) =
      ((levelSqrt N K : ℂ) * (levelRoot N K)⁻¹) •
        LevelBraidQuotient.permBraidSum N K (m + 1) (levelRoot N K * (levelSqrt N K : ℂ)) :=
    Homfly.SkeinAlgebra.braidSum_weight_mul_ofBraid_σ (exp_ne_zero _) (levelSqrt N K).ne_zero i
  rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer,
    levelRoot_pow_one_add N K hN, smul_mul_assoc, h, smul_comm]

/-- For `N ≥ 1` the product of a generator and `g_n` is `-(q^{1/2} x)⁻¹ g_n`. -/
theorem generator_mul_antisymmetrizer (N K : ℕ) (hN : N ≠ 0) {m : ℕ} (i : Fin m) :
    LevelBraidQuotient.ofBraid N K (σ (n := m + 1) i) *
        (jonesWenzlIdempotents N K (m + 1)).1 =
      (-((levelSqrt N K : ℂ) * levelRoot N K)⁻¹) •
        (jonesWenzlIdempotents N K (m + 1)).1 := by
  have h : LevelBraidQuotient.ofBraid N K (σ (n := m + 1) i) *
      LevelBraidQuotient.permBraidSum N K (m + 1) (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) =
      (-((levelSqrt N K : ℂ) * levelRoot N K)⁻¹) •
        LevelBraidQuotient.permBraidSum N K (m + 1)
          (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) :=
    Homfly.SkeinAlgebra.ofBraid_σ_mul_braidSum_neg_weight (exp_ne_zero _)
      (levelSqrt N K).ne_zero i
  rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer,
    neg_levelRoot_zpow N K hN, mul_smul_comm, h, smul_comm]

/-- For `N ≥ 1` the product of `g_n` and a generator is `-(q^{1/2} x)⁻¹ g_n`. -/
theorem antisymmetrizer_mul_generator (N K : ℕ) (hN : N ≠ 0) {m : ℕ} (i : Fin m) :
    (jonesWenzlIdempotents N K (m + 1)).1 *
        LevelBraidQuotient.ofBraid N K (σ (n := m + 1) i) =
      (-((levelSqrt N K : ℂ) * levelRoot N K)⁻¹) •
        (jonesWenzlIdempotents N K (m + 1)).1 := by
  have h : LevelBraidQuotient.permBraidSum N K (m + 1)
        (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) *
      LevelBraidQuotient.ofBraid N K (σ (n := m + 1) i) =
      (-((levelSqrt N K : ℂ) * levelRoot N K)⁻¹) •
        LevelBraidQuotient.permBraidSum N K (m + 1)
          (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) :=
    Homfly.SkeinAlgebra.braidSum_neg_weight_mul_ofBraid_σ (exp_ne_zero _)
      (levelSqrt N K).ne_zero i
  rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer,
    neg_levelRoot_zpow N K hN, smul_mul_assoc, h,
    smul_comm]

/-! ### Idempotency and orthogonality -/

/-- For `N ≥ 1`, where `[n]!` is invertible, `f_n` is an idempotent. -/
theorem symmetrizer_mul_self (N K : ℕ) (hN : N ≠ 0) (n : ℕ)
    (h : QuantumGroup.qFactorial (levelSqrt N K) n ≠ 0) :
    (jonesWenzlIdempotents N K n).2 * (jonesWenzlIdempotents N K n).2 =
      (jonesWenzlIdempotents N K n).2 := by
  cases n with
  | zero => rw [symmetrizer_zero, mul_one]
  | succ m =>
    have hs : (levelSqrt N K : ℂ) ≠ 0 := (levelSqrt N K).ne_zero
    have key : LevelBraidQuotient.permBraidSum N K (m + 1)
          (levelRoot N K * (levelSqrt N K : ℂ)) *
        LevelBraidQuotient.permBraidSum N K (m + 1) (levelRoot N K * (levelSqrt N K : ℂ)) =
        ((levelSqrt N K : ℂ) ^ (m + 1).choose 2 *
            QuantumGroup.qFactorial (Units.mk0 (levelSqrt N K : ℂ) hs) (m + 1)) •
          LevelBraidQuotient.permBraidSum N K (m + 1) (levelRoot N K * (levelSqrt N K : ℂ)) :=
      Homfly.SkeinAlgebra.braidSum_weight_mul_self (exp_ne_zero _) hs
    rw [Units.mk0_val] at key
    rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer,
      levelRoot_pow_one_add N K hN, smul_mul_smul_comm, key,
      smul_smul, Units.val_inv_eq_inv_val]
    congr 1
    field_simp
    rw [one_div, ← mul_pow, inv_mul_cancel₀ hs, one_pow]

/-- For `N ≥ 1`, where `[n]!` is invertible, `g_n` is an idempotent. -/
theorem antisymmetrizer_mul_self (N K : ℕ) (hN : N ≠ 0) (n : ℕ)
    (h : QuantumGroup.qFactorial (levelSqrt N K) n ≠ 0) :
    (jonesWenzlIdempotents N K n).1 * (jonesWenzlIdempotents N K n).1 =
      (jonesWenzlIdempotents N K n).1 := by
  cases n with
  | zero => rw [antisymmetrizer_zero, mul_one]
  | succ m =>
    have hs : (levelSqrt N K : ℂ) ≠ 0 := (levelSqrt N K).ne_zero
    have key : LevelBraidQuotient.permBraidSum N K (m + 1)
          (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) *
        LevelBraidQuotient.permBraidSum N K (m + 1)
          (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) =
        ((levelSqrt N K : ℂ)⁻¹ ^ (m + 1).choose 2 *
            QuantumGroup.qFactorial (Units.mk0 (levelSqrt N K : ℂ) hs) (m + 1)) •
          LevelBraidQuotient.permBraidSum N K (m + 1)
            (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) :=
      Homfly.SkeinAlgebra.braidSum_neg_weight_mul_self (exp_ne_zero _) hs
    rw [Units.mk0_val] at key
    rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer,
      neg_levelRoot_zpow N K hN, smul_mul_smul_comm, key,
      smul_smul]
    congr 1
    field_simp
    rw [one_div, ← mul_pow, mul_inv_cancel₀ hs, one_pow]

/-- For `N ≥ 1` and `n ≥ 2` the product `f_n g_n` is zero. -/
theorem symmetrizer_mul_antisymmetrizer (N K : ℕ) (hN : N ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (jonesWenzlIdempotents N K n).2 * (jonesWenzlIdempotents N K n).1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : LevelBraidQuotient.permBraidSum N K (m + 1)
        (levelRoot N K * (levelSqrt N K : ℂ)) *
      LevelBraidQuotient.permBraidSum N K (m + 1)
        (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) = 0 :=
    Homfly.SkeinAlgebra.braidSum_weight_mul_braidSum_neg_weight (exp_ne_zero _)
      (levelSqrt N K).ne_zero (by omega)
  rw [snd_jonesWenzlIdempotents, fst_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer,
    LevelBraidQuotient.qAntisymmetrizer,
    levelRoot_pow_one_add N K hN, neg_levelRoot_zpow N K hN, smul_mul_smul_comm, key, smul_zero]

/-- For `N ≥ 1` and `n ≥ 2` the product `g_n f_n` is zero. -/
theorem antisymmetrizer_mul_symmetrizer (N K : ℕ) (hN : N ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (jonesWenzlIdempotents N K n).1 * (jonesWenzlIdempotents N K n).2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : LevelBraidQuotient.permBraidSum N K (m + 1)
        (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹)) *
      LevelBraidQuotient.permBraidSum N K (m + 1)
        (levelRoot N K * (levelSqrt N K : ℂ)) = 0 :=
    Homfly.SkeinAlgebra.braidSum_neg_weight_mul_braidSum_weight (exp_ne_zero _)
      (levelSqrt N K).ne_zero (by omega)
  rw [snd_jonesWenzlIdempotents, fst_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer,
    LevelBraidQuotient.qAntisymmetrizer,
    levelRoot_pow_one_add N K hN, neg_levelRoot_zpow N K hN, smul_mul_smul_comm, key, smul_zero]

/-! ### The two characters -/

/-- The algebra `H_n` has a character with the value `q^{1/2} x⁻¹` on all
generators and a character with the value `-(q^{1/2} x)⁻¹` on all generators. -/
theorem exists_characters (N K : ℕ) (n : ℕ) :
    (∃ χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ, ∀ i : Fin (n - 1),
      χ (LevelBraidQuotient.ofBraid N K (σ i)) = (levelSqrt N K : ℂ) * (levelRoot N K)⁻¹) ∧
    ∃ χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ, ∀ i : Fin (n - 1),
      χ (LevelBraidQuotient.ofBraid N K (σ i)) = -((levelSqrt N K : ℂ) * levelRoot N K)⁻¹ := by
  have hξ : levelRoot N K ≠ 0 := exp_ne_zero _
  have hs : (levelSqrt N K : ℂ) ≠ 0 := (levelSqrt N K).ne_zero
  constructor
  · refine Homfly.SkeinAlgebra.exists_character _ _ ((levelSqrt N K : ℂ) * (levelRoot N K)⁻¹)
      (mul_ne_zero hs (inv_ne_zero hξ)) ?_ n
    change levelRoot N K * ((levelSqrt N K : ℂ) * (levelRoot N K)⁻¹) -
      (levelRoot N K)⁻¹ * ((levelSqrt N K : ℂ) * (levelRoot N K)⁻¹)⁻¹ =
      (levelSqrt N K : ℂ) - (levelSqrt N K : ℂ)⁻¹
    field_simp
  · refine Homfly.SkeinAlgebra.exists_character _ _ (-((levelSqrt N K : ℂ) * levelRoot N K)⁻¹)
      (neg_ne_zero.2 (inv_ne_zero (mul_ne_zero hs hξ))) ?_ n
    change levelRoot N K * -((levelSqrt N K : ℂ) * levelRoot N K)⁻¹ -
      (levelRoot N K)⁻¹ * (-((levelSqrt N K : ℂ) * levelRoot N K)⁻¹)⁻¹ =
      (levelSqrt N K : ℂ) - (levelSqrt N K : ℂ)⁻¹
    field_simp
    ring

/-- For `N ≥ 1`, where `[n]!` is invertible, a character with the value `q^{1/2} x⁻¹` on all
generators takes the value `1` on `f_n`. -/
theorem character_symmetrizer (N K : ℕ) (hN : N ≠ 0) (n : ℕ)
    (h : QuantumGroup.qFactorial (levelSqrt N K) n ≠ 0)
    (χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ)
    (hχ : ∀ i : Fin (n - 1), χ (LevelBraidQuotient.ofBraid N K (σ i)) =
      (levelSqrt N K : ℂ) * (levelRoot N K)⁻¹) :
    χ ((jonesWenzlIdempotents N K n).2) = 1 := by
  cases n with
  | zero => rw [symmetrizer_zero, map_one]
  | succ m =>
    have hs : (levelSqrt N K : ℂ) ≠ 0 := (levelSqrt N K).ne_zero
    have key : χ (LevelBraidQuotient.permBraidSum N K (m + 1)
          (levelRoot N K * (levelSqrt N K : ℂ))) =
        (levelSqrt N K : ℂ) ^ (m + 1).choose 2 *
          QuantumGroup.qFactorial (Units.mk0 (levelSqrt N K : ℂ) hs) (m + 1) :=
      Homfly.SkeinAlgebra.algHom_braidSum_weight (exp_ne_zero _) hs χ hχ
    rw [Units.mk0_val] at key
    rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer,
      levelRoot_pow_one_add N K hN, map_smul, key,
      Units.val_inv_eq_inv_val, smul_eq_mul]
    field_simp
    rw [one_div, ← mul_pow, inv_mul_cancel₀ hs, one_pow]

/-- For `N ≥ 1`, where `[n]!` is invertible, a character with the value `-(q^{1/2} x)⁻¹` on all
generators takes the value `1` on `g_n`. -/
theorem character_antisymmetrizer (N K : ℕ) (hN : N ≠ 0) (n : ℕ)
    (h : QuantumGroup.qFactorial (levelSqrt N K) n ≠ 0)
    (χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ)
    (hχ : ∀ i : Fin (n - 1), χ (LevelBraidQuotient.ofBraid N K (σ i)) =
      -((levelSqrt N K : ℂ) * levelRoot N K)⁻¹) :
    χ ((jonesWenzlIdempotents N K n).1) = 1 := by
  cases n with
  | zero => rw [antisymmetrizer_zero, map_one]
  | succ m =>
    have hs : (levelSqrt N K : ℂ) ≠ 0 := (levelSqrt N K).ne_zero
    have key : χ (LevelBraidQuotient.permBraidSum N K (m + 1)
          (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹))) =
        (levelSqrt N K : ℂ)⁻¹ ^ (m + 1).choose 2 *
          QuantumGroup.qFactorial (Units.mk0 (levelSqrt N K : ℂ) hs) (m + 1) :=
      Homfly.SkeinAlgebra.algHom_braidSum_neg_weight (exp_ne_zero _) hs χ hχ
    rw [Units.mk0_val] at key
    rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer,
      neg_levelRoot_zpow N K hN, map_smul, key,
      smul_eq_mul]
    field_simp
    rw [one_div, ← mul_pow, mul_inv_cancel₀ hs, one_pow]

/-- For `N ≥ 1` and `n ≥ 2` a character with the value `-(q^{1/2} x)⁻¹` on all generators
vanishes on `f_n`. -/
theorem character_symmetrizer_eq_zero (N K : ℕ) (hN : N ≠ 0) (n : ℕ) (hn : 2 ≤ n)
    (χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ)
    (hχ : ∀ i : Fin (n - 1), χ (LevelBraidQuotient.ofBraid N K (σ i)) =
      -((levelSqrt N K : ℂ) * levelRoot N K)⁻¹) :
    χ ((jonesWenzlIdempotents N K n).2) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : χ (LevelBraidQuotient.permBraidSum N K (m + 1)
      (levelRoot N K * (levelSqrt N K : ℂ))) = 0 :=
    Homfly.SkeinAlgebra.algHom_braidSum_weight_eq_zero (exp_ne_zero _) (levelSqrt N K).ne_zero
      (by omega) χ hχ
  rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer,
    levelRoot_pow_one_add N K hN, map_smul, key, smul_zero]

/-- For `N ≥ 1` and `n ≥ 2` a character with the value `q^{1/2} x⁻¹` on all generators vanishes
on `g_n`. -/
theorem character_antisymmetrizer_eq_zero (N K : ℕ) (hN : N ≠ 0) (n : ℕ) (hn : 2 ≤ n)
    (χ : LevelBraidQuotient N K n →ₐ[ℂ] ℂ)
    (hχ : ∀ i : Fin (n - 1), χ (LevelBraidQuotient.ofBraid N K (σ i)) =
      (levelSqrt N K : ℂ) * (levelRoot N K)⁻¹) :
    χ ((jonesWenzlIdempotents N K n).1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : χ (LevelBraidQuotient.permBraidSum N K (m + 1)
      (-(levelRoot N K * (levelSqrt N K : ℂ)⁻¹))) = 0 :=
    Homfly.SkeinAlgebra.algHom_braidSum_neg_weight_eq_zero (exp_ne_zero _)
      (levelSqrt N K).ne_zero (by omega) χ hχ
  rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer,
    neg_levelRoot_zpow N K hN, map_smul, key, smul_zero]

/-- For `N ≥ 1`, where `[n]!` is invertible, `f_n` is not zero. -/
theorem symmetrizer_ne_zero (N K : ℕ) (hN : N ≠ 0) (n : ℕ)
    (h : QuantumGroup.qFactorial (levelSqrt N K) n ≠ 0) :
    (jonesWenzlIdempotents N K n).2 ≠ 0 := by
  obtain ⟨χ, hχ⟩ := (exists_characters N K n).1
  intro h0
  have h1 := character_symmetrizer N K hN n h χ hχ
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- For `N ≥ 1`, where `[n]!` is invertible, `g_n` is not zero. -/
theorem antisymmetrizer_ne_zero (N K : ℕ) (hN : N ≠ 0) (n : ℕ)
    (h : QuantumGroup.qFactorial (levelSqrt N K) n ≠ 0) :
    (jonesWenzlIdempotents N K n).1 ≠ 0 := by
  obtain ⟨χ, hχ⟩ := (exists_characters N K n).2
  intro h0
  have h1 := character_antisymmetrizer N K hN n h χ hχ
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- For `N ≥ 1` and `n ≥ 2`, where `[n]!` is invertible, `f_n` and `g_n` are different. -/
theorem symmetrizer_ne_antisymmetrizer (N K : ℕ) (hN : N ≠ 0) (n : ℕ) (hn : 2 ≤ n)
    (h : QuantumGroup.qFactorial (levelSqrt N K) n ≠ 0) :
    (jonesWenzlIdempotents N K n).2 ≠ (jonesWenzlIdempotents N K n).1 := by
  obtain ⟨χ, hχ⟩ := (exists_characters N K n).1
  intro h0
  have h1 := character_symmetrizer N K hN n h χ hχ
  rw [h0, character_antisymmetrizer_eq_zero N K hN n hn χ hχ] at h1
  exact zero_ne_one h1

/-! ### Where the quantum factorial vanishes -/

/-- For `K + N ≥ 2` and `n ≥ K + N`, where `[n]! = 0`, the element `f_n` is `0`. -/
theorem symmetrizer_eq_zero (N K : ℕ) (h : 2 ≤ K + N) (n : ℕ) (hn : K + N ≤ n) :
    (jonesWenzlIdempotents N K n).2 = 0 := by
  have h0 : QuantumGroup.qFactorial (levelSqrt N K) n = 0 := by
    by_contra hne
    exact absurd ((qFactorial_levelSqrt_ne_zero_iff N K h n).1 hne) (by omega)
  rw [snd_jonesWenzlIdempotents, LevelBraidQuotient.qSymmetrizer, h0, inv_zero, zero_mul, zero_smul]

/-- For `K + N ≥ 2` and `n ≥ K + N`, where `[n]! = 0`, the element `g_n` is `0`. -/
theorem antisymmetrizer_eq_zero (N K : ℕ) (h : 2 ≤ K + N) (n : ℕ) (hn : K + N ≤ n) :
    (jonesWenzlIdempotents N K n).1 = 0 := by
  have h0 : QuantumGroup.qFactorial (levelSqrt N K) n = 0 := by
    by_contra hne
    exact absurd ((qFactorial_levelSqrt_ne_zero_iff N K h n).1 hne) (by omega)
  rw [fst_jonesWenzlIdempotents, LevelBraidQuotient.qAntisymmetrizer,
    h0, inv_zero, zero_mul, zero_smul]

end Hecke.JonesWenzlSanity
