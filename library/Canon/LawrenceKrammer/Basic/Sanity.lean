import Canon.LawrenceKrammer.Basic
import Canon.Lemmas.LawrenceKrammer.Positivity
import Canon.Lemmas.Braid.Generators
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Lawrence–Krammer representation

* The representation sends each Artin generator to the matrix of the formula, and it is the only
  homomorphism that does so; the image of `v_{j,k}` under `σ_i` lies in the span of the `v_{a,b}`
  with `a`, `b` among `i`, `i + 1`, `j`, `k`.
* Two strands: the generator acts on the one basis vector by `-t q²`, its powers by the powers
  of this scalar; over the rationals at `q = 2`, `t = 3` its cube acts by `-1728`, and the
  representation is faithful.
* The ring of the source: over `ℤ[q^{±1}, t^{±1}]`, the group ring of `ℤ × ℤ`, with `q` and `t`
  the two generators, the generator for two strands acts by `-t q²`, the negative of the
  monomial of bidegree `(2, 1)`.
* Extension of scalars along a ring homomorphism.
* Three strands: the full twist `(σ_1 σ_2)³` acts by the scalar `q⁶ t²`. Every number `n` of
  strands: the full twist `(σ_{n-1} ⋯ σ_1)^n` acts by the scalar `q^{2n} t²`.
* Over a field the matrix of every braid has rank `n (n - 1) / 2`.
* Three strands at `q = 2`, `t = 3`: the square of a generator does not act trivially, so the
  representation does not factor through the symmetric group.
* A failure: at `q = 1`, `t = -1` the squares of the generators act trivially, so the
  representation is not faithful for these parameters.
-/

namespace LawrenceKrammer.BasicSanity

open Braid Braid.BraidGroup Matrix

variable {R : Type*} [CommRing R]

/-! ### The generators -/

/-- The representation sends the generator `σ i` to the matrix of the formula. -/
theorem rep_σ_val (q t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    (rep q t n (σ i)).val = genMatrix (q : R) (t : R) n i := by
  rw [rep, lift_σ]
  rfl

/-- The representation is the only homomorphism to the invertible matrices that sends each
generator `σ i` to the matrix of the formula. -/
theorem rep_unique (q t : Rˣ) (n : ℕ)
    (f : BraidGroup n →* GL {p : Fin n × Fin n // p.1 < p.2} R)
    (hf : ∀ i, (f (σ i)).val = genMatrix (q : R) (t : R) n i) : f = rep q t n := by
  apply hom_ext
  intro i
  apply Units.ext
  rw [hf, rep_σ_val]

/-- The braid `σ i` sends the basis vector `v_{j,k}` into the span of the basis vectors
`v_{a,b}` with `a` and `b` among `i`, `i + 1`, `j`, `k` (Claim 4.2 of the source): an entry of
the matrix of `σ i` that is not zero, in row `(a, b)` and column `(j, k)`, has both `a` and `b`
among these four numbers. -/
theorem rep_σ_apply_ne_zero (q t : Rˣ) {n : ℕ} (i : Fin (n - 1))
    (α β : {p : Fin n × Fin n // p.1 < p.2}) (h : (rep q t n (σ i)).val α β ≠ 0) :
    ((α.1.1 : ℕ) = i ∨ (α.1.1 : ℕ) = i + 1 ∨ α.1.1 = β.1.1 ∨ α.1.1 = β.1.2) ∧
      ((α.1.2 : ℕ) = i ∨ (α.1.2 : ℕ) = i + 1 ∨ α.1.2 = β.1.1 ∨ α.1.2 = β.1.2) := by
  rw [rep_σ_val] at h
  simp only [Fin.ext_iff]
  by_contra hc
  apply h
  change coeff (q : R) (t : R) i β.1.1 β.1.2 α.1.1 α.1.2 = 0
  unfold coeff
  split_ifs <;> simp only [Prod.mk.injEq] at * <;> first | omega | simp

/-! ### Two strands -/

/-- For two strands there is one basis vector. -/
theorem subsingleton_two : Subsingleton {p : Fin 2 × Fin 2 // p.1 < p.2} :=
  ⟨by decide⟩

/-- Two strands: the power `σ_1 ^ m` acts on the basis vector `v_{1,2}` by `(-t q²) ^ m`. -/
theorem rep_two_pow (q t : Rˣ) (m : ℕ) (a b : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
    (rep q t 2 (σ 0 ^ m)).val a b = (-((t : R) * (q : R) ^ 2)) ^ m := by
  have := subsingleton_two
  have h1 : ∀ a b : {p : Fin 2 × Fin 2 // p.1 < p.2},
      (rep q t 2 (σ 0)).val a b = -((t : R) * (q : R) ^ 2) := by
    intro a b
    rw [rep_σ_val]
    obtain ⟨⟨a1, a2⟩, ha⟩ := a
    obtain ⟨⟨b1, b2⟩, hb⟩ := b
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      first
      | exact absurd ha (by decide)
      | exact absurd hb (by decide)
      | simp [genMatrix, coeff]
  induction m generalizing a b with
  | zero =>
    rw [pow_zero, map_one, Units.val_one, Subsingleton.elim a b, Matrix.one_apply_eq, pow_zero]
  | succ m ih =>
    rw [pow_succ (σ 0), map_mul, Units.val_mul, Matrix.mul_apply, Fintype.sum_subsingleton _ a,
      ih, h1]
    exact (pow_succ _ m).symm

/-- Two strands: the generator acts on the basis vector `v_{1,2}` by `-t q²`. -/
theorem rep_two (q t : Rˣ) (a b : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
    (rep q t 2 (σ 0)).val a b = -((t : R) * (q : R) ^ 2) := by
  have h := rep_two_pow q t 1 a b
  rwa [pow_one, pow_one] at h

/-- Two strands over the rationals at `q = 2`, `t = 3`: the cube of the generator acts by
`(-12)³ = -1728`. -/
theorem rep_two_rat (a b : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
    (rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 2 (σ 0 ^ 3)).val a b =
      -1728 := by
  rw [rep_two_pow]
  norm_num

/-- Two strands over the rationals at `q = 2`, `t = 3`: the representation is faithful. -/
theorem rep_two_rat_injective :
    Function.Injective
      (rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 2) := by
  rw [injective_iff_map_eq_one]
  intro b hb
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = σ 0 ^ k :=
    ⟨Multiplicative.toAdd (twoEquivInt b), by
      apply twoEquivInt.injective
      rw [map_zpow, twoEquivInt_apply, twoEquivInt_apply, exponentSum_σ, ← ofAdd_zsmul,
        smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  have key : ∀ m : ℕ, m ≠ 0 → σ (0 : Fin (2 - 1)) ^ m ≠ 1 ∧
      rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 2 (σ 0 ^ m) ≠ 1 := by
    intro m hm
    refine ⟨σ_pow_ne_one 0 hm, fun h => ?_⟩
    have h1 := rep_two_pow (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) m
      ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩
    rw [h, Units.val_one, Matrix.one_apply_eq] at h1
    have h2 : |(-((3 : ℚ) * 2 ^ 2)) ^ m| = 12 ^ m := by
      rw [abs_pow]
      norm_num
    have h3 : (1 : ℚ) < 12 ^ m := one_lt_pow₀ (by norm_num) hm
    simp only [Units.val_mk0] at h1
    rw [← h1, abs_one] at h2
    rw [← h2] at h3
    exact lt_irrefl _ h3
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · exfalso
    have h := (key (-k).toNat (by omega)).2
    apply h
    have hk' : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, hk', zpow_neg, map_inv, hb, inv_one]
  · rw [zpow_zero]
  · exfalso
    have h := (key k.toNat (by omega)).2
    apply h
    have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, hk', hb]

/-! ### The ring of the source -/

/-- The unit `q` of the ring `ℤ[q^{±1}, t^{±1}]`, realised as the group ring of `ℤ × ℤ`: the
monomial of bidegree `(1, 0)`. -/
noncomputable def laurentQ : (AddMonoidAlgebra ℤ (ℤ × ℤ))ˣ :=
  Units.map (AddMonoidAlgebra.of ℤ (ℤ × ℤ)) (toUnits (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))

/-- The unit `t` of the ring `ℤ[q^{±1}, t^{±1}]`: the monomial of bidegree `(0, 1)`. -/
noncomputable def laurentT : (AddMonoidAlgebra ℤ (ℤ × ℤ))ˣ :=
  Units.map (AddMonoidAlgebra.of ℤ (ℤ × ℤ)) (toUnits (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))

/-- Over the ring of the source, with `q` and `t` the two generators, the generator for two
strands acts by `-t q²`, the negative of the monomial of bidegree `(2, 1)`. -/
theorem rep_two_laurent (a b : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
    (rep laurentQ laurentT 2 (σ 0)).val a b =
      -AddMonoidAlgebra.single ((2, 1) : ℤ × ℤ) (1 : ℤ) := by
  rw [rep_two]
  simp [laurentQ, laurentT, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single]

/-! ### Extension of scalars -/

/-- The representation is compatible with ring homomorphisms. -/
theorem map_comp_rep {S : Type*} [CommRing S] (f : R →+* S) (q t : Rˣ) (n : ℕ) :
    (Matrix.GeneralLinearGroup.map f).comp (rep q t n) =
      rep (Units.map (f : R →* S) q) (Units.map (f : R →* S) t) n := by
  apply hom_ext
  intro i
  apply Units.ext
  rw [MonoidHom.comp_apply, rep_σ_val]
  exact (congrArg (fun M : Matrix _ _ R => M.map f) (rep_σ_val q t n i)).trans
    (genMatrix_map (q : R) (t : R) f n i)

/-! ### The full twist -/

/-- Three strands: the full twist `(σ_1 σ_2)³`, which generates the centre of the braid group,
acts by the scalar `q⁶ t²`. -/
theorem rep_fullTwist_three (q t : Rˣ) :
    (rep q t 3 ((σ 0 * σ 1) ^ 3)).val = ((q : R) ^ 6 * (t : R) ^ 2) • (1 : Matrix _ _ R) := by
  have key : ∀ x y : R, genMatrix x y 3 0 * genMatrix x y 3 1 *
      (genMatrix x y 3 0 * genMatrix x y 3 1) * (genMatrix x y 3 0 * genMatrix x y 3 1) =
        (x ^ 6 * y ^ 2) • (1 : Matrix _ _ R) := by
    intro x y
    apply Matrix.mulVec_injective
    funext c
    apply emb_injective
    have h0 : ((0 : Fin (3 - 1)) : ℕ) = 0 := rfl
    have h1 : ((1 : Fin (3 - 1)) : ℕ) = 1 := rfl
    simp only [← Matrix.mulVec_mulVec, ← act_emb, Matrix.smul_mulVec, Matrix.one_mulVec,
      map_smul, h0, h1]
    have h := ext_emb (f := act x y 0 ∘ₗ act x y 1 ∘ₗ act x y 0 ∘ₗ act x y 1 ∘ₗ act x y 0 ∘ₗ
      act x y 1) (g := (x ^ 6 * y ^ 2) • LinearMap.id) 3 (fun c d hcd hd => by
        have hc : c = 0 ∨ c = 1 := by omega
        have hd' : d = 1 ∨ d = 2 := by omega
        rcases hc with rfl | rfl <;> rcases hd' with rfl | rfl <;>
          first
          | (exfalso; omega)
          | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.smul_apply,
              LinearMap.id_apply, map_add, map_sub, map_smul, act_two, act_three,
              act_four, act_five, act_six, Nat.reduceAdd]; module)) c
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using h
  rw [pow_succ, pow_succ, pow_one, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, rep_σ_val, rep_σ_val]
  exact key q t

/-- Every number of strands: the full twist `(σ_{n-1} ⋯ σ_1)^n`, the `n`-th power of the product
of all generators in decreasing order, acts by the scalar `q^{2n} t²`. -/
theorem rep_fullTwist (q t : Rˣ) (n : ℕ) :
    (rep q t n ((List.ofFn σ).reverse.prod ^ n)).val =
      ((q : R) ^ (2 * n) * (t : R) ^ 2) • (1 : Matrix _ _ R) := by
  have h : (rep q t n (List.ofFn σ).reverse.prod).val =
      (List.ofFn (genMatrix (q : R) (t : R) n)).reverse.prod := by
    have h1 := map_list_prod ((Units.coeHom _).comp (rep q t n)) (List.ofFn σ).reverse
    rw [List.map_reverse, List.map_ofFn] at h1
    rw [show (List.ofFn (genMatrix (q : R) (t : R) n)) =
      List.ofFn (⇑((Units.coeHom _).comp (rep q t n)) ∘ σ) from
        congrArg List.ofFn (funext fun i => (rep_σ_val q t n i).symm)]
    exact h1
  rw [map_pow, Units.val_pow_eq_pow_val, h]
  exact genMatrix_fullTwist (q : R) (t : R) n

/-- Every number of strands, over a field: the matrix of every braid has rank `n (n - 1) / 2`,
the number of the basis vectors `v_{j,k}`. -/
theorem rank_rep {K : Type*} [Field K] (q t : Kˣ) (n : ℕ) (b : BraidGroup n) :
    (rep q t n b).val.rank = n * (n - 1) / 2 := by
  rw [Matrix.rank_of_isUnit _ (rep q t n b).isUnit, Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

/-! ### Not through the symmetric group -/

/-- Three strands over the rationals at `q = 2`, `t = 3`: the square of the first generator
multiplies the basis vector `v_{1,2}` by `(t q²)² = 144`, so it does not act trivially and the
representation does not factor through the symmetric group. -/
theorem rep_three_sq_ne_one :
    rep (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) 3 (σ 0 ^ 2) ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : GL {p : Fin 3 × Fin 3 // p.1 < p.2} ℚ =>
    g.val ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩) h
  simp only [pow_two, map_mul, Units.val_mul, rep_σ_val, Units.val_mk0, Units.val_one,
    Matrix.one_apply_eq] at h1
  have h2 : (genMatrix (2 : ℚ) 3 3 0 * genMatrix (2 : ℚ) 3 3 0) ⟨(0, 1), by decide⟩
      ⟨(0, 1), by decide⟩ = 144 := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨(0, 1), by decide⟩ :
      {p : Fin 3 × Fin 3 // p.1 < p.2})]
    · simp [genMatrix, coeff]
      norm_num
    · intro b hb
      obtain ⟨⟨b1, b2⟩, hb'⟩ := b
      fin_cases b1 <;> fin_cases b2 <;>
        first
        | exact absurd hb' (by decide)
        | exact absurd rfl hb
        | simp [genMatrix, coeff]
  rw [h2] at h1
  norm_num at h1

/-! ### A failure of faithfulness -/

/-- At `q = 1`, `t = -1` the square of every generator acts trivially: the generators then
permute the basis vectors as the transpositions of neighbours permute the pairs. -/
theorem rep_one_neg_one_sq (n : ℕ) (i : Fin (n - 1)) :
    rep (1 : Rˣ) (-1) n (σ i ^ 2) = 1 := by
  have key : genMatrix (1 : R) (-1) n i * genMatrix (1 : R) (-1) n i = 1 := by
    apply Matrix.mulVec_injective
    funext c
    apply emb_injective
    simp only [← Matrix.mulVec_mulVec, ← act_emb, Matrix.one_mulVec]
    have h : act (1 : R) (-1) i ∘ₗ act (1 : R) (-1) i = LinearMap.id := by
      refine lhom_ext_one fun p => ?_
      obtain ⟨c, d⟩ := p
      by_cases hcd : c < d
      · have hc : c < (i : ℕ) ∨ c = i ∨ c = i + 1 ∨ (i : ℕ) + 1 < c := by omega
        have hd' : d < (i : ℕ) ∨ d = i ∨ d = i + 1 ∨ (i : ℕ) + 1 < d := by omega
        rcases hc with hc | rfl | rfl | hc <;> rcases hd' with hd' | rfl | rfl | hd' <;>
          first
          | (exfalso; omega)
          | (simp (disch := omega) only [LinearMap.comp_apply, LinearMap.id_apply, map_add,
              map_sub, map_smul, act_fix, act_two, act_three, act_four, act_five, act_six] <;>
              module)
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, act_of_not_lt (1 : R) (-1) hcd]
    exact LinearMap.congr_fun h (emb n c)
  apply Units.ext
  rw [pow_two, map_mul, Units.val_mul, rep_σ_val]
  simpa only [Units.val_one, Units.val_neg] using key

/-- At `q = 1`, `t = -1` the representation is not faithful, for at least two strands. -/
theorem not_injective_one_neg_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Injective (rep (1 : Rˣ) (-1) n) := by
  intro h
  have h1 : σ (⟨0, by omega⟩ : Fin (n - 1)) ^ 2 = 1 :=
    h (by rw [rep_one_neg_one_sq, map_one])
  exact σ_pow_ne_one _ two_ne_zero h1

end LawrenceKrammer.BasicSanity
