/-
Log-canonical Poisson brackets under mutation of extended clusters.
-/
import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Cluster.ExchangeType
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Log-canonical Poisson brackets and mutation

Let `{y i, y j} = Ω i j • (y i * y j)` on an extended cluster `y` with exchange matrix `B`, whose
column labels name rows by `f`. If `Bᵀ Ω` is a diagonal matrix `d` followed by zero columns, the
mutated cluster is log-canonical for the matrix `exchangeForm f B k Ω`, and the mutated pair
satisfies the same condition with the same `d`. Conversely, log-canonicity of one mutated cluster
forces the row of `Bᵀ Ω` at the mutation index to vanish off its diagonal place.

This is the computation of Gekhtman, Shapiro and Vainshtein, in the form of the classical limit
of the compatible pairs of Berenstein and Zelevinsky.
-/

noncomputable section

namespace PoissonAlgebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (P : PoissonAlgebra K F)

/-- A Poisson bracket changes sign with its arguments. -/
theorem bracket_eq_neg_bracket (a b : F) : P.bracket a b = -P.bracket b a := by
  have h := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The Leibniz rule in the first argument. -/
theorem bracket_mul_left (a b c : F) :
    P.bracket (a * b) c = P.bracket a c * b + a * P.bracket b c := by
  rw [P.bracket_eq_neg_bracket (a * b), P.leibniz, P.bracket_eq_neg_bracket a,
    P.bracket_eq_neg_bracket b]
  ring

/-- The bracket of one with anything is zero. -/
theorem bracket_one_left (c : F) : P.bracket 1 c = 0 := by
  have h := P.bracket_mul_left 1 1 c
  rw [mul_one, mul_one, one_mul] at h
  exact left_eq_add.1 h

/-- The logarithmic derivatives of the factors of a monomial add up to that of the monomial. -/
theorem bracket_prod_pow {ι : Type*} (s : Finset ι) (y : ι → F) (e : ι → ℕ) (c : ι → K) (z : F)
    (h : ∀ i, P.bracket (y i) z = c i • (y i * z)) :
    P.bracket (∏ i ∈ s, y i ^ e i) z = (∑ i ∈ s, (e i : K) * c i) • ((∏ i ∈ s, y i ^ e i) * z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket_one_left]
  | insert a s ha ih =>
    have hp : ∀ n : ℕ, P.bracket (y a ^ n) z = ((n : K) * c a) • (y a ^ n * z) := by
      intro n
      induction n with
      | zero => simp [bracket_one_left]
      | succ n hn =>
        rw [pow_succ, bracket_mul_left, hn, h]
        simp only [Algebra.smul_def, map_mul, map_natCast, Nat.cast_succ, map_add, map_one]
        ring
    rw [Finset.prod_insert ha, Finset.sum_insert ha, bracket_mul_left, hp, ih]
    simp only [Algebra.smul_def, map_add]
    ring

end PoissonAlgebra

namespace Cluster

open PoissonAlgebra

variable {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The matrix `Bᵀ Ω` is the diagonal matrix `d` followed by zero columns. -/
def IsPoissonPair (f : κ → ι) (B : Matrix ι κ ℤ) (Ω : ι → ι → K) (d : κ → K) : Prop :=
  ∀ l j, ∑ i, (B i l : K) * Ω i j = if f l = j then d l else 0

variable (f : κ → ι) (B : Matrix ι κ ℤ) (k : κ) (Ω : ι → ι → K)

/-- The coefficient of the new variable at the mutation index with the variable `j`. -/
def exchangeRow (j : ι) : K := ∑ i, ((B i k).toNat : K) * Ω i j - Ω (f k) j

/-- The coefficient matrix of the bracket in the mutated cluster. -/
def exchangeForm (i j : ι) : K :=
  if i = f k then (if j = f k then 0 else exchangeRow f B k Ω j)
  else if j = f k then -exchangeRow f B k Ω i else Ω i j

variable {f B k Ω}

/-- The coefficient matrix of a mutated cluster is skew-symmetric. -/
theorem exchangeForm_skew (hΩ : ∀ i j, Ω i j = -Ω j i) (i j : ι) :
    exchangeForm f B k Ω i j = -exchangeForm f B k Ω j i := by
  unfold exchangeForm
  split_ifs <;> simp [← hΩ]

omit [DecidableEq ι] in
/-- The negative parts of a column weigh the coefficients as the positive parts, less the value
of the column. -/
theorem sum_toNat_neg_mul (j : ι) : ∑ i, ((-B i k).toNat : K) * Ω i j =
    ∑ i, ((B i k).toNat : K) * Ω i j - ∑ i, (B i k : K) * Ω i j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  congr 1
  rw [← Int.cast_natCast, ← Int.cast_natCast (B i k).toNat, ← Int.cast_sub]
  exact congrArg _ (by omega)

/-- The symmetrising identity of a pair: `Bᵀ Ω B` is skew-symmetric. -/
theorem IsPoissonPair.symmetrizer {d : κ → K} (h : IsPoissonPair f B Ω d)
    (hΩ : ∀ i j, Ω i j = -Ω j i) (l m : κ) :
    d l * (B (f l) m : K) = -(d m * (B (f m) l : K)) := by
  have e : ∀ p q : κ, ∑ j, ∑ i, (B i p : K) * Ω i j * (B j q : K) = d p * (B (f p) q : K) := by
    intro p q
    calc ∑ j, ∑ i, (B i p : K) * Ω i j * (B j q : K)
        = ∑ j, (if f p = j then d p else 0) * (B j q : K) :=
          Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, h p j]
      _ = d p * (B (f p) q : K) := by simp [ite_mul]
  rw [← e l m, ← e m l, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hΩ i j]
  ring

/-- For a sign-skew-symmetric principal part the symmetrising identity holds for the positive
parts. -/
theorem IsPoissonPair.toNat_symmetrizer {d : κ → K} (h : IsPoissonPair f B Ω d)
    (hΩ : ∀ i j, Ω i j = -Ω j i) (hsign : ∀ a b, 0 < B (f a) b ↔ B (f b) a < 0) (l : κ) :
    d l * ((B (f l) k).toNat : K) = d k * ((-B (f k) l).toNat : K) := by
  have hz : ∀ a b, 0 ≤ B (f b) a → B (f a) b ≤ 0 := fun a b hab =>
    not_lt.1 fun hp => absurd ((hsign a b).1 hp) (not_lt.2 hab)
  by_cases hp : 0 < B (f l) k
  · have hn : B (f k) l < 0 := (hsign l k).1 hp
    have h1 : ((B (f l) k).toNat : K) = (B (f l) k : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
    have h2 : ((-B (f k) l).toNat : K) = -(B (f k) l : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
    rw [h1, h2, h.symmetrizer hΩ l k, mul_neg]
  · have h1 : (B (f l) k).toNat = 0 := by omega
    have h2 : (-B (f k) l).toNat = 0 := by
      rcases lt_or_ge (B (f k) l) 0 with hk | hk
      · exact absurd ((hsign l k).2 hk) hp
      · omega
    simp [h1, h2]

/-- **Mutation preserves the pairs**: the mutated matrix and the mutated coefficient matrix
satisfy the condition with the same diagonal matrix. -/
theorem IsPoissonPair.mutate [DecidableEq κ] {d : κ → K} (h : IsPoissonPair f B Ω d)
    (hf : Function.Injective f) (hΩ : ∀ i j, Ω i j = -Ω j i) (hΩ₀ : ∀ i, Ω i i = 0)
    (hsign : ∀ a b, 0 < B (f a) b ↔ B (f b) a < 0) :
    IsPoissonPair f (matrixMutation f B k) (exchangeForm f B k Ω) d := by
  have hkk : B (f k) k = 0 := by
    rcases lt_trichotomy (B (f k) k) 0 with hs | hs | hs
    · exact absurd ((hsign k k).2 hs) (by omega)
    · exact hs
    · exact absurd ((hsign k k).1 hs) (by omega)
  -- the three weighted sums of the new row
  have hrowB : ∀ l, ∑ i, (B i l : K) * exchangeRow f B k Ω i =
      (if l = k then d k else 0) - d l * ((B (f l) k).toNat : K) := by
    intro l
    simp only [exchangeRow, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e1 : ∀ p, ∑ i, (B i l : K) * (((B p k).toNat : K) * Ω p i) =
        -(((B p k).toNat : K) * if f l = p then d l else 0) := by
      intro p
      rw [← h l p, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hΩ p i]; ring
    have e2 : ∑ i, (B i l : K) * Ω (f k) i = -(if f l = f k then d l else 0) := by
      rw [← h l (f k), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hΩ (f k) i]; ring
    rw [Finset.sum_congr rfl fun p _ => e1 p, e2]
    simp only [mul_ite, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, hf.eq_iff]
    rcases eq_or_ne l k with rfl | hl
    · simp [hkk]
    · simp [hl]; ring
  have hrowP : ∑ i, ((B i k).toNat : K) * exchangeRow f B k Ω i =
      exchangeRow f B k Ω (f k) := by
    simp only [exchangeRow, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, hΩ₀, sub_zero]
    have e : ∑ i, ∑ p, ((B i k).toNat : K) * (((B p k).toNat : K) * Ω p i) = 0 := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hne heq => ?_)
        (fun p _ => Finset.mem_univ _) (fun p _ => rfl)
      · change ((B p.1 k).toNat : K) * (((B p.2 k).toNat : K) * Ω p.2 p.1) +
          ((B p.2 k).toNat : K) * (((B p.1 k).toNat : K) * Ω p.1 p.2) = 0
        rw [hΩ p.1 p.2]
        ring
      · refine hne ?_
        have hq : p.2 = p.1 := congrArg Prod.fst heq
        rw [hq]
        simp [hΩ₀]
    rw [e, zero_sub, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hΩ i (f k)]; ring
  intro l j
  rcases eq_or_ne l k with rfl | hl
  · have hb : ∀ i, matrixMutation f B l i l = -B i l := fun i =>
      matrixMutation_of_eq f B l i l (Or.inr rfl)
    simp only [hb, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    rcases eq_or_ne j (f l) with rfl | hj
    · have e : ∀ i, (B i l : K) * exchangeForm f B l Ω i (f l) =
          -((B i l : K) * exchangeRow f B l Ω i) := by
        intro i
        rcases eq_or_ne i (f l) with rfl | hi
        · simp [hkk]
        · simp [exchangeForm, hi]
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_neg_distrib, neg_neg, hrowB, if_pos rfl,
        if_pos rfl, hkk]
      simp
    · have e : ∀ i, (B i l : K) * exchangeForm f B l Ω i j = (B i l : K) * Ω i j := by
        intro i
        rcases eq_or_ne i (f l) with rfl | hi
        · simp [hkk]
        · simp [exchangeForm, hi, hj]
      rw [Finset.sum_congr rfl fun i _ => e i, h l j, if_neg hj.symm, neg_zero]
  · have hfl : f l ≠ f k := fun he => hl (hf he)
    let a : ι → K := fun i =>
      (B i l : K) + ((B i k).toNat : K) * (B (f k) l : K) + (B i k : K) * ((-B (f k) l).toNat : K)
    have hb : ∀ i, i ≠ f k → (matrixMutation f B k i l : K) = a i := by
      intro i hi
      have hmax : ∀ z : ℤ, max z 0 = (z.toNat : ℤ) := fun z => by omega
      rw [matrixMutation_of_ne f B k i l hi hl, hmax, hmax]
      simp only [a, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    have hbk : matrixMutation f B k (f k) l = -B (f k) l :=
      matrixMutation_of_eq f B k (f k) l (Or.inl rfl)
    have hak : a (f k) = (B (f k) l : K) := by simp [a, hkk]
    have hsplit : ∀ g : ι → K, ∀ c : K, (∀ i, i ≠ f k → exchangeForm f B k Ω i j = g i) →
        exchangeForm f B k Ω (f k) j = c →
        ∑ i, (matrixMutation f B k i l : K) * exchangeForm f B k Ω i j =
          ∑ i, a i * g i - (B (f k) l : K) * g (f k) - (B (f k) l : K) * c := by
      intro g c hg hc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f k)),
        ← Finset.add_sum_erase _ (fun i => a i * g i) (Finset.mem_univ (f k)), hc, hbk, hak,
        Int.cast_neg]
      have e : ∑ i ∈ Finset.univ.erase (f k),
          (matrixMutation f B k i l : K) * exchangeForm f B k Ω i j =
          ∑ i ∈ Finset.univ.erase (f k), a i * g i :=
        Finset.sum_congr rfl fun i hi => by
          rw [hb i (Finset.ne_of_mem_erase hi), hg i (Finset.ne_of_mem_erase hi)]
      rw [e]
      ring
    have hsum : ∀ g : ι → K, ∑ i, a i * g i = (∑ i, (B i l : K) * g i) +
        (B (f k) l : K) * ∑ i, ((B i k).toNat : K) * g i +
        ((-B (f k) l).toNat : K) * ∑ i, (B i k : K) * g i := by
      intro g
      simp only [a, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rcases eq_or_ne j (f k) with rfl | hj
    · rw [hsplit (fun i => -exchangeRow f B k Ω i) 0 (fun i hi => by simp [exchangeForm, hi])
        (by simp [exchangeForm]), hsum, if_neg hfl]
      simp only [mul_neg, Finset.sum_neg_distrib, hrowB, hrowP, if_neg hl, hkk,
        h.toNat_symmetrizer hΩ hsign l]
      simp
      ring
    · rw [hsplit (fun i => Ω i j) (exchangeRow f B k Ω j)
        (fun i hi => by simp [exchangeForm, hi, hj]) (by simp [exchangeForm, hj]), hsum, h l j,
        h k j, if_neg hj.symm, exchangeRow]
      ring

variable {F : Type*} [Field F] [Algebra K F] (P : PoissonAlgebra K F)

/-- **The mutated cluster is log-canonical**, with the matrix `exchangeForm`. -/
theorem bracket_exchange {y y' : ι → F} (hy : ∀ i j, P.bracket (y i) (y j) = Ω i j • (y i * y j))
    (hy' : ∀ i, i ≠ f k → y' i = y i) (hk : y (f k) ≠ 0)
    (hrel : y (f k) * y' (f k) = ∏ i, y i ^ (B i k).toNat + ∏ i, y i ^ (-B i k).toNat)
    (h : ∀ j, j ≠ f k → ∑ i, (B i k : K) * Ω i j = 0) (i j : ι) :
    P.bracket (y' i) (y' j) = exchangeForm f B k Ω i j • (y' i * y' j) := by
  have hrow : ∀ j, j ≠ f k →
      P.bracket (y' (f k)) (y j) = exchangeRow f B k Ω j • (y' (f k) * y j) := by
    intro j hj
    have h1 := congrArg (fun z => P.bracket z (y j)) hrel
    simp only [map_add, LinearMap.add_apply] at h1
    rw [bracket_mul_left, hy, bracket_prod_pow P _ y _ _ _ fun i => hy i j,
      bracket_prod_pow P _ y _ _ _ fun i => hy i j, sum_toNat_neg_mul j, h j hj, sub_zero,
      ← smul_add, ← add_mul, ← hrel] at h1
    refine mul_left_cancel₀ hk ?_
    simp only [exchangeRow, Algebra.smul_def, map_sub] at h1 ⊢
    linear_combination h1
  unfold exchangeForm
  rcases eq_or_ne i (f k) with rfl | hi <;> rcases eq_or_ne j (f k) with hj | hj
  · subst hj
    simp [P.bracket_self]
  · rw [if_pos rfl, if_neg hj, hy' j hj, hrow j hj]
  · subst hj
    rw [if_neg hi, if_pos rfl, hy' i hi, P.bracket_eq_neg_bracket, hrow i hi, neg_smul,
      mul_comm (y i)]
  · rw [if_neg hi, if_neg hj, hy' i hi, hy' j hj, hy]

/-- **Log-canonicity of one mutated cluster** forces the row of `Bᵀ Ω` at the mutation index to
vanish off the mutation index, when the two monomials of the exchange relation differ. -/
theorem sum_mul_eq_zero_of_bracket_exchange {y : ι → F} {y₁ : F} (hy : AlgebraicIndependent K y)
    (hΩ : ∀ i j, P.bracket (y i) (y j) = Ω i j • (y i * y j)) (hne : ∃ i, B i k ≠ 0)
    (hrel : y (f k) * y₁ = ∏ i, y i ^ (B i k).toNat + ∏ i, y i ^ (-B i k).toNat)
    {j : ι} {ω : K} (hω : P.bracket y₁ (y j) = ω • (y₁ * y j)) :
    ∑ i, (B i k : K) * Ω i j = 0 := by
  have h1 := congrArg (fun z => P.bracket z (y j)) hrel
  simp only [map_add, LinearMap.add_apply] at h1
  rw [bracket_mul_left, hΩ, hω, bracket_prod_pow P _ y _ _ _ fun i => hΩ i j,
    bracket_prod_pow P _ y _ _ _ fun i => hΩ i j, sum_toNat_neg_mul j] at h1
  simp only [Algebra.smul_def, map_sub] at h1
  set a := ∑ i, ((B i k).toNat : K) * Ω i j
  set s := ∑ i, (B i k : K) * Ω i j
  have h2 : algebraMap K F (a - ω - Ω (f k) j) * ∏ i, y i ^ (B i k).toNat +
      algebraMap K F (a - s - ω - Ω (f k) j) * ∏ i, y i ^ (-B i k).toNat = 0 := by
    refine mul_right_cancel₀ (hy.ne_zero j) ?_
    simp only [map_sub]
    linear_combination -h1 + (algebraMap K F (Ω (f k) j) + algebraMap K F ω) * (y j) * hrel
  let u : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (B i k).toNat
  let v : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (-B i k).toNat
  have huv : u ≠ v := by
    obtain ⟨i, hi⟩ := hne
    intro he
    have := congrArg (fun w => w i) he
    simp only [u, v, Finsupp.coe_equivFunOnFinite_symm] at this
    omega
  have hev : ∀ (w : ι →₀ ℕ) (c : K), MvPolynomial.aeval y (MvPolynomial.monomial w c) =
      algebraMap K F c * ∏ i, y i ^ w i := by
    intro w c
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  have h3 := (injective_iff_map_eq_zero _).1 hy
    (MvPolynomial.monomial u (a - ω - Ω (f k) j) +
      MvPolynomial.monomial v (a - s - ω - Ω (f k) j)) (by
        rw [map_add, hev, hev]
        simpa [u, v] using h2)
  have h4 := congrArg (MvPolynomial.coeff u) h3
  have h5 := congrArg (MvPolynomial.coeff v) h3
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero,
    ↓reduceIte, if_neg huv, if_neg huv.symm, add_zero, zero_add] at h4 h5
  linear_combination h4 - h5

end Cluster
