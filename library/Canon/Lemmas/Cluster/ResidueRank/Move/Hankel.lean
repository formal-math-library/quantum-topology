/-
Hankel matrices of two inverse polynomials have the same ranks of minors.
-/
import Canon.Lemmas.Cluster.ResidueRank.Move.FormRank
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Hankel matrices of inverse polynomials

Let `e * h = 1` be polynomials over an algebra with constant term one, of degrees at most `m` and
`m'`, and let `m + m' = n + n'`. The Hankel matrices with the coefficients `e (m - n + 1 + s + t)`,
`s, t < n`, and `h (m' - n' + 1 + s + t)`, `s, t < n'`, have generating series of ranks of minors
with `(1 + X) ^ m` times the first equal to `(1 + X) ^ n` times the second.

## Main results

* `Cluster.ResidueRank.minorSeries_hankel`: the equality of the series.
-/

noncomputable section

open Matrix Polynomial
open scoped Kronecker

namespace Cluster.ResidueRank

variable {A : Type*} [CommRing A]

/-- The coefficient at an integer, zero at a negative one. -/
def intCoeff (e : A[X]) (i : ℤ) : A :=
  if 0 ≤ i then e.coeff i.toNat else 0

/-- The coefficients above the degree vanish. -/
theorem intCoeff_eq_zero {e : A[X]} {m : ℕ} (he : e.natDegree ≤ m) {i : ℤ} (hi : (m : ℤ) < i) :
    intCoeff e i = 0 := by
  rw [intCoeff, if_pos (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The coefficient of a product of two shifts. -/
theorem sum_intCoeff_mul {N : ℕ} (e h : A[X]) (i k : Fin N) :
    ∑ j : Fin N, intCoeff e ((i : ℤ) - j) * intCoeff h ((j : ℤ) - k) =
      intCoeff (e * h) ((i : ℤ) - k) := by
  rcases lt_or_ge (i : ℕ) k with hik | hik
  · rw [intCoeff, if_neg (by omega)]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold intCoeff
    split_ifs <;> first | omega | simp
  · rw [intCoeff, if_pos (by omega), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => e.coeff a * h.coeff b]
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin N => (k : ℕ) ≤ j ∧ (j : ℕ) ≤ i)]
    · refine Finset.sum_nbij' (fun j => (i : ℕ) - j)
        (fun a => if ha : (i : ℕ) - a < N then ⟨(i : ℕ) - a, ha⟩ else i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter] at hj
        simp only [Finset.mem_range]
        omega
      · intro a ha
        simp only [Finset.mem_range] at ha
        have : (i : ℕ) - a < N := by omega
        simp only [dif_pos this, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [Finset.mem_filter] at hj
        have : (i : ℕ) - ((i : ℕ) - j) < N := by omega
        rw [dif_pos this]
        ext
        simp only
        omega
      · intro a ha
        simp only [Finset.mem_range] at ha
        have : (i : ℕ) - a < N := by omega
        rw [dif_pos this]
        simp only
        omega
      · intro j hj
        simp only [Finset.mem_filter] at hj
        rw [intCoeff, intCoeff, if_pos (by omega), if_pos (by omega)]
        congr 2 <;> omega
    · intro j _ hj
      unfold intCoeff at hj
      split_ifs at hj <;> simp at hj
      omega

/-- The coefficient of `1`. -/
theorem intCoeff_one (i : ℤ) : intCoeff (1 : A[X]) i = if i = 0 then 1 else 0 := by
  unfold intCoeff
  rw [coeff_one]
  split_ifs <;> first | rfl | omega

/-- The recursion between the coefficients of inverse polynomials. -/
theorem intCoeff_recursion {e h : A[X]} (he : e * h = 1) (hh : h.coeff 0 = 1) {d : ℕ}
    (hd : h.natDegree ≤ d) {i : ℤ} (hi : 0 < i) :
    intCoeff e i = -∑ a ∈ Finset.range d, h.coeff (a + 1) * intCoeff e (i - a - 1) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
  have h1 : (e * h).coeff n = 0 := by rw [he, coeff_one, if_neg (by omega)]
  have h0 : ∑ a ∈ Finset.range (d + 1), h.coeff a * intCoeff e ((n : ℤ) - a) = 0 := by
    rw [← h1, mul_comm e, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => h.coeff a * e.coeff b,
      ← Finset.sum_filter_of_ne (p := fun a => a ≤ n),
      ← Finset.sum_filter_of_ne (s := Finset.range n.succ) (p := fun a => a ≤ d)]
    · refine Finset.sum_congr ?_ fun a ha => ?_
      · ext a
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · simp only [Finset.mem_filter, Finset.mem_range] at ha
        rw [intCoeff, if_pos (by omega)]
        congr 2
        omega
    · intro a _ ha
      by_contra hc
      exact ha (by rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul])
    · intro a _ ha
      by_contra hc
      exact ha (by rw [intCoeff, if_neg (by omega), mul_zero])
  rw [Finset.sum_range_succ'] at h0
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, ← sub_sub] at h0
  rw [hh, one_mul] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- The Hankel matrix of the coefficients from `o` on. -/
def hankel (e : A[X]) (o : ℤ) (p q : ℕ) : Matrix (Fin p) (Fin q) A :=
  Matrix.of fun s t => intCoeff e (o + s + t)

/-- The transpose of a Hankel matrix. -/
theorem transpose_hankel (e : A[X]) (o : ℤ) (p q : ℕ) :
    (hankel e o p q)ᵀ = hankel e o q p :=
  Matrix.ext fun s t => congrArg (intCoeff e) (by ring)

/-- The columns beyond the degree of the inverse are combinations of the earlier ones. -/
theorem isPullback_hankel {e h : A[X]} (he : e * h = 1) (hh : h.coeff 0 = 1) {d : ℕ}
    (hd : h.natDegree ≤ d) {o : ℤ} (ho : 0 < o + d) (p q : ℕ) :
    IsPullback (hankel e o p q) (hankel e o p d) := by
  have key : ∀ t : ℕ, ∃ c : Fin d → A, ∀ s : Fin p,
      intCoeff e (o + s + t) = ∑ b : Fin d, hankel e o p d s b * c b := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases lt_or_ge t d with ht | ht
      · exact ⟨Pi.single ⟨t, ht⟩ 1, fun s => by simp [hankel, Pi.single_apply]⟩
      · choose c hc using fun a : Fin d => ih (t - a - 1) (by omega)
        refine ⟨fun b => -∑ a : Fin d, h.coeff ((a : ℕ) + 1) * c a b, fun s => ?_⟩
        rw [intCoeff_recursion he hh hd (by omega), Finset.sum_range]
        simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
        rw [show o + s + t - a - 1 = o + s + ((t - a - 1 : ℕ) : ℤ) by omega, hc a s,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
  choose c hc using key
  exact ⟨1, Matrix.of fun b t => c (t : ℕ) b, Matrix.ext fun s t => by
    simp [Matrix.mul_apply, hankel, hc (t : ℕ) s]⟩

/-- The columns from the first coefficient above the degree on vanish. -/
theorem isPullback_hankel_of_lt {e : A[X]} {m : ℕ} (he : e.natDegree ≤ m) {o : ℤ} {q : ℕ}
    (ho : (m : ℤ) < o + q) (p d : ℕ) : IsPullback (hankel e o p d) (hankel e o p q) := by
  refine ⟨1, Matrix.of fun (b : Fin q) (t : Fin d) => if (b : ℕ) = t then 1 else 0,
    Matrix.ext fun s t => ?_⟩
  simp only [Matrix.one_mul, Matrix.mul_apply, hankel, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  rcases lt_or_ge (t : ℕ) q with ht | ht
  · rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · exact fun b _ hb => if_neg fun hv => hb (Fin.ext hv)
    · simp
  · rw [intCoeff_eq_zero he (by omega), Finset.sum_eq_zero fun b _ => if_neg (by omega)]

/-- The lower triangular Toeplitz matrix of a polynomial. -/
def toeplitz (e : A[X]) (N : ℕ) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j => intCoeff e ((i : ℤ) - j)

/-- The first `p` unit columns followed by the first `q` columns of a Toeplitz matrix. -/
def halfUnit (e : A[X]) (N p q : ℕ) : Matrix (Fin N) (Fin p ⊕ Fin q) A :=
  Matrix.fromCols (Matrix.of fun i b => intCoeff 1 ((i : ℤ) - b))
    (Matrix.of fun i c => intCoeff e ((i : ℤ) - c))

/-- Multiplication by the inverse Toeplitz matrix exchanges the two sorts of columns. -/
theorem toeplitz_mul_halfUnit {e h : A[X]} (he : e * h = 1) {N p q : ℕ} (hp : p ≤ N)
    (hq : q ≤ N) :
    toeplitz h N * halfUnit e N p q = (halfUnit h N q p).submatrix id (Equiv.sumComm _ _) := by
  have h1 : ∀ (f : A[X]) (r : ℕ) (i : Fin N) (b : Fin r), r ≤ N →
      ∑ j : Fin N, intCoeff h ((i : ℤ) - j) * intCoeff f ((j : ℤ) - b) =
        intCoeff (h * f) ((i : ℤ) - b) := fun f r i b hr =>
    sum_intCoeff_mul h f i ⟨b, by omega⟩
  ext i (b | c)
  · simp [Matrix.mul_apply, toeplitz, halfUnit, h1 1 p i b hp]
  · simp [Matrix.mul_apply, toeplitz, halfUnit, h1 e q i c hq, mul_comm h e, he]

variable {K : Type*} [Field K] [Algebra K A] [FiniteDimensional K A] (l : A →ₗ[K] K)
  {X' Y' : Type*} [Fintype X'] [Fintype Y'] (F : Matrix X' Y' A)

/-- Identity blocks multiply the series by powers of `1 + X`. -/
theorem minorSeries_fromBlocks_one {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J A)
    (k : ℕ) :
    minorSeries l F (fromBlocks M 0 0 (1 : Matrix (Fin k) (Fin k) A)) =
      (1 + PowerSeries.X) ^ k * minorSeries l F M := by
  classical
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    refine minorSeries_eq l F ?_ ?_
    · have : fromBlocks M 0 0 (1 : Matrix (Fin 0) (Fin 0) A) =
          M.submatrix (Equiv.sumEmpty I (Fin 0)) (Equiv.sumEmpty J (Fin 0)) :=
        Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;>
          first | rfl | exact i.elim0 | exact j.elim0
      rw [this]
      exact isPullback_submatrix _ _ _
    · exact isPullback_submatrix (fromBlocks M 0 0 (1 : Matrix (Fin 0) (Fin 0) A)) Sum.inl Sum.inl
  | succ k ih =>
    set σ : Fin (k + 1) ≃ Fin k ⊕ Unit :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv)
    set e₁ := ((Equiv.refl I).sumCongr σ).trans (Equiv.sumAssoc I (Fin k) Unit).symm
    set e₂ := ((Equiv.refl J).sumCongr σ).trans (Equiv.sumAssoc J (Fin k) Unit).symm
    have hM : fromBlocks M 0 0 (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) A) =
        (padOne (fromBlocks M 0 0 (1 : Matrix (Fin k) (Fin k) A))).submatrix e₁ e₂ := by
      ext (i | a) (j | b)
      · rfl
      · rcases h : σ b with b' | b' <;> simp [e₁, e₂, h, padOne]
      · rcases h : σ a with a' | a' <;> simp [e₁, e₂, h, padOne]
      · have hab : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) A) a b =
            (1 : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) A) (σ a) (σ b) := by
          simp [Matrix.one_apply]
        rcases h : σ a with a' | a' <;> rcases h' : σ b with b' | b' <;>
          simp [e₁, e₂, h, h', padOne, hab, Matrix.one_apply]
    have hM' : padOne (fromBlocks M 0 0 (1 : Matrix (Fin k) (Fin k) A)) =
        (fromBlocks M 0 0 (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) A)).submatrix e₁.symm
          e₂.symm := by
      simp [hM]
    rw [pow_succ', mul_assoc, ← ih, ← minorSeries_padOne]
    refine minorSeries_eq l F ?_ ?_
    · rw [hM]
      exact isPullback_submatrix _ _ _
    · rw [hM']
      exact isPullback_submatrix _ _ _

/-- The series of a matrix of unit and Toeplitz columns. -/
theorem minorSeries_halfUnit (e : A[X]) (p q r : ℕ) :
    minorSeries l F (halfUnit e (p + r) p q) =
      (1 + PowerSeries.X) ^ p * minorSeries l F (hankel e ((p : ℤ) - q + 1) r q) := by
  classical
  rw [← minorSeries_fromBlocks_one]
  set E0 : Matrix (Fin p) (Fin q) A := Matrix.of fun b c => intCoeff e ((b : ℤ) - c)
  set E : Matrix (Fin r) (Fin q) A := (hankel e ((p : ℤ) - q + 1) r q).submatrix id Fin.revPerm
  set ρ : Fin (p + r) ≃ Fin r ⊕ Fin p := finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  have hE : ∀ (a : Fin r) (c : Fin q), E a c = intCoeff e ((p : ℤ) + a - c) := fun a c => by
    simp only [E, Matrix.submatrix_apply, id_eq, hankel, Matrix.of_apply, Fin.revPerm_apply,
      Fin.val_rev]
    congr 1
    have := c.isLt
    omega
  have hφ : halfUnit e (p + r) p q =
      (fromBlocks E 0 E0 (1 : Matrix (Fin p) (Fin p) A)).submatrix ρ (Equiv.sumComm _ _) := by
    ext i (b | c) <;> refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [halfUnit, ρ, Matrix.fromCols_apply_inl, intCoeff_one, Matrix.of_apply]
      simp [Matrix.one_apply, sub_eq_zero, Fin.val_inj]
    · simp only [halfUnit, ρ, Matrix.fromCols_apply_inl, intCoeff_one, Matrix.of_apply]
      simp
      omega
    · simp [halfUnit, ρ, E0]
    · simp [halfUnit, ρ, hE]
  have h1 : fromBlocks E 0 E0 (1 : Matrix (Fin p) (Fin p) A) =
      fromBlocks E 0 0 1 * fromBlocks 1 0 E0 1 := by
    simp [fromBlocks_multiply]
  have h2 : fromBlocks E 0 0 (1 : Matrix (Fin p) (Fin p) A) =
      fromBlocks E 0 E0 1 * fromBlocks 1 0 (-E0) 1 := by
    simp [fromBlocks_multiply]
  set M := hankel e ((p : ℤ) - q + 1) r q
  have h3 : fromBlocks E 0 0 (1 : Matrix (Fin p) (Fin p) A) = (fromBlocks M 0 0 1).submatrix id
      ((Fin.revPerm : Equiv.Perm (Fin q)).sumCongr (Equiv.refl _)) := by
    ext (a | b) (c | d) <;> simp [E, M]
  have h4 : fromBlocks M 0 0 (1 : Matrix (Fin p) (Fin p) A) = (fromBlocks E 0 0 1).submatrix id
      ((Fin.revPerm : Equiv.Perm (Fin q)).sumCongr (Equiv.refl _)).symm := by
    rw [h3, Matrix.submatrix_submatrix]
    ext (a | b) (c | d) <;> simp
  refine minorSeries_eq l F ?_ ?_
  · rw [hφ]
    refine (isPullback_submatrix _ _ _).trans ?_
    rw [h1]
    refine IsPullback.trans ⟨1, fromBlocks 1 0 E0 1, by rw [Matrix.one_mul]⟩ ?_
    rw [h3]
    exact isPullback_submatrix _ _ _
  · rw [h4]
    refine (isPullback_submatrix _ _ _).trans ?_
    rw [h2]
    refine IsPullback.trans ⟨1, fromBlocks 1 0 (-E0) 1, by rw [Matrix.one_mul]⟩ ?_
    have h5 : fromBlocks E 0 E0 (1 : Matrix (Fin p) (Fin p) A) =
        (halfUnit e (p + r) p q).submatrix ρ.symm (Equiv.sumComm _ _).symm := by
      simp [hφ]
    rw [h5]
    exact isPullback_submatrix _ _ _

/-- A power of `1 + X` cancels. -/
theorem eq_of_one_add_X_pow_mul_eq {n : ℕ} {a b : PowerSeries ℕ}
    (h : (1 + PowerSeries.X) ^ n * a = (1 + PowerSeries.X) ^ n * b) : a = b := by
  induction n generalizing a b with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, mul_assoc, mul_assoc] at h
    have h1 := ih h
    ext k
    induction k with
    | zero => simpa [add_mul] using congrArg (PowerSeries.coeff 0) h1
    | succ k hk =>
      have h2 := congrArg (PowerSeries.coeff (k + 1)) h1
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul] at h2
      omega

/-- **Hankel matrices of inverse polynomials.** The series of the two matrices differ by powers
of `1 + X`. -/
theorem minorSeries_hankel {e h : A[X]} (he : e * h = 1) (he0 : e.coeff 0 = 1) {m m' n n' : ℕ}
    (hem : e.natDegree ≤ m) (hhm : h.natDegree ≤ m') (hn : m + m' = n + n') :
    (1 + PowerSeries.X) ^ m * minorSeries l F (hankel e ((m : ℤ) - n + 1) n n) =
      (1 + PowerSeries.X) ^ n * minorSeries l F (hankel h ((m' : ℤ) - n' + 1) n' n') := by
  classical
  have hhe : h * e = 1 := by rw [mul_comm, he]
  have hh0 : h.coeff 0 = 1 := by
    have h00 := mul_coeff_zero e h
    rwa [he, he0, coeff_one_zero, one_mul, eq_comm] at h00
  have e1 : minorSeries l F (hankel e ((m : ℤ) - n + 1) n n) =
      minorSeries l F (hankel e ((n' : ℤ) - m' + 1) n m') := by
    rw [show ((n' : ℤ) - m' + 1) = (m : ℤ) - n + 1 by omega]
    exact minorSeries_eq l F (isPullback_hankel he hh0 hhm (by omega) n n)
      (isPullback_hankel_of_lt hem (by omega) n m')
  have e2 : minorSeries l F (hankel h ((m' : ℤ) - n' + 1) n' n') =
      minorSeries l F (hankel h ((m' : ℤ) - n' + 1) m n') := by
    set o := (m' : ℤ) - n' + 1
    rw [← transpose_hankel h o n' n', ← transpose_hankel h o n' m]
    exact minorSeries_eq l F (isPullback_hankel hhe he0 hem (by omega) n' n').transpose
      (isPullback_hankel_of_lt hhm (by omega) n' m).transpose
  have e3 : minorSeries l F (halfUnit e (n' + n) n' m') =
      minorSeries l F (halfUnit h (m' + m) m' n') := by
    rw [show m' + m = n' + n by omega]
    have h1 := toeplitz_mul_halfUnit (q := m') (p := n') (N := n' + n) he (by omega) (by omega)
    have h2 := toeplitz_mul_halfUnit (q := n') (p := m') (N := n' + n) hhe (by omega) (by omega)
    refine minorSeries_eq l F ?_ ?_
    · have h2' : IsPullback ((halfUnit e (n' + n) n' m').submatrix id (Equiv.sumComm _ _))
          (halfUnit h (n' + n) m' n') :=
        ⟨toeplitz e (n' + n), 1, by rw [Matrix.mul_one, h2]⟩
      refine IsPullback.trans ?_ h2'
      simpa using isPullback_submatrix
        ((halfUnit e (n' + n) n' m').submatrix id (Equiv.sumComm (Fin m') (Fin n'))) id
        (Equiv.sumComm (Fin n') (Fin m'))
    · have h1' : IsPullback ((halfUnit h (n' + n) m' n').submatrix id (Equiv.sumComm _ _))
          (halfUnit e (n' + n) n' m') :=
        ⟨toeplitz h (n' + n), 1, by rw [Matrix.mul_one, h1]⟩
      refine IsPullback.trans ?_ h1'
      simpa using isPullback_submatrix
        ((halfUnit h (n' + n) m' n').submatrix id (Equiv.sumComm (Fin n') (Fin m'))) id
        (Equiv.sumComm (Fin m') (Fin n'))
  rw [minorSeries_halfUnit, minorSeries_halfUnit, ← e1, ← e2] at e3
  refine eq_of_one_add_X_pow_mul_eq (n := n') ?_
  calc (1 + PowerSeries.X) ^ n' * ((1 + PowerSeries.X) ^ m * _)
      = (1 + PowerSeries.X) ^ m * ((1 + PowerSeries.X) ^ n' *
          minorSeries l F (hankel e ((m : ℤ) - n + 1) n n)) := by ring
    _ = (1 + PowerSeries.X) ^ m * ((1 + PowerSeries.X) ^ m' *
          minorSeries l F (hankel h ((m' : ℤ) - n' + 1) n' n')) := by rw [e3]
    _ = (1 + PowerSeries.X) ^ n' * ((1 + PowerSeries.X) ^ n * _) := by
        rw [← mul_assoc, ← pow_add, hn, pow_add]
        ring

end Cluster.ResidueRank

end
