import Canon.Algebra.Homology.MatrixFactorization.Basic
import Mathlib.Algebra.Polynomial.Derivative

universe u

namespace Polynomial

variable {A : Type*} [CommRing A]

def IsDifferenceQuotient (p : A[X]) (a b q : A) : Prop :=
  (a - b) * q = p.eval a - p.eval b

theorem sub_mul_differenceQuotient_eq (p : A[X]) (a b : A) :
    (a - b) * p.differenceQuotient a b = p.eval a - p.eval b := by
  have hroot : (p - C (p.eval b)).IsRoot b := by
    rw [IsRoot.def]; simp
  have := congrArg (eval a) (mul_divByMonic_eq_iff_isRoot.2 hroot)
  simpa [differenceQuotient] using this

theorem isDifferenceQuotient_differenceQuotient (p : A[X]) (a b : A) :
    IsDifferenceQuotient p a b (p.differenceQuotient a b) :=
  sub_mul_differenceQuotient_eq p a b

theorem isDifferenceQuotient_iff (p : A[X]) {a b : A} (hab : a - b ∈ nonZeroDivisors A)
    (q : A) : IsDifferenceQuotient p a b q ↔ q = p.differenceQuotient a b := by
  constructor
  · intro hq
    have h : (a - b) * (q - p.differenceQuotient a b) = 0 := by
      rw [mul_sub, show (a - b) * q = p.eval a - p.eval b from hq,
        sub_mul_differenceQuotient_eq, sub_self]
    exact sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff hab).1 h)
  · rintro rfl
    exact sub_mul_differenceQuotient_eq p a b

theorem differenceQuotient_eq_div {K : Type*} [Field K] (p : K[X]) {a b : K} (hab : a ≠ b) :
    p.differenceQuotient a b = (p.eval a - p.eval b) / (a - b) := by
  rw [eq_div_iff (sub_ne_zero.2 hab), mul_comm, sub_mul_differenceQuotient_eq]

theorem differenceQuotient_self (p : A[X]) (a : A) :
    p.differenceQuotient a a = (derivative p).eval a := by
  have hroot : (p - C (p.eval a)).IsRoot a := by
    rw [IsRoot.def]; simp
  have hd := congrArg (fun f => (derivative f).eval a) (mul_divByMonic_eq_iff_isRoot.2 hroot)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
  rw [differenceQuotient]
  exact hd

end Polynomial

namespace MvPolynomial

variable (k : Type u) [CommRing k]

def telescopingPoint {A : Type*} {m : ℕ} (a b : Fin m → A) (j : ℕ) : Fin m → A :=
  fun l => if (l : ℕ) < j then b l else a l

theorem telescopingPoint_zero {A : Type*} {m : ℕ} (a b : Fin m → A) :
    telescopingPoint a b 0 = a :=
  funext fun _ => if_neg (Nat.not_lt_zero _)

theorem telescopingPoint_self {A : Type*} {m : ℕ} (a b : Fin m → A) :
    telescopingPoint a b m = b :=
  funext fun l => if_pos l.is_lt

def IsTelescopingQuotient {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (h : MvPolynomial (Fin m) k) (a b : Fin m → A) (i : Fin m) (q : A) : Prop :=
  q * (a i - b i) =
    aeval (telescopingPoint a b (i : ℕ)) h - aeval (telescopingPoint a b ((i : ℕ) + 1)) h

theorem telescopingQuotient_mul_sub_eq {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (h : MvPolynomial (Fin m) k) (a b : Fin m → A) (i : Fin m) :
    telescopingQuotient k h a b i * (a i - b i) =
      aeval (telescopingPoint a b (i : ℕ)) h - aeval (telescopingPoint a b ((i : ℕ) + 1)) h := by
  have hev (g : Fin m → Polynomial A) (t : A) :
      (aeval g h).eval t = aeval (fun l => (g l).eval t) h := by
    simpa using comp_aeval_apply (f := g) ((Polynomial.aeval t).restrictScalars k) h
  rw [mul_comm, telescopingQuotient, Polynomial.sub_mul_differenceQuotient_eq, hev, hev]
  refine congrArg₂ (· - ·) (congrArg (fun g => aeval g h) (funext fun l => ?_))
    (congrArg (fun g => aeval g h) (funext fun l => ?_))
  · rcases lt_trichotomy l i with hl | rfl | hl
    · simp [telescopingPoint, hl, Fin.lt_def.1 hl]
    · simp [telescopingPoint]
    · simp [telescopingPoint, hl.ne', lt_asymm hl, Nat.not_lt.2 (Fin.le_def.1 hl.le)]
  · rcases lt_trichotomy l i with hl | rfl | hl
    · simp [telescopingPoint, hl, Nat.lt_succ_of_lt (Fin.lt_def.1 hl)]
    · simp [telescopingPoint]
    · simp [telescopingPoint, hl.ne', lt_asymm hl, not_le.2 hl]

theorem isTelescopingQuotient_telescopingQuotient {A : Type*} [CommRing A] [Algebra k A]
    {m : ℕ} (h : MvPolynomial (Fin m) k) (a b : Fin m → A) (i : Fin m) :
    IsTelescopingQuotient k h a b i (telescopingQuotient k h a b i) :=
  telescopingQuotient_mul_sub_eq k h a b i

theorem isTelescopingQuotient_iff {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (h : MvPolynomial (Fin m) k) (a b : Fin m → A) (i : Fin m)
    (hab : a i - b i ∈ nonZeroDivisors A) (q : A) :
    IsTelescopingQuotient k h a b i q ↔ q = telescopingQuotient k h a b i := by
  constructor
  · intro hq
    have e : (q - telescopingQuotient k h a b i) * (a i - b i) = 0 := by
      rw [sub_mul, show q * (a i - b i) = _ from hq, telescopingQuotient_mul_sub_eq, sub_self]
    exact sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff hab).1 e)
  · rintro rfl
    exact telescopingQuotient_mul_sub_eq k h a b i

theorem sum_telescopingQuotient_mul_sub_eq {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (h : MvPolynomial (Fin m) k) (a b : Fin m → A) :
    ∑ i, telescopingQuotient k h a b i * (a i - b i) = aeval a h - aeval b h := by
  rw [Finset.sum_congr rfl fun i _ => telescopingQuotient_mul_sub_eq k h a b i,
    Fin.sum_univ_eq_sum_range
      (fun j => aeval (telescopingPoint a b j) h - aeval (telescopingPoint a b (j + 1)) h),
    Finset.sum_range_sub', telescopingPoint_zero, telescopingPoint_self]

theorem telescopingQuotient_of_eq {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}
    (h : MvPolynomial (Fin m) k) (a b : Fin m → A) (i : Fin m) (hi : a i = b i) :
    telescopingQuotient k h a b i =
      (Polynomial.derivative (aeval (fun j => if j < i then Polynomial.C (b j)
        else if j = i then Polynomial.X else Polynomial.C (a j)) h)).eval (a i) := by
  rw [telescopingQuotient, hi, Polynomial.differenceQuotient_self]

theorem aeval_esymm_powerSumInElementary_eq_psum (r n : ℕ) :
    aeval (fun i : Fin r => esymm (Fin r) k ((i : ℕ) + 1)) (powerSumInElementary k r n) =
      psum (Fin r) k (n + 1) := by
  rw [← esymmAlgHom_apply]
  exact congrArg Subtype.val ((esymmAlgEquiv (Fin r) k (Fintype.card_fin r)).apply_symm_apply _)

end MvPolynomial

namespace KhovanovRozansky

open MvPolynomial

variable (k : Type u) [CommRing k]

noncomputable def printedPoint (j : Fin 4) : Fin 3 → MvPolynomial (Fin 6) k :=
  let s := blockEsymm k (Fin.castAdd 3)
  let t := blockEsymm k (Fin.natAdd 3)
  ![![s 0, s 1, s 2], ![t 0, s 1, s 2], ![t 0, t 1, s 2], ![t 0, t 1, t 2]] j

def IsPrintedQuotient (n : ℕ) (i : Fin 3) (q : MvPolynomial (Fin 6) k) : Prop :=
  q * esymmDifference k i = aeval (printedPoint k i.castSucc) (powerSumInElementary k 3 n) -
    aeval (printedPoint k i.succ) (powerSumInElementary k 3 n)

noncomputable def printedPotential (n : ℕ) : MvPolynomial (Fin 6) k :=
  aeval (printedPoint k 0) (powerSumInElementary k 3 n) -
    aeval (printedPoint k 3) (powerSumInElementary k 3 n)

theorem telescopingPoint_blockEsymm (j : Fin 4) :
    telescopingPoint (blockEsymm k (Fin.castAdd 3)) (blockEsymm k (Fin.natAdd 3)) (j : ℕ) =
      printedPoint k j := by
  funext l
  fin_cases j <;> fin_cases l <;> simp [telescopingPoint, printedPoint]

theorem powerSumQuotient_mul_esymmDifference_eq (n : ℕ) (i : Fin 3) :
    powerSumQuotient k n i * esymmDifference k i =
      aeval (printedPoint k i.castSucc) (powerSumInElementary k 3 n) -
        aeval (printedPoint k i.succ) (powerSumInElementary k 3 n) := by
  rw [← telescopingPoint_blockEsymm k i.castSucc, ← telescopingPoint_blockEsymm k i.succ]
  exact telescopingQuotient_mul_sub_eq k (powerSumInElementary k 3 n)
    (blockEsymm k (Fin.castAdd 3)) (blockEsymm k (Fin.natAdd 3)) i

theorem isPrintedQuotient_powerSumQuotient (n : ℕ) (i : Fin 3) :
    IsPrintedQuotient k n i (powerSumQuotient k n i) :=
  powerSumQuotient_mul_esymmDifference_eq k n i

theorem esymmDifference_ne_zero [Nontrivial k] (i : Fin 3) : esymmDifference k i ≠ 0 := by
  intro h0
  have h1 := congrArg (eval fun l : Fin 6 => if (l : ℕ) ≤ (i : ℕ) then (1 : k) else 0) h0
  have h2 : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  have h3 : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} := by decide
  have h4 : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  fin_cases i
  · simp [esymmDifference, blockEsymm, esymm, h4] at h1
  · simp [esymmDifference, blockEsymm, esymm, h2] at h1
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)] at h1
    simp at h1
  · simp [esymmDifference, blockEsymm, esymm, h3] at h1

theorem isPrintedQuotient_iff [IsDomain k] (n : ℕ) (i : Fin 3) (q : MvPolynomial (Fin 6) k) :
    IsPrintedQuotient k n i q ↔ q = powerSumQuotient k n i := by
  constructor
  · intro hq
    have h : (q - powerSumQuotient k n i) * esymmDifference k i = 0 := by
      rw [sub_mul, show q * esymmDifference k i = _ from hq,
        powerSumQuotient_mul_esymmDifference_eq, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (esymmDifference_ne_zero k i))
  · rintro rfl
    exact powerSumQuotient_mul_esymmDifference_eq k n i

theorem sum_powerSumQuotient_mul_esymmDifference_eq_printedPotential (n : ℕ) :
    ∑ i, powerSumQuotient k n i * esymmDifference k i = printedPotential k n := by
  refine (sum_telescopingQuotient_mul_sub_eq k (powerSumInElementary k 3 n)
    (blockEsymm k (Fin.castAdd 3)) (blockEsymm k (Fin.natAdd 3))).trans ?_
  have h0 : printedPoint k 0 = blockEsymm k (Fin.castAdd 3) := by
    funext l; fin_cases l <;> rfl
  have h3 : printedPoint k 3 = blockEsymm k (Fin.natAdd 3) := by
    funext l; fin_cases l <;> rfl
  rw [printedPotential, h0, h3]

theorem aeval_blockEsymm_powerSumInElementary (n : ℕ) (f : Fin 3 → Fin 6) :
    aeval (blockEsymm k f) (powerSumInElementary k 3 n) = ∑ l : Fin 3, X (f l) ^ (n + 1) := by
  have e := congrArg (rename (R := k) f) (aeval_esymm_powerSumInElementary_eq_psum k 3 n)
  rw [comp_aeval_apply] at e
  show aeval (fun i : Fin 3 => rename f (esymm (Fin 3) k ((i : ℕ) + 1))) _ = _
  rw [e]
  simp [psum]

theorem sum_powerSumQuotient_mul_esymmDifference (n : ℕ) :
    ∑ i, powerSumQuotient k n i * esymmDifference k i =
      X 0 ^ (n + 1) + X 1 ^ (n + 1) + X 2 ^ (n + 1) - X 3 ^ (n + 1) - X 4 ^ (n + 1) -
        X 5 ^ (n + 1) := by
  refine (sum_telescopingQuotient_mul_sub_eq k (powerSumInElementary k 3 n)
    (blockEsymm k (Fin.castAdd 3)) (blockEsymm k (Fin.natAdd 3))).trans ?_
  rw [aeval_blockEsymm_powerSumInElementary, aeval_blockEsymm_powerSumInElementary,
    Fin.sum_univ_three, Fin.sum_univ_three]
  have e0 : (Fin.castAdd 3 (0 : Fin 3) : Fin (3 + 3)) = 0 := rfl
  have e1 : (Fin.castAdd 3 (1 : Fin 3) : Fin (3 + 3)) = 1 := rfl
  have e2 : (Fin.castAdd 3 (2 : Fin 3) : Fin (3 + 3)) = 2 := rfl
  have e3 : (Fin.natAdd 3 (0 : Fin 3) : Fin (3 + 3)) = 3 := rfl
  have e4 : (Fin.natAdd 3 (1 : Fin 3) : Fin (3 + 3)) = 4 := rfl
  have e5 : (Fin.natAdd 3 (2 : Fin 3) : Fin (3 + 3)) = 5 := rfl
  rw [e0, e1, e2, e3, e4, e5]
  ring

end KhovanovRozansky
