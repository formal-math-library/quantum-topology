/-
Differential operators of an algebra with coordinates in characteristic zero.
-/
import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.ClassicalLanglands.Holonomic.WeylAction
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Differential operators in coordinates

Over a field of characteristic zero an algebra with coordinates `xᵢ` has as its differential
operators exactly the sums `∑ aₘ ∂ᵐ`, the coefficients are unique, and the order is the total
degree. Such sums are written through polynomials with coefficients in the algebra.

## Main results

* `DerivedGeometry.CoordinateSystem.operator_injective`: coefficients are unique.
* `DerivedGeometry.CoordinateSystem.isDifferentialOperatorLE_iff`: the operators of order at most
  `n` are those of polynomials of total degree at most `n`.
* `DerivedGeometry.CoordinateSystem.mem_differentialOperators_iff`: these exhaust all operators.
-/

noncomputable section

open MvPolynomial

namespace DerivedGeometry

namespace CoordinateSystem

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] (c : CoordinateSystem k A ι)

/-- A polynomial with constant coefficients evaluated at the coordinate derivations. -/
def derivEval : MvPolynomial ι k →ₐ[k] Module.End k A :=
  WeylAction.commutingEval (fun i => (c.deriv i : A →ₗ[k] A)) fun i j =>
    LinearMap.ext fun a => c.deriv_commute i j a

@[simp]
theorem derivEval_X (i : ι) :
    c.derivEval (MvPolynomial.X i) = (c.deriv i : A →ₗ[k] A) :=
  WeylAction.commutingEval_X _ _ i

/-- The operator `∂ᵐ`. -/
def derivMonomial (m : ι →₀ ℕ) : Module.End k A :=
  c.derivEval (monomial m 1)

@[simp]
theorem derivMonomial_zero : c.derivMonomial 0 = 1 := by
  rw [derivMonomial, show (monomial (0 : ι →₀ ℕ) (1 : k)) = 1 from rfl, map_one]

theorem derivMonomial_add (m n : ι →₀ ℕ) :
    c.derivMonomial (m + n) = c.derivMonomial m * c.derivMonomial n := by
  rw [derivMonomial, derivMonomial, derivMonomial, ← map_mul, monomial_mul, one_mul]

@[simp]
theorem derivMonomial_single (i : ι) :
    c.derivMonomial (Finsupp.single i 1) = (c.deriv i : A →ₗ[k] A) :=
  c.derivEval_X i

/-- The operator `∑ aₘ ∂ᵐ` of a polynomial `∑ aₘ Xᵐ`, coefficients standing on the left. -/
def operator : MvPolynomial ι A →ₗ[A] Module.End k A :=
  (MvPolynomial.basisMonomials ι A).constr A c.derivMonomial

@[simp]
theorem operator_monomial (m : ι →₀ ℕ) (a : A) :
    c.operator (monomial m a) = a • c.derivMonomial m := by
  have h : monomial m a = a • MvPolynomial.basisMonomials ι A m := by
    rw [MvPolynomial.coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, operator, Module.Basis.constr_basis]

theorem operator_C_apply (a b : A) : c.operator (C a) b = a * b := by
  rw [C_apply, operator_monomial, derivMonomial_zero]
  rfl

/-- The coordinate derivations commute with constant-coefficient operators. -/
theorem derivEval_apply_deriv (i : ι) (p : MvPolynomial ι k) (a : A) :
    c.derivEval p (c.deriv i a) = c.deriv i (c.derivEval p a) := by
  simpa using LinearMap.congr_fun (congrArg c.derivEval (mul_comm p (MvPolynomial.X i))) a

/-- Constant-coefficient operators commute past a coordinate by differentiating the symbol. -/
theorem derivEval_apply_coord_mul (i : ι) (p : MvPolynomial ι k) (a : A) :
    c.derivEval p (c.coord i * a) =
      c.coord i * c.derivEval p a + c.derivEval (pderiv i p) a := by
  classical
  induction p using MvPolynomial.induction_on generalizing a with
  | C r => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, map_add, pderiv_X, derivEval_X, Module.End.mul_apply,
      LinearMap.add_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, deriv_coord, hp]
    rcases eq_or_ne j i with rfl | h <;> simp [*, add_assoc, add_comm, derivEval_apply_deriv]

/-- The commutator of an operator with a coordinate differentiates its symbol. -/
theorem scalarCommutator_operator (i : ι) (p : MvPolynomial ι A) :
    scalarCommutator (c.operator p) (c.coord i) = c.operator (pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    ext b
    have h := c.derivEval_apply_coord_mul i (monomial m (1 : k)) b
    rw [pderiv_monomial, show monomial (m - Finsupp.single i 1) (1 * (m i : k)) =
        (m i : k) • monomial (m - Finsupp.single i 1) (1 : k) by simp [smul_monomial],
      map_smul, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul] at h
    rw [pderiv_monomial, operator_monomial, operator_monomial, scalarCommutator_apply]
    simp only [derivMonomial, LinearMap.smul_apply, smul_eq_mul, h, nsmul_eq_mul]
    ring
  | add p q hp hq =>
    ext b
    simp only [map_add, scalarCommutator_apply, LinearMap.add_apply, ← hp, ← hq, smul_add]
    abel

/-- The monomial `∂ᵐ` has order at most the total degree of `m`. -/
theorem isDifferentialOperatorLE_derivMonomial (m : ι →₀ ℕ) :
    IsDifferentialOperatorLE A m.degree (c.derivMonomial m) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, m.degree = d := ⟨_, rfl⟩
  induction d generalizing m with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff m).1 hd]
    intro a b
    simp
  | succ d ih =>
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show m ≠ 0 by rintro rfl; simp at hd)
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
    have hm := (tsub_add_cancel_of_le hle).symm
    have hdeg : (m - Finsupp.single i 1).degree = d := by
      have := congrArg Finsupp.degree hm
      simp only [map_add, Finsupp.degree_single] at this
      omega
    rw [hd, hm, c.derivMonomial_add, ← hdeg, c.derivMonomial_single]
    exact (ih _ hdeg).comp (Derivation.isDifferentialOperatorLE_one _)

/-- A polynomial of total degree at most `n` gives an operator of order at most `n`. -/
theorem isDifferentialOperatorLE_operator {n : ℕ} {p : MvPolynomial ι A}
    (hp : p.totalDegree ≤ n) : IsDifferentialOperatorLE A n (c.operator p) := by
  classical
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (IsDifferentialOperatorLE A n) (fun P Q => .add)
    (.zero n) fun m hm => ?_
  rw [operator_monomial]
  have h := (c.isDifferentialOperatorLE_derivMonomial m).mono
    ((show m.degree ≤ p.totalDegree from le_totalDegree hm).trans hp)
  have h' := (IsDifferentialOperatorLE.lsmul (k := k) (M := A) (coeff m p)).comp h
  rw [zero_add] at h'
  exact h'

/-- An operator of finite order that commutes with the coordinates is a multiplication. -/
theorem apply_eq_mul_of_scalarCommutator_coord {n : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A n P) (hc : ∀ i, scalarCommutator P (c.coord i) = 0)
    (a : A) : P a = P 1 * a := by
  induction n generalizing P a with
  | zero => simpa [mul_comm] using hP a 1
  | succ n ih =>
    have hmul : ∀ a b, P (a * b) - a * P b = scalarCommutator P a 1 * b := fun a b =>
      ih (hP a) (fun i => by
        ext y
        have h1 := LinearMap.congr_fun (hc i) (a * y)
        have h2 := LinearMap.congr_fun (hc i) y
        simp only [scalarCommutator_apply, smul_eq_mul, LinearMap.zero_apply, sub_eq_zero] at h1 h2
        simp only [scalarCommutator_apply, smul_eq_mul, LinearMap.zero_apply]
        rw [mul_left_comm a, h1, h2]
        ring) b
    let d : Derivation k A A := Derivation.mk'
      (P - Algebra.lmul k A (P 1)) fun a b => by
        have h1 := hmul a b
        have h2 := hmul b 1
        simp only [scalarCommutator_apply, smul_eq_mul, mul_one] at h1 h2
        simp only [LinearMap.sub_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply_apply,
          smul_eq_mul]
        linear_combination h1
    have hd : d = 0 := c.derivation_ext fun i => by
      have := LinearMap.congr_fun (hc i) 1
      simpa [d, mul_comm, sub_eq_zero] using this
    have hda : d a = 0 := by rw [hd]; rfl
    simpa [d, sub_eq_zero] using hda

variable [CharZero k]

variable (k) in
include k in
theorem coeff_eq_zero_of_pderiv_eq_zero {p : MvPolynomial ι A} {m : ι →₀ ℕ} {i : ι}
    (hi : m i ≠ 0) (h : pderiv i p = 0) : coeff m p = 0 := by
  have hm : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
  have h' := congrArg (coeff (m - Finsupp.single i 1)) h
  rw [coeff_pderiv, hm, coeff_zero] at h'
  have hu : IsUnit (((m - Finsupp.single i 1 : ι →₀ ℕ) i : A) + 1) := by
    rw [← Nat.cast_add_one, ← map_natCast (algebraMap k A)]
    exact (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))).map _
  exact hu.mul_left_eq_zero.1 h'

theorem eq_zero_of_operator_eq_zero {p : MvPolynomial ι A} (h : c.operator p = 0) : p = 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ∀ m ∈ p.support, m.degree ≤ n :=
    ⟨p.totalDegree, fun m hm => le_totalDegree hm⟩
  induction n generalizing p with
  | zero =>
    have hp : p = C (coeff 0 p) := by
      ext m
      rw [coeff_C]
      split_ifs with hm
      · rw [hm]
      · by_contra hne
        exact hm ((Finsupp.degree_eq_zero_iff m).1
          (Nat.le_zero.1 (hn m (mem_support_iff.2 hne)))).symm
    have h1 : coeff 0 p = 0 := by
      rw [hp] at h
      simpa using (c.operator_C_apply _ 1).symm.trans (LinearMap.congr_fun h 1)
    rw [hp, h1, map_zero]
  | succ n ih =>
    refine ih h fun m hm => ?_
    by_contra hlt
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show m ≠ 0 by rintro rfl; simp at hlt)
    refine mem_support_iff.1 hm (coeff_eq_zero_of_pderiv_eq_zero k hi (ih ?_ fun m' hm' => ?_))
    · rw [← c.scalarCommutator_operator, h]
      ext b
      simp
    · have : m' + Finsupp.single i 1 ∈ p.support := by
        rw [mem_support_iff, coeff_pderiv] at hm'
        exact mem_support_iff.2 (left_ne_zero_of_mul hm')
      have := hn _ this
      simp only [map_add, Finsupp.degree_single] at this
      omega

/-- The coefficients of a differential operator in coordinates are unique. -/
theorem operator_injective : Function.Injective c.operator :=
  (injective_iff_map_eq_zero _).2 fun _ => c.eq_zero_of_operator_eq_zero

variable (k) in
include k in
/-- Symbols integrate: closed families of partial derivatives have a primitive. -/
theorem exists_pderiv_eq [Fintype ι] {n : ℕ} (q : ι → MvPolynomial ι A)
    (hq : ∀ i j, pderiv i (q j) = pderiv j (q i)) (hn : ∀ i, (q i).totalDegree ≤ n) :
    ∃ p : MvPolynomial ι A, p.totalDegree ≤ n + 1 ∧ ∀ i, pderiv i p = q i := by
  classical
  let S : Finset (ι →₀ ℕ) := Finset.univ.biUnion fun i =>
    (q i).support.image (· + Finsupp.single i 1)
  let v : (ι →₀ ℕ) → A := fun m =>
    algebraMap k A (m.degree : k)⁻¹ *
      ∑ i, if m i = 0 then 0 else coeff (m - Finsupp.single i 1) (q i)
  refine ⟨∑ m ∈ S, monomial m (v m), ?_, fun j => ?_⟩
  · refine (totalDegree_finsetSum S _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hm
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hi
    have : m'.degree ≤ n := (le_totalDegree hm').trans (hn i)
    have h1 : (m' + Finsupp.single i 1).degree = m'.degree + 1 := by simp
    exact h1.le.trans (Nat.succ_le_succ this)
  · ext l
    rw [coeff_pderiv, coeff_sum]
    have hv : ∑ m ∈ S, coeff (l + Finsupp.single j 1) (monomial m (v m)) =
        v (l + Finsupp.single j 1) := by
      simp only [coeff_monomial]
      rw [Finset.sum_ite_eq' S (l + Finsupp.single j 1) v]
      split_ifs with h
      · rfl
      · symm
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
        split_ifs with hi
        · rfl
        by_contra hne
        refine h (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2
          ⟨_, mem_support_iff.2 hne, tsub_add_cancel_of_le
            (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))⟩⟩)
    rw [hv]
    have hterm : ∀ i, (if (l + Finsupp.single j 1 : ι →₀ ℕ) i = 0 then 0 else
          coeff (l + Finsupp.single j 1 - Finsupp.single i 1) (q i)) * ((l j : A) + 1) =
        coeff l (q j) * ((l + Finsupp.single j 1 : ι →₀ ℕ) i : A) := by
      intro i
      rcases eq_or_ne i j with rfl | hij
      · simp
      · have hlij : (l + Finsupp.single j 1 : ι →₀ ℕ) i = l i := by simp [hij.symm]
        rw [hlij]
        rcases eq_or_ne (l i) 0 with h0 | h0
        · simp [h0]
        rw [if_neg h0]
        have he : l + Finsupp.single j 1 - Finsupp.single i 1 =
            l - Finsupp.single i 1 + Finsupp.single j 1 :=
          (tsub_add_eq_add_tsub (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))).symm
        have h := congrArg (coeff (l - Finsupp.single i 1)) (hq i j)
        rw [coeff_pderiv, coeff_pderiv, tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))] at h
        rw [he]
        have hi : ((l - Finsupp.single i 1 : ι →₀ ℕ) i : A) + 1 = (l i : A) := by
          rw [← Nat.cast_add_one]; congr 1; simp; omega
        have hj : (l - Finsupp.single i 1 : ι →₀ ℕ) j = l j := by simp [hij]
        rw [hi, hj] at h
        exact h.symm
    simp only [v]
    rw [mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum,
      ← Nat.cast_sum, ← Finsupp.degree_eq_sum, ← map_natCast (algebraMap k A), mul_comm,
      mul_assoc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by simp)), map_one, mul_one]

/-- In coordinates every operator of order at most `n` comes from a polynomial of degree at most
`n`, and conversely. -/
theorem isDifferentialOperatorLE_iff [Finite ι] {n : ℕ} {P : Module.End k A} :
    IsDifferentialOperatorLE A n P ↔
      ∃ p : MvPolynomial ι A, p.totalDegree ≤ n ∧ c.operator p = P := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hP => ?_, fun ⟨p, hp, e⟩ => e ▸ c.isDifferentialOperatorLE_operator hp⟩
  induction n generalizing P with
  | zero =>
    refine ⟨C (P 1), by simp, ?_⟩
    ext b
    rw [operator_C_apply]
    simpa [mul_comm] using (hP b 1).symm
  | succ n ih =>
    choose q hq hqP using fun i => ih (hP (c.coord i))
    obtain ⟨p, hp, hpq⟩ := exists_pderiv_eq k q (fun i j => c.operator_injective <| by
      rw [← c.scalarCommutator_operator, ← c.scalarCommutator_operator, hqP, hqP]
      ext b
      simp only [scalarCommutator_apply, smul_eq_mul, mul_sub, mul_left_comm]
      abel) hq
    have hc : ∀ i, scalarCommutator (P - c.operator p) (c.coord i) = 0 := fun i => by
      ext b
      have h := LinearMap.congr_fun
        ((c.scalarCommutator_operator i p).trans ((congrArg _ (hpq i)).trans (hqP i))) b
      simp only [scalarCommutator_apply, smul_eq_mul] at h
      simp only [scalarCommutator_apply, LinearMap.sub_apply, smul_eq_mul, LinearMap.zero_apply]
      linear_combination (-1 : A) * h
    have hord : IsDifferentialOperatorLE A (n + 1) (P - c.operator p) := by
      have h := hP.add ((c.isDifferentialOperatorLE_operator hp).smul (-1 : k))
      rwa [neg_one_smul k (c.operator p), ← sub_eq_add_neg] at h
    refine ⟨p + C ((P - c.operator p) 1), (totalDegree_add _ _).trans ?_, ?_⟩
    · rw [totalDegree_C]
      exact max_le hp (Nat.zero_le _)
    ext b
    rw [map_add, LinearMap.add_apply, operator_C_apply,
      ← c.apply_eq_mul_of_scalarCommutator_coord hord hc b, LinearMap.sub_apply]
    abel

/-- In coordinates the differential operators are exactly the operators of polynomials. -/
theorem mem_differentialOperators_iff [Finite ι] {P : Module.End k A} :
    P ∈ differentialOperators k A ↔ P ∈ Set.range c.operator := by
  rw [DerivedGeometry.mem_differentialOperators]
  exact ⟨fun ⟨_, h⟩ => let ⟨p, _, e⟩ := c.isDifferentialOperatorLE_iff.1 h; ⟨p, e⟩,
    fun ⟨p, e⟩ => ⟨p.totalDegree, c.isDifferentialOperatorLE_iff.2 ⟨p, le_rfl, e⟩⟩⟩

end CoordinateSystem

end DerivedGeometry
