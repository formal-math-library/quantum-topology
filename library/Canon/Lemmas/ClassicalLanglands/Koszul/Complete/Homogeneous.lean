/-
Homogeneous polynomials and good filtrations.
-/
import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Homogeneous polynomials and good filtrations

A homogeneous polynomial moves a good filtration by its degree. Over a noetherian ring ascending
families of parts of the filtration become stationary, up to lower degrees.

## Main results

* `Koszul.IsGood.smul_mem`
* `Koszul.IsGood.exists_forall_exists_sub_mem`
-/

open MvPolynomial

namespace Koszul

variable {n : ℕ} {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M]
  [Module (MvPolynomial (Fin n) A) M] {β : Fin n → ℤ} {K : ℤ → AddSubgroup M}

/-- The components of a multiple of a variable. -/
private theorem component_X_mul (i : Fin n) (p : MvPolynomial (Fin n) A) (m : ℤ) :
    weightedHomogeneousComponent β m (X i * p) =
      X i * weightedHomogeneousComponent β (m - β i) p := by
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_X_mul', coeff_X_mul']
  by_cases h : i ∈ d.support
  · have h1 : Finsupp.weight β d = Finsupp.weight β (d - Finsupp.single i 1) + β i := by
      conv_lhs => rw [← tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)))]
      rw [map_add, Finsupp.weight_single, one_smul]
    rw [if_pos h, if_pos h, coeff_weightedHomogeneousComponent]
    simp only [h1, eq_sub_iff_add_eq]
  · rw [if_neg h, if_neg h, ite_self]

/-- A homogeneous polynomial moves the filtration by its degree. -/
theorem IsGood.smul_mem (hK : IsGood A β K) {p : MvPolynomial (Fin n) A} {a : ℤ}
    (hp : IsWeightedHomogeneous β p a) {m : ℤ} {x : M} (hx : x ∈ K m) : p • x ∈ K (m + a) := by
  refine hp.induction_on (motive := fun p _ => p • x ∈ K (m + a)) ?_ (fun p q _ _ hp hq => ?_)
    fun d r hd => ?_
  · rw [zero_smul]
    exact zero_mem _
  · rw [add_smul]
    exact add_mem hp hq
  · have h1 (d : Fin n →₀ ℕ) : ∀ m, ∀ x ∈ K m,
        (monomial d (1 : A) : MvPolynomial (Fin n) A) • x ∈ K (m + Finsupp.weight β d) := by
      induction d using Finsupp.induction_linear with
      | zero => exact fun m x hx => by simpa using hx
      | add d e hd he =>
        intro m x hx
        have h2 := he _ _ (hd m x hx)
        rwa [smul_smul, monomial_mul, one_mul, add_comm e, add_assoc, ← map_add] at h2
      | single i k =>
        induction k with
        | zero => exact fun m x hx => by simpa using hx
        | succ k ih =>
          intro m x hx
          have h2 := hK.X_smul_mem i (ih m x hx)
          rwa [smul_smul, X, monomial_mul, one_mul, add_comm (Finsupp.single i 1),
            ← Finsupp.single_add, add_assoc, Finsupp.weight_single, ← succ_nsmul,
            ← Finsupp.weight_single] at h2
    have h2 := hK.C_smul_mem r (h1 d m x hx)
    rwa [smul_smul, C_mul_monomial, mul_one, hd] at h2

variable [IsNoetherianRing A]

/-- **Ascending families of parts of a good filtration** become stationary, up to lower degrees. -/
theorem IsGood.exists_forall_exists_sub_mem (hK : IsGood A β K) {N : ℕ → ℤ → AddSubgroup M}
    (hN : ∀ m, Monotone fun c => N c m)
    (hC : ∀ c m (a : A), ∀ x ∈ N c m, (C a : MvPolynomial (Fin n) A) • x ∈ N c m)
    (hX : ∀ c m i, ∀ x ∈ N c m, (X i : MvPolynomial (Fin n) A) • x ∈ N c (m + β i))
    (hNK : ∀ c m, N c m ≤ K m) :
    ∃ c, ∀ c' m, ∀ x ∈ N c' m, ∃ y ∈ N c m, x - y ∈ K (m - 1) := by
  obtain ⟨r, e, d, he, hd⟩ := hK.exists_generators
  let φ (P : Fin r → MvPolynomial (Fin n) A) (m : ℤ) : M :=
    ∑ l, weightedHomogeneousComponent β (m - d l) (P l) • e l
  have hφ (i : Fin n) (P) (m) : φ ((X i : MvPolynomial (Fin n) A) • P) m =
      (X i : MvPolynomial (Fin n) A) • φ P (m - β i) := by
    simp only [φ, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, component_X_mul, mul_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sub_right_comm]
  have hadd (c : ℕ) {P Q : Fin r → MvPolynomial (Fin n) A}
      (hP : ∀ m, ∃ y ∈ N c m, φ P m - y ∈ K (m - 1))
      (hQ : ∀ m, ∃ y ∈ N c m, φ Q m - y ∈ K (m - 1)) (m : ℤ) :
      ∃ y ∈ N c m, φ (P + Q) m - y ∈ K (m - 1) := by
    obtain ⟨y, hy, h⟩ := hP m
    obtain ⟨z, hz, h'⟩ := hQ m
    refine ⟨y + z, add_mem hy hz, ?_⟩
    have h1 : φ (P + Q) m = φ P m + φ Q m := by
      simp only [φ, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    rw [h1, add_sub_add_comm]
    exact add_mem h h'
  let S (c : ℕ) : Submodule (MvPolynomial (Fin n) A) (Fin r → MvPolynomial (Fin n) A) := {
    carrier := {P | ∀ m, ∃ y ∈ N c m, φ P m - y ∈ K (m - 1)}
    zero_mem' := fun m => ⟨0, zero_mem _, by simp [φ]⟩
    add_mem' := fun hP hQ => hadd c hP hQ
    smul_mem' := fun b => by
      induction b using MvPolynomial.induction_on with
      | C a =>
        intro P hP m
        obtain ⟨y, hy, h⟩ := hP m
        refine ⟨_, hC c m a y hy, ?_⟩
        have h1 : φ ((C a : MvPolynomial (Fin n) A) • P) m =
            (C a : MvPolynomial (Fin n) A) • φ P m := by
          simp only [φ, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul,
            weightedHomogeneousComponent_C_mul]
        rw [h1, ← smul_sub]
        exact hK.C_smul_mem a h
      | add p q hp hq =>
        intro P hP
        rw [add_smul]
        exact hadd c (hp hP) (hq hP)
      | mul_X p i hp =>
        intro P hP
        rw [mul_smul]
        refine hp fun m => ?_
        obtain ⟨y, hy, h⟩ := hP (m - β i)
        refine ⟨(X i : MvPolynomial (Fin n) A) • y, by simpa using hX c _ i y hy, ?_⟩
        rw [hφ, ← smul_sub]
        have h1 := hK.X_smul_mem i h
        rwa [show m - β i - 1 + β i = m - 1 by ring] at h1 }
  obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance
    (⟨S, fun c c' h P hP m => (hP m).imp fun y hy => ⟨hN m h hy.1, hy.2⟩⟩ : ℕ →o _)
  refine ⟨c, fun c' m x hx => ?_⟩
  obtain h | h := le_total c' c
  · exact ⟨x, hN m h hx, by simp⟩
  obtain ⟨P, hP, hxP⟩ := hd m x (hNK c' m hx)
  have h1 : φ P m = ∑ l, P l • e l := Finset.sum_congr rfl fun l _ => by
    rw [(hP l).weightedHomogeneousComponent_same]
  have h2 : P ∈ S c' := fun m' => by
    obtain rfl | hm := eq_or_ne m' m
    · exact ⟨x, hx, by rwa [h1, ← neg_mem_iff, neg_sub]⟩
    · refine ⟨0, zero_mem _, ?_⟩
      have h3 : φ P m' = 0 := Finset.sum_eq_zero fun l _ => by
        rw [(hP l).weightedHomogeneousComponent_ne _ fun h => hm (by omega), zero_smul]
      rw [h3, sub_zero]
      exact zero_mem _
  have h3 : P ∈ S c := by
    rwa [show S c = S c' from hc c' h]
  obtain ⟨y, hy, h4⟩ := h3 m
  refine ⟨y, hy, ?_⟩
  rw [h1] at h4
  simpa using add_mem hxP h4

end Koszul
