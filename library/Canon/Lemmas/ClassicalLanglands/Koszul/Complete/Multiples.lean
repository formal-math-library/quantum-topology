import Canon.Lemmas.ClassicalLanglands.Koszul.Complete.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Modules of multiples of the variables

Let a module with a good filtration over a polynomial ring consist of combinations of multiples of
the variables, and let it have derivations. Then the filtration is constant.

The generators are combinations of multiples of themselves, up to terms of low degree. So the
determinant of this system, a polynomial with the constant term one, lowers the filtration as much
as we like, up to terms of negative degree. Its derivatives do so as well, and with them we can
remove all monomials but the constant term.

## Main results

* `Koszul.IsGood.mem_of_forall_exists_sum`
-/

open MvPolynomial

noncomputable section

namespace Koszul

variable {n : ℕ} {β : Fin n → ℤ} {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M]
  [Module (MvPolynomial (Fin n) A) M] {K : ℤ → AddSubgroup M}

/-- The commutator of a polynomial with a derivation is the partial derivative. -/
theorem apply_smul_eq {D : Fin n → M →+ M}
    (hD : ∀ i j x, D i ((X j : MvPolynomial (Fin n) A) • x) =
      (X j : MvPolynomial (Fin n) A) • D i x + if i = j then x else 0)
    (hC : ∀ i (a : A) x, D i ((C a : MvPolynomial (Fin n) A) • x) =
      (C a : MvPolynomial (Fin n) A) • D i x) (i : Fin n) (P : MvPolynomial (Fin n) A) (x : M) :
    D i (P • x) = P • D i x + pderiv i P • x := by
  induction P using MvPolynomial.induction_on generalizing x with
  | C a => simp [hC]
  | add P Q hP hQ =>
    rw [add_smul, map_add, hP, hQ, map_add, add_smul, add_smul]
    abel
  | mul_X P j hP =>
    rw [mul_smul, hP, hD, pderiv_mul, pderiv_X, smul_add, add_smul, mul_smul, mul_smul, mul_smul]
    rcases eq_or_ne i j with rfl | h
    · simp
      abel
    · simp [h]

variable {r : ℕ} {e : Fin r → M}

/-- The determinant of a system of equations for the generators lowers them. -/
theorem IsGood.det_smul_mem (hK : IsGood A β K)
    {T : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) A)} {a m : ℤ} (ha : 0 ≤ a)
    (hT : ∀ i j, T i j ∈ below A β a) (he : ∀ i, ∑ j, T i j • e j ∈ K m) (i : Fin r) :
    T.det • e i ∈ K (m + r * a) := by
  have h₁ (i j) : T.adjugate i j ∈ below A β (r * a) := by
    rw [Matrix.adjugate_apply]
    refine det_mem_below fun k l => ?_
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs
    · exact below_mono ha one_mem_below
    · exact zero_mem _
    · exact hT k l
  have h₂ : ∑ j, T.adjugate i j • ∑ k, T j k • e k = T.det • e i := by
    simp_rw [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  rw [← h₂]
  exact sum_mem fun j _ => hK.smul_mem_of_mem_below (h₁ i j) (he j)

variable {d : Fin r → ℤ} (he : ∀ m, ∀ x ∈ K m, ∃ P : Fin r → MvPolynomial (Fin n) A,
  (∀ l, IsWeightedHomogeneous β (P l) (m - d l)) ∧ x - ∑ l, P l • e l ∈ K (m - 1))

include he

/-- A combination of the variables is a combination of the generators, up to terms of low
degree. -/
theorem exists_sum_add_sum {b p : ℤ} (hb : ∀ j, β j ≤ b) {y : Fin n → M} (hy : ∀ j, y j ∈ K p)
    (N : ℕ) : ∃ (S : Fin r → MvPolynomial (Fin n) A) (z : Fin n → M),
      (∀ k, constantCoeff (S k) = 0) ∧ (∀ k, S k ∈ below A β (b + (p - d k))) ∧
      (∀ j, z j ∈ K (p - N)) ∧ ∑ j, (X j : MvPolynomial (Fin n) A) • y j =
        ∑ k, S k • e k + ∑ j, (X j : MvPolynomial (Fin n) A) • z j := by
  choose F hF hFy using fun j => exists_sub_sum_smul_mem he (hy j) N
  refine ⟨fun k => ∑ j, X j * F j k, fun j => y j - ∑ k, F j k • e k, fun k => by simp, fun k =>
    sum_mem fun j _ => below_mono (by linarith [hb j]) (mul_mem_below (X_mem_below j) (hF j k)),
    hFy, ?_⟩
  simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm, add_sub_cancel]

/-- If the generators are combinations of multiples of the variables, there are polynomials that
lower them as much as we like and only differ in terms of negative degree. -/
theorem IsGood.exists_smul_mem (hK : IsGood A β K)
    (h : ∀ l, ∃ y : Fin n → M, ∑ j, (X j : MvPolynomial (Fin n) A) • y j = e l) :
    ∃ P : MvPolynomial (Fin n) A, constantCoeff P = 1 ∧ ∀ m : ℤ, ∃ Q, Q - P ∈ below A β (-1) ∧
      ∀ l, Q • e l ∈ K m := by
  choose y hy using h
  choose p' hp' using fun lj : Fin r × Fin n => hK.exists_mem (y lj.1 lj.2)
  obtain ⟨p, hp⟩ := (Set.finite_range p').bddAbove
  have hyp (l j) : y l j ∈ K p := hK.monotone (hp ⟨(l, j), rfl⟩) (hp' (l, j))
  obtain ⟨b, hb⟩ := (Set.finite_range β).bddAbove
  have hb' (j) : β j ≤ b := hb ⟨j, rfl⟩
  obtain ⟨a', ha'⟩ := (Set.finite_range fun k => b + (p - d k)).bddAbove
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a' ≤ a := ⟨a'.toNat, a'.self_le_toNat⟩
  have hd (k) : b + (p - d k) ≤ a := (ha' ⟨k, rfl⟩).trans ha
  choose S z hS₀ hS hz hSz using fun l => exists_sum_add_sum he hb' (hyp l) (r * a + a + 1)
  refine ⟨(1 - Matrix.of S).det, ?_, fun m => ?_⟩
  · have h₁ : constantCoeff.mapMatrix (1 - Matrix.of S) = 1 := by
      rw [map_sub, map_one, sub_eq_self]
      exact Matrix.ext hS₀
    rw [RingHom.map_det, h₁, Matrix.det_one]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, b + (p - (r * a + a + 1 : ℕ) - N) + r * a ≤ m :=
    ⟨(b + p - m).toNat, by push_cast; linarith [(b + p - m).self_le_toNat]⟩
  choose T w _ hT hw hTw using fun l => exists_sum_add_sum he hb' (hz l) N
  have h₁ (i j) : (1 - Matrix.of S) i j ∈ below A β a := by
    refine sub_mem ?_ (below_mono (hd j) (hS i j))
    rw [Matrix.one_apply]
    split_ifs
    · exact below_mono (by simp) one_mem_below
    · exact zero_mem _
  have h₂ (i j) : (-Matrix.of T) i j ∈ below A β (-(r * a + 1)) :=
    neg_mem (below_mono (by push_cast; linarith [hd j]) (hT i j))
  have h₃ : -(r * a + 1 : ℤ) ≤ a := by nlinarith
  have h₄ (i) : ∑ j, (1 - Matrix.of S + -Matrix.of T) i j • e j =
      ∑ j, (X j : MvPolynomial (Fin n) A) • w i j := by
    have h₅ := hSz i
    rw [hTw, hy] at h₅
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.of_apply, add_smul,
      sub_smul, neg_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h₅]
    abel
  refine ⟨(1 - Matrix.of S + -Matrix.of T).det, below_mono (by linarith)
    (det_add_sub_det_mem_below h₁ h₂ (by simp) h₃), fun l => hK.monotone hN (hK.det_smul_mem
      (a := a) (m := b + (p - (r * a + a + 1 : ℕ) - N)) (by simp)
      (fun i j => add_mem (h₁ i j) (below_mono h₃ (h₂ i j))) (fun i => ?_) l)⟩
  exact (h₄ i).symm ▸ sum_mem fun j _ =>
    hK.monotone (by linarith [hb' j]) (hK.X_smul_mem j (hw i j))

omit he

/-- The operator `x i ∂ i` multiplies each monomial by a number. -/
theorem coeff_X_mul_pderiv (i : Fin n) (P : MvPolynomial (Fin n) A) (δ : Fin n →₀ ℕ) :
    coeff δ (X i * pderiv i P) = coeff δ P * δ i := by
  rw [mul_comm, coeff_mul_X']
  split_ifs with h
  · obtain ⟨δ, rfl⟩ : ∃ δ', δ = δ' + Finsupp.single i 1 :=
      ⟨δ - Finsupp.single i 1, (tsub_add_cancel_of_le
        (by simpa [Nat.one_le_iff_ne_zero] using h)).symm⟩
    rw [add_tsub_cancel_right, coeff_pderiv]
    simp
  · rw [Finsupp.notMem_support_iff.1 h, Nat.cast_zero, mul_zero]

/-- **Multiples of the variables**: a good filtration of a module with derivations is constant if
all elements of the module are combinations of multiples of the variables. -/
theorem IsGood.mem_of_forall_exists_sum [Algebra ℚ A] (hK : IsGood A β K) {D : Fin n → M →+ M}
    (hD : ∀ i j x, D i ((X j : MvPolynomial (Fin n) A) • x) =
      (X j : MvPolynomial (Fin n) A) • D i x + if i = j then x else 0)
    (hC : ∀ i (a : A) x, D i ((C a : MvPolynomial (Fin n) A) • x) =
      (C a : MvPolynomial (Fin n) A) • D i x)
    (hDK : ∀ i, ∃ δ, ∀ m, ∀ x ∈ K m, D i x ∈ K (m + δ))
    (h : ∀ x : M, ∃ y : Fin n → M, ∑ j, (X j : MvPolynomial (Fin n) A) • y j = x) (m : ℤ) (x : M) :
    x ∈ K m := by
  let S : Set (MvPolynomial (Fin n) A) := {P | ∀ N : ℤ, ∃ Q, Q - P ∈ below A β (-1) ∧
    ∀ m, ∀ x ∈ K m, Q • x ∈ K (m - N)}
  have hS (a : A) {P P' : MvPolynomial (Fin n) A} (hP : P ∈ S) (hP' : P' ∈ S) :
      P - C a * P' ∈ S := fun N => by
    obtain ⟨Q, hQ, hQK⟩ := hP N
    obtain ⟨Q', hQ', hQK'⟩ := hP' N
    refine ⟨Q - C a * Q', ?_, fun m x hx => ?_⟩
    · have h1 := sub_mem hQ (Submodule.smul_mem _ a hQ')
      rw [smul_eq_C_mul] at h1
      convert h1 using 1
      ring
    · rw [sub_smul, mul_smul]
      exact sub_mem (hQK m x hx) (hK.C_smul_mem a (hQK' m x hx))
  have hSX (i : Fin n) {P : MvPolynomial (Fin n) A} (hP : P ∈ S) : X i * pderiv i P ∈ S :=
    fun N => by
    obtain ⟨δ, hδ⟩ := hDK i
    obtain ⟨Q, hQ, hQK⟩ := hP (N + β i + δ)
    refine ⟨X i * pderiv i Q, mem_below_iff.2 fun ε hε => mem_below_iff.1 hQ ε ?_, fun m x hx => ?_⟩
    · rw [← mul_sub, ← map_sub, mem_support_iff, coeff_X_mul_pderiv] at hε
      exact mem_support_iff.2 (left_ne_zero_of_mul hε)
    · have h1 := sub_mem (hδ _ _ (hQK m x hx)) (hK.monotone (by linarith) (hQK _ _ (hδ m x hx)))
      rw [apply_smul_eq hD hC, add_sub_cancel_left] at h1
      rw [mul_smul]
      exact hK.monotone (by linarith) (hK.X_smul_mem i h1)
  -- the determinant
  obtain ⟨P, hP1, hP⟩ : ∃ P ∈ S, coeff 0 P = 1 := by
    obtain ⟨r, e, d, -, he⟩ := hK.exists_generators
    obtain ⟨P, hP, hPe⟩ := hK.exists_smul_mem he fun l => h (e l)
    obtain ⟨w, hw⟩ := (P.support.finite_toSet.image (Finsupp.weight β)).bddAbove
    obtain ⟨c, hc⟩ := (Set.finite_range d).bddBelow
    refine ⟨P, fun N => ?_, hP⟩
    obtain ⟨Q, hQ, hQe⟩ := hPe (c - N)
    refine ⟨Q, hQ, fun m x hx => ?_⟩
    obtain ⟨F, hF, hFx⟩ := exists_sub_sum_smul_mem he hx (N + max w (-1)).toNat
    have hQ' : Q ∈ below A β (max w (-1)) := by
      rw [← sub_add_cancel Q P]
      exact add_mem (below_mono (le_max_right _ _) hQ) (below_mono (le_max_left _ _)
        fun δ hδ => hw ⟨δ, hδ, rfl⟩)
    have h₂ := add_mem (hK.monotone (by
      linarith [(N + max w (-1)).self_le_toNat]) (hK.smul_mem_of_mem_below hQ' hFx) : _ ∈ K (m - N))
      (sum_mem fun l (_ : l ∈ Finset.univ) => hK.monotone (by linarith [hc ⟨l, rfl⟩])
        (hK.smul_mem_of_mem_below (hF l) (hQe l)))
    simpa [smul_sub, Finset.smul_sum, smul_smul, mul_comm Q] using h₂
  -- only the constant term remains
  have h1 : (1 : MvPolynomial (Fin n) A) ∈ S := by
    induction hs : P.support.card using Nat.strong_induction_on generalizing P with
    | _ s ih =>
    by_cases h0 : ∃ δ ∈ P.support, δ ≠ 0
    · obtain ⟨δ, hδ, h0⟩ := h0
      obtain ⟨i, hi⟩ : ∃ i, δ i ≠ 0 := by
        by_contra! h
        exact h0 (Finsupp.ext h)
      have hc (ε : Fin n →₀ ℕ) : coeff ε (P - C (algebraMap ℚ A (δ i : ℚ)⁻¹) *
          (X i * pderiv i P)) = coeff ε P - algebraMap ℚ A (δ i : ℚ)⁻¹ * (coeff ε P * ε i) := by
        rw [coeff_sub, coeff_C_mul, coeff_X_mul_pderiv]
      refine ih _ ((Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun ε hε => ?_).2
        ⟨δ, hδ, ?_⟩)).trans_eq hs) _ (hS (algebraMap ℚ A (δ i : ℚ)⁻¹) hP1 (hSX i hP1)) ?_ rfl
      · rw [mem_support_iff, hc] at hε
        exact mem_support_iff.2 fun h => hε (by rw [h, zero_mul, mul_zero, sub_zero])
      · rw [notMem_support_iff, hc, mul_left_comm, ← map_natCast (algebraMap ℚ A), ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 hi), map_one, mul_one, sub_self]
      · rw [hc, hP]
        simp
    · push Not at h0
      convert hP1
      ext ε
      rcases eq_or_ne ε 0 with rfl | hε
      · rw [hP, coeff_zero_one]
      · rw [notMem_support_iff.1 fun h => hε (h0 ε h), coeff_one, if_neg hε.symm]
  obtain ⟨Q, hQ, hQK⟩ := h1 1
  obtain ⟨m₀, hm₀⟩ := hK.exists_mem x
  have h₂ (k : ℕ) : x ∈ K (m₀ - k) := by
    induction k with
    | zero => simpa using hm₀
    | succ k ih =>
      rw [Nat.cast_add_one, ← sub_sub]
      have h₃ := sub_mem (hQK _ x ih) (hK.smul_mem_of_mem_below hQ ih)
      rwa [← sub_smul, sub_sub_cancel, one_smul] at h₃
  exact hK.monotone (by linarith [(m₀ - m).self_le_toNat]) (h₂ (m₀ - m).toNat)

end Koszul
