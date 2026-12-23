/-
The factor `X 0 - 1` of an A-polynomial: the line `l = 1` as a component of the deformation variety.
-/
import Canon.Lemmas.APolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The factor `l - 1` of the A-polynomial

When the deformation variety of a group with two marked elements contains the line `l = 1`, as it
does for a knot group with a peripheral pair because of the abelian representations, the line is
an irreducible component of the variety unless the variety is the whole plane.  Hence every
A-polynomial is divisible by `X 0 - 1` or is `±1`.

* `MvPolynomial.zeroLocus_span_singleton_subset_purePart_one`: an irreducible plane curve inside
  the Zariski closure of a set that is not dense is a component of dimension one.
* `MvPolynomial.dvd_of_zeroLocus_span_singleton_subset`: a polynomial vanishing on an irreducible
  plane curve is divisible by its equation.
* `PlaneLocus.X_sub_one_dvd_of_map`: divisibility by `X 0 - 1` descends from the complex numbers
  to the integers.
* `IsAPolynomial.eq_one_or_eq_neg_one_or_X_sub_one_dvd`: the statement for A-polynomials.
-/

open MvPolynomial

namespace MvPolynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- An irreducible plane curve inside the Zariski closure of a set that is not Zariski dense lies
in the part of dimension one of the set: it is one of the irreducible components. -/
theorem zeroLocus_span_singleton_subset_purePart_one {V : Set (Fin 2 → K)}
    (hV : vanishingIdeal K V ≠ ⊥) {p : MvPolynomial (Fin 2) K} (hp : Prime p)
    (h : zeroLocus K (Ideal.span {p}) ⊆ zeroLocus K (vanishingIdeal K V)) :
    zeroLocus K (Ideal.span {p}) ⊆ purePart K 1 V := by
  have hprime : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hle : vanishingIdeal K V ≤ Ideal.span {p} := by
    have h1 : vanishingIdeal K (zeroLocus K (vanishingIdeal K V)) ≤
        vanishingIdeal K (zeroLocus K (Ideal.span {p})) := vanishingIdeal_anti_mono h
    rw [vanishingIdeal_zeroLocus_eq_radical, vanishingIdeal_zeroLocus_eq_radical,
      hprime.radical] at h1
    exact Ideal.le_radical.trans h1
  obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le hle
  have hPprime : P.IsPrime := hP.1.1
  obtain ⟨f, hfV, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hfP : f ∈ P := hP.1.2 hfV
  obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {f} ≤ P from (Ideal.span_singleton_le_iff_mem _).2 hfP)
  obtain ⟨q, hq, hQq⟩ := exists_prime_span_singleton_eq_of_ringKrullDim_eq_one hQ.1.1
    (ringKrullDim_quotient_of_mem_minimalPrimes_span_singleton hf0 hQ)
  have hqp : Ideal.span {q} ≤ Ideal.span {p} := by
    rw [← hQq]
    exact hQle.trans hPle
  have hpq : p ∣ q := (Ideal.span_singleton_le_span_singleton).1 hqp
  have hassoc : Associated p q := hp.irreducible.associated_of_dvd hq.irreducible hpq
  have hPeq : P = Ideal.span {p} := by
    refine le_antisymm hPle ?_
    rw [Ideal.span_singleton_eq_span_singleton.2 hassoc, ← hQq]
    exact hQle
  intro x hx
  rw [mem_purePart]
  exact ⟨P, hP, by rw [hPeq]; simpa using ringKrullDim_quotient_span_singleton_of_prime hp,
    by rw [hPeq]; exact hx⟩

/-- A polynomial that vanishes on an irreducible plane curve is divisible by its equation. -/
theorem dvd_of_zeroLocus_span_singleton_subset {p f : MvPolynomial (Fin 2) K} (hp : Prime p)
    (h : zeroLocus K (Ideal.span {p}) ⊆ zeroLocus K (Ideal.span {f})) : p ∣ f := by
  have hprime : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have h1 : vanishingIdeal K (zeroLocus K (Ideal.span {f})) ≤
      vanishingIdeal K (zeroLocus K (Ideal.span {p})) := vanishingIdeal_anti_mono h
  rw [vanishingIdeal_zeroLocus_eq_radical, vanishingIdeal_zeroLocus_eq_radical,
    hprime.radical] at h1
  exact Ideal.mem_span_singleton.1 (h1 (Ideal.le_radical (Ideal.mem_span_singleton_self f)))

end MvPolynomial

namespace PlaneLocus

/-- Every polynomial in two variables is congruent modulo `X 0 - 1` to the polynomial obtained by
putting `X 0 = 1`. -/
theorem X_sub_one_dvd_sub_bind₁ {R : Type*} [CommRing R] (q : MvPolynomial (Fin 2) R) :
    (X 0 - 1 : MvPolynomial (Fin 2) R) ∣ q - bind₁ ![1, X 1] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, bind₁_X_right]
    fin_cases i
    · have h : p * X 0 - bind₁ ![1, X 1] p * ![1, X 1] 0 =
          (p - bind₁ ![1, X 1] p) * X 0 + bind₁ ![1, X 1] p * (X 0 - 1) := by
        simp only [Matrix.cons_val_zero]
        ring
      show (X 0 - 1 : MvPolynomial (Fin 2) R) ∣ p * X 0 - bind₁ ![1, X 1] p * ![1, X 1] 0
      rw [h]
      exact dvd_add (hp.mul_right _) (dvd_mul_left _ _)
    · have h : p * X 1 - bind₁ ![1, X 1] p * ![1, X 1] 1 = (p - bind₁ ![1, X 1] p) * X 1 := by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      show (X 0 - 1 : MvPolynomial (Fin 2) R) ∣ p * X 1 - bind₁ ![1, X 1] p * ![1, X 1] 1
      rw [h]
      exact hp.mul_right _

/-- A polynomial with integer coefficients that is divisible by `X 0 - 1` over the complex numbers
is divisible by `X 0 - 1` over the integers. -/
theorem X_sub_one_dvd_of_map {A : MvPolynomial (Fin 2) ℤ}
    (h : (X 0 - 1 : MvPolynomial (Fin 2) ℂ) ∣ map (Int.castRingHom ℂ) A) :
    (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ∣ A := by
  have h0 : bind₁ ![(1 : MvPolynomial (Fin 2) ℂ), X 1] (map (Int.castRingHom ℂ) A) = 0 := by
    obtain ⟨c, hc⟩ := h
    rw [hc, map_mul, map_sub, bind₁_X_right, map_one]
    simp
  have h1 : map (Int.castRingHom ℂ) (bind₁ ![(1 : MvPolynomial (Fin 2) ℤ), X 1] A) = 0 := by
    rw [map_bind₁, ← h0]
    congr 2
    funext i
    fin_cases i <;> simp
  have h2 : bind₁ ![(1 : MvPolynomial (Fin 2) ℤ), X 1] A = 0 :=
    map_injective _ Int.cast_injective (h1.trans (map_zero _).symm)
  have h3 := X_sub_one_dvd_sub_bind₁ A
  rwa [h2, sub_zero] at h3

end PlaneLocus

namespace IsAPolynomial

variable {G : Type*} [Group G]

/-- **The factor `l - 1`.**  If the deformation variety contains the line `l = 1`, every
A-polynomial is divisible by `X 0 - 1`, unless it is `±1`: the line is an irreducible component
of the deformation variety, unless that variety is the whole plane. -/
theorem eq_one_or_eq_neg_one_or_X_sub_one_dvd {ℓ μ : G} {A : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial G ℓ μ A)
    (hline : {x : Fin 2 → ℂ | x 0 = 1} ⊆ APolynomial.deformationVariety G ℓ μ) :
    A = 1 ∨ A = -1 ∨ (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ∣ A := by
  by_cases hV : vanishingIdeal ℂ (APolynomial.eigenvalueSet G ℓ μ) = ⊥
  · have h1 : IsAPolynomial G ℓ μ 1 := by
      refine ⟨fun d hd => ?_, ?_, ?_⟩
      · exact isUnit_of_dvd_one (by simpa using (map_dvd (eval (0 : Fin 2 → ℤ)) hd))
      · rw [map_one]
        exact squarefree_one
      · rw [map_one, PlaneLocus.zeroLocus_span_one, APolynomial.deformationVariety,
          purePart_zeroLocus_vanishingIdeal]
        ext y
        rw [mem_purePart, hV, Ideal.minimalPrimes_eq_subsingleton_self]
        simp only [Set.mem_empty_iff_false, false_iff]
        rintro ⟨P, rfl, hdim, -⟩
        rw [ringKrullDim_fin_two_quotient_bot] at hdim
        norm_num at hdim
    rcases APolynomial.eq_or_eq_neg_of_isAPolynomial h1 hA with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (PlaneLocus.X_sub_one_dvd_of_map ?_))
    have hp : Prime (X 0 - 1 : MvPolynomial (Fin 2) ℂ) := PlaneLocus.irreducible_X_sub_one.prime
    refine dvd_of_zeroLocus_span_singleton_subset hp ?_
    rw [hA.2.2, APolynomial.deformationVariety, purePart_zeroLocus_vanishingIdeal]
    refine zeroLocus_span_singleton_subset_purePart_one hV hp ?_
    rw [PlaneLocus.zeroLocus_span_X_sub_one]
    exact hline

end IsAPolynomial
