/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Reduced

/-!
# Generic vanishing on the representations of a surface group

Let the ideal of a finite family `F` of polynomials over an algebraically closed field be
radical, and let a weakly regular sequence be longer than `F`.  Then no irreducible component
of the zero set of `F` lies in the zero set of the sequence: a minimal prime of the ideal has
height at most the number of equations, and a prime that contains the sequence has height at
least its length.  Hence a polynomial which vanishes at the zeros of `F` at which some
polynomial of the sequence does not vanish belongs to the ideal.

For the surface group of genus `g ≥ 2` the ideal of the `2 g + 3` equations of its
representations in `SL₂(ℂ)` is radical, and the representations all of whose handles commute
lie in the zero set of a weakly regular sequence of `4 g` polynomials.  So a polynomial which
vanishes at the representations with a handle that does not commute vanishes at all
representations.

## Main statements

* `Ideal.exists_mem_notMem_of_mem_minimalPrimes_span`: a minimal prime of the ideal of a finite
  family does not contain a longer weakly regular sequence.
* `MvPolynomial.mem_span_range_of_forall_eval_eq_zero`: generic vanishing for a radical ideal.
* `CharacterVariety.eval_eq_zero_of_forall_not_commute`: generic vanishing on the
  representations of a surface group.
-/

open RingTheory.Sequence

/-- A minimal prime of the ideal of a finite family of elements of a Noetherian ring does not
contain a weakly regular sequence which is longer than the family. -/
theorem Ideal.exists_mem_notMem_of_mem_minimalPrimes_span {R : Type*} [CommRing R]
    [IsNoetherianRing R] {ι : Type*} [Fintype ι] (F : ι → R) {hs : List R}
    (hreg : IsWeaklyRegular R hs) (hlen : Fintype.card ι < hs.length) {Q : Ideal R}
    (hQ : Q ∈ (Ideal.span (Set.range F)).minimalPrimes) : ∃ h ∈ hs, h ∉ Q := by
  have : Q.IsPrime := hQ.1.1
  by_contra hcon
  push Not at hcon
  have hle : (hs.length : ℕ∞) ≤ Q.height :=
    Ideal.length_le_height_of_isWeaklyRegular hreg (Ideal.span_le.mpr hcon)
  have hht : Q.height ≤ (Set.range F).ncard :=
    Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range F) hQ
  have hcard : (Set.range F).ncard ≤ Fintype.card ι := by
    rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_image_le
  have h : (hs.length : ℕ∞) ≤ (Fintype.card ι : ℕ) :=
    hle.trans (hht.trans (by exact_mod_cast hcard))
  exact absurd (by exact_mod_cast h) (not_le.mpr hlen)

namespace MvPolynomial

variable {k : Type*} [Field k] {σ : Type*}

/-- **Generic vanishing.**  Let the ideal of a finite family `F` of polynomials over an
algebraically closed field be radical, and let `hs` be a weakly regular sequence longer than
`F`.  A polynomial which vanishes at every zero of `F` at which some polynomial of `hs` does not
vanish belongs to the ideal of `F`. -/
theorem mem_span_range_of_forall_eval_eq_zero [IsAlgClosed k] [Finite σ] {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ k) (hrad : (Ideal.span (Set.range F)).IsRadical)
    {hs : List (MvPolynomial σ k)} (hreg : IsWeaklyRegular (MvPolynomial σ k) hs)
    (hlen : Fintype.card ι < hs.length) {p : MvPolynomial σ k}
    (hp : ∀ x : σ → k, (∀ i, eval x (F i) = 0) → (∃ h ∈ hs, eval x h ≠ 0) → eval x p = 0) :
    p ∈ Ideal.span (Set.range F) := by
  rw [← hrad.radical, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
  intro Q hQ
  have hprime : Q.IsPrime := hQ.1.1
  by_contra hpQ
  obtain ⟨h, hh, hhQ⟩ := Ideal.exists_mem_notMem_of_mem_minimalPrimes_span F hreg hlen hQ
  obtain ⟨y, hy, hne⟩ := exists_mem_zeroLocus_eval_ne_zero Q
    fun hmem : p * h ∈ Q => (hprime.mem_or_mem hmem).elim hpQ hhQ
  rw [map_mul] at hne
  exact left_ne_zero_of_mul hne (hp y (fun i => hy (F i) (hQ.1.2 (Ideal.subset_span ⟨i, rfl⟩)))
    ⟨h, hh, right_ne_zero_of_mul hne⟩)

end MvPolynomial

namespace CharacterVariety

open Surface (surfaceRelator)

/-- **Generic vanishing.**  For `g ≥ 2`, a polynomial which vanishes at the zeros of the
equations of the surface group with a handle that does not commute vanishes at all zeros. -/
theorem eval_eq_zero_of_forall_not_commute (g : ℕ) (hg : 2 ≤ g)
    (p : MvPolynomial ((Fin g ⊕ Fin g) × Fin 2 × Fin 2) ℂ)
    (hp : ∀ x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ,
      (∀ i, MvPolynomial.eval x (surfaceEquations ℂ g i) = 0) →
      (∃ i : Fin g, pointMatrix x (Sum.inl i) * pointMatrix x (Sum.inr i) ≠
        pointMatrix x (Sum.inr i) * pointMatrix x (Sum.inl i)) →
      MvPolynomial.eval x p = 0)
    (x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ)
    (hx : ∀ i, MvPolynomial.eval x (surfaceEquations ℂ g i) = 0) :
    MvPolynomial.eval x p = 0 := by
  obtain ⟨hs, hreg, hlen, hvan⟩ := exists_isWeaklyRegular_forall_eval_eq_zero ℂ g
  have hrad : (Ideal.span (Set.range (surfaceEquations ℂ g))).IsRadical := by
    rw [← span_presentedRelations_surfaceRelator, Ideal.isRadical_iff_quotient_reduced]
    exact isReduced_quotient_presentedRelations_surfaceRelator g hg
  have hmem : p ∈ Ideal.span (Set.range (surfaceEquations ℂ g)) := by
    refine MvPolynomial.mem_span_range_of_forall_eval_eq_zero (surfaceEquations ℂ g) hrad hreg ?_
      fun y hy ⟨h, hh, hne⟩ => hp y hy ?_
    · rw [hlen, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    · by_contra hcomm
      push Not at hcomm
      exact hne (hvan y (det_pointMatrix_of_eval_surfaceEquations hy) hcomm h hh)
  have hker : Ideal.span (Set.range (surfaceEquations ℂ g)) ≤ RingHom.ker (MvPolynomial.eval x) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => hx i)
  exact hker hmem

end CharacterVariety
