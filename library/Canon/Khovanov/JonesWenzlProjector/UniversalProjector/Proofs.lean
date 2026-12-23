/-
Proof: universal projectors are unique up to homotopy.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector.Statements
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands

/-!
# Uniqueness of universal projectors: proof

Two universal projectors are homotopy equivalent to their product, so to each other; a projector of
the asked form is the bar complex of the turnbacks.

## Main results

* `BarNatan.universalProjector_unique_proved`
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R] {n : ℕ} {C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ}

/-- A universal projector contains the unshifted identity once, in degree `0`, and otherwise
turnbacks. -/
private theorem IsUniversalProjector.exists_identity_turnbacks {T : Set (ℤ × ℤ)}
    (h : IsUniversalProjector T C) :
    ∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((C.X x.1).X x.2) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2) := by
  obtain ⟨x, hp, hs, hx, hy⟩ := h.exists_identity
  exact ⟨x, hp, hs, hx, fun y hne => (hy y hne).1⟩

/-- Over a nonzero ring a categorified projector whose summands outside degree `0` have positive
shifts is a universal projector with turnbacks in negative degrees and of positive shifts. -/
private theorem IsCategorifiedProjector.isUniversalProjector [Nontrivial R]
    (h : IsCategorifiedProjector (Or.inr rfl) C)
    (hshift : ∀ x : Σ p, (C.X p).ι, x.1 ≠ 0 → 0 < ((C.X x.1).X x.2).shift) :
    IsUniversalProjector {x | x.1 < 0 ∧ 0 < x.2} C := by
  obtain ⟨⟨p, x⟩, hp, hs, hx, hy⟩ := h.exists_identity
  obtain rfl : p = 0 := hp
  have hsub := h.subsingleton_zero
  refine ⟨h.isZero_of_pos, ⟨⟨0, x⟩, rfl, hs, hx, fun y hne => ?_⟩, h.isContractibleUnderTurnbacks⟩
  have h0 : y.1 ≠ 0 := by
    obtain ⟨q, y⟩ := y
    rintro (rfl : q = 0)
    exact hne (congrArg (Sigma.mk 0) (Subsingleton.elim y x))
  exact ⟨hy y hne, lt_of_le_of_ne (not_lt.1 fun hpos =>
    not_isZero_of_summand y.2 (h.isZero_of_pos y.1 hpos)) h0, hshift y h0⟩

/-- **Uniqueness of the categorified Jones–Wenzl projector** (Cooper–Krushkal).

Route: The composition of two projectors (Cooper–Krushkal's proposition on compositions, with its
collapse of a bicomplex with contractible columns) is
`BarNatan.nonempty_homotopyEquiv_stack_of_cup` and `BarNatan.nonempty_homotopyEquiv_stack_of_cap`,
by `BarNatan.nonempty_homotopyEquiv_stackComplex_bot`,
`BarNatan.nonempty_homotopyEquiv_stackComplex_top` and
`BarNatan.nonempty_homotopyEquiv_topColumn`; that a turnback diagram is a cup or cap stacked on a
diagram is `BarNatan.exists_iso_stack_cupDiagram` and `BarNatan.exists_iso_stack_capDiagram`;
uniqueness is `BarNatan.IsContractibleUnderTurnbacks.nonempty_homotopyEquiv`. Departures: the
composition is used for a complex killed by caps and one killed by cups, so uniqueness does not
need that projectors are idempotent, which is `BarNatan.IsCategorifiedProjector.idempotent`; the
existence of a projector of the form `1 → ⋯` is not taken from the inductive construction of Cooper
and Krushkal but from the bar complex of the saddles into the turnbacks,
`BarNatan.exists_isCategorifiedProjector_chain`, whose contraction under a cap is the retraction
of a saddle that splits off a circle, `BarNatan.exists_cap_turnUp`, and which is killed by cups
because it is homotopy equivalent to its mirror image,
`BarNatan.isCategorifiedProjector_of_cap_cup`. -/
theorem universalProjector_unique_proved (n : ℕ) (_hn : 1 ≤ n) :
    (∀ C C' : ChainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ,
      IsUniversalProjector Set.univ C → IsUniversalProjector Set.univ C' →
        Nonempty (HomotopyEquiv C C')) ∧
    (∀ C : ChainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ, IsUniversalProjector Set.univ C →
      Nonempty (HomotopyEquiv C (categorifiedProjector ℤ (Or.inr rfl) n))) ∧
    ∃ (P : ChainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ) (hP : boundedAbove P),
      IsUniversalProjector {x | x.1 < 0 ∧ 0 < x.2} P ∧
      Nonempty (HomotopyEquiv (stackComplex (Or.inr rfl) P P hP hP) P) ∧
      Nonempty (HomotopyEquiv (categorifiedProjector ℤ (Or.inr rfl) n) P) := by
  have hQ := isCategorifiedProjector_categorifiedProjector ℤ
    (c := ComplexShape.down ℤ) (Or.inr rfl) n
  obtain ⟨P, hP, -, hshift⟩ := exists_isCategorifiedProjector_chain ℤ n
  exact ⟨fun _ _ h h' => h.isContractibleUnderTurnbacks.nonempty_homotopyEquiv h.isZero_of_pos
      h'.isZero_of_pos h'.isContractibleUnderTurnbacks h.exists_identity_turnbacks
      h'.exists_identity_turnbacks,
    fun _ h => h.isContractibleUnderTurnbacks.nonempty_homotopyEquiv h.isZero_of_pos
      hQ.isZero_of_pos hQ.isContractibleUnderTurnbacks h.exists_identity_turnbacks
      hQ.exists_identity,
    P, hP.boundedAbove, hP.isUniversalProjector hshift, hP.idempotent, hQ.nonempty_homotopyEquiv hP⟩

end BarNatan
