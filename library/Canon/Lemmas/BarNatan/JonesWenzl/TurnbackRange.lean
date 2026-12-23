/-
Universal projectors against Cooper and Krushkal's definition.
-/
import Canon.Khovanov.JonesWenzlProjector.TurnbackRange
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands

/-!
# Universal projectors are categorified Jones–Wenzl projectors

With turnbacks in negative degrees only, and no negative shifts, a universal projector is the same
as a categorified projector of Cooper and Krushkal.  With turnbacks in any other range it is
homotopy equivalent to one.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R] {n : ℕ} {C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ}

/-- **Universal projectors are Cooper and Krushkal's categorified projectors** when their turnbacks
are to lie in negative degrees and to have no negative shifts. -/
theorem isUniversalProjector_iff_isCategorifiedProjector [Nontrivial R] :
    IsUniversalProjector {x | x.1 < 0 ∧ 0 ≤ x.2} C ↔ IsCategorifiedProjector (Or.inr rfl) C := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨p, x⟩, hp, hs, hx, hy⟩ := h.exists_identity
    obtain rfl : p = 0 := hp
    have hsub (i : (C.X 0).ι) : i = x := by
      by_contra hi
      exact lt_irrefl (0 : ℤ) (hy ⟨0, i⟩ fun e => hi (eq_of_heq (Sigma.mk.inj e).2)).2.1
    refine ⟨h.isZero_of_pos, ⟨fun i j => (hsub i).trans (hsub j).symm⟩,
      ⟨⟨0, x⟩, rfl, hs, hx, fun y hne => (hy y hne).1⟩, fun _ y => ?_,
      fun hr => absurd hr (by simp), h.isContractibleUnderTurnbacks.1,
      h.isContractibleUnderTurnbacks.2⟩
    obtain rfl | hne := eq_or_ne y ⟨0, x⟩
    exacts [hs.ge, (hy y hne).2.2]
  · obtain ⟨⟨p, x⟩, hp, hs, hx, hy⟩ := h.exists_identity
    obtain rfl : p = 0 := hp
    refine ⟨h.isZero_of_pos, ⟨⟨0, x⟩, rfl, hs, hx, fun y hne => ⟨hy y hne, ?_,
      h.shift_nonneg (by simp) y⟩⟩, h.isContractibleUnderTurnbacks⟩
    obtain ⟨q, j⟩ := y
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · exact hq
    · exact absurd (congrArg (Sigma.mk (0 : ℤ)) (h.subsingleton_zero.elim j x)) hne
    · exact ((isEmpty_of_isZero (h.isZero_of_pos q hq)).false j).elim

/-- **Every universal projector is homotopy equivalent to a categorified projector**, whatever the
range of its turnbacks. -/
theorem IsUniversalProjector.exists_isCategorifiedProjector {T : Set (ℤ × ℤ)}
    (h : IsUniversalProjector T C) :
    ∃ P, IsCategorifiedProjector (Or.inr rfl) P ∧ Nonempty (HomotopyEquiv C P) := by
  obtain ⟨x, hp, hs, hx, hy⟩ := h.exists_identity
  obtain ⟨P, hP, -⟩ := exists_isCategorifiedProjector_chain R n
  exact ⟨P, hP, h.isContractibleUnderTurnbacks.nonempty_homotopyEquiv h.isZero_of_pos
    hP.isZero_of_pos hP.isContractibleUnderTurnbacks
    ⟨x, hp, hs, hx, fun y hne => (hy y hne).1⟩ hP.exists_identity⟩

end BarNatan
