/-
Proof: existence of a categorified Jones–Wenzl projector with the class of the Jones–Wenzl
projector.
-/
import Canon.Khovanov.JonesWenzlProjector.Decategorification.Statements
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.BarNatan.JonesWenzl.ProjectorModel

/-!
# Existence of a categorified Jones–Wenzl projector: proof

The model of the infinite twist is of finite type and becomes contractible under caps; comparison
with the bar complex makes it a projector, and its class is then the Jones–Wenzl idempotent.
-/

open CategoryTheory

namespace BarNatan

/-- **Existence of a categorified Jones–Wenzl projector** (Rozansky).

Route: The limit of the complexes of the torus braids (Theorem th:lmt) is taken as in Proposition
pr:chlm, that a Cauchy sequence has a limit: the complexes of the words of the infinite twist grow
one crossing at a time, each new part, a turnback on the complex of a word, is replaced by a small
model (`BarNatan.CrossingFamily.hasModel_newPart`) and the stabilising sequence has a limit
(`BarNatan.exists_modelLimit_of_sub`, `BarNatan.exists_twistModel_down`). That the new parts are
homologically small, Theorem th:2.1, is the passage of a cap through a full twist,
`BarNatan.TwistSlide.slide_fullTwist_pow` and
`BarNatan.CrossingFamily.CapMoves.hasModel_cap_fullTwist`, and the estimate for the words after it,
the source's special presentation of the complex of a braid (Theorem th:prop), is
`BarNatan.CrossingFamily.HasDepth.append`. Proposition pr:ismc with Theorem th:zl, that a
homologically infinitely small complex is contractible, which gives the contractibility under caps,
is `ChainComplex.isContractibleOn_univ_of_windows`. The class is
`BarNatan.exists_jonesWenzl_eulerClass_eq`, by invariance of the class under homotopy equivalence
and the uniqueness of the Jones–Wenzl idempotent. Departures: the uniqueness of the limit (Theorem
th:lmt2) is not needed; the crossings are added one at a time where the source adds one twist at a
time, and the contractibility under cups and the idempotence are not proved by sliding on the other
side, nor from Theorem th:cnpr and Corollary cr:odct, but by comparing the limit with the bar
complex of the turnbacks (`BarNatan.exists_isCategorifiedProjector_chain`,
`BarNatan.IsTwistModel.isContractibleUnderTurnbacks`). -/
theorem exists_categorified_jonesWenzl_proved (n : ℕ) (_hn : 1 ≤ n) :
    ∃ (P : ChainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ) (hP : boundedAbove P)
      (hfin : IsFiniteType P),
      Nonempty (HomotopyEquiv (stackComplex (Or.inr rfl) P P hP hP) P) ∧
      IsContractibleUnderTurnbacks (Or.inr rfl) P hP ∧
      (∀ (i : ℕ) (h : i + 1 < n),
        IsContractibleComplex
            (stackComplex (Or.inr rfl) (turnbackComplex ℚ _ i h) P
              (boundedAbove_turnbackComplex _ i h) hP) ∧
          IsContractibleComplex
            (stackComplex (Or.inr rfl) P (turnbackComplex ℚ _ i h) hP
              (boundedAbove_turnbackComplex _ i h))) ∧
      ∃ p : TemperleyLiebB.TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n,
        TemperleyLiebB.IsJonesWenzlIdempotent p ∧
        (∀ p' : TemperleyLiebB.TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n,
          TemperleyLiebB.IsJonesWenzlIdempotent p' → p' = p) ∧
        eulerClass P hfin = laurentExpand p := by
  obtain ⟨B, hB, -, -⟩ := exists_isCategorifiedProjector_chain ℚ n
  exact exists_categorified_jonesWenzl_of_projector hB

end BarNatan
