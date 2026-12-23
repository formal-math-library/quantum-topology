/-
Proof: the complexes of the powers of the full twist converge to a categorified Jones–Wenzl
projector.
-/
import Canon.Khovanov.JonesWenzlProjector.TwistComplex.Statements
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.FurtherTheorems.TwistLimit.Limit

/-!
# The infinite twist is the categorified Jones–Wenzl projector: proof

The complex of each power of the full twist is included in that of the next one by the identity
tangle of the further twist, with a homologically small quotient.  The bar complex of the turnbacks
is a projector `P`, and the unit of `P` includes the complex of each power in its product with `P`,
which is `P` up to homotopy, again with a homologically small quotient, so `P` is the limit.
-/

open CategoryTheory FurtherTheorems.SequenceLimit FurtherTheorems.TwistLimit

namespace BarNatan

/-- **Rozansky's torus-braid limit is the categorified Jones–Wenzl projector.**

Route: The special presentation of the braids, one identity in bidegree `(0, 0)` and turnbacks
below, is `BarNatan.exists_identity_braidWordComplex`. The connecting maps with the source's bound
on the orders of their cones are `FurtherTheorems.TwistLimit.exists_hom_twistKom`: as in the source,
the cone is made of turnbacks on full twists, and these are homologically small by the passage of a
cap through a full twist (`BarNatan.TwistSlide.slide_fullTwist_pow`), with the shift of the
source's framing change formula (`BarNatan.CrossingFamily.CapMoves.hasModel_cap_fullTwist`,
`BarNatan.isContractibleOn_stackTop_fullTwist`). Uniqueness of the limit, the source's theorem on
limits of chain sequences, is `FurtherTheorems.SequenceLimit.IsSequenceLimit.nonempty_homotopyEquiv`.
Departures: the limit is not built from the Cauchy property of the sequence, but is the bar complex
of the turnbacks, a categorified projector
(`BarNatan.exists_isCategorifiedProjector_cochain`); the complex `C` of a power of the twist maps to
it by the inclusion of `C` in `P ⊗ C` by the identity of `P`, followed by `P ⊗ C ≃ P`, and these
maps agree with the connecting ones up to homotopy
(`FurtherTheorems.TwistLimit.isSequenceLimit_projector`). Idempotence is
`BarNatan.IsCategorifiedProjector.idempotent`, and contractibility under turnbacks is that under
caps and cups (`BarNatan.IsCategorifiedProjector.turnback_contractible`). So three results of the
source are not used: that the limit is a cone over the rest of the sequence, the bounds on the
quantum degrees of the cones, and that a limit is zero if the orders of its terms grow. -/
theorem twistComplex_tendsto_projector_proved (n : ℕ) (_hn : 1 ≤ n) :
    (∀ k : ℕ, ∃! x : Σ p, ((twistComplex ℤ n k).X p).ι,
      IsIdentityTangle (((twistComplex ℤ n k).X x.1).X x.2)) ∧
    (∀ (k : ℕ) (x : Σ p, ((twistComplex ℤ n k).X p).ι),
      IsIdentityTangle (((twistComplex ℤ n k).X x.1).X x.2) →
        x.1 = 0 ∧ (((twistComplex ℤ n k).X x.1).X x.2).shift = 0) ∧
    (∀ (k : ℕ) (p : ℤ), 0 < p → Limits.IsZero ((twistComplex ℤ n k).X p)) ∧
    ∃ (f : ∀ k : ℕ, twistComplex ℤ n k ⟶ twistComplex ℤ n (k + 1 : ℕ))
      (P : CochainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ) (hP : boundedAbove P),
      (∀ k, IsIso ((f k).f 0) ∧ ((2 * k * (n - 1) + 1 : ℤ) : WithBot (WithTop ℤ)) ≤
        homologicalOrder (CochainComplex.mappingCone (f k))) ∧
      IsSequenceLimit (fun k : ℕ => twistComplex ℤ n k) f P ∧
      (∀ L, IsSequenceLimit (fun k : ℕ => twistComplex ℤ n k) f L →
        Nonempty (HomotopyEquiv L P)) ∧
      IsCategorifiedProjector (Or.inl rfl) P ∧ Subsingleton (P.X 0).ι ∧
      Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) P P hP hP) P) ∧
      ∀ (i : ℕ) (h : i + 1 < n),
        IsContractibleComplex
            (stackComplex (Or.inl rfl) (turnbackComplex ℤ _ i h) P
              (boundedAbove_turnbackComplex _ i h) hP) ∧
          IsContractibleComplex
            (stackComplex (Or.inl rfl) P (turnbackComplex ℤ _ i h) hP
              (boundedAbove_turnbackComplex _ i h)) := by
  obtain ⟨B, hB, -, -⟩ := exists_isCategorifiedProjector_cochain ℤ n
  choose f iso order using exists_hom_twistKom (R := ℤ) (n := n)
  have limit : IsSequenceLimit (fun k : ℕ => twistComplex ℤ n k) f B :=
    isSequenceLimit_projector (B := ⟨B, hB.boundedAbove⟩) hB f iso
  refine ⟨fun k => existsUnique_identity_braidWordComplex _, fun k x hx => ?_,
    fun k => isZero_braidWordComplex_X _, f, B, hB.boundedAbove, fun k => ⟨iso k, order k⟩, limit,
    fun L hL => hL.nonempty_homotopyEquiv limit, hB, hB.subsingleton_zero, hB.idempotent,
    hB.turnback_contractible⟩
  obtain ⟨y, hy, shift, -, rest⟩ := exists_identity_braidWordComplex (R := ℤ) (fullTwistWord n k)
  obtain rfl : x = y := by_contra fun hne => (rest x hne).2.ne_id hx.1
  exact ⟨hy, shift⟩

end BarNatan
