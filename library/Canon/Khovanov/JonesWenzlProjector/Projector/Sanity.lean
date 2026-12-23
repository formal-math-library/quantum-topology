/-
Tests for the categorified projector on a number of strands.
-/
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector.Sanity
import Canon.Khovanov.JonesWenzlProjector.Decategorification
import Canon.Lemmas.BarNatan.JonesWenzl.ProjectorClass
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandProjector

/-!
# Tests for the categorified projector

It is a projector, it is the only one up to homotopy equivalence, also among complexes with
turnbacks beside the identity in degree `0` and shifts of any sign, it is idempotent, it is one
strand for `n = 1`, and from two strands on it is not in degree `0` alone.  For falling
differentials over the rationals the projector on two strands is the source's, one turnback in each
degree with its `q`-shift, and the class of the projector is the Jones–Wenzl idempotent.
-/

namespace BarNatan

open CategoryTheory

namespace CategorifiedProjectorSanity

variable (R : Type) [CommRing R] {c : ComplexShape ℤ} (hc : StepsByOne c)

/-- The axioms hold. -/
theorem is_projector (n : ℕ) :
    IsCategorifiedProjector hc (categorifiedProjector R hc n) :=
  isCategorifiedProjector_categorifiedProjector R hc n

/-- Every projector is homotopy equivalent to it, so no choice is felt. -/
theorem unique {n : ℕ} {P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hP : IsCategorifiedProjector hc P) :
    Nonempty (HomotopyEquiv P (categorifiedProjector R hc n)) :=
  hP.nonempty_homotopyEquiv (is_projector R hc n)

/-- So is every complex that turnbacks make contractible and whose one summand that does not turn
back is the unshifted identity, in degree `0`. -/
theorem unique_of_isContractibleUnderTurnbacks {n : ℕ}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p))
    (hid : ∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((C.X x.1).X x.2) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2))
    (hC : IsContractibleUnderTurnbacks hc C ⟨0, hpos⟩) :
    Nonempty (HomotopyEquiv C (categorifiedProjector R hc n)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := UniversalProjectorSanity.exists_strict hpos hid hC
  obtain ⟨f⟩ := unique R hc hP
  exact ⟨e.trans f⟩

/-- It is idempotent. -/
theorem idempotent (n : ℕ) :
    Nonempty (HomotopyEquiv
      (stackComplex hc (categorifiedProjector R hc n) (categorifiedProjector R hc n)
        (boundedAbove_categorifiedProjector R hc n) (boundedAbove_categorifiedProjector R hc n))
      (categorifiedProjector R hc n)) :=
  (is_projector R hc n).idempotent

/-- For `n ≤ 1` it is the plain strands. -/
theorem le_one {n : ℕ} (hn : n ≤ 1) :
    Nonempty (HomotopyEquiv
      (diagramComplex ℤ c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)))
      (categorifiedProjector ℤ hc n)) :=
  unique ℤ hc (UniversalProjectorSanity.isCategorifiedProjector_id hc hn)

/-- From two strands on it has summands outside degree `0`. -/
theorem exists_ne_zero [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Σ p, ((categorifiedProjector R hc n).X p).ι, x.1 ≠ 0 :=
  UniversalProjectorSanity.exists_ne_zero (is_projector R hc n) hn

/-- **It categorifies `pₙ`**: over the rationals and for falling differentials it is homotopy
equivalent to a complex of finite type, and every such complex has the Jones–Wenzl idempotent as
its class. -/
theorem eulerClass_eq_jonesWenzl (n : ℕ) :
    (∃ (Q : ChainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ) (_ : IsFiniteType Q),
      Nonempty (HomotopyEquiv Q (categorifiedProjector ℚ (Or.inr rfl) n))) ∧
      ∀ (Q : ChainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ) (hfin : IsFiniteType Q),
        HomotopyEquiv Q (categorifiedProjector ℚ (Or.inr rfl) n) →
          eulerClass Q hfin = laurentExpand
            (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) :=
  ⟨have ⟨Q, hQ, h, _⟩ := exists_finiteType_categorifiedProjector n; ⟨Q, hQ, h⟩,
    fun Q hfin e => eulerClass_of_homotopyEquiv_categorifiedProjector Q hfin e⟩

/-- **The shifts on two strands**: in such a complex the turnback counts `(-1) ^ (k + 1)` at
`q ^ (2 k + 1)` and nothing at even powers, and the identity once at `q ^ 0`. -/
theorem eulerCoeff_two (Q : ChainComplex (Mat_ (ShiftedDotted ℚ (2 + 2))) ℤ)
    (hfin : IsFiniteType Q)
    (e : HomotopyEquiv Q (categorifiedProjector ℚ (c := ComplexShape.down ℤ) (Or.inr rfl) 2))
    (k : ℕ) :
    eulerCoeff Q (TemperleyLiebB.Diagram.cupCap 0 Nat.one_lt_two) (2 * k + 1) = (-1) ^ (k + 1) ∧
      eulerCoeff Q (TemperleyLiebB.Diagram.cupCap 0 Nat.one_lt_two) (2 * k) = 0 ∧
      eulerCoeff Q (TemperleyLiebB.Diagram.id 2) 0 = 1 :=
  eulerCoeff_categorifiedProjector_two Q hfin e k

/-- **The source's `P₂`**: over every ring it is the complex of the saddle followed alternately by
the difference and the sum of the dots on the two arcs, `1 → e{1} → e{3} → e{5} → ⋯`, with one
summand in each degree: the strands in degree `0` and in degree `-(k + 1)` the turnback shifted
by `2 k + 1`. -/
theorem two_strands :
    Nonempty (HomotopyEquiv (twoStrandProjector R)
        (categorifiedProjector R (c := ComplexShape.down ℤ) (Or.inr rfl) 2)) ∧
      (∃ z : ((twoStrandProjector R).X 0).ι, (((twoStrandProjector R).X 0).X z).shift = 0 ∧
        IsIdentityTangle (((twoStrandProjector R).X 0).X z)) ∧
      (∀ p, Subsingleton ((twoStrandProjector R).X p).ι) ∧
      ∀ k : ℕ, ∃ z : ((twoStrandProjector R).X (-(k + 1))).ι,
        ((twoStrandProjector R).X (-(k + 1))).X z =
          ShiftedDotted.of R TwoStrand.turn (2 * k + 1) := by
  refine ⟨nonempty_homotopyEquiv_categorifiedProjector_two R, ?_,
    fun p => inferInstanceAs (Subsingleton (Mat_.SequenceIndex p)), fun k => ?_⟩
  · obtain ⟨z, hs, hz, -⟩ := exists_identity_twoStrandProjector R
    exact ⟨z, hs, hz⟩
  · refine ⟨⟨k + 1, by push_cast; ring⟩, ?_⟩
    exact summand_twoStrandProjector R k _ _ rfl

end CategorifiedProjectorSanity

end BarNatan
