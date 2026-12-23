/-
The finite-type model of the infinite twist as a categorified projector.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingCapMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.EulerClass
import Canon.Lemmas.BarNatan.JonesWenzl.TwistModel
import Canon.Lemmas.BarNatan.JonesWenzl.TwistSummands
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness

/-!
# A projector of finite type

A model of the infinite twist is contractible under caps; being comparable with any categorified
projector it is contractible under cups as well, so it is contractible under turnbacks.

## Main results

* `BarNatan.IsTwistModel.isContractibleUnderTurnbacks`: a model is contractible under turnbacks,
  given one categorified projector.
* `BarNatan.exists_twistModel_down`: a model for differentials lowering the degree.
* `BarNatan.exists_categorified_jonesWenzl_of_projector`: a projector of finite type with the
  class of the Jones–Wenzl idempotent, given one projector.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {n : ℕ} {sh : ComplexShape ℤ} {hc : StepsByOne sh}

/-- Contractibility is invariant under homotopy equivalence. -/
theorem IsContractibleComplex.of_homotopyEquiv {V : Type*} [Category V] [Preadditive V]
    {K L : HomologicalComplex V sh} (h : IsContractibleComplex K) (e : HomotopyEquiv K L) :
    IsContractibleComplex L := by
  obtain ⟨H⟩ := h
  exact ((HomologicalComplex.IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
    e).nonempty_homotopy

namespace IsTwistModel

variable {σ : ℤ} {P B : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh}

/-- The identity summand of a model. -/
theorem exists_identity_turnback (hP : IsTwistModel hc σ P) :
    ∃ z : (P.X 0).ι, ((P.X 0).X z).shift = 0 ∧ IsIdentityTangle ((P.X 0).X z) ∧
      ∀ y : Σ p, (P.X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback ((P.X y.1).X y.2).smoothing.toDiagram := by
  obtain ⟨z, hs, hz, h⟩ := hP.exists_identity
  exact ⟨z, hs, hz, fun y hy => (h y hy).2⟩

/-- A model is homotopy equivalent to every categorified projector. -/
theorem nonempty_homotopyEquiv (hP : IsTwistModel hc σ P) (hB : IsCategorifiedProjector hc B) :
    Nonempty (HomotopyEquiv P B) :=
  nonempty_homotopyEquiv_of_cap_cup hc hP.isZero_of_pos hB.isZero_of_pos
    hP.exists_identity_turnback hB.exists_identity_zero hP.cap_contractible hB.cup_contractible

/-- **A model is contractible under turnbacks**, given a categorified projector. -/
theorem isContractibleUnderTurnbacks (hP : IsTwistModel hc σ P)
    (hB : IsCategorifiedProjector hc B) :
    IsContractibleUnderTurnbacks hc P ⟨0, hP.isZero_of_pos⟩ :=
  ⟨hP.cap_contractible, fun i h => by
    obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc hB.boundedAbove
      (boundedAbove_diagramComplex R sh _) ⟨0, hP.isZero_of_pos⟩
      (boundedAbove_diagramComplex R sh (Smoothing.ofDiagram (cupDiagram n i h)))
      ((hP.nonempty_homotopyEquiv hB).map HomotopyEquiv.symm) ⟨HomotopyEquiv.refl _⟩
    exact (hB.cup_contractible i h).of_homotopyEquiv E⟩

end IsTwistModel

variable (R) in
/-- On fewer than two strands the identity is a model. -/
theorem isTwistModel_oneSummand (hc : StepsByOne sh) (σ : ℤ) (hn : n < 2) :
    IsTwistModel hc σ (oneSummand sh 0
      (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id n)) 0)) where
  isZero_of_pos p hp := isZero_oneSummand _ hp.ne'
  exists_identity := ⟨⟨rfl⟩, ShiftedDotted.shift_of _ _,
    ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩,
    fun ⟨p, ⟨hp⟩⟩ hy => absurd (by subst hp; rfl) hy⟩
  finite N := ((finite_support_oneSummand (c := sh) 0 _).biUnion
    fun i _ => Set.finite_range (Sigma.mk i)).subset fun ⟨p, x⟩ _ =>
      Set.mem_biUnion (show Nonempty _ from ⟨x⟩) ⟨x, rfl⟩
  cap_contractible i h := absurd h (by omega)

variable (R) in
/-- The crossing of the family with differentials lowering the degree has the identity as its
quotient. -/
theorem exists_downCrossingSplitting (i : Fin (n - 1)) :
    ∃ U : ShiftedDotted R (n + n), Light 1 (-1) U ∧ HasTurnback U.smoothing.toDiagram ∧
      Nonempty (TwistedSum.Splitting (oneSummand (ComplexShape.down ℤ) (-1) U)
        (oneSummand (ComplexShape.down ℤ) 0
          (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id n)) 0))
        ((downFamily R n).cx i)) := by
  have h : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  refine ⟨crossingObj R i h false true (0 + 1),
    light_crossingObj i h false true (0 + 1) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [toDiagram_crossingObj]
    exact hasTurnback_cupCap i h
  obtain ⟨s⟩ := nonempty_doubleSplitting (crossingEdge R i h false 0)
    (show (ComplexShape.down ℤ).Rel 0 (-1) by simp) (by norm_num)
  refine ⟨s.congr (Iso.refl _) (oneSummandMapIso 0 (ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_))
    (Iso.refl _)⟩
  · rw [toDiagram_crossingObj, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
    rfl
  · rw [loopCount_crossingObj, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram]
  · rw [shift_crossingObj, ShiftedDotted.shift_of]

variable (R) in
/-- **A model for differentials lowering the degree.** -/
theorem exists_twistModel_down (n : ℕ) :
    ∃ P : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ, IsTwistModel (Or.inr rfl) 1 P := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact ⟨_, isTwistModel_oneSummand R _ 1 hn⟩
  · exact (downFamily R n).exists_twistModel_of_sub downFamily_capMoves (by norm_num) hn
      (exists_downCrossingSplitting R)

/-- **A projector of finite type with the class of the Jones–Wenzl idempotent**, given one
categorified projector. -/
theorem exists_categorified_jonesWenzl_of_projector
    {B : ChainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ}
    (hB : IsCategorifiedProjector (Or.inr rfl) B) :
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
  obtain ⟨P, hP⟩ := exists_twistModel_down ℚ n
  have hC := hP.isContractibleUnderTurnbacks hB
  obtain ⟨z, hs, hz, hy⟩ := hP.exists_identity_turnback
  have hfin : IsFiniteType P := ⟨⟨0, hP.isZero_of_pos⟩, fun N => (hP.finite N).subset fun y hy => by
    simp only [Set.mem_ofPred_eq, one_mul] at hy ⊢
    exact hy⟩
  exact ⟨P, ⟨0, hP.isZero_of_pos⟩, hfin,
    nonempty_homotopyEquiv_stack_of_cup _ ⟨0, hP.isZero_of_pos⟩ hC.2 ⟨0, hP.isZero_of_pos⟩
      hP.isZero_of_pos ⟨z, hs, hz, hy⟩,
    hC, fun i h => hC.turnback_contractible i h,
    exists_jonesWenzl_eulerClass_eq _ hfin ⟨0, hP.isZero_of_pos⟩ ⟨⟨0, z⟩, rfl, hs, hz, hy⟩
      fun i h => (hC.turnback_contractible i h).1⟩

end BarNatan

end
