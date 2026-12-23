/-
Tests for universal projectors with turnbacks in a given range.
-/
import Canon.Khovanov.JonesWenzlProjector.Projector.Sanity
import Canon.Khovanov.JonesWenzlProjector.TurnbackRange

/-!
# Tests for universal projectors with turnbacks in a given range

With negative degrees and shifts that are not negative, the turnbacks of the source, the notion is
that of a categorified projector.  The complex `1 → e{1} → e{3} → ⋯` on two strands, whose turnback
in degree `k` has the shift `-2k - 1`, is a universal projector with exactly these turnbacks.  A
cancelling pair of turnbacks of negative shift beside the identity gives one that is no categorified
projector, though it is homotopy equivalent to one.  Shifted identities, two identities, a turnback,
the zero complex, and from two strands on the identity alone are none in any range.
-/

namespace BarNatan

open CategoryTheory

namespace TurnbackRangeSanity

variable {R : Type} [CommRing R] {n : ℕ}

/-! ### The range of the source -/

/-- With turnbacks in negative degrees only, and no negative shifts, a universal projector is the
same as a categorified projector with falling differentials. -/
theorem iff_isCategorifiedProjector [Nontrivial R]
    {C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ} :
    IsUniversalProjector {x | x.1 < 0 ∧ 0 ≤ x.2} C ↔ IsCategorifiedProjector (Or.inr rfl) C := by
  constructor
  · intro h
    obtain ⟨⟨p, x⟩, hp, hs, hx, hy⟩ := h.exists_identity
    obtain rfl : p = 0 := hp
    have hsub : ∀ i : (C.X 0).ι, i = x := fun i => by
      by_contra hi
      exact lt_irrefl (0 : ℤ) (hy ⟨0, i⟩ fun e => hi (eq_of_heq (Sigma.mk.inj e).2)).2.1
    refine ⟨h.isZero_of_pos, ⟨fun i j => (hsub i).trans (hsub j).symm⟩,
      ⟨⟨0, x⟩, rfl, hs, hx, fun y hne => (hy y hne).1⟩, fun _ y => ?_,
      fun hr => absurd hr (by simp), h.isContractibleUnderTurnbacks.1,
      h.isContractibleUnderTurnbacks.2⟩
    by_cases hne : y = ⟨0, x⟩
    · subst hne
      exact hs.ge
    · exact (hy y hne).2.2
  · intro h
    obtain ⟨x, hp, hs, hx, hy⟩ := h.exists_identity
    refine ⟨h.isZero_of_pos, ⟨x, hp, hs, hx, fun y hne => ⟨hy y hne, ?_,
      h.shift_nonneg (by simp) y⟩⟩, h.isContractibleUnderTurnbacks⟩
    rcases UniversalProjectorSanity.eq_identity_or_turnback h y with ⟨-, -, hid⟩ | ⟨hneg, -⟩
    · exact absurd (hy y hne)
        (UniversalProjectorSanity.not_isTurnbackTangle_of_isIdentityTangle hid)
    · exact hneg

/-- A larger range allows more complexes. -/
theorem mono {T T' : Set (ℤ × ℤ)} (hT : T ⊆ T')
    {C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ} (h : IsUniversalProjector T C) :
    IsUniversalProjector T' C := by
  obtain ⟨x, hp, hs, hx, hy⟩ := h.exists_identity
  exact ⟨h.isZero_of_pos, ⟨x, hp, hs, hx, fun y hne => ⟨(hy y hne).1, hT (hy y hne).2⟩⟩,
    h.isContractibleUnderTurnbacks⟩

/-! ### Examples -/

/-- **The source's projector on two strands**, `1 → e{1} → e{3} → e{5} → ⋯`: its turnbacks are in
the degrees `k < 0`, with the shifts `-2k - 1`. -/
theorem two_strands :
    IsUniversalProjector {x | x.1 < 0 ∧ x.2 = -2 * x.1 - 1} (twoStrandProjector R) := by
  obtain ⟨z, hs, hz, hy⟩ := exists_identity_twoStrandProjector R
  refine ⟨fun _ => isZero_twoStrandProjector R, ⟨⟨0, z⟩, rfl, hs, hz, fun y hne => ⟨hy y hne, ?_⟩⟩,
    (isCategorifiedProjector_twoStrandProjector R).isContractibleUnderTurnbacks⟩
  obtain ⟨p, ⟨k, hk⟩⟩ := y
  cases k with
  | zero =>
    obtain rfl : p = 0 := by simpa using hk.symm
    exact absurd (congrArg (Sigma.mk (0 : ℤ)) (Subsingleton.elim (α := Mat_.SequenceIndex 0) _ z))
      hne
  | succ k =>
    have hp : p = -(k + 1) := by push_cast at hk; omega
    have hsum := summand_twoStrandProjector R k p ⟨k + 1, hk⟩ hp
    refine ⟨by dsimp only; omega, (congrArg ShiftedDotted.shift hsum).trans ?_⟩
    rw [ShiftedDotted.shift_of]
    dsimp only
    omega

/-- On at most one strand the identity tangle is a universal projector without turnbacks. -/
theorem of_le_one (hn : n ≤ 1) :
    IsUniversalProjector (R := ℤ) ∅
      (diagramComplex ℤ _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))) := by
  obtain ⟨x, hp, hX, hx⟩ := diagramComplex_summands (R := ℤ) (ComplexShape.down ℤ)
    (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
  have h := UniversalProjectorSanity.isCategorifiedProjector_id (c := ComplexShape.down ℤ)
    (Or.inr rfl) hn
  refine ⟨h.isZero_of_pos, ⟨x, hp, congrArg ShiftedDotted.shift hX, ?_,
    fun y hy => absurd (hx y) hy⟩, h.isContractibleUnderTurnbacks⟩
  rw [hX]
  exact UniversalProjectorSanity.isIdentityTangle_id 0

/-- On every number of strands there is a universal projector all of whose turnbacks lie in negative
degrees and have positive shifts. -/
theorem exists_pos [Nontrivial R] (n : ℕ) :
    ∃ C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ,
      IsUniversalProjector {x | x.1 < 0 ∧ 0 < x.2} C := by
  obtain ⟨C, hC, -, hshift⟩ := exists_isCategorifiedProjector_chain R n
  obtain ⟨hpos, ⟨x, hp, hs, hx, hy⟩, hk⟩ := iff_isCategorifiedProjector.2 hC
  exact ⟨C, hpos, ⟨x, hp, hs, hx, fun y hne =>
    ⟨(hy y hne).1, (hy y hne).2.1, hshift y (hy y hne).2.1.ne⟩⟩, hk⟩

/-- Turnbacks beside the identity: on two strands some universal projector has a second summand in
degree `0` and a summand of negative shift.  It is no categorified projector. -/
theorem exists_beside :
    ∃ C : ChainComplex (Mat_ (ShiftedDotted ℤ (2 + 2))) ℤ, IsUniversalProjector Set.univ C ∧
      ¬ IsCategorifiedProjector (Or.inr rfl) C ∧ ¬ Subsingleton (C.X 0).ι ∧
      ∃ x : Σ p, (C.X p).ι, ((C.X x.1).X x.2).shift < 0 := by
  obtain ⟨C, hpos, ⟨x, hp, hs, hx, hy⟩, hC, hrest⟩ :=
    UniversalProjectorSanity.exists_isContractibleUnderTurnbacks_not_isCategorifiedProjector
  exact ⟨C, ⟨hpos, ⟨x, hp, hs, hx, fun y hne => ⟨hy y hne, trivial⟩⟩, hC⟩, hrest⟩

/-! ### Properties -/

/-- The identity is the only summand of a universal projector without a turnback. -/
theorem existsUnique_identity {T : Set (ℤ × ℤ)}
    {C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ} (h : IsUniversalProjector T C) :
    ∃! x : Σ p, (C.X p).ι, IsIdentityTangle ((C.X x.1).X x.2) := by
  obtain ⟨x, -, -, hx, hy⟩ := h.exists_identity
  refine ⟨x, hx, fun y hyi => ?_⟩
  by_contra hne
  exact UniversalProjectorSanity.not_isTurnbackTangle_of_isIdentityTangle hyi (hy y hne).1

/-- A universal projector with any turnbacks is homotopy equivalent to one of the source's range. -/
theorem exists_strict [Nontrivial R] {T : Set (ℤ × ℤ)}
    {C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ} (h : IsUniversalProjector T C) :
    ∃ P : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ,
      IsUniversalProjector {x | x.1 < 0 ∧ 0 ≤ x.2} P ∧ Nonempty (HomotopyEquiv C P) := by
  obtain ⟨x, hp, hs, hx, hy⟩ := h.exists_identity
  obtain ⟨P, hP, e⟩ := UniversalProjectorSanity.exists_strict h.isZero_of_pos
    ⟨x, hp, hs, hx, fun y hne => (hy y hne).1⟩ h.isContractibleUnderTurnbacks
  exact ⟨P, iff_isCategorifiedProjector.2 hP, e⟩

/-- A universal projector stacked on itself is homotopy equivalent to itself. -/
theorem idempotent {T : Set (ℤ × ℤ)} {C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ}
    (h : IsUniversalProjector T C) :
    Nonempty (HomotopyEquiv (stackComplex (Or.inr rfl) C C h.boundedAbove h.boundedAbove) C) := by
  obtain ⟨x, hp, hs, hx, hy⟩ := h.exists_identity
  exact UniversalProjectorSanity.idempotent_of_isContractibleUnderTurnbacks h.isZero_of_pos
    ⟨x, hp, hs, hx, fun y hne => (hy y hne).1⟩ h.isContractibleUnderTurnbacks h.boundedAbove

/-! ### Complexes that are none -/

/-- On two or more strands the identity tangle alone is none: caps do not kill it. -/
theorem not_id (T : Set (ℤ × ℤ)) (hn : 2 ≤ n) :
    ¬ IsUniversalProjector (R := ℤ) T
      (diagramComplex ℤ _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))) := fun h =>
  UniversalProjectorSanity.not_isContractibleUnderTurnbacks_id _ hn h.isContractibleUnderTurnbacks

/-- A turnback alone is none. -/
theorem not_turnback (T : Set (ℤ × ℤ)) (i : ℕ) (h : i + 1 < n) :
    ¬ IsUniversalProjector (R := ℤ) T (turnbackComplex ℤ _ i h) := fun hP =>
  UniversalProjectorSanity.not_isContractibleUnderTurnbacks_turnback _ i h
    hP.isContractibleUnderTurnbacks

/-- The zero complex is none, though it is contractible under turnbacks. -/
theorem not_of_isZero [Nontrivial R] (T : Set (ℤ × ℤ))
    (C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ) (hC : ∀ p, Limits.IsZero (C.X p)) :
    ¬ IsUniversalProjector T C := fun h => by
  obtain ⟨x, -⟩ := h.exists_identity
  exact not_isZero_of_summand x.2 (hC x.1)

/-- An identity tangle in another degree or with another shift is none, in any range. -/
theorem not_shifted (T : Set (ℤ × ℤ)) (r s : ℤ) (h : r ≠ 0 ∨ s ≠ 0) :
    ¬ IsUniversalProjector (R := ℤ) T
      (oneSummand _ r
        (ShiftedDotted.of ℤ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) s)) := fun hP => by
  obtain ⟨⟨p, u⟩, hp, hs, -⟩ := hP.exists_identity
  rcases h with h | h
  · exact h (u.down.symm.trans hp)
  · exact h hs

end TurnbackRangeSanity

end BarNatan
