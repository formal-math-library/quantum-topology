/-
The summands of the complexes of braid words.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingFamilies
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.SlotSplitting
import Canon.Lemmas.BarNatan.JonesWenzl.SplittingTrans
import Canon.Lemmas.BarNatan.JonesWenzl.TwistModel

/-!
# The summands of the complex of a braid word

The complex of a word in the crossings of `BarNatan.crossingComplex` is zero in positive degrees
and, over a nonzero ring, has the unshifted identity tangle as its only summand in degree `0`;
all others turn back and are in negative degrees, finitely many.

## Main results

* `BarNatan.isZero_braidWordComplex_X`: nothing in positive degrees.
* `BarNatan.exists_identity_braidWordComplex`: the identity and the other summands.
* `BarNatan.existsUnique_identity_braidWordComplex`: the identity occurs once.
* `BarNatan.finite_support_braidWordComplex`: finitely many degrees.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open TwistedSum

variable {R : Type} [CommRing R] {n : ℕ}

/-- The object of a summand of a product of two complexes. -/
theorem stackComplex_summand {sh : ComplexShape ℤ} {a b c : ℕ} {hc : StepsByOne sh}
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} {hX : boundedAbove X}
    {hY : boundedAbove Y} {r : ℤ} (z : AboveIndex (stackFamily X Y) r) :
    ((stackComplex hc X Y hX hY).X r).X z =
      stackObj ((X.X (z.1 0).1).X (z.1 0).2) ((Y.X (z.1 1).1).X (z.1 1).2) :=
  congrArg (stackOp a b c R).obj (funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl)

/-- The generator turns back. -/
theorem hasTurnback_cupCap (i : ℕ) (h : i + 1 < n) : HasTurnback (Diagram.cupCap i h) :=
  Or.inl ⟨⟨i, by omega⟩, ⟨i + 1, h⟩, by
    simp [Diagram.cupCap, TemperleyLiebB.cupCapPartner]⟩

/-- **The complex of a braid word is zero in positive degrees.** -/
theorem isZero_braidWordComplex_X : ∀ (w : List (Fin (n - 1))) (r : ℤ), 0 < r →
    IsZero ((braidWordComplex R w).X r)
  | [], r, hr => HomologicalComplex.isZero_single_obj_X _ 0 _ r hr.ne'
  | i :: w, r, hr => by
    have : IsEmpty ((braidWordComplex R (i :: w)).X r).ι := by
      refine ⟨fun z => ?_⟩
      obtain ⟨z, hz⟩ := z
      have h₀ : ((z 0).1 : ℤ) ≤ 0 := not_lt.1 fun h => (z 0).1.2
        (HomologicalComplex.isZero_double_X _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) _
          (by omega) (by omega))
      have h₁ : ((z 1).1 : ℤ) ≤ 0 :=
        not_lt.1 fun h => (z 1).1.2 (isZero_braidWordComplex_X w _ h)
      rw [Fin.sum_univ_two] at hz
      omega
    exact isZero_mat_of_isEmpty _

variable (R) in
/-- The two summands of the complex of a crossing. -/
theorem exists_identity_crossingComplex [Nontrivial R] (i : ℕ) (h : i + 1 < n) :
    ∃ x : Σ p, ((crossingComplex R i h).X p).ι,
      x.1 = 0 ∧ (((crossingComplex R i h).X x.1).X x.2).shift = 0 ∧
        IsIdentityTangle (((crossingComplex R i h).X x.1).X x.2) ∧
        ∀ y, y ≠ x → y.1 < 0 ∧
          HasTurnback (((crossingComplex R i h).X y.1).X y.2).smoothing.toDiagram := by
  have key : ∀ {M : Mat_ (ShiftedDotted R (n + n))} {Z}, M = (Mat_.embedding _).obj Z →
      ∃ j : M.ι, M.X j = Z ∧ ∀ j', j' = j := by
    rintro M Z rfl
    exact ⟨PUnit.unit, rfl, fun _ => rfl⟩
  obtain ⟨j₀, hj₀, huniq₀⟩ := key ((if_neg (by decide)).trans (if_pos rfl) :
    (crossingComplex R i h).X 0 = (Mat_.embedding _).obj (crossingObj R i h true true (-1 + 1)))
  obtain ⟨j₁, hj₁, huniq₁⟩ := key (if_pos rfl :
    (crossingComplex R i h).X (-1) = (Mat_.embedding _).obj (crossingObj R i h true false (-1)))
  refine ⟨⟨0, j₀⟩, rfl, ?_, ⟨?_, ?_⟩, fun y hy => ?_⟩
  · exact (congrArg ShiftedDotted.shift hj₀).trans (shift_crossingObj i h true true _)
  · exact (congrArg (fun X => X.smoothing.toDiagram) hj₀).trans
      (toDiagram_crossingObj i h true true _)
  · exact (congrArg (fun X => X.smoothing.loopCount) hj₀).trans
      (loopCount_crossingObj i h true true _)
  · obtain ⟨p, y⟩ := y
    by_cases h₀ : p = 0
    · subst h₀
      exact absurd (congrArg (Sigma.mk (0 : ℤ)) (huniq₀ y)) hy
    by_cases h₁ : p = -1
    · subst h₁
      refine ⟨by norm_num, ?_⟩
      obtain rfl := huniq₁ y
      refine (congrArg (fun X : ShiftedDotted R (n + n) =>
        HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing)) hj₁).mpr ?_
      exact (toDiagram_crossingObj (R := R) i h true false (-1)).symm ▸ hasTurnback_cupCap i h
    · exact ((isEmpty_of_isZero
        (HomologicalComplex.isZero_double_X _ _ p h₁ h₀)).false y).elim

/-- **The summands of the complex of a braid word**: the unshifted identity in degree `0`, all
others turning back in negative degrees. -/
theorem exists_identity_braidWordComplex [Nontrivial R] : ∀ w : List (Fin (n - 1)),
    ∃ x : Σ p, ((braidWordComplex R w).X p).ι,
      x.1 = 0 ∧ (((braidWordComplex R w).X x.1).X x.2).shift = 0 ∧
        IsIdentityTangle (((braidWordComplex R w).X x.1).X x.2) ∧
        ∀ y, y ≠ x → y.1 < 0 ∧
          HasTurnback (((braidWordComplex R w).X y.1).X y.2).smoothing.toDiagram
  | [] => by
    obtain ⟨x, h0, hX, huniq⟩ := diagramComplex_summands (R := R) (ComplexShape.up ℤ)
      (Smoothing.ofDiagram (Diagram.id n))
    refine ⟨x, h0, ?_, ?_, fun y hy => absurd (huniq y) hy⟩
    · exact (congrArg ShiftedDotted.shift hX).trans (ShiftedDotted.shift_of _ _)
    · exact ⟨(congrArg (fun X => X.smoothing.toDiagram) hX).trans
        (Smoothing.toDiagram_ofDiagram _), (congrArg (fun X => X.smoothing.loopCount) hX).trans
          (Smoothing.loopCount_ofDiagram _)⟩
  | i :: w => by
    obtain ⟨⟨p, a⟩, hp, has, haI, haU⟩ := exists_identity_crossingComplex R (i : ℕ)
      (n := n) (by omega)
    obtain ⟨⟨q, b⟩, hq, hbs, hbI, hbU⟩ := exists_identity_braidWordComplex w
    obtain rfl : p = 0 := hp
    obtain rfl : q = 0 := hq
    let X := crossingComplex R (n := n) (i : ℕ) (by omega)
    let Y := braidWordComplex R w
    let z₀ : AboveIndex (stackFamily X Y) 0 :=
      ⟨pairSummand ⟨⟨0, not_isZero_of_summand a⟩, a⟩ ⟨⟨0, not_isZero_of_summand b⟩, b⟩,
        (Fin.sum_univ_two _).trans (add_zero 0)⟩
    have he : ∀ {r : ℤ} (z : AboveIndex (stackFamily X Y) r),
        ((braidWordComplex R (i :: w)).X r).X z =
          stackObj ((X.X (z.1 0).1).X (z.1 0).2) ((Y.X (z.1 1).1).X (z.1 1).2) :=
      fun z => stackComplex_summand (hc := Or.inl rfl)
        (hX := boundedAbove_crossingComplex R (i : ℕ) _)
        (hY := boundedAbove_braidWordComplex R w) z
    refine ⟨⟨0, z₀⟩, rfl, ?_, ⟨?_, ?_⟩, ?_⟩
    · exact (congrArg ShiftedDotted.shift (he z₀)).trans
        ((shift_stackObj ((X.X 0).X a) ((Y.X 0).X b)).trans (by rw [has, hbs, add_zero]))
    · exact (congrArg (fun U : ShiftedDotted R (n + n) =>
        Smoothing.toDiagram (m := n) (n := n) U.smoothing) (he z₀)).trans
        ((toDiagram_stackObj ((X.X 0).X a) ((Y.X 0).X b)).trans (by
          rw [haI.1, hbI.1, Diagram.comp_id]))
    · exact (congrArg (fun U : ShiftedDotted R (n + n) => U.smoothing.loopCount) (he z₀)).trans
        ((loopCount_stackObj ((X.X 0).X a) ((Y.X 0).X b)).trans (by
          rw [haI.1, haI.2, hbI.1, hbI.2, Diagram.loops_id_right]))
    · rintro ⟨r, z⟩ hne
      have hr : ((z.1 0).1 : ℤ) + (z.1 1).1 = r := (Fin.sum_univ_two _).symm.trans z.2
      have hX0 : ((z.1 0).1 : ℤ) ≤ 0 := not_lt.1 fun h => (z.1 0).1.2
        (HomologicalComplex.isZero_double_X _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) _
          (by omega) (by omega))
      have hY0 : ((z.1 1).1 : ℤ) ≤ 0 :=
        not_lt.1 fun h => (z.1 1).1.2 (isZero_braidWordComplex_X w _ h)
      have hT : ∀ {U : ShiftedDotted R (n + n)}, U = ((braidWordComplex R (i :: w)).X r).X z →
          HasTurnback (Smoothing.toDiagram (m := n) (n := n) U.smoothing) →
          HasTurnback (Smoothing.toDiagram (m := n) (n := n)
            (((braidWordComplex R (i :: w)).X r).X z).smoothing) := fun h h' => h ▸ h'
      by_cases hu : (⟨((z.1 0).1 : ℤ), (z.1 0).2⟩ : Σ p, (X.X p).ι) = ⟨0, a⟩
      · by_cases hl : (⟨((z.1 1).1 : ℤ), (z.1 1).2⟩ : Σ p, (Y.X p).ι) = ⟨0, b⟩
        · refine absurd ?_ hne
          obtain ⟨hu₁, hu₂⟩ := Sigma.mk.inj hu
          obtain ⟨hl₁, hl₂⟩ := Sigma.mk.inj hl
          obtain rfl : r = 0 := by rw [hu₁, hl₁] at hr; exact hr.symm.trans (add_zero 0)
          refine congrArg (Sigma.mk (0 : ℤ)) (Subtype.ext (summands_ext ?_ ?_))
          · exact Sigma.ext (Subtype.ext hu₁) hu₂
          · exact Sigma.ext (Subtype.ext hl₁) hl₂
        · obtain ⟨hlt, hT'⟩ := hbU _ hl
          refine ⟨show r < 0 by dsimp only at hlt; omega, hT (he z).symm ?_⟩
          exact hasTurnback_stackObj_of_right ((X.X (z.1 0).1).X (z.1 0).2)
            ((Y.X (z.1 1).1).X (z.1 1).2) hT'
      · obtain ⟨hlt, hT'⟩ := haU _ hu
        refine ⟨show r < 0 by dsimp only at hlt; omega, hT (he z).symm ?_⟩
        exact hasTurnback_stackObj_of_left ((X.X (z.1 0).1).X (z.1 0).2)
          ((Y.X (z.1 1).1).X (z.1 1).2) hT'

/-- **The identity is a summand of the complex of a braid word exactly once.** -/
theorem existsUnique_identity_braidWordComplex [Nontrivial R] (w : List (Fin (n - 1))) :
    ∃! x : Σ p, ((braidWordComplex R w).X p).ι,
      IsIdentityTangle (((braidWordComplex R w).X x.1).X x.2) := by
  obtain ⟨x, -, -, hI, hU⟩ := exists_identity_braidWordComplex (R := R) w
  exact ⟨x, hI, fun y hy => by_contra fun hne => (hU y hne).2.ne_id hy.1⟩

/-- **The complex of a braid word has summands in finitely many degrees only.** -/
theorem finite_support_braidWordComplex [Nontrivial R] : ∀ w : List (Fin (n - 1)),
    {p | Nonempty ((braidWordComplex R w).X p).ι}.Finite
  | [] => (Set.finite_singleton 0).subset fun p ⟨x⟩ => by_contra fun hp =>
      not_isZero_of_summand x (HomologicalComplex.isZero_single_obj_X _ 0 _ p hp)
  | i :: w => finite_support_stackComplex (hc := Or.inl rfl)
      (boundedAbove_crossingComplex (n := n) R i (by omega))
      (boundedAbove_braidWordComplex R w)
      ((Set.finite_singleton 0).insert (-1) |>.subset fun p ⟨x⟩ => by_contra fun hp => by
        rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
        exact not_isZero_of_summand x
          (HomologicalComplex.isZero_double_X _ _ p hp.1 hp.2))
      (finite_support_braidWordComplex w)

variable (R) in
/-- The identity as a split subcomplex of a crossing, the generator as quotient. -/
theorem nonempty_crossingSplitting (i : ℕ) (h : i + 1 < n) :
    Nonempty (Splitting
      (oneSummand (ComplexShape.up ℤ) 0
        (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id n)) 0))
      (oneSummand (ComplexShape.up ℤ) (-1) (crossingObj R i h true false (-1)))
      (crossingComplex R i h)) := by
  obtain ⟨s⟩ := nonempty_doubleSplitting (crossingEdge R i h true (-1))
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (by norm_num)
  refine ⟨s.congr (oneSummandMapIso 0 (ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_)) (Iso.refl _)
    (Iso.refl _)⟩
  · rw [toDiagram_crossingObj, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
    rfl
  · rw [loopCount_crossingObj, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram]
  · rw [shift_crossingObj, ShiftedDotted.shift_of]
    norm_num

end BarNatan

end
