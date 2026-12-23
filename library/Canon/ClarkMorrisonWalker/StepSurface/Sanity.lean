/-
Tests for the seams and joins of the steps of a movie.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.ClarkMorrisonWalker.StepSurface
import Canon.Lemmas.ClarkMorrisonWalker.BesideExample
import Canon.Lemmas.ClarkMorrisonWalker.CircleBesideExample
import Canon.Lemmas.ClarkMorrisonWalker.IslandExample

/-!
# Tests for the surfaces of the steps of a movie

Outside the hole of an interaction the seams are vertical and keep sources and sinks, and every
dart of a trefoil there is joined after the interaction to itself alone; a circle
born in an empty disc is joined to nothing, a saddle that splits a circle joins it to both
circles that it becomes, and of two unchanged circles neither is joined to the other.  A relabelling
joins each point to one point alone.
-/

namespace ClarkMorrisonWalker.StepSurfaceSanity

open BarNatan BarNatan.MovieSanity Sum

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A crossing of a composite has the oriented resolution of the crossing of the diagram in its
hole from which it comes: the `1`-smoothing exactly when it is negative. -/
theorem orientedState_composite {X : ∀ j, OrientedTangleDiagram (withActiveString s₀ ss j)} {n : ℕ}
    (I : D.PieceRegion X → Fin n) (μ : Fin (Fintype.card (D.SeamLoop X)) ≃ D.SeamLoop X)
    (hI : D.IsRegionGluing X I) (x : Σ j, Fin (X j).numCrossings) :
    (D.composite X I μ hI).toCode.1.orientedState (D.composite X I μ hI).toCode.2
        (finSigmaFinEquiv x) = decide ((X x.1).sign x.2 ≠ 1) := by
  refine (Diagram.PD.orientedState_apply _ _ _).trans ?_
  have e : ∀ u v : Bool, (u == v) = decide ((if u != v then (1 : ℤ) else -1) ≠ 1) := by decide
  refine Eq.trans ?_ (e _ _)
  simp only [OrientedTangleDiagram.toCode, OrientedTangleDiagram.toOrientation,
    OrientedPlanarArcCode.composite, Sum.elim_inr]
  have : ∀ y : Σ j, Fin (X j).numCrossings, y = x →
      (((X y.1).start (inr ⟨y.2, (0 : Fin 4)⟩) == (X y.1).start (inr ⟨y.2, (1 : Fin 4)⟩)) ==
          (X y.1).oddOver y.2) =
        (((X x.1).start (inr ⟨x.2, (0 : Fin 4)⟩) == (X x.1).start (inr ⟨x.2, (1 : Fin 4)⟩)) ==
          (X x.1).oddOver x.2) := by
    rintro y rfl
    rfl
  refine Eq.trans ?_ (this _ (finSigmaFinEquiv.symm_apply_apply x))
  simp [OrientedTangleDiagram.toPD, Diagram.PD.oddOver, Diagram.PD.overOfOdd]
  rfl

/-- A crossing outside the hole is resolved in the oriented way by a state exactly when the same
crossing is by a state that agrees with it outside the hole. -/
theorem isDisoriented_outside_iff
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    (h : AgreesOutside L L' T a a') (y : Σ j, Fin (T j).numCrossings) :
    IsDisoriented (D.composite (withActive L T) J ν hJ) a ((holeCrossing L T).symm (inr y)) ↔
      IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
        ((holeCrossing L' T).symm (inr y)) := by
  unfold IsDisoriented Diagram.PD.IsDisorientedAt
  have e : ∀ (K : OrientedTangleDiagram s₀),
      finSigmaFinEquiv.symm ((holeCrossing K T).symm (inr y)) = ⟨y.1.succ, y.2⟩ := fun _ =>
    finSigmaFinEquiv.symm_apply_apply _
  have key : ∀ (K : OrientedTangleDiagram s₀) {n : ℕ} (I : D.PieceRegion (withActive K T) → Fin n)
      (μ : Fin (Fintype.card (D.SeamLoop (withActive K T))) ≃ D.SeamLoop (withActive K T))
      (hI : D.IsRegionGluing (withActive K T) I),
      (((D.composite (withActive K T) I μ hI).toCode.2.out ((holeCrossing K T).symm (inr y), 0) ==
          (D.composite (withActive K T) I μ hI).toCode.2.out
            ((holeCrossing K T).symm (inr y), 1)) ==
        (D.composite (withActive K T) I μ hI).toCode.1.oddOver
          ((holeCrossing K T).symm (inr y))) =
      (((T y.1).start (inr ⟨y.2, (0 : Fin 4)⟩) == (T y.1).start (inr ⟨y.2, (1 : Fin 4)⟩)) ==
        (T y.1).oddOver y.2) := by
    intro K n I μ hI
    simp only [OrientedTangleDiagram.toCode, OrientedTangleDiagram.toOrientation,
      OrientedPlanarArcCode.composite, Sum.elim_inr]
    have : ∀ x : Σ i, Fin (withActive K T i).numCrossings, x = ⟨y.1.succ, y.2⟩ →
        (((withActive K T x.1).start (inr ⟨x.2, (0 : Fin 4)⟩) ==
          (withActive K T x.1).start (inr ⟨x.2, (1 : Fin 4)⟩)) ==
          (withActive K T x.1).oddOver x.2) =
        (((T y.1).start (inr ⟨y.2, (0 : Fin 4)⟩) == (T y.1).start (inr ⟨y.2, (1 : Fin 4)⟩)) ==
          (T y.1).oddOver y.2) := by
      rintro x rfl
      rfl
    refine Eq.trans ?_ (this _ (e K))
    simp [OrientedTangleDiagram.toPD, Diagram.PD.oddOver, Diagram.PD.overOfOdd]
    rfl
  have eo := ((Diagram.PD.orientedState_apply _ _ _).trans (key L J ν hJ)).trans
    ((Diagram.PD.orientedState_apply _ _ _).trans (key L' J' ν' hJ')).symm
  exact ⟨fun g g' => g ((h y).trans (g'.trans eo.symm)),
    fun g g' => g ((h y).symm.trans (g'.trans eo))⟩

/-- Outside the hole the seams are vertical: a mark goes to the mark of the same kind at the same
crossing after the interaction. -/
theorem actMate_outside
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    (mate : HoleMark L L' → HoleMark L L')
    (x : RecordMark (D.composite (withActive L T) J ν hJ) a) (y : Σ j, Fin (T j).numCrossings)
    (hy : x.1.1 = (holeCrossing L T).symm (inr y))
    (h : AgreesOutside L L' T a a') :
    ∃ x' : RecordMark (D.composite (withActive L' T) J' ν' hJ') a',
      x'.1.1 = (holeCrossing L' T).symm (inr y) ∧ x'.2 = x.2 ∧
        actMate D T J ν hJ J' ν' hJ' mate (inl x) = inr x' := by
  have hd : IsDisoriented (D.composite (withActive L T) J ν hJ) a
      ((holeCrossing L T).symm (inr y)) := by
    have := x.1.2
    rw [hy] at this
    exact this
  have hd' := (isDisoriented_outside_iff D T J ν hJ J' ν' hJ' h y).1 hd
  refine ⟨(⟨_, hd'⟩, x.2), rfl, rfl, ?_⟩
  have e : holeCrossing L T x.1.1 = inr y := by
    rw [hy]
    exact Equiv.apply_symm_apply _ _
  simp only [actMate, e, Sum.elim_inr, markAt, dif_pos hd', Option.map_some, Option.getD_some]

/-- Where a required mark is missing, so that a mark is fixed, there is no surface with these
seams. -/
theorem not_isSeamPairing_of_actMate_fixed
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    (mate : HoleMark L L' → HoleMark L L')
    (x : RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
      RecordMark (D.composite (withActive L' T) J' ν' hJ') a')
    (hx : actMate D T J ν hJ J' ν' hJ' mate x = x) :
    ¬ IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' mate
      (a := a) (a' := a'))) := by
  intro h
  have h2 := h.2 (Sum.map (Diagram.PD.markEquiv _ _ _) (Diagram.PD.markEquiv _ _ _) x)
  rcases x with x | x <;> simp [Diagram.PD.stateMate, hx] at h2

/-- The same holds read from the end of the interaction: a mark after it goes to the mark of the
same kind at the same crossing before it. -/
theorem actMate_outside_after
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    (mate : HoleMark L L' → HoleMark L L')
    (x : RecordMark (D.composite (withActive L' T) J' ν' hJ') a') (y : Σ j, Fin (T j).numCrossings)
    (hy : x.1.1 = (holeCrossing L' T).symm (inr y))
    (h : AgreesOutside L L' T a a') :
    ∃ x' : RecordMark (D.composite (withActive L T) J ν hJ) a,
      x'.1.1 = (holeCrossing L T).symm (inr y) ∧ x'.2 = x.2 ∧
        actMate D T J ν hJ J' ν' hJ' mate (inr x) = inl x' := by
  have hd' : IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
      ((holeCrossing L' T).symm (inr y)) := by
    have := x.1.2
    rw [hy] at this
    exact this
  have hd := (isDisoriented_outside_iff D T J ν hJ J' ν' hJ' h y).2 hd'
  refine ⟨(⟨_, hd⟩, x.2), rfl, rfl, ?_⟩
  have e : holeCrossing L' T x.1.1 = inr y := by
    rw [hy]
    exact Equiv.apply_symm_apply _ _
  simp only [actMate, e, Sum.elim_inr, markAt, dif_pos hd, Option.map_some, Option.getD_some]

/-- Outside the hole the seams pair the marks: a seam followed twice returns to its mark. -/
theorem actMate_outside_involutive
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    (mate : HoleMark L L' → HoleMark L L')
    (x : RecordMark (D.composite (withActive L T) J ν hJ) a) (y : Σ j, Fin (T j).numCrossings)
    (hy : x.1.1 = (holeCrossing L T).symm (inr y))
    (h : AgreesOutside L L' T a a') :
    actMate D T J ν hJ J' ν' hJ' mate (actMate D T J ν hJ J' ν' hJ' (a' := a') mate (inl x)) =
      inl x := by
  obtain ⟨x', hc', hk', e'⟩ := actMate_outside D T J ν hJ J' ν' hJ' mate x y hy h
  obtain ⟨x'', hc'', hk'', e''⟩ := actMate_outside_after D T J ν hJ J' ν' hJ' mate x' y hc' h
  rw [e', e'']
  exact congrArg inl (Prod.ext (Subtype.ext (hc''.trans hy.symm)) (hk''.trans hk'))

/-- A crossing outside the hole is resolved in the disoriented way exactly when the state differs
there from the oriented resolution of the diagram in its hole. -/
theorem isDisoriented_outside_sign {n : ℕ} {K : OrientedTangleDiagram s₀}
    (I : D.PieceRegion (withActive K T) → Fin n)
    (μ : Fin (Fintype.card (D.SeamLoop (withActive K T))) ≃ D.SeamLoop (withActive K T))
    (hI : D.IsRegionGluing (withActive K T) I)
    (a : Fin (D.composite (withActive K T) I μ hI).numCrossings → Bool)
    (y : Σ j, Fin (T j).numCrossings) :
    IsDisoriented (D.composite (withActive K T) I μ hI) a ((holeCrossing K T).symm (inr y)) ↔
      a ((holeCrossing K T).symm (inr y)) ≠ decide ((T y.1).sign y.2 ≠ 1) := by
  exact not_congr (Iff.of_eq (congrArg (a ((holeCrossing K T).symm (inr y)) = ·)
    (orientedState_composite D I μ hI ⟨y.1.succ, y.2⟩)))

/-- A crossing in the hole is resolved in the disoriented way exactly when the state of the hole
differs there from the oriented resolution. -/
theorem isDisoriented_hole_sign {n : ℕ} {K : OrientedTangleDiagram s₀}
    (I : D.PieceRegion (withActive K T) → Fin n)
    (μ : Fin (Fintype.card (D.SeamLoop (withActive K T))) ≃ D.SeamLoop (withActive K T))
    (hI : D.IsRegionGluing (withActive K T) I)
    (a : Fin (D.composite (withActive K T) I μ hI).numCrossings → Bool) (c : Fin K.numCrossings) :
    IsDisoriented (D.composite (withActive K T) I μ hI) a ((holeCrossing K T).symm (inl c)) ↔
      holeState K T a c ≠ decide (K.sign c ≠ 1) := by
  exact not_congr (Iff.of_eq (congrArg (a ((holeCrossing K T).symm (inl c)) = ·)
    (orientedState_composite D I μ hI ⟨0, c⟩)))

/-- Whether a seam, with the directions of a surface, starts at a mark of the hole: at a sink
before the interaction and at a source after it. -/
def holeEntry : HoleMark L L' → Bool := Sum.elim (fun x => x.2) fun x => !x.2

/-- The marks in the hole that the states have: those at the crossings that they resolve there in
the disoriented way. -/
def IsHoleMark (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool) :
    HoleMark L L' → Prop :=
  Sum.elim (fun x => holeState L T a x.1 ≠ decide (L.sign x.1 ≠ 1))
    fun x => holeState L' T a' x.1 ≠ decide (L'.sign x.1 ≠ 1)

/-- A pairing of marks by seams, read on sinks and sources. -/
theorem isSeamPairing_stateMate_iff {X Y : OrientedTangleDiagram []} {a a'}
    (f : RecordMark X a ⊕ RecordMark Y a' → RecordMark X a ⊕ RecordMark Y a') :
    IsSeamPairing (Diagram.PD.stateMate f) ↔ Function.Involutive f ∧
      ∀ x, Sum.elim (fun m => m.2) (fun m => !m.2) (f x) =
        !Sum.elim (fun m => m.2) (fun m => !m.2) x := by
  let q : RecordMark X a ⊕ RecordMark Y a' ≃ EndMark (X.toCode.1.disorientedSmoothing X.toCode.2 a)
      (Y.toCode.1.disorientedSmoothing Y.toCode.2 a') :=
    Equiv.sumCongr (Diagram.PD.markEquiv _ _ _) (Diagram.PD.markEquiv _ _ _)
  have hq : ∀ x, (q x).isEntry = Sum.elim (fun m => m.2) (fun m => !m.2) x := by
    rintro (⟨c, _ | _⟩ | ⟨c, _ | _⟩) <;> rfl
  have hf : ∀ x, Diagram.PD.stateMate f (q x) = q (f x) := by
    rintro (x | x) <;> simp [Diagram.PD.stateMate, q]
  refine ⟨fun h => ⟨fun x => q.injective ?_, fun x => ?_⟩, fun h => ⟨fun m => ?_, fun m => ?_⟩⟩
  · rw [← hf, ← hf, h.1]
  · rw [← hq, ← hq, ← hf, h.2]
  · obtain ⟨x, rfl⟩ := q.surjective m
    rw [hf, hf, h.1]
  · obtain ⟨x, rfl⟩ := q.surjective m
    rw [hf, hq, hq, h.2]

/-- The seams of an interaction inside a diagram pair the marks exactly when the states agree
outside the hole and the seams in the hole pair the marks there. -/
theorem isSeamPairing_actMate_iff
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    (mate : HoleMark L L' → HoleMark L L') :
    IsSeamPairing (Diagram.PD.stateMate
        (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))) ↔
      AgreesOutside L L' T a a' ∧ ∀ x, IsHoleMark D T J ν hJ J' ν' hJ' a a' x →
        IsHoleMark D T J ν hJ J' ν' hJ' a a' (mate x) ∧ mate (mate x) = x ∧
          holeEntry (mate x) = !holeEntry x := by
  rw [isSeamPairing_stateMate_iff]
  set f := actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')
  let Mark := RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
    RecordMark (D.composite (withActive L' T) J' ν' hJ') a'
  let sgn : Mark → Bool := Sum.elim (fun m => m.2) fun m => !m.2
  let lift : ∀ x, IsHoleMark D T J ν hJ J' ν' hJ' a a' x → Mark
    | inl x, h => inl (⟨_, (isDisoriented_hole_sign D T J ν hJ a x.1).2 h⟩, x.2)
    | inr x, h => inr (⟨_, (isDisoriented_hole_sign D T J' ν' hJ' a' x.1).2 h⟩, x.2)
  have sgn_lift : ∀ x h, sgn (lift x h) = holeEntry x := by rintro (x | x) h <;> rfl
  have lift_inj : ∀ x h y h', lift x h = lift y h' → x = y := by
    rintro (⟨c, t⟩ | ⟨c, t⟩) h (⟨c', t'⟩ | ⟨c', t'⟩) h' e
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (inl.inj e)
      exact congrArg inl (Prod.ext (inl.inj ((holeCrossing L T).symm.injective
        (congrArg Subtype.val e₁))) e₂)
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (inr.inj e)
      exact congrArg inr (Prod.ext (inl.inj ((holeCrossing L' T).symm.injective
        (congrArg Subtype.val e₁))) e₂)
  have or_pos : ∀ (z : Mark) x h, holeMarkOr D T J ν hJ J' ν' hJ' z x = lift x h := by
    rintro z (⟨c, t⟩ | ⟨c, t⟩) h
    · have hd := (isDisoriented_hole_sign D T J ν hJ a c).2 h
      simp only [holeMarkOr, markAt, dif_pos hd, Option.map_some, Option.getD_some]
      rfl
    · have hd := (isDisoriented_hole_sign D T J' ν' hJ' a' c).2 h
      simp only [holeMarkOr, markAt, dif_pos hd, Option.map_some, Option.getD_some]
      rfl
  have or_neg : ∀ (z : Mark) x, ¬ IsHoleMark D T J ν hJ J' ν' hJ' a a' x →
      holeMarkOr D T J ν hJ J' ν' hJ' z x = z := by
    rintro z (⟨c, t⟩ | ⟨c, t⟩) h
    · have hd := mt (isDisoriented_hole_sign D T J ν hJ a c).1 h
      simp only [holeMarkOr, markAt, dif_neg hd, Option.map_none, Option.getD_none]
    · have hd := mt (isDisoriented_hole_sign D T J' ν' hJ' a' c).1 h
      simp only [holeMarkOr, markAt, dif_neg hd, Option.map_none, Option.getD_none]
  have f_lift : ∀ x h, f (lift x h) = holeMarkOr D T J ν hJ J' ν' hJ' (lift x h) (mate x) := by
    rintro (⟨c, t⟩ | ⟨c, t⟩) h <;>
      simp only [f, lift, actMate, Equiv.apply_symm_apply, Sum.elim_inl]
  constructor
  · rintro ⟨hf, hsgn⟩
    refine ⟨fun y => ?_, fun x h => ?_⟩
    · by_contra hne
      have h1 := isDisoriented_outside_sign D T J ν hJ a y
      have h2 := isDisoriented_outside_sign D T J' ν' hJ' a' y
      by_cases hd : IsDisoriented (D.composite (withActive L T) J ν hJ) a
          ((holeCrossing L T).symm (inr y))
      · have hd' : ¬ IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
            ((holeCrossing L' T).symm (inr y)) :=
          fun hd' => hne ((Bool.eq_not_of_ne (h1.1 hd)).trans
            (Bool.eq_not_of_ne (h2.1 hd')).symm)
        have := hsgn (inl (⟨_, hd⟩, true))
        simp only [f, actMate, Equiv.apply_symm_apply, Sum.elim_inr, markAt, dif_neg hd',
          Option.map_none, Option.getD_none] at this
        simp at this
      · have hd' : IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
            ((holeCrossing L' T).symm (inr y)) :=
          h2.2 fun e => hne ((not_not.1 (mt h1.2 hd)).trans e.symm)
        have := hsgn (inr (⟨_, hd'⟩, true))
        simp only [f, actMate, Equiv.apply_symm_apply, Sum.elim_inr, markAt, dif_neg hd,
          Option.map_none, Option.getD_none] at this
        simp at this
    · have hx : IsHoleMark D T J ν hJ J' ν' hJ' a a' (mate x) := by
        by_contra hn
        have := hsgn (lift x h)
        rw [f_lift, or_neg _ _ hn] at this
        exact (Bool.eq_not_self _).1 this
      have e : f (lift x h) = lift (mate x) hx := (f_lift x h).trans (or_pos _ _ hx)
      have hx' : IsHoleMark D T J ν hJ J' ν' hJ' a a' (mate (mate x)) := by
        by_contra hn
        have := hsgn (lift (mate x) hx)
        rw [f_lift, or_neg _ _ hn] at this
        exact (Bool.eq_not_self _).1 this
      refine ⟨hx, lift_inj _ hx' _ h ?_, ?_⟩
      · rw [← or_pos (lift (mate x) hx) _ hx', ← f_lift, ← e, hf]
      · rw [← sgn_lift _ hx, ← e, ← sgn_lift _ h]
        exact hsgn _
  · rintro ⟨hag, hmate⟩
    have main : ∀ z : Mark, f (f z) = z ∧ sgn (f z) = !sgn z := by
      intro z
      have hole : ∀ x h, f (f (lift x h)) = lift x h ∧ sgn (f (lift x h)) = !sgn (lift x h) := by
        intro x h
        obtain ⟨hx, e, es⟩ := hmate x h
        rw [f_lift, or_pos _ _ hx, f_lift, or_pos _ _ ((hmate _ hx).1)]
        refine ⟨?_, by rw [sgn_lift, sgn_lift, es]⟩
        congr 1
      rcases z with ⟨⟨k, hk⟩, t⟩ | ⟨⟨k, hk⟩, t⟩
      · obtain ⟨c | y, rfl⟩ := (holeCrossing L T).symm.surjective k
        · exact hole (inl (c, t)) ((isDisoriented_hole_sign D T J ν hJ a c).1 hk)
        · obtain ⟨x', hc, ht, ex⟩ := actMate_outside D T J ν hJ J' ν' hJ' mate
            (⟨_, hk⟩, t) y rfl hag
          exact ⟨actMate_outside_involutive D T J ν hJ J' ν' hJ' mate (⟨_, hk⟩, t) y rfl hag,
            by
              refine (congrArg sgn ex).trans ?_
              exact congrArg (fun b => !b) ht⟩
      · obtain ⟨c | y, rfl⟩ := (holeCrossing L' T).symm.surjective k
        · exact hole (inr (c, t)) ((isDisoriented_hole_sign D T J' ν' hJ' a' c).1 hk)
        · obtain ⟨x', hc, ht, ex⟩ := actMate_outside_after D T J ν hJ J' ν' hJ' mate
            (⟨_, hk⟩, t) y rfl hag
          obtain ⟨x'', hc'', ht'', ex''⟩ := actMate_outside D T J ν hJ J' ν' hJ' mate x' y hc hag
          refine ⟨?_, (congrArg sgn ex).trans (by simpa [sgn] using ht)⟩
          refine (congrArg f ex).trans (ex''.trans ?_)
          exact congrArg inr (Prod.ext (Subtype.ext hc'') (ht''.trans ht))
    exact ⟨fun z => (main z).1, fun z => (main z).2⟩

/-- The interaction that changes nothing in the hole has, at equal states, the vertical seams: those
of the product of the smoothing with an interval. -/
theorem actMate_swap (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool) :
    actMate D T J ν hJ J ν hJ Sum.swap (a := a) (a' := a) =
      (D.composite (withActive L T) J ν hJ).toCode.1.saddleMate
        (D.composite (withActive L T) J ν hJ).toCode.2 a a := by
  funext z
  rcases z with ⟨⟨k, hk⟩, t⟩ | ⟨⟨k, hk⟩, t⟩ <;>
    obtain ⟨c | y, rfl⟩ := (holeCrossing L T).symm.surjective k <;>
    simp only [Diagram.PD.saddleMate, dif_pos hk, actMate, Equiv.apply_symm_apply, Sum.elim_inl,
      Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, holeMarkOr, markAt] <;>
    (rw [dif_pos (show IsDisoriented _ a _ from hk)]; rfl)

/-- The crossings of the diagram in the hole keep their numbers and those outside come after
them. -/
theorem holeCrossing_symm_val :
    (∀ c : Fin L.numCrossings, ((holeCrossing L T).symm (inl c)).val = c.val) ∧
      ∀ y, L.numCrossings ≤ ((holeCrossing L T).symm (inr y)).val := by
  refine ⟨fun c => ?_, fun y => ?_⟩
  · exact (finSigmaFinEquiv_apply
      (n := fun j => (withActive L T j).numCrossings) ⟨0, c⟩).trans (by simp)
  · refine le_of_le_of_eq ?_ (finSigmaFinEquiv_apply
      (n := fun j => (withActive L T j).numCrossings) ⟨y.1.succ, y.2⟩).symm
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact Finset.single_le_sum
      (f := fun i : Fin (y.1.succ : ℕ) =>
        (withActive L T (Fin.castLE y.1.succ.2.le i)).numCrossings)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, Nat.succ_pos _⟩ : Fin (y.1.succ : ℕ)))

/-- The numberings are concatenated in the order of the holes: a crossing of a further hole comes
after those of the hole `0` and of the holes before its own, in the order of its diagram. -/
theorem holeCrossing_symm_outside_val (y : Σ j, Fin (T j).numCrossings) :
    ((holeCrossing L T).symm (inr y)).val = L.numCrossings +
      (∑ i : Fin y.1.val, (T (Fin.castLE y.1.2.le i)).numCrossings) + y.2.val := by
  refine (finSigmaFinEquiv_apply
    (n := fun j => (withActive L T j).numCrossings) ⟨y.1.succ, y.2⟩).trans ?_
  refine congrArg (· + y.2.val) ?_
  refine (Fin.sum_univ_succ (n := y.1.val) _).trans ?_
  rfl

/-- When every hole holds one crossing, the crossing of each further hole has the number of its
hole: with the crossing of the hole `0` first they are numbered in the order of the holes. -/
theorem holeCrossing_one_each (hL : L.numCrossings = 1) (hT : ∀ j, (T j).numCrossings = 1)
    (c : Fin L.numCrossings) (y : Σ j, Fin (T j).numCrossings) :
    ((holeCrossing L T).symm (inl c)).val = 0 ∧
      ((holeCrossing L T).symm (inr y)).val = y.1.val + 1 := by
  have h1 := c.isLt
  have h2 := y.2.isLt
  refine ⟨?_, ?_⟩
  · rw [holeCrossing_symm_val T |>.1 c]
    omega
  · rw [holeCrossing_symm_outside_val, hL, Finset.sum_congr rfl fun i _ => hT _]
    have := hT y.1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- The joins of the interaction itself are kept: in the hole whatever it joins is joined. -/
theorem actJoin_hole {join : HolePoint L L' → HolePoint L L' → Prop} {x y : HolePoint L L'}
    (h : join x y) :
    ActJoin D T J ν hJ J' ν' hJ' join
      (Sum.map (holePoint D T J ν hJ) (holePoint D T J' ν' hJ') x)
      (Sum.map (holePoint D T J ν hJ) (holePoint D T J' ν' hJ') y) :=
  .inr (.inr ⟨x, y, h, rfl, rfl⟩)

/-- The circle born on the island is joined to nothing. -/
theorem not_actJoin_birth (b : Bool)
    (p q : CodePoint islandEmpty.frame.toCode ⊕ CodePoint (islandCircle b).frame.toCode) :
    ¬ ActJoin island noPieces islandEmpty.region islandEmpty.seam islandEmpty.isRegionGluing
      (islandCircle b).region (islandCircle b).seam (islandCircle b).isRegionGluing
      (fun _ _ => False) p q := by
  rintro (⟨u, v, z, -, -, -, -⟩ | ⟨x, -, -⟩ | ⟨x, y, hxy, -, -⟩)
  · rcases z with q | ⟨i, p⟩
    · exact q.elim0
    · fin_cases i
      exact p.elim0
  · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
    · exact j.elim0
    · exact l.elim0
    · exact j.elim0
  · exact hxy

set_option synthInstance.maxSize 1024 in
/-- The saddle that splits a circle joins it to each of the two circles that it becomes. -/
theorem actJoin_split (a : Bool) (l : Fin 1) (l' : Fin 2) :
    ActJoin (ring a) noPieces (ringFlat a).region (ringFlat a).seam (ringFlat a).isRegionGluing
      (ringTurnback a).region (ringTurnback a).seam (ringTurnback a).isRegionGluing
      (fun _ _ => False) (inl (inr (Fin.cast (by cases a <;> decide +kernel) l)))
      (inr (inr (Fin.cast (by cases a <;> decide +kernel) l'))) := by
  have key : ∀ (a : Bool) (l : Fin 1) (l' : Fin 2),
      ∃ z, (∃ δ, (ring a).loopKind (solo (OrientedTangleDiagram.flat a)) (ringFlat a).seam
          (Fin.cast (by cases a <;> decide +kernel) l) = inr δ ∧
            Quotient.mk _ (inl z) = δ.1) ∧
        ∃ δ, (ring a).loopKind (solo (OrientedTangleDiagram.turnback a)) (ringTurnback a).seam
          (Fin.cast (by cases a <;> decide +kernel) l') = inr δ ∧
            Quotient.mk _ (inl z) = δ.1 := by
    intro a l l'
    fin_cases l
    fin_cases l'
    · exact ⟨inr ⟨0, (0 : Fin 4)⟩,
        ⟨seamAt (ring a) (OrientedTangleDiagram.flat a) (0 : Fin 4)
          (by cases a <;> decide +kernel), by cases a <;> decide +kernel, rfl⟩,
        ⟨seamAt (ring a) (OrientedTangleDiagram.turnback a) (0 : Fin 4)
          (by cases a <;> decide +kernel), by cases a <;> decide +kernel, rfl⟩⟩
    · exact ⟨inr ⟨0, (2 : Fin 4)⟩,
        ⟨seamAt (ring a) (OrientedTangleDiagram.flat a) (0 : Fin 4)
          (by cases a <;> decide +kernel), by cases a <;> decide +kernel,
          Quotient.sound (by cases a <;> decide +kernel)⟩,
        ⟨seamAt (ring a) (OrientedTangleDiagram.turnback a) (2 : Fin 4)
          (by cases a <;> decide +kernel), by cases a <;> decide +kernel, rfl⟩⟩
  obtain ⟨z, h, h'⟩ := key a l l'
  exact .inl ⟨_, _, z, rfl, rfl, h, h'⟩

/-- A marked point lies on one closed curve only. -/
theorem eq_of_isAtMarkedPoint {n n'} {z}
    (h : IsAtMarkedPoint D T J ν hJ (inr n) z) (h' : IsAtMarkedPoint D T J ν hJ (inr n') z) :
    n = n' := by
  obtain ⟨δ, hδ, hd⟩ := h
  obtain ⟨δ', hδ', hd'⟩ := h'
  obtain rfl : δ = δ' := Subtype.ext (hd.symm.trans hd')
  exact (D.loopKind (withActive L T) ν).injective (hδ.trans hδ'.symm)

/-- Of the closed curves through marked points none is joined to another one that is unchanged:
before and after the interaction a strand through a marked point is the same. -/
theorem eq_of_actJoin_seamLoop (δ δ' : D.SeamLoop (withActive L T))
    (h : ActJoin D T J ν hJ J ν hJ (fun _ _ => False)
      (inl (inr ((D.loopKind (withActive L T) ν).symm (inr δ))))
      (inr (inr ((D.loopKind (withActive L T) ν).symm (inr δ'))))) : δ = δ' := by
  rcases h with ⟨u, v, z, hu, hv, hz, hz'⟩ | ⟨x, hu, -⟩ | ⟨x, y, hxy, -, -⟩
  · have hu' := inl.inj hu
    have hv' := inr.inj hv
    subst hu' hv'
    exact inr.inj ((Equiv.injective _) (eq_of_isAtMarkedPoint D T J ν hJ hz hz'))
  · rcases x with y | k | y
    · exact absurd (inl.inj hu) (by simp [outsidePoint])
    · exact absurd ((Equiv.injective _) (inr.inj (inl.inj hu))) (by simp)
    · exact absurd ((Equiv.injective _) (inr.inj (inl.inj hu))) (by simp)
  · exact hxy.elim

/-- Every closed curve through marked points, through whichever holes it runs, is joined to itself
after an interaction that changes nothing. -/
theorem actJoin_seamLoop (δ : D.SeamLoop (withActive L T)) :
    ActJoin D T J ν hJ J ν hJ (fun _ _ => False)
      (inl (inr ((D.loopKind (withActive L T) ν).symm (inr δ))))
      (inr (inr ((D.loopKind (withActive L T) ν).symm (inr δ)))) := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep δ.1
  have at_point : ∀ x, Quotient.mk _ (inl x) = δ.1 →
      IsAtMarkedPoint D T J ν hJ (inr ((D.loopKind (withActive L T) ν).symm (inr δ))) x :=
    fun _ hx => ⟨δ, Equiv.apply_symm_apply _ _, hx⟩
  rcases z with x | ⟨i, p | y⟩
  · exact .inl ⟨_, _, x, rfl, rfl, at_point x hz, at_point x hz⟩
  · have hx : Quotient.mk _ (inl (inr ⟨i, p⟩)) = δ.1 :=
      (Quotient.sound (Or.inr (Equiv.Perm.SameCycle.refl _ _))).trans hz
    exact .inl ⟨_, _, inr ⟨i, p⟩, rfl, rfl, at_point _ hx, at_point _ hx⟩
  · exact absurd rfl (δ.2 _ hz)

open BesideExample in
/-- Beside an empty hole, a dart of the trefoil before an interaction is joined to that dart after
it and to no other. -/
theorem actJoin_beside_iff (c c' : Fin trefoil.numCrossings) (k k' : ZMod 4) :
    ActJoin BesideExample.code others region seam isRegionGluing region seam isRegionGluing
        (fun _ _ => False)
        (inl (inl ((holeCrossing BesideExample.empty others).symm (inr ⟨(0 : Fin 1), c⟩), k)))
        (inr (inl ((holeCrossing BesideExample.empty others).symm (inr ⟨(0 : Fin 1), c'⟩), k'))) ↔
      c = c' ∧ k = k' := by
  refine ⟨?_, fun ⟨hc, hk⟩ => .inr (.inl ⟨inl ⟨(0 : Fin 1), c, k⟩, rfl, by rw [hc, hk]; rfl⟩)⟩
  rintro (⟨u, v, z, -, -, -, -⟩ | ⟨x, hu, hv⟩ | ⟨x, y, hxy, -, -⟩)
  · rcases z with q | ⟨i, p⟩
    · exact q.elim0
    · fin_cases i <;> exact p.elim0
  · rcases x with ⟨j, y⟩ | l | ⟨j, l⟩
    · have hu' := inl.inj (inl.inj hu)
      have hv' := inl.inj (inr.inj hv)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hu'
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hv'
      have e1 := inr.inj ((holeCrossing BesideExample.empty others).symm.injective h1)
      have e3 := inr.inj ((holeCrossing BesideExample.empty others).symm.injective h3)
      exact ⟨eq_of_heq (Sigma.ext_iff.1 (e1.trans e3.symm)).2, h2.trans h4.symm⟩
    · exact l.elim0
    · exact Fin.elim0 l
  · exact hxy.elim

/-- Of the four darts of a curl, two have arcs that run to the ends of the disk. -/
theorem card_curl_ends (b a : Bool) :
    (Finset.univ.filter fun k : ZMod 4 =>
      ((OrientedTangleDiagram.kink b a).arcs.pair (inr ⟨(0 : Fin 1), k⟩)).isLeft = true).card =
      2 := by
  cases b <;> cases a <;> decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The removal of a curl closed up by an arc joins to the circle after it the two darts of the
curl whose arcs run to the ends of the disk, and not the two darts of the arc that closes the
curl: the strands of the joins end at the crossings. -/
theorem actJoin_curl_iff (b a : Bool) (k : ZMod 4) :
    ActJoin (loop a) noPieces (loopKink b a).region (loopKink b a).seam
        (loopKink b a).isRegionGluing (loopStrand a).region (loopStrand a).seam
        (loopStrand a).isRegionGluing (fun _ _ => False)
        (inl (inl ((holeCrossing (OrientedTangleDiagram.kink b a) noPieces).symm
          (inl ⟨0, Nat.one_pos⟩), k)))
        (inr (inr (Fin.cast (by cases a <;> decide +kernel) (0 : Fin 1)))) ↔
      ((OrientedTangleDiagram.kink b a).arcs.pair (inr ⟨(0 : Fin 1), k⟩)).isLeft = true := by
  have dart : ∀ (b a : Bool) (k : ZMod 4),
      (∃ z, (loop a).toPlanarArcCode.toArcDiagram.OnStrand
        (pieces (OrientedTangleDiagram.kink b a) noPieces) false (inl z)
        (ArcDiagram.dartPoint (pieces (OrientedTangleDiagram.kink b a) noPieces)
          ((holeCrossing (OrientedTangleDiagram.kink b a) noPieces).symm
            (inl ⟨0, Nat.one_pos⟩), k))) ↔
      ((OrientedTangleDiagram.kink b a).arcs.pair (inr ⟨(0 : Fin 1), k⟩)).isLeft = true := by
    decide +kernel
  have circ : ∀ (a : Bool) (z : ArcEnd (Fin (0 + 1)) (fun j => (alone [a, !a] j).length) 0),
      ∃ δ, (loop a).loopKind (solo (OrientedTangleDiagram.strand a)) (loopStrand a).seam
        (Fin.cast (by cases a <;> decide +kernel) (0 : Fin 1)) = inr δ ∧
          Quotient.mk _ (inl z) = δ.1 := by
    have only : ∀ a : Bool, (loop a).loopKind (solo (OrientedTangleDiagram.strand a))
        (loopStrand a).seam (Fin.cast (by cases a <;> decide +kernel) (0 : Fin 1)) =
        inr (seamAt (loop a) (OrientedTangleDiagram.strand a) 0
          (by cases a <;> decide +kernel)) := by
      intro a
      cases a <;> decide +kernel
    intro a z
    refine ⟨_, only a, Quotient.sound ?_⟩
    revert z
    cases a <;> decide +kernel
  rw [← dart b a k]
  constructor
  · rintro (⟨u, v, z, hu, -, hz, -⟩ | ⟨x, hu, -⟩ | ⟨x, y, hxy, -, -⟩)
    · cases inl.inj hu
      exact ⟨z, hz⟩
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      · exact j.elim0
      · exact l.elim0
      · exact j.elim0
    · exact hxy.elim
  · rintro ⟨z, hz⟩
    exact .inl ⟨_, _, z, rfl, rfl, hz, circ a z⟩

/-- The regions of the trefoil in the only hole of the island. -/
def holeRegion : IslandExample.code.PieceRegion (withActive BesideExample.trefoil
    IslandExample.others) → Fin 5
  | Sum.inl _ => 3
  | Sum.inr ⟨⟨0, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

theorem card_holeSeamLoop : Fintype.card (IslandExample.code.SeamLoop
    (withActive BesideExample.trefoil IslandExample.others)) = 0 := by decide +kernel

/-- The numbering of no closed curves through seams. -/
def holeSeam : Fin (Fintype.card (IslandExample.code.SeamLoop
      (withActive BesideExample.trefoil IslandExample.others))) ≃
    IslandExample.code.SeamLoop (withActive BesideExample.trefoil IslandExample.others) where
  toFun i := (Fin.cast card_holeSeamLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_holeSeamLoop).false x).elim
  left_inv i := (Fin.cast card_holeSeamLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_holeSeamLoop).false x).elim

set_option synthInstance.maxSize 1024 in
theorem isRegionGluing_hole : IslandExample.code.IsRegionGluing
    (withActive BesideExample.trefoil IslandExample.others) holeRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- A crossing of the trefoil in the hole, as a crossing of the composite. -/
abbrev holeFirst : Fin (IslandExample.code.composite (withActive BesideExample.trefoil
    IslandExample.others) holeRegion holeSeam isRegionGluing_hole).numCrossings :=
  (holeCrossing BesideExample.trefoil IslandExample.others).symm (inl ⟨0, Nat.succ_pos 2⟩)

/-- In the hole a seam runs as the interaction has it: here from the sink at a crossing before it
to the source at that crossing, also before it. -/
theorem actMate_hole
    (hd : IsDisoriented (IslandExample.code.composite (withActive BesideExample.trefoil
      IslandExample.others) holeRegion holeSeam isRegionGluing_hole) (fun _ => true) holeFirst) :
    actMate IslandExample.code IslandExample.others holeRegion holeSeam isRegionGluing_hole
        holeRegion holeSeam isRegionGluing_hole (a := fun _ => true) (a' := fun _ => true)
        (Sum.map (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2))) (inl (⟨holeFirst, hd⟩, true)) =
      inl (⟨holeFirst, hd⟩, false) := by
  have e : holeCrossing BesideExample.trefoil IslandExample.others holeFirst =
      inl ⟨0, Nat.succ_pos 2⟩ := Equiv.apply_symm_apply _ _
  simp only [actMate, e, Sum.elim_inl, Sum.map_inl, holeMarkOr, markAt, dif_pos hd,
    Option.map_some, Option.getD_some, Bool.not_true]

/-- In the hole a seam that starts after the interaction runs as the interaction has it: here
from the sink at a crossing to the source at that crossing, both after it. -/
theorem actMate_hole_after
    (hd : IsDisoriented (IslandExample.code.composite (withActive BesideExample.trefoil
      IslandExample.others) holeRegion holeSeam isRegionGluing_hole) (fun _ => true) holeFirst) :
    actMate IslandExample.code IslandExample.others holeRegion holeSeam isRegionGluing_hole
        holeRegion holeSeam isRegionGluing_hole (a := fun _ => true) (a' := fun _ => true)
        (Sum.map (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2))) (inr (⟨holeFirst, hd⟩, true)) =
      inr (⟨holeFirst, hd⟩, false) := by
  have e : holeCrossing BesideExample.trefoil IslandExample.others holeFirst =
      inl ⟨0, Nat.succ_pos 2⟩ := Equiv.apply_symm_apply _ _
  simp only [actMate, e, Sum.elim_inl, Sum.map_inr, holeMarkOr, markAt, dif_pos hd,
    Option.map_some, Option.getD_some, Bool.not_true]

/-- In the hole a seam of the interaction may cross it: with the seams that lead from each mark
to the same mark at the other end, a sink or source before it goes to that sink or source after
it, and back. -/
theorem actMate_hole_across (t : Bool)
    (hd : IsDisoriented (IslandExample.code.composite (withActive BesideExample.trefoil
      IslandExample.others) holeRegion holeSeam isRegionGluing_hole) (fun _ => true) holeFirst) :
    actMate IslandExample.code IslandExample.others holeRegion holeSeam isRegionGluing_hole
        holeRegion holeSeam isRegionGluing_hole (a := fun _ => true) (a' := fun _ => true)
        Sum.swap (inl (⟨holeFirst, hd⟩, t)) = inr (⟨holeFirst, hd⟩, t) ∧
    actMate IslandExample.code IslandExample.others holeRegion holeSeam isRegionGluing_hole
        holeRegion holeSeam isRegionGluing_hole (a := fun _ => true) (a' := fun _ => true)
        Sum.swap (inr (⟨holeFirst, hd⟩, t)) = inl (⟨holeFirst, hd⟩, t) := by
  have e : holeCrossing BesideExample.trefoil IslandExample.others holeFirst =
      inl ⟨0, Nat.succ_pos 2⟩ := Equiv.apply_symm_apply _ _
  constructor <;>
    simp only [actMate, e, Sum.elim_inl, Sum.swap_inl, Sum.swap_inr, holeMarkOr, markAt,
      dif_pos hd, Option.map_some, Option.getD_some]

/-- When the interaction joins one dart of a crossing in the hole to that dart after it and
nothing else, that pair alone is joined at the crossing. -/
theorem actJoin_hole_dart (i k k' : ZMod 4) :
    ActJoin IslandExample.code IslandExample.others holeRegion holeSeam isRegionGluing_hole
        holeRegion holeSeam isRegionGluing_hole
        (fun x y => x = inl (inl (⟨0, Nat.succ_pos 2⟩, i)) ∧
          y = inr (inl (⟨0, Nat.succ_pos 2⟩, i)))
        (inl (inl (holeFirst, k))) (inr (inl (holeFirst, k'))) ↔ k = i ∧ k' = i := by
  refine ⟨?_, fun ⟨hk, hk'⟩ =>
    .inr (.inr ⟨_, _, ⟨rfl, rfl⟩, by rw [hk]; rfl, by rw [hk']; rfl⟩)⟩
  rintro (⟨u, v, z, -, -, -, -⟩ | ⟨x, -, -⟩ | ⟨x, y, ⟨hx, hy⟩, hp, hq⟩)
  · rcases z with q | ⟨i, p⟩
    · exact q.elim0
    · fin_cases i
      exact p.elim0
  · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
    · exact j.elim0
    · exact l.elim0
    · exact j.elim0
  · subst hx hy
    exact ⟨congrArg Prod.snd (inl.inj (inl.inj hp)), congrArg Prod.snd (inl.inj (inr.inj hq))⟩

/-- Two circles side by side. -/
abbrev circles : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 2 fun _ => true

theorem card_circlesSeamLoop : Fintype.card (IslandExample.code.SeamLoop
    (withActive circles IslandExample.others)) = 0 := by decide +kernel

/-- The numbering of no closed curves through seams. -/
def circlesSeam : Fin (Fintype.card (IslandExample.code.SeamLoop
      (withActive circles IslandExample.others))) ≃
    IslandExample.code.SeamLoop (withActive circles IslandExample.others) where
  toFun i := (Fin.cast card_circlesSeamLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_circlesSeamLoop).false x).elim
  left_inv i := (Fin.cast card_circlesSeamLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_circlesSeamLoop).false x).elim

/-- The regions of the two circles in the only hole of the island. -/
def circlesRegion : IslandExample.code.PieceRegion (withActive circles IslandExample.others) → Fin 3
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨0, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024 in
theorem isRegionGluing_circles : IslandExample.code.IsRegionGluing
    (withActive circles IslandExample.others) circlesRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

theorem loops_circles : (IslandExample.code.composite (withActive circles IslandExample.others)
    circlesRegion circlesSeam isRegionGluing_circles).arcs.loops = 2 := by decide +kernel

/-- When the interaction joins one of two circles in the hole to that circle after it and nothing
else, that pair alone is joined. -/
theorem actJoin_hole_circle (i l l' : Fin 2) :
    ActJoin IslandExample.code IslandExample.others circlesRegion circlesSeam isRegionGluing_circles
        circlesRegion circlesSeam isRegionGluing_circles
        (fun x y => x = inl (inr i) ∧ y = inr (inr i))
        (inl (inr (Fin.cast loops_circles.symm l))) (inr (inr (Fin.cast loops_circles.symm l'))) ↔
      l = i ∧ l' = i := by
  have key : ∀ i : Fin 2, (IslandExample.code.loopKind (withActive circles IslandExample.others)
      circlesSeam).symm (inl (inr ⟨0, i⟩)) = Fin.cast loops_circles.symm i := by
    intro i
    fin_cases i <;> exact Fin.ext (by decide +kernel)
  refine ⟨?_, ?_⟩
  · rintro (⟨u, v, z, -, -, -, -⟩ | ⟨x, -, -⟩ | ⟨x, y, ⟨rfl, rfl⟩, hp, hq⟩)
    · rcases z with q | ⟨i, p⟩
      · exact q.elim0
      · fin_cases i
        exact p.elim0
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      · exact j.elim0
      · exact l.elim0
      · exact j.elim0
    · exact ⟨Fin.cast_injective _ ((inr.inj (inl.inj hp)).trans (key i)),
        Fin.cast_injective _ ((inr.inj (inr.inj hq)).trans (key i))⟩
  · rintro ⟨rfl, rfl⟩
    exact .inr (.inr ⟨_, _, ⟨rfl, rfl⟩, congrArg (fun t => inl (inr t)) (key _).symm,
      congrArg (fun t => inr (inr t)) (key _).symm⟩)

open CircleBesideExample in
/-- A closed arc of `D` and a circle in a further hole are each joined after the interaction to
itself alone. -/
theorem actJoin_circles_beside_iff (l l' : Fin 2) :
    ActJoin CircleBesideExample.code others region seam isRegionGluing region seam isRegionGluing
        (fun _ _ => False) (inl (inr (Fin.cast loops_eq.symm l)))
        (inr (inr (Fin.cast loops_eq.symm l'))) ↔ l = l' := by
  refine ⟨?_, ?_⟩
  · rintro (⟨u, v, z, -, -, -, -⟩ | ⟨x, hu, hv⟩ | ⟨x, y, hxy, -, -⟩)
    · rcases z with q | ⟨i, p⟩
      · exact q.elim0
      · fin_cases i <;> exact p.elim0
    · have e := (inl.inj hu).trans (inr.inj hv).symm
      exact Fin.ext (congrArg Fin.val (inr.inj e))
    · exact hxy.elim
  · rintro rfl
    fin_cases l
    · exact .inr (.inl ⟨inr (inl (0 : Fin 1)), by decide +kernel, by decide +kernel⟩)
    · exact .inr (.inl ⟨inr (inr ⟨(0 : Fin 1), (0 : Fin 1)⟩), by decide +kernel, by decide +kernel⟩)

/-- The second crossing of the trefoil in the hole. -/
abbrev holeSecond : Fin (IslandExample.code.composite (withActive BesideExample.trefoil
    IslandExample.others) holeRegion holeSeam isRegionGluing_hole).numCrossings :=
  (holeCrossing BesideExample.trefoil IslandExample.others).symm (inl ⟨1, by decide⟩)

/-- A seam of the interaction may lead to another crossing, as in the second move: with a seam
from the sink at each crossing of the trefoil to the source at the next crossing, the sink at the
first crossing goes to the source at the second. -/
theorem actMate_hole_crossings
    (hd : IsDisoriented (IslandExample.code.composite (withActive BesideExample.trefoil
      IslandExample.others) holeRegion holeSeam isRegionGluing_hole) (fun _ => true) holeFirst)
    (hd' : IsDisoriented (IslandExample.code.composite (withActive BesideExample.trefoil
      IslandExample.others) holeRegion holeSeam isRegionGluing_hole) (fun _ => true) holeSecond) :
    actMate IslandExample.code IslandExample.others holeRegion holeSeam isRegionGluing_hole
        holeRegion holeSeam isRegionGluing_hole (a := fun _ => true) (a' := fun _ => true)
        (Sum.map (fun x => (bif x.2 then finRotate _ x.1 else (finRotate _).symm x.1, !x.2)) id)
        (inl (⟨holeFirst, hd⟩, true)) = inl (⟨holeSecond, hd'⟩, false) := by
  revert hd hd'
  decide +kernel

/-- The first two crossings of the trefoil in the hole are resolved in the disoriented way. -/
theorem isDisoriented_hole :
    IsDisoriented (IslandExample.code.composite (withActive BesideExample.trefoil
      IslandExample.others) holeRegion holeSeam isRegionGluing_hole) (fun _ => true) holeFirst ∧
    IsDisoriented (IslandExample.code.composite (withActive BesideExample.trefoil
      IslandExample.others) holeRegion holeSeam isRegionGluing_hole) (fun _ => true)
      holeSecond := by
  decide +kernel

/-! ### Relabellings -/

/-- A relabelling joins each point before it to exactly one point after it, and each point after it
to exactly one before it. -/
theorem existsUnique_relabelJoin {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) :
    (∀ u, ∃! v, RelabelJoin e r π (inl u) (inr v)) ∧
      ∀ v, ∃! u, RelabelJoin e r π (inl u) (inr v) := by
  constructor
  · intro u
    refine ⟨_, ⟨u, rfl, rfl⟩, ?_⟩
    rintro v ⟨u', hu, hv⟩
    cases inl.inj hu
    exact inr.inj hv
  · rintro (⟨c, k⟩ | l)
    · refine ⟨inl (e.symm c, (show Fin 4 from k) - r (e.symm c)), ⟨_, rfl, congrArg inr
        (congrArg inl (Prod.ext (e.apply_symm_apply c).symm (sub_add_cancel _ _).symm))⟩, ?_⟩
      rintro (⟨c', k'⟩ | l') ⟨u, hu, hv⟩
      · cases inl.inj hu
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (inl.inj (inr.inj hv))
        have h3 : c' = e.symm c := (e.symm_apply_apply c').symm.trans (congrArg e.symm h1.symm)
        subst h3
        exact congrArg inl (Prod.ext rfl (eq_sub_of_add_eq h2.symm))
      · cases inl.inj hu
        exact absurd (inr.inj hv) inl_ne_inr
    · refine ⟨inr (π.symm l), ⟨_, rfl, congrArg inr (congrArg inr (π.apply_symm_apply l).symm)⟩, ?_⟩
      rintro (⟨c', k'⟩ | l') ⟨u, hu, hv⟩
      · cases inl.inj hu
        exact absurd (inr.inj hv) inr_ne_inl
      · cases inl.inj hu
        exact congrArg inr ((π.symm_apply_apply l').symm.trans
          (congrArg π.symm (inr.inj (inr.inj hv)).symm))

/-- Without new names and turns each point is joined to itself. -/
theorem relabelJoin_refl (X : OrientedTangleDiagram []) (u : CodePoint X.toCode) :
    RelabelJoin (X := X) (Y := X) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) (inl u) (inr u) := by
  refine ⟨u, rfl, congrArg inr ?_⟩
  rcases u with ⟨c, k⟩ | l
  · exact congrArg inl (Prod.ext rfl (add_zero k).symm)
  · rfl

/-- A relabelling that turns the crossing `c` by `r c` joins its dart `k` to the dart `k + r c` at
the renumbered crossing alone. -/
theorem relabelJoin_dart_iff {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (c : Fin X.numCrossings) (c' : Fin Y.numCrossings)
    (k k' : ZMod 4) :
    RelabelJoin e r π (inl (inl (c, k))) (inr (inl (c', k'))) ↔
      c' = e c ∧ k' = k + (show ZMod 4 from r c) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hv⟩
    cases inl.inj hu
    exact Prod.ext_iff.1 (inl.inj (inr.inj hv))
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl⟩

/-- The seams of a relabelling lead a mark to the mark of the same kind at the renumbered crossing,
and back. -/
theorem relabelMate_mark {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) {a : Fin X.numCrossings → Bool}
    {a' : Fin Y.numCrossings → Bool} (c : Fin X.numCrossings) (t : Bool)
    (h : IsDisoriented X a c) (h' : IsDisoriented Y a' (e c)) :
    relabelMate e (a := a) (a' := a') (inl (⟨c, h⟩, t)) = inr (⟨e c, h'⟩, t) ∧
      relabelMate e (a := a) (a' := a') (inr (⟨e c, h'⟩, t)) = inl (⟨c, h⟩, t) := by
  refine ⟨?_, ?_⟩
  · simp only [relabelMate, markAt, dif_pos h', Option.map_some, Option.getD_some]
  · simp only [relabelMate, markAt, Equiv.symm_apply_apply, dif_pos h, Option.map_some,
      Option.getD_some]

end ClarkMorrisonWalker.StepSurfaceSanity
