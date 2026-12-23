/-
The crossings of the surroundings keep their places in placed movies.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.RigidMoves
import Canon.Lemmas.BarNatan.Assembly.Unique.Saddle
import Canon.Lemmas.BarNatan.Assembly.Unique.Step
import Canon.Lemmas.BarNatan.Ends.LinkMovies

/-!
# The crossings of the surroundings

A movie of tangle diagrams is placed into a hole of a larger diagram, between tangle diagrams that
stay as they are.  The steps of the placed movie carry the crossings of these tangle diagrams to
themselves.

## Main definitions and results

* `BarNatan.Exchange.KeepsCrossing.exists_eq`: the crossings that an elementary string interaction
  keeps lie outside its small disk.
* `BarNatan.CarriesCrossing`: a movie of link diagrams carries a crossing to a crossing.
* `BarNatan.TangleContext.IsPlaced.carriesCrossing`: the crossings of the surroundings.
-/

namespace BarNatan

open ArcDiagram OrientedTangleDiagram

/-- **The crossings that an elementary string interaction keeps** lie outside its small disk. -/
theorem Exchange.KeepsCrossing.exists_eq {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀}
    {X Y : OrientedTangleDiagram s} {E : Exchange L L' X Y} {c : Fin X.numCrossings}
    {c' : Fin Y.numCrossings} (h : E.KeepsCrossing c c') (σ : LocalStep L L') :
    ∃ w : E.context.Crossing, E.before.cross ⟨w.1.succ, w.2⟩ = c ∧
      E.after.cross ⟨w.1.succ, w.2⟩ = c' := by
  have key : L'.IsRigid → ∃ w : E.context.Crossing, E.before.cross ⟨w.1.succ, w.2⟩ = c ∧
      E.after.cross ⟨w.1.succ, w.2⟩ = c' := fun hL' =>
    (h.symm.exists_eq_of_isRigid hL').imp fun _ h => h.symm
  cases σ with
  | r1 b a => exact h.exists_eq_of_isRigid (isRigid_kink b a)
  | r1Inv b a => exact key (isRigid_kink b a)
  | r2 a c => exact h.exists_eq_of_isRigid (isRigid_bigon a c)
  | r2Inv a c => exact key (isRigid_bigon a c)
  | r3 h' a b c => exact h.exists_eq_of_isRigid (isRigid_triangle h' a b c)
  | r3Inv h' a b c => exact h.exists_eq_of_isRigid (isRigid_triangle' h' a b c)
  | birth b => exact h.exists_eq_of_isRigid isRigid_circles
  | death b => exact key isRigid_circles
  | saddle a => exact h.exists_eq_of_two rfl (eq_or_eq_turnback a)

/-- A step of a movie carries a dart of the crossing `c` to a dart of the crossing `c'`. -/
def StepCarriesCrossing {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y)
    (c : Fin X.1.numCrossings) (c' : Fin Y.1.numCrossings) : Prop :=
  ∃ p p', s.dart (c, p) (c', p')

/-- The steps of a movie, one after the other, carry the crossing `c` of its first diagram to the
crossing `c'` of its last one. -/
def CarriesCrossing {X : Σ P : Diagram.PD, P.Orientation} :
    ∀ {Y : Σ P : Diagram.PD, P.Orientation}, Knot.Movie X Y →
      Fin X.1.numCrossings → Fin Y.1.numCrossings → Prop
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, c, c' => c = c'
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s, c, c' =>
    ∃ b, CarriesCrossing m c b ∧ StepCarriesCrossing s b c'

section Step

variable {X Y A B : OrientedTangleDiagram []}

/-- A relabelling carries a crossing to the same crossing under its new number. -/
theorem stepCarriesCrossing_relabel (R : X.Renaming Y) {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y R.cross R.turn π) (c : Fin X.numCrossings) :
    StepCarriesCrossing (MovieStep.relabel R.cross R.turn π h).toKnot c (R.cross c) :=
  ⟨(0 : Fin 4), (0 + R.turn c : Fin 4), rfl⟩

/-- A step carries a crossing whose darts are kept. -/
theorem stepCarriesCrossing_of_common {τ : MovieStep X Y} {c : Fin X.numCrossings}
    {c' : Fin Y.numCrossings} {r : Fin 4}
    (h : ∀ p : Fin 4, X.start (Sum.inr ⟨c, p⟩) = Y.start (Sum.inr ⟨c', p + r⟩) ∧
      τ.toTangle.Common (Curves.thru (Sum.inr ⟨c, p⟩)) (Curves.thru (Sum.inr ⟨c', p + r⟩))) :
    StepCarriesCrossing τ.toKnot c c' := by
  cases τ with
  | relabel e r π h' =>
    obtain ⟨R, rfl, rfl, hπ⟩ := h'.exists_renaming
    obtain ⟨hs, h1⟩ := h 0
    rw [MovieStep.toTangle, TangleStep.common_eq (K := fun u v => R.strand u = v)
      (TangleStep.keeps_relabel_iff R h' hπ), R.strand_thru] at h1
    obtain rfl : R.cross c = c' := congrArg Sigma.fst
      (Sum.inr_injective (Y.eq_of_thru_eq h1 ((R.start_relabel _).trans hs)))
    exact stepCarriesCrossing_relabel R h' c
  | @act _ s₀ _ D L L' σ T _ J ν hJ _ J' ν' hJ' =>
    let E : Exchange L L' (D.composite (withActive L T) J ν hJ)
        (D.composite (withActive L' T) J' ν' hJ') :=
      ⟨⟨_, _, D, T⟩, ⟨_, D.compositeAssembly (withActive L T) J ν hJ, Renaming.refl _⟩,
        ⟨_, D.compositeAssembly (withActive L' T) J' ν' hJ', Renaming.refl _⟩,
        D.isOrdered_compositeAssembly _ J ν hJ, D.isOrdered_compositeAssembly _ J' ν' hJ'⟩
    have hE : E.KeepsCrossing c c' := by
      refine ⟨r, fun p => ⟨(h p).1, (E.keeps_iff_of_act (R := Renaming.refl _)
        (fun _ => rfl) _ _).2 ⟨_, _, rfl, ?_, rfl⟩⟩⟩
      have h1 := (h p).2
      rw [MovieStep.toTangle,
        TangleStep.common_eq (TangleStep.keeps_act_iff D σ T J ν hJ J' ν' hJ')] at h1
      exact h1
    obtain ⟨w, rfl, rfl⟩ := hE.exists_eq σ
    exact ⟨0, 0, Or.inl ⟨w.1, w.2, rfl, rfl, rfl⟩⟩

/-- **A step between two relabellings** carries a crossing whose darts are kept. -/
theorem exists_stepCarriesCrossing {ρ : MovieStep X A} {τ : MovieStep A B} {ρ' : MovieStep B Y}
    (hρ : ρ.toTangle.interaction = none) (hρ' : ρ'.toTangle.interaction = none)
    {c : Fin X.numCrossings} {c' : Fin Y.numCrossings}
    (hs : ∀ p, X.start (Sum.inr ⟨c, p⟩) = Y.start (Sum.inr ⟨c', p⟩))
    (hK : ∀ p, ∃ b b', ρ.toTangle.Common (Curves.thru (Sum.inr ⟨c, p⟩)) b ∧
      τ.toTangle.Common b b' ∧ ρ'.toTangle.Common b' (Curves.thru (Sum.inr ⟨c', p⟩))) :
    ∃ b b', StepCarriesCrossing ρ.toKnot c b ∧ StepCarriesCrossing τ.toKnot b b' ∧
      StepCarriesCrossing ρ'.toKnot b' c' := by
  cases ρ with
  | act => exact nomatch hρ
  | relabel e r π h =>
  cases ρ' with
  | act => exact nomatch hρ'
  | relabel e' r' π' h' =>
  obtain ⟨R, rfl, rfl, hπ⟩ := h.exists_renaming
  obtain ⟨Q, rfl, rfl, hπ'⟩ := h'.exists_renaming
  obtain ⟨d, rfl⟩ := Q.cross.surjective c'
  refine ⟨R.cross c, d, stepCarriesCrossing_relabel R h c,
    stepCarriesCrossing_of_common (r := -R.turn c - Q.turn d) fun p => ?_,
    stepCarriesCrossing_relabel Q h' d⟩
  obtain ⟨q, rfl⟩ : ∃ q, q + R.turn c = p := ⟨p - R.turn c, sub_add_cancel _ _⟩
  have hq : q + R.turn c + (-R.turn c - Q.turn d) + Q.turn d = q := by abel
  have h1 : TangleDiagram.relabel Q.cross Q.turn
      (Sum.inr ⟨d, q + R.turn c + (-R.turn c - Q.turn d)⟩) = Sum.inr ⟨Q.cross d, q⟩ :=
    congrArg (fun q : Fin 4 => (Sum.inr ⟨Q.cross d, q⟩ :
      ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0)) hq
  obtain ⟨b, b', hb, hτ, hb'⟩ := hK q
  rw [MovieStep.toTangle, TangleStep.common_eq (K := fun u v => R.strand u = v)
    (TangleStep.keeps_relabel_iff R h hπ), R.strand_thru] at hb
  rw [MovieStep.toTangle, TangleStep.common_eq (K := fun u v => Q.strand u = v)
    (TangleStep.keeps_relabel_iff Q h' hπ'), ← h1, ← Q.strand_thru] at hb'
  refine ⟨(R.start_relabel (Sum.inr ⟨c, q⟩)).trans ((hs q).trans ?_), ?_⟩
  · rw [← Q.start_relabel, h1]
  · rw [← Q.bijective.1 hb']
    exact hb ▸ hτ

end Step

namespace TangleContext

variable {s s' : List Bool}

/-- The number of a crossing of the surroundings in the composite diagram. -/
def crossing (E : TangleContext s s') (X : OrientedTangleDiagram s) (w : E.Crossing) :
    Fin (E.fill X).numCrossings :=
  finSigmaFinEquiv (n := fun i => (withActive X E.piece i).numCrossings) ⟨w.1.succ, w.2⟩

variable {E : TangleContext s []}

/-- **The crossings of the surroundings** are carried to themselves by every movie that is placed
between them. -/
theorem IsPlaced.carriesCrossing {X Y : OrientedTangleDiagram s} {m : TangleMovie X Y}
    {M : Movie (E.fill X) (E.fill Y)} (h : E.IsPlaced m M.toTangle) (w : E.Crossing) :
    CarriesCrossing M.toKnot (E.crossing X w) (E.crossing Y w) := by
  generalize hM : M.toTangle = M' at h
  induction h with
  | nil =>
    obtain rfl : M = Movie.nil _ := (Movie.bijective_toTangle _ _).1 hM
    rfl
  | @snoc Y Z m M' h t A B ρ τ ρ' hρ hτ hρ' hK ih =>
    obtain ⟨M', rfl⟩ := (Movie.bijective_toTangle _ _).2 M'
    obtain ⟨ρ, rfl⟩ := (MovieStep.bijective_toTangle _ _).2 ρ
    obtain ⟨τ, rfl⟩ := (MovieStep.bijective_toTangle _ _).2 τ
    obtain ⟨ρ', rfl⟩ := (MovieStep.bijective_toTangle _ _).2 ρ'
    obtain rfl : M = ((M'.snoc ρ).snoc τ).snoc ρ' := (Movie.bijective_toTangle _ _).1 hM
    let P := E.arcs.compositeAssembly (withActive Y E.piece) (E.region Y) (E.seam Y)
      (E.isRegionGluing Y)
    let P' := E.arcs.compositeAssembly (withActive Z E.piece) (E.region Z) (E.seam Z)
      (E.isRegionGluing Z)
    have hs : ∀ p, (E.fill Y).start (Sum.inr ⟨E.crossing Y w, p⟩) =
        (E.fill Z).start (Sum.inr ⟨E.crossing Z w, p⟩) := fun p =>
      (P.start_cross ⟨w.1.succ, w.2⟩ p).trans (P'.start_cross ⟨w.1.succ, w.2⟩ p).symm
    obtain ⟨b, b', h1, h2, h3⟩ := exists_stepCarriesCrossing (τ := τ) hρ hρ' hs fun p => by
      obtain ⟨v, v', h1, h2, h3⟩ := (hK (Sum.inl (Sum.inr ⟨E.crossing Y w, p⟩))
        (Sum.inl (Sum.inr ⟨E.crossing Z w, p⟩))).2 (Or.inr ⟨w.1.succ,
          Sum.inl (Sum.inr ⟨w.2, p⟩), Sum.inl (Sum.inr ⟨w.2, p⟩), rfl,
          (E.arcs.isPart_inr_iff _ _ _ (E.isRegionGluing Y) _ _ _).2 (P.inner_dart w.1.succ w.2 p),
          (E.arcs.isPart_inr_iff _ _ _ (E.isRegionGluing Z) _ _ _).2
            (P'.inner_dart w.1.succ w.2 p)⟩)
      exact ⟨_, _, ⟨_, v, h1, rfl, rfl⟩, ⟨v, v', h2, rfl, rfl⟩, ⟨v', _, h3, rfl, rfl⟩⟩
    exact ⟨b', ⟨b, ⟨_, ih rfl, h1⟩, h2⟩, h3⟩

end TangleContext

end BarNatan
