/-
The movie in which a ring passes through a ring, read on frames with the rings side by side.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.RelabelledFrame
import Canon.Lemmas.BarNatan.RingThroughRing.Movie
import Canon.Lemmas.BarNatan.RingsApart.Exchange
import Canon.Lemmas.BarNatan.RingsApart.Marking
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.Knot.Cobordism.LevelTrack

/-!
# What the codes of a movie do not see

In the movie `AdditionalLemmas.Rings.through` a small ring leaves a large one over it and comes back
under it.  The codes of its diagrams do not know that the small ring lies inside the large one.  Two
rings side by side show the same codes: one is pushed over the other one and pulled back, they
change places, and the same happens on the way back.  So the codes alone would allow that the movie
presents the product of two rings with an interval.

## Main results

* `AdditionalLemmas.Rings.exists_represents_through`.
-/

open BarNatan OrientedTangleDiagram Diagram Knot
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Rings

section Isotopy

variable {n n₀ n₁ : ℕ} {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The surface of a family of links, there and back, is isotopic to the product cobordism. -/
theorem isotopicB_there_back {m : ℕ} {E : LinkCobordism L₀ L₁}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier) :
    (E.stack E.reverse).IsotopicB (.cylinder L₀) := by
  obtain ⟨_, _, hf⟩ := LinkCobordism.isTrack_of_levels hs h
  exact (FloerLinks.Ball.isotopicB_stack_reverse hf).symm

/-- After a cobordism, the way there, a rest and the way back may be left out. -/
theorem isotopicB_rest {E : LinkCobordism L₀ L₁} (h : (E.stack E.reverse).IsotopicB (.cylinder L₀))
    (S : LinkCobordism K L₀) : (((S.stack E).stack (.cylinder L₁)).stack E.reverse).IsotopicB S :=
  FurtherTheory.isotopicB_compose
    ((LinkCobordism.isotopic_stack_cylinder (S.stack E)).symm.stack_left E.reverse)
    (FurtherTheory.isotopicB_compose (LinkCobordism.isotopic_stack_assoc S E E.reverse)
      (FurtherTheory.isotopicB_compose (h.stack_right S)
        (LinkCobordism.isotopic_stack_cylinder S).symm))

end Isotopy

section Relabel

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- A code of the finger and the ring remains one under a relabelling, and nothing moves. -/
theorem exists_isShownBy_relabel (h : X.IsRelabelling Y e r π) {a hm l} : ∃ a' hm' l',
    (BarNatan.MovieStep.relabel e r π h).toKnot.IsShownBy
      (fingerFrame (fun d => fingerCurve (X.toCode.1.isOver d)) a hm l)
      (fingerFrame (fun d => fingerCurve (Y.toCode.1.isOver d)) a' hm' l')
      (.cylinder (bigonFamily 1)) := by
  have key : ∃ c a' hm' l', (c = fun d => fingerCurve (Y.toCode.1.isOver d)) ∧
      (BarNatan.MovieStep.relabel e r π h).toKnot.IsShownBy
        (fingerFrame (fun d => fingerCurve (X.toCode.1.isOver d)) a hm l)
        (fingerFrame c a' hm' l') (.cylinder (bigonFamily 1)) := by
    refine ⟨_, _, _, _, ?_, Frame.isShownBy_rename h.isIsoVia h.out_dartEquiv π _ rfl
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => id) fun _ _ => id⟩
    funext d
    obtain ⟨d, rfl⟩ := h.isIsoVia.dartEquiv.surjective d
    exact congrArg fingerCurve ((congrArg X.toCode.1.isOver
      (h.isIsoVia.dartEquiv.symm_apply_apply d)).trans (h.isIsoVia.isOver_dartEquiv d).symm)
  obtain ⟨_, a', hm', l', rfl, h'⟩ := key
  exact ⟨a', hm', l', h'⟩

end Relabel

section Through

set_option synthInstance.maxSize 1024

variable (a c : Bool) (o : Fin 3)

/-- The first ring, which is moved over the other one, is the second component of the link. -/
def place : Fin (apart a c o).toCode.1.loops ≃ Fin 2 :=
  (finCongr (loops_apart a c o)).trans (Equiv.swap 0 1)

/-- The two rings side by side. -/
abbrev besideFrame : Frame (apart a c o).toCode :=
  apartFrame (numCrossings_apart a c o) (place a c o)

instance (j d) : Decidable ((cross a c o).toKnot.loopDart j d) := by
  show Decidable (ArcDiagram.LoopOnStrand _ _ _ _ _ _ _)
  unfold ArcDiagram.LoopOnStrand
  infer_instance

instance (d j) : Decidable ((separate a c o).toKnot.dartLoop d j) := by
  show Decidable (ArcDiagram.LoopOnStrand _ _ _ _ _ _ _)
  unfold ArcDiagram.LoopOnStrand
  infer_instance

theorem loopDart_cross : ∀ j d, (cross a c o).toKnot.loopDart j d ↔
    fingerCurve ((crossed a c o).toCode.1.isOver d) = place a c o j := by
  revert a c o
  decide +kernel

theorem dartLoop_separate : ∀ d j, (separate a c o).toKnot.dartLoop d j ↔
    fingerCurve ((crossed a c o).toCode.1.isOver d) = place a c o j := by
  revert a c o
  decide +kernel

/-- **The codes allow a ring to pass through a ring without anything having happened.** -/
theorem exists_represents_through : ∃ (F : Frame (apart false false 0).toCode)
    (J : List (Σ Z : Σ P : PD, P.Orientation, Frame Z)) (S : LinkCobordism F.link F.link),
    through.toKnot.Represents F J F S ∧ S.IsotopicB (.cylinder F.link) := by
  have hm := isMarking_finger (crossed false false 0).toCode.1 (crossed false false 0).toCode.2
    (fun c => c.1 == 1) (by decide +kernel) (loops_crossed _ _ _) (by decide +kernel)
    (by decide +kernel)
  obtain ⟨a₁, hm₁, l₁, h₁⟩ : ∃ a' hm' l', turn.toKnot.IsShownBy (fingerFrame _ _ hm
    ((finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm)) (fingerFrame _ a' hm' l') _ :=
    exists_isShownBy_relabel _
  obtain ⟨a₂, hm₂, l₂, h₂⟩ : ∃ a' hm' l', turnBack.toKnot.IsShownBy (fingerFrame _ _ hm₁ l₁)
    (fingerFrame _ a' hm' l') _ := exists_isShownBy_relabel _
  let F := besideFrame
  obtain ⟨_, r₁⟩ := ((Knot.Movie.represents_nil (F _ _ _) _ [] _).2
    ⟨rfl, rfl, FurtherTheory.isotopicB_self _⟩).snoc (isShownBy_finger (hm := hm)
      (l := (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm) (loops_crossed _ _ _) rfl
        (loopDart_cross _ _ _))
  obtain ⟨_, r₂⟩ := r₁.snoc h₁
  obtain ⟨_, r₃⟩ := r₂.snoc (G := F _ _ _)
    (isShownBy_finger_reverse (loops_crossed _ _ _) rfl (dartLoop_separate _ _ _))
  obtain ⟨_, r₄⟩ := r₃.snoc (s := exchange.toKnot) (G := F _ _ _)
    (isShownBy_exchange rfl (by
      show ∀ j j', renumber 2 _ _ (Equiv.swap 0 1) j = j' ↔ _
      decide +kernel))
  obtain ⟨_, r₅⟩ := r₄.snoc (isShownBy_finger (hm := hm₁) (l := l₁) (loops_crossed _ _ _) rfl
    (loopDart_cross _ _ _))
  obtain ⟨_, r₆⟩ := r₅.snoc h₂
  obtain ⟨_, r₇⟩ := r₆.snoc (G := F _ _ _)
    (isShownBy_finger_reverse (loops_crossed _ _ _) rfl (dartLoop_separate _ _ _))
  obtain ⟨J, r₈⟩ := r₇.snoc (s := exchangeNested.toKnot) (G := F _ _ _)
    (isShownBy_exchange_reverse rfl (by
      show ∀ j j', renumber 2 _ _ (Equiv.swap 0 1) j = j' ↔ _
      decide +kernel))
  have hE := isotopicB_there_back (E := bigonTrace) contDiff_bigonFamily fun _ _ _ => Iff.rfl
  have hR := isotopicB_there_back (E := exchangeTrace) contDiff_exchangeFamily fun _ _ _ => Iff.rfl
  refine ⟨_, J, _, r₈, FurtherTheory.isotopicB_compose ((isotopicB_rest hE _).stack_left _) ?_⟩
  exact FurtherTheory.isotopicB_compose (LinkCobordism.isotopic_stack_assoc _ _ _)
    (FurtherTheory.isotopicB_compose (hR.stack_right _) (FurtherTheory.isotopicB_compose
      (LinkCobordism.isotopic_stack_cylinder _).symm (isotopicB_rest hE _)))

end Through

end AdditionalLemmas.Rings

end
