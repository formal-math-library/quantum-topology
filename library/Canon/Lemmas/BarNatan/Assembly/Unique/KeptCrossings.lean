/-
Crossings whose darts an exchange keeps lie outside its small disk.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.Rigid

/-!
# Crossings that an exchange keeps

An exchange of the tangle diagram in a small disk keeps the crossings outside with their darts.  If
one of the two tangle diagrams is rigid, or if they consist of two strands without crossings, no
other crossing is kept.

## Main definitions and results

* `BarNatan.Exchange.KeepsCrossing`: the four darts of a crossing are kept.
* `BarNatan.Exchange.keepsCrossing_cross`: the crossings outside the small disk are kept.
* `BarNatan.Exchange.KeepsCrossing.exists_eq_of_isRigid`,
  `BarNatan.Exchange.KeepsCrossing.exists_eq_of_two`: no others are.
-/

namespace BarNatan

open ArcDiagram

/-- Two strands leave a crossing. -/
theorem OrientedTangleDiagram.exists_start {s : List Bool} (X : OrientedTangleDiagram s)
    (c : Fin X.numCrossings) :
    ∃ p q : Fin 4, p ≠ q ∧ X.start (Sum.inr ⟨c, p⟩) = true ∧ X.start (Sum.inr ⟨c, q⟩) = true := by
  have key : ∀ p : Fin 4, ∃ q : Fin 4, (q = p ∨ q = p + 2) ∧
      X.start (Sum.inr ⟨c, q⟩) = true := fun p => by
    cases h : X.start (Sum.inr ⟨c, p⟩)
    · exact ⟨p + 2, Or.inr rfl, (X.start_opp c p).trans (by rw [h]; rfl)⟩
    · exact ⟨p, Or.inl rfl, h⟩
  obtain ⟨p, hp, h1⟩ := key 0
  obtain ⟨q, hq, h2⟩ := key 1
  refine ⟨p, q, ?_, h1, h2⟩
  clear h1 h2 key
  revert p q
  decide

namespace Exchange

variable {s₀ s : List Bool} {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s}
  {E F : Exchange L L' X Y}

/-- The curves at the ends of a rigid tangle diagram are kept in one way. -/
theorem rest_injective_of_isRigid (hL : L.IsRigid) : Function.Injective E.before.rest := by
  refine E.before.isGlued_rest.injective_left fun q q' hq => ?_
  rcases Curves.eq_or_eq_of_thru L.arcs.pair_pair hq with h1 | h1
  · exact (Sum.inl_injective h1).symm
  · obtain ⟨x, hx⟩ := hL.exists_dart q
    exact nomatch h1.trans hx

variable {c : Fin X.numCrossings} {c' : Fin Y.numCrossings}

variable (E c c') in
/-- The exchange keeps the darts of the crossing `c`, which are the darts of `c'` after it. -/
def KeepsCrossing : Prop :=
  ∃ r : Fin 4, ∀ p, X.start (Sum.inr ⟨c, p⟩) = Y.start (Sum.inr ⟨c', p + r⟩) ∧
    E.Keeps (Curves.thru (Sum.inr ⟨c, p⟩)) (Curves.thru (Sum.inr ⟨c', p + r⟩))

variable (E) in
/-- **The crossings outside the small disk** are kept. -/
theorem keepsCrossing_cross (w : E.context.Crossing) :
    E.KeepsCrossing (E.before.cross ⟨w.1.succ, w.2⟩) (E.after.cross ⟨w.1.succ, w.2⟩) := by
  refine ⟨-E.before.turn ⟨w.1.succ, w.2⟩ + E.after.turn ⟨w.1.succ, w.2⟩, fun p => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ q, q + E.before.turn ⟨w.1.succ, w.2⟩ = p := ⟨p - _, sub_add_cancel _ _⟩
  rw [← add_assoc, add_neg_cancel_right]
  exact ⟨(E.before.start_dart w.1.succ ⟨w.2, p⟩).trans (E.after.start_dart w.1.succ ⟨w.2, p⟩).symm,
    _, E.before.rest_dartStrand w p, E.after.rest_dartStrand w p⟩

namespace KeepsCrossing

/-- The exchange backwards keeps the same crossings. -/
theorem symm (h : E.KeepsCrossing c c') : E.symm.KeepsCrossing c' c := by
  obtain ⟨r, h⟩ := h
  refine ⟨-r, fun p => ?_⟩
  have h1 := h (p + -r)
  rw [neg_add_cancel_right] at h1
  exact ⟨h1.1.symm, (keeps_symm _ _).2 h1.2⟩

/-- Exchanges that keep the same curves keep the same crossings. -/
theorem congr (h : E.KeepsCrossing c c') (hk : ∀ u v, E.Keeps u v ↔ F.Keeps u v) :
    F.KeepsCrossing c c' :=
  h.imp fun _ h p => ⟨(h p).1, (hk _ _).1 (h p).2⟩

/-- A crossing outside the small disk is found after the exchange by the curve at one dart. -/
theorem cross_after_eq {w : E.context.Crossing} {p p' : Fin 4}
    (hs : X.start (Sum.inr (E.before.dart w.1.succ ⟨w.2, p⟩)) = Y.start (Sum.inr ⟨c', p'⟩))
    (h : E.after.rest (E.context.dartStrand w p) = Curves.thru (Sum.inr ⟨c', p'⟩)) :
    E.after.cross ⟨w.1.succ, w.2⟩ = c' :=
  congrArg Sigma.fst <| Sum.inr_injective <|
    Y.eq_of_thru_eq ((E.after.rest_dartStrand w p).symm.trans h) <|
      (E.after.start_dart w.1.succ ⟨w.2, p⟩).trans <|
        (E.before.start_dart w.1.succ ⟨w.2, p⟩).symm.trans hs

/-- A crossing that is kept when a rigid tangle diagram is exchanged lies outside the small disk. -/
theorem exists_eq_of_isRigid (h : E.KeepsCrossing c c') (hL : L.IsRigid) :
    ∃ w : E.context.Crossing, E.before.cross ⟨w.1.succ, w.2⟩ = c ∧
      E.after.cross ⟨w.1.succ, w.2⟩ = c' := by
  obtain ⟨r, h⟩ := h
  obtain ⟨⟨i, d⟩, rfl⟩ := E.before.cross.surjective c
  cases i using Fin.cases with
  | zero =>
    obtain ⟨p, x, hx⟩ := hL.exists_arc d
    obtain ⟨o, ho, -⟩ := (h (p + E.before.turn ⟨0, d⟩)).2
    refine absurd ⟨o, ho.trans (E.before.inner_thru 0 ⟨d, p⟩).symm⟩
      (notMem_range_rest (E := E) (F := E) (fun _ _ => Iff.rfl) fun q hq => ?_)
    rcases Curves.eq_or_eq_of_thru L.arcs.pair_pair hq with h1 | h1
    · exact nomatch h1
    · exact nomatch hx.symm.trans ((congrArg L.arcs.pair h1).trans (L.arcs.pair_pair _))
  | succ j =>
    obtain ⟨hs, o, ho, ho'⟩ := h (0 + E.before.turn ⟨j.succ, d⟩)
    obtain rfl := rest_injective_of_isRigid hL (ho.trans (E.before.rest_dartStrand ⟨j, d⟩ 0).symm)
    exact ⟨⟨j, d⟩, rfl, cross_after_eq hs ho'⟩

/-- A crossing that is kept when two strands without crossings are exchanged lies outside the small
disk. -/
theorem exists_eq_of_two (h : E.KeepsCrossing c c') (hL : L.numCrossings = 0)
    (hc : ∀ c₁ c₂ c₃ : L'.Strand, c₁ ≠ c₂ → c₃ = c₁ ∨ c₃ = c₂) :
    ∃ w : E.context.Crossing, E.before.cross ⟨w.1.succ, w.2⟩ = c ∧
      E.after.cross ⟨w.1.succ, w.2⟩ = c' := by
  obtain ⟨r, h⟩ := h
  obtain ⟨⟨i, d⟩, rfl⟩ := E.before.cross.surjective c
  cases i using Fin.cases with
  | zero => exact Fin.elim0 (hL ▸ d)
  | succ j =>
    refine ⟨⟨j, d⟩, rfl, ?_⟩
    by_cases h1 : ∃ p, E.before.rest (E.context.dartStrand ⟨j, d⟩ p) ∉
        Set.range fun c => E.before.inner ⟨0, c⟩
    · obtain ⟨p, hp⟩ := h1
      obtain ⟨hs, o, ho, ho'⟩ := h (p + E.before.turn ⟨j.succ, d⟩)
      have h2 := ho.trans (E.before.rest_dartStrand ⟨j, d⟩ p).symm
      obtain rfl := E.before.isGlued_rest.eq_of_notMem_range h2 (h2 ▸ hp)
      exact cross_after_eq hs ho'
    · have h2 : ∀ o p, E.before.rest o = E.before.rest (E.context.dartStrand ⟨j, d⟩ p) →
          ∃ c, E.after.inner ⟨0, c⟩ = E.after.rest o := fun o p ho =>
        E.before.isGlued_rest.mem_range_of_mem_range E.after.isGlued_rest
          (ho ▸ not_not.1 fun h => h1 ⟨p, h⟩)
      obtain ⟨p, q, hpq, hp, hq⟩ := (E.context.piece j).exists_start d
      obtain ⟨p', -, -, hp', -⟩ := Y.exists_start c'
      obtain ⟨hs, o, ho, ho'⟩ := h (p' - r)
      rw [sub_add_cancel] at hs ho'
      obtain ⟨c₁, hc₁⟩ := h2 _ p rfl
      obtain ⟨c₂, hc₂⟩ := h2 _ q rfl
      obtain ⟨c₃, hc₃⟩ := h2 o (p' - r - E.before.turn ⟨j.succ, d⟩) (ho.trans (by
        rw [E.before.rest_dartStrand, sub_add_cancel]))
      have key : ∀ {p : Fin 4}, (E.context.piece j).start (Sum.inr ⟨d, p⟩) = true →
          E.after.inner ⟨0, c₃⟩ = E.after.rest (E.context.dartStrand ⟨j, d⟩ p) →
            E.after.cross ⟨j.succ, d⟩ = c' := fun {p} hp h =>
        cross_after_eq (w := ⟨j, d⟩) (p := p) (p' := p')
          ((E.before.start_dart j.succ ⟨d, p⟩).trans (hp.trans hp'.symm))
          (h.symm.trans (hc₃.trans ho'))
      refine (hc c₁ c₂ c₃ ?_).elim (fun h => key hp (h ▸ hc₁)) fun h => key hq (h ▸ hc₂)
      rintro rfl
      have h5 := Y.eq_of_thru_eq ((E.after.rest_dartStrand ⟨j, d⟩ p).symm.trans
        (hc₁.symm.trans (hc₂.trans (E.after.rest_dartStrand ⟨j, d⟩ q))))
        ((E.after.start_dart j.succ ⟨d, p⟩).trans (hp.trans
          (hq.symm.trans (E.after.start_dart j.succ ⟨d, q⟩).symm)))
      exact hpq (add_right_cancel (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h5)).2))

end KeepsCrossing

end Exchange

end BarNatan
