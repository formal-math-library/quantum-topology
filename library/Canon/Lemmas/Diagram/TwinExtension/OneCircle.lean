/-
States of twins with one circle.
-/
import Canon.Lemmas.Diagram.TwinExtension.Good
import Canon.Lemmas.Diagram.OneCircleInterlacement

/-!
# States of twins with one circle

A diagram in one piece has a state with one circle, and twins of a diagram joined by dependence
are joined by dependence.  So at a state with one circle of the twins interlacement joins all
crossings, and some interlaced pair at such a state has both `0`-smoothings.

## Main results

* `Diagram.PD.exists_card_circle_eq_one`: a state with one circle.
* `Diagram.PD.Twins.eqvGen_dependent`: the twins are joined by dependence.
* `Diagram.PD.Twins.exists_bottom`: interlaced `0`-smoothings at one circle.
-/

namespace Diagram

namespace PD

variable {D E : PD}

/-- **A diagram in one piece with a crossing has a state with one circle.** -/
theorem exists_card_circle_eq_one (D : PD) (hl : D.loops = 0) (hD : ∀ a b, D.Joined a b)
    (hn : 0 < D.numCrossings) : ∃ s : D.State, Fintype.card (D.Circle s) = 1 := by
  obtain ⟨s, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset D.State)
    (fun s => Fintype.card (D.Circle s)) ⟨fun _ => false, Finset.mem_univ _⟩
  have hall : ∀ c, D.IsSelfMeet s c := fun c => by
    rcases card_circle_toggle s c with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · have := hmin (toggle s c) (Finset.mem_univ _)
      omega
  have hone : ∀ A B : D.Circle s, A = B := fun A B => by
    induction D.eqvGen_meetAlong_univ hl hD s A B with
    | rel A B h =>
      obtain ⟨c, -, rfl, rfl⟩ := h
      exact hall c
    | refl A => rfl
    | symm A B _ ih => exact ih.symm
    | trans A B C _ _ ih ih' => exact ih.trans ih'
  exact ⟨s, Fintype.card_eq_one_iff.2
    ⟨D.dartCircle s (⟨0, hn⟩, 0), fun A => hone A _⟩⟩

namespace Twins

variable (T : Twins D E)

/-- **The twins of a diagram joined by dependence are joined by dependence.** -/
theorem eqvGen_dependent
    (hdep : ∀ a b, D.Dependent a b → E.Dependent (T.knob a 1) (T.knob b 1))
    (hknob : ∀ c k, Relation.EqvGen E.Dependent (T.knob c 1) (T.knob c k))
    (hD : ∀ a b, Relation.EqvGen D.Dependent a b) (e e' : E.Crossing) :
    Relation.EqvGen E.Dependent e e' := by
  obtain ⟨c, k, rfl⟩ := T.exists_knob e
  obtain ⟨c', k', rfl⟩ := T.exists_knob e'
  have key : ∀ {a b}, Relation.EqvGen D.Dependent a b →
      Relation.EqvGen E.Dependent (T.knob a 1) (T.knob b 1) := by
    intro a b h
    induction h with
    | rel a b h => exact Relation.EqvGen.rel _ _ (hdep a b h)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
  exact (Relation.EqvGen.symm _ _ (hknob c k)).trans _ _ _
    ((key (hD c c')).trans _ _ _ (hknob c' k'))

include T in
/-- **Interlaced `0`-smoothings at a state of the twins with one circle.** -/
theorem exists_bottom {s : D.State} (hs : Fintype.card (D.Circle s) = 1) {a b : D.Crossing}
    (hne : a ≠ b) (hab : ¬ D.IsSelfMeet (toggle s a) b) :
    ∃ (u : E.State) (x y : E.Crossing), u x = false ∧ u y = false ∧
      Fintype.card (E.Circle u) = 1 ∧ x ≠ y ∧ ¬ E.IsSelfMeet (toggle u x) y := by
  let k : D.Crossing → Fin 4 := fun c => if s c = true then 2 else 1
  have hk : ∀ c, (k c).castSucc = faceModes s c := fun c => by
    simp only [k, faceModes]
    split <;> rfl
  obtain ⟨i, hi, hs', -⟩ := T.exists_step (faceModes s) (Or.inl (hk a))
  refine ⟨T.state (faceModes s), T.knob a (k a), T.knob b (k b), by simp [T.state_knob, hk],
    by simp [T.state_knob, hk], ?_,
    fun e => hne (congrArg Prod.fst (T.knob_bijective.1 (a₁ := (a, k a)) (a₂ := (b, k b)) e)), ?_⟩
  · rw [(T.sameCircles_state _).card_eq, modeSmoothings_faceModes, hs]
  · have hb : (k b).castSucc = Function.update (faceModes s) a i b := by
      rw [Function.update_of_ne hne.symm, hk]
    rw [← hi, T.isSelfMeet_knob_iff _ (Or.inl hb), hs', modeSmoothings_faceModes]
    exact hab

end Twins

end PD

end Diagram
