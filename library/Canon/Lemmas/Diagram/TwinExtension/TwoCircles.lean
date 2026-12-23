/-
Interlaced crossings at states with two circles.
-/
import Canon.Lemmas.Diagram.OneCircleInterlacement

/-!
# Interlaced crossings at two circles

Of two crossings that interlace on one circle of a state exactly one differs from the checkerboard
state, so two partners of one crossing do not interlace.  In a diagram joined by dependence a
crossing on one of two circles is joined by interlacing on that circle to one whose split leaves
two crossings between the circles apart.

## Main definitions

* `Diagram.PD.InterlaceOn s a b`: two crossings interlace on one circle of the state.

## Main results

* `Diagram.PD.InterlaceOn.isSelfMeet_toggle`: partners of one crossing do not interlace.
* `Diagram.PD.exists_witness`: a split that three changes merge along different pairs.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- Two crossings that meet one circle of the state each, with ends that alternate: after a change
at the first the second meets two circles. -/
def InterlaceOn (s : D.State) (a b : D.Crossing) : Prop :=
  a ≠ b ∧ D.IsSelfMeet s a ∧ D.IsSelfMeet s b ∧ ¬ D.IsSelfMeet (toggle s a) b

/-- Interlacing is symmetric. -/
theorem InterlaceOn.symm {s : D.State} {a b : D.Crossing} (h : InterlaceOn s a b) :
    InterlaceOn s b a :=
  ⟨h.1.symm, h.2.2.1, h.2.1,
    fun e => h.2.2.2 (((isSelfMeet_square s a b).1 (iff_of_true e h.2.1)).2 h.2.2.1)⟩

/-- Exactly one of two interlacing crossings differs from the checkerboard state. -/
theorem InterlaceOn.eq_checkerState_iff {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) {s : D.State}
    {a b : D.Crossing} (h : InterlaceOn s a b) :
    s a = D.checkerState χ a ↔ s b ≠ D.checkerState χ b := by
  obtain ⟨hne, ha, hb, hab⟩ := h
  refine ⟨fun ea eb => hab ?_, fun eb => by_contra fun ea => ?_⟩
  · refine isSelfMeet_mono h1 h2 eb ((toggle_of_ne s hne.symm).trans eb) (fun k hk => ?_) hb
    rcases eq_or_ne k a with rfl | hka
    · exact absurd ea hk
    · rwa [toggle_of_ne s hka]
  · have eb' : toggle s b b = D.checkerState χ b := by
      rw [toggle_self]
      revert eb
      cases s b <;> cases D.checkerState χ b <;> simp
    refine (isSelfMeet_toggle_self s b).1 ?_ hb
    refine isSelfMeet_mono h1 h2 (s := toggle (toggle s b) a)
      ((toggle_of_ne _ hne.symm).trans eb') eb' (fun k hk => ?_) ?_
    · rcases eq_or_ne k a with rfl | hka
      · rw [toggle_self, toggle_of_ne s hne] at hk
        revert hk ea
        cases s k <;> cases D.checkerState χ k <;> simp
      · rwa [toggle_of_ne _ hka] at hk
    · rw [toggle_comm, isSelfMeet_toggle_self]
      exact hab

/-- **Two partners of one crossing do not interlace.** -/
theorem InterlaceOn.isSelfMeet_toggle {s : D.State} {a b c : D.Crossing}
    (hb : InterlaceOn s a b) (hc : InterlaceOn s a c) (hbc : b ≠ c) :
    D.IsSelfMeet (toggle s b) c := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  by_contra hn
  have eb := hb.eq_checkerState_iff h1 h2
  have ec := hc.eq_checkerState_iff h1 h2
  have e : InterlaceOn s b c := ⟨hbc, hb.2.2.1, hc.2.2.1, hn⟩
  have := e.eq_checkerState_iff h1 h2
  tauto

/-- A crossing between two circles stays between two when a circle splits. -/
theorem not_isSelfMeet_toggle_of_split {s : D.State} {a m : D.Crossing} (ha : D.IsSelfMeet s a)
    (hm : ¬ D.IsSelfMeet s m) : ¬ D.IsSelfMeet (toggle s a) m := fun e => hm <| by
  have h := (dartCircle_toggle_eq_iff (s := toggle s a)
    (fun h => (isSelfMeet_toggle_self s a).1 h ha) (m, 0) (m, 2)).2 (Or.inl e)
  rwa [toggle_toggle] at h

/-- After a split, a merge at a crossing that met two circles before leaves apart the circles at a
crossing that the split separated. -/
theorem not_isSelfMeet_toggle_toggle {s : D.State} {a b m : D.Crossing}
    (ha : D.IsSelfMeet s a) (hb : D.IsSelfMeet s b) (hab : ¬ D.IsSelfMeet (toggle s a) b)
    (hm : ¬ D.IsSelfMeet s m) : ¬ D.IsSelfMeet (toggle (toggle s a) m) b := by
  have hm' := not_isSelfMeet_toggle_of_split ha hm
  have hx : ¬ D.IsSelfMeet (toggle (toggle s a) m) a := by
    rw [toggle_comm, isSelfMeet_toggle_self]
    exact not_not.2 ((dartCircle_toggle_eq_iff hm _ _).2 (Or.inl ha))
  have he : D.dartCircle (toggle (toggle s a) a) (b, 0) =
      D.dartCircle (toggle (toggle s a) a) (b, 2) := by
    rw [toggle_toggle]
    exact hb
  intro hbm
  have keep : ∀ {u v : D.Dart}, D.dartCircle (toggle s a) u = D.dartCircle (toggle s a) v →
      D.dartCircle (toggle (toggle s a) m) u = D.dartCircle (toggle (toggle s a) m) v :=
    fun e => (dartCircle_toggle_eq_iff hm' _ _).2 (Or.inl e)
  rcases (dartCircle_toggle_eq_iff (fun h => (isSelfMeet_toggle_self s a).1 h ha) _ _).1 he with
    e | ⟨e | e, e' | e'⟩
  · exact hab e
  · exact hab (e.trans e'.symm)
  · exact hx ((keep e).symm.trans (hbm.trans (keep e')))
  · exact hx ((keep e').symm.trans (hbm.symm.trans (keep e)))
  · exact hab (e.trans e'.symm)

/-- **A split with two crossings between the circles that it keeps apart**: at two circles of a
diagram joined by dependence, interlacing on a circle leads there. -/
theorem exists_witness (hdep : ∀ a b, Relation.EqvGen D.Dependent a b) {s : D.State}
    (hs : Fintype.card (D.Circle s) = 2) {m₀ : D.Crossing} (hm₀ : ¬ D.IsSelfMeet s m₀)
    {a : D.Crossing} (ha : D.IsSelfMeet s a) :
    ∃ x y, Relation.ReflTransGen (InterlaceOn s) a x ∧ D.IsSelfMeet s x ∧
      ¬ D.IsSelfMeet s y ∧ m₀ ≠ y ∧ ¬ D.IsSelfMeet (toggle (toggle s x) m₀) y := by
  classical
  have hone : Fintype.card (D.Circle (toggle s m₀)) = 1 := by
    rcases card_circle_toggle s m₀ with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hm₀
    · omega
  let K : D.Crossing → Prop := fun x =>
    Relation.ReflTransGen (InterlaceOn s) a x ∧ D.IsSelfMeet s x
  suffices ∃ x y, K x ∧ ¬ K y ∧ x ≠ y ∧ ¬ D.IsSelfMeet (toggle (toggle s m₀) x) y by
    obtain ⟨x, y, hx, hy, hne, hxy⟩ := this
    have hmy : m₀ ≠ y := fun e => by
      subst e
      refine hxy ?_
      rw [toggle_comm, isSelfMeet_toggle_self]
      exact not_isSelfMeet_toggle_of_split hx.2 hm₀
    rw [toggle_comm] at hxy
    refine ⟨x, y, hx.1, hx.2, fun hy' => hy ⟨hx.1.tail ⟨hne, hx.2, hy', fun e => hxy ?_⟩, hy'⟩,
      hmy, hxy⟩
    exact (dartCircle_toggle_eq_iff (not_isSelfMeet_toggle_of_split hx.2 hm₀) _ _).2 (Or.inl e)
  by_contra hno
  push Not at hno
  have key : ∀ b c, Relation.EqvGen
      (fun b c => b ≠ c ∧ ¬ D.IsSelfMeet (toggle (toggle s m₀) b) c) b c → (K b ↔ K c) := by
    intro b c h
    induction h with
    | rel b c h =>
      exact ⟨fun hb => by_contra fun hc => h.2 (hno b c hb hc h.1),
        fun hc => by_contra fun hb =>
          (interlace_symm hone h).2 (hno c b hc hb h.1.symm)⟩
    | refl b => rfl
    | symm b c _ ih => exact ih.symm
    | trans b c d _ _ ih ih' => exact ih.trans ih'
  exact hm₀ ((key a m₀ (eqvGen_interlace hone (hdep a m₀))).1 ⟨.refl, ha⟩).2

end PD

end Diagram
