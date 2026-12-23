/-
States of twins that keep a merge out and a split in at every crossing that separates circles.
-/
import Canon.Lemmas.Diagram.TwinExtension.Exists
import Canon.Lemmas.Diagram.TreeState

/-!
# Good states of twins

In a diagram with twins at every crossing a mode at a crossing changes one knob forwards and one
backwards, both with the behaviour of the crossing, and closes a circle at the others.  The good
states are those of modes below the last, in the first and fourth only at crossings that meet one
circle.  A merge from a good state is a change of mode between good states, and at each good state
the knobs that the modes change forwards, all with the `0`-smoothing, connect the circles, as do
those that they change backwards, with the `1`-smoothing.

## Main definitions

* `Diagram.PD.modeSmoothings m`: the state of the diagram that modes show.
* `Diagram.PD.Twins.good T`: the good states.

## Main results

* `Diagram.PD.Twins.toggle_mem_good`: merges stay among good states.
* `Diagram.PD.Twins.exists_forward`, `Diagram.PD.Twins.exists_backward`: connecting knobs.
* `Diagram.PD.Twins.state_faceModes_mem_good`: a face of good states, two modes at each crossing.
-/

namespace Diagram

namespace PD

variable {D E : PD}

/-- The state of the diagram that modes at its crossings show. -/
def modeSmoothings (m : D.Crossing → Fin 5) : D.State := fun c => twinBit (m c)

/-- A mode changed at one crossing. -/
theorem modeSmoothings_update (m : D.Crossing → Fin 5) (c : D.Crossing) (i : Fin 5) :
    modeSmoothings (Function.update m c i) =
      Function.update (modeSmoothings m) c (twinBit i) :=
  funext fun e => by
    rcases eq_or_ne e c with rfl | he
    · simp [modeSmoothings]
    · simp [modeSmoothings, Function.update_of_ne he]

/-- Modes below the last, in the first and the fourth only at crossings that meet one circle of
the state shown. -/
def IsGoodModes (m : D.Crossing → Fin 5) : Prop :=
  ∀ c, m c ≠ 4 ∧ (m c = 0 ∨ m c = 3 → D.IsSelfMeet (modeSmoothings m) c)

/-- When corresponding changes merge, the two circles at the crossings correspond. -/
theorem SameCircles.eqvGen_meetAlong {s : D.State} {t : E.State} {pt : D.Point → E.Point}
    {c : D.Crossing} {k : E.Crossing} (h : SameCircles s t pt)
    (h' : SameCircles (toggle s c) (toggle t k) pt) (hm : ¬ D.IsSelfMeet s c)
    {T : Finset E.Crossing} (hk : k ∈ T) :
    Relation.EqvGen (E.MeetAlong t T) (E.circleAt t (pt (Sum.inl (c, 0))))
      (E.circleAt t (pt (Sum.inl (c, 2)))) := by
  have hkm : ¬ E.IsSelfMeet t k := (h.isSelfMeet_iff h').not.2 hm
  have hne : E.circleAt t (pt (Sum.inl (c, 0))) ≠ E.circleAt t (pt (Sum.inl (c, 2))) :=
    fun e => hm ((h.1 _ _).1 e)
  have he : E.circleAt (toggle t k) (pt (Sum.inl (c, 0))) =
      E.circleAt (toggle t k) (pt (Sum.inl (c, 2))) :=
    (h'.1 _ _).2 ((isSelfMeet_toggle_self s c).2 hm)
  revert hne he
  generalize pt (Sum.inl (c, 0)) = x
  generalize pt (Sum.inl (c, 2)) = y
  intro hne he
  rcases x with d | l <;> rcases y with d' | l'
  · rcases (dartCircle_toggle_eq_iff hkm d d').1 he with e | ⟨e | e, e' | e'⟩
    · exact absurd e hne
    · exact absurd (e.trans e'.symm) hne
    · exact Relation.EqvGen.rel _ _ ⟨k, hk, e, e'⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨k, hk, e', e⟩)
    · exact absurd (e.trans e'.symm) hne
  · exact absurd he (E.dartCircle_ne_loopCircle _ d l')
  · exact absurd he.symm (E.dartCircle_ne_loopCircle _ d' l)
  · exact absurd (congrArg (E.loopCircle t) (E.loopCircle_injective _ he)) hne

/-- A diagram in one piece: the circles of every state are joined along the crossings. -/
theorem eqvGen_meetAlong_univ (D : PD) (hl : D.loops = 0) (hD : ∀ a b, D.Joined a b)
    (s : D.State) (A B : D.Circle s) : Relation.EqvGen (D.MeetAlong s Finset.univ) A B := by
  obtain ⟨a, rfl⟩ := D.circleAt_surjective s A
  obtain ⟨b, rfl⟩ := D.circleAt_surjective s B
  rcases a with a | a
  swap
  · exact (Fin.cast hl a).elim0
  rcases b with b | b
  swap
  · exact (Fin.cast hl b).elim0
  induction hD a b with
  | rel a b h =>
    rcases h with rfl | rfl
    · rw [D.circleAt_inl, D.circleAt_inl, D.dartCircle_edge]
      exact Relation.EqvGen.refl _
    · obtain ⟨c, i⟩ := a
      have hr : Relation.EqvGen (D.MeetAlong s Finset.univ) (D.dartCircle s (c, 0))
          (D.dartCircle s (c, 2)) :=
        Relation.EqvGen.rel _ _ ⟨c, Finset.mem_univ c, rfl, rfl⟩
      show Relation.EqvGen _ (D.dartCircle s (c, i)) (D.dartCircle s (c, i + 1))
      rcases D.dartCircle_eq_zero_or_two s c i with e | e <;>
        rcases D.dartCircle_eq_zero_or_two s c (i + 1) with e' | e' <;> rw [e, e']
      exacts [Relation.EqvGen.refl _, hr, Relation.EqvGen.symm _ _ hr, Relation.EqvGen.refl _]
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

namespace Twins

variable (T : Twins D E)

/-- The good states. -/
def good : Set E.State :=
  {u | ∃ m, IsGoodModes m ∧ T.state m = u}

/-- The state of modes has the circles of the smoothings shown. -/
theorem sameCircles_state (m : D.Crossing → Fin 5) :
    SameCircles (modeSmoothings m) (T.state m) T.pt :=
  T.sameCircles _ m (T.state_knob m)

/-- Every crossing of the larger diagram is a knob. -/
theorem exists_knob (e : E.Crossing) : ∃ c k, T.knob c k = e :=
  let ⟨x, hx⟩ := T.knob_bijective.2 e
  ⟨x.1, x.2, hx⟩

/-- Changing the knob of a mode moves the mode one step forwards. -/
theorem toggle_state (m : D.Crossing → Fin 5) {c : D.Crossing} {k : Fin 4}
    (h : k.castSucc = m c) :
    toggle (T.state m) (T.knob c k) = T.state (Function.update m c k.succ) := by
  funext e
  obtain ⟨c', k', rfl⟩ := T.exists_knob e
  rcases eq_or_ne (T.knob c' k') (T.knob c k) with he | he
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (T.knob_bijective.1 (a₁ := (c', k')) (a₂ := (c, k)) he)
    rw [toggle_self, T.state_knob, T.state_knob, Function.update_self, ← h]
    simp
  · rw [toggle_of_ne _ he, T.state_knob, T.state_knob]
    rcases eq_or_ne c' c with rfl | hc
    · have hk : k' ≠ k := fun h => he (h ▸ rfl)
      rw [Function.update_self, ← h]
      exact (by decide : ∀ k k' : Fin 4, k' ≠ k →
        decide (k'.castSucc < k.castSucc) = decide (k'.castSucc < k.succ)) k k' hk
    · rw [Function.update_of_ne hc]

/-- A change of mode shows a change of the crossing, in either direction. -/
theorem exists_step (m : D.Crossing → Fin 5) {c : D.Crossing} {k : Fin 4}
    (h : k.castSucc = m c ∨ k.succ = m c) :
    ∃ i : Fin 5, T.state (Function.update m c i) = toggle (T.state m) (T.knob c k) ∧
      modeSmoothings (Function.update m c i) = toggle (modeSmoothings m) c ∧
      ((k.castSucc = m c ∧ i = k.succ) ∨ (k.succ = m c ∧ i = k.castSucc)) := by
  have hbit : ∀ k : Fin 4, twinBit k.succ = !twinBit k.castSucc := by decide
  rcases h with h | h
  · refine ⟨k.succ, (T.toggle_state m h).symm, ?_, Or.inl ⟨h, rfl⟩⟩
    rw [modeSmoothings_update, hbit, h]
    rfl
  · refine ⟨k.castSucc, ?_, ?_, Or.inr ⟨h, rfl⟩⟩
    · have e := T.toggle_state (Function.update m c k.castSucc) (c := c) (k := k)
        (Function.update_self (f := m) c k.castSucc).symm
      rw [Function.update_idem, h, Function.update_eq_self] at e
      rw [← e, toggle_toggle]
    · rw [modeSmoothings_update, show twinBit k.castSucc = !twinBit (m c) by
        rw [← h, hbit, Bool.not_not]]
      rfl

/-- The knobs that a mode changes behave as the crossing. -/
theorem isSelfMeet_knob_iff (m : D.Crossing → Fin 5) {c : D.Crossing} {k : Fin 4}
    (h : k.castSucc = m c ∨ k.succ = m c) :
    E.IsSelfMeet (T.state m) (T.knob c k) ↔ D.IsSelfMeet (modeSmoothings m) c := by
  obtain ⟨i, hi, hs, -⟩ := T.exists_step m h
  have h' := T.sameCircles_state (Function.update m c i)
  rw [hi, hs] at h'
  exact (T.sameCircles_state m).isSelfMeet_iff h'

/-- At good modes the other knobs meet one circle. -/
theorem isSelfMeet_knob {m : D.Crossing → Fin 5} (hm : IsGoodModes m) {c : D.Crossing}
    {k : Fin 4} (h : k.castSucc ≠ m c) (h' : k.succ ≠ m c) :
    E.IsSelfMeet (T.state m) (T.knob c k) :=
  T.selfMeet _ m (T.state_knob m) c k (hm c).1 h h' fun h0 _ => (hm c).2 (Or.inl h0)

/-- A knob that merges at good modes is changed by them, at a crossing that merges. -/
theorem step_of_not_isSelfMeet {m : D.Crossing → Fin 5} (hm : IsGoodModes m) {c : D.Crossing}
    {k : Fin 4} (h : ¬ E.IsSelfMeet (T.state m) (T.knob c k)) :
    (k.castSucc = m c ∨ k.succ = m c) ∧ ¬ D.IsSelfMeet (modeSmoothings m) c := by
  have hk : k.castSucc = m c ∨ k.succ = m c :=
    or_iff_not_imp_left.2 fun h1 => by_contra fun h2 => h (T.isSelfMeet_knob hm h1 h2)
  exact ⟨hk, (T.isSelfMeet_knob_iff m hk).not.1 h⟩

/-- **Merges stay among good states**, in either direction. -/
theorem toggle_mem_good {u : E.State} (hu : u ∈ T.good) {e : E.Crossing}
    (he : ¬ E.IsSelfMeet u e) : toggle u e ∈ T.good := by
  obtain ⟨m, hm, rfl⟩ := hu
  obtain ⟨c, k, rfl⟩ := T.exists_knob e
  obtain ⟨hk, hc⟩ := T.step_of_not_isSelfMeet hm he
  obtain ⟨i, hi, hs, hik⟩ := T.exists_step m hk
  refine ⟨Function.update m c i, fun c' => ?_, hi⟩
  rw [hs]
  rcases eq_or_ne c' c with rfl | hc'
  · rw [Function.update_self]
    refine ⟨?_, fun _ => (isSelfMeet_toggle_self _ _).2 hc⟩
    have h03 : ¬ (m c' = 0 ∨ m c' = 3) := fun e => hc ((hm c').2 e)
    have key : ∀ (j : Fin 5) (k : Fin 4) (i : Fin 5), j ≠ 4 → ¬ (j = 0 ∨ j = 3) →
        (k.castSucc = j ∧ i = k.succ) ∨ (k.succ = j ∧ i = k.castSucc) → i ≠ 4 := by decide
    exact key _ k i (hm c').1 h03 hik
  · rw [Function.update_of_ne hc']
    exact ⟨(hm c').1, fun h => (dartCircle_toggle_eq_iff hc _ _).2 (Or.inl ((hm c').2 h))⟩

/-- Knobs that connect the circles of a state of modes. -/
theorem eqvGen_meetAlong (m : D.Crossing → Fin 5) (hl : D.loops = 0)
    (hD : ∀ a b, D.Joined a b) (K : Finset E.Crossing)
    (hK : ∀ c, ¬ D.IsSelfMeet (modeSmoothings m) c →
      ∃ k : Fin 4, (k.castSucc = m c ∨ k.succ = m c) ∧ T.knob c k ∈ K)
    (A B : E.Circle (T.state m)) : Relation.EqvGen (E.MeetAlong (T.state m) K) A B := by
  have h := T.sameCircles_state m
  obtain ⟨a, rfl⟩ := h.2 A
  obtain ⟨b, rfl⟩ := h.2 B
  suffices key : ∀ P Q : D.Circle (modeSmoothings m),
      Relation.EqvGen (D.MeetAlong (modeSmoothings m) Finset.univ) P Q → ∀ a b,
        D.circleAt (modeSmoothings m) a = P → D.circleAt (modeSmoothings m) b = Q →
          Relation.EqvGen (E.MeetAlong (T.state m) K) (E.circleAt (T.state m) (T.pt a))
            (E.circleAt (T.state m) (T.pt b)) from
    key _ _ (D.eqvGen_meetAlong_univ hl hD _ _ _) a b rfl rfl
  have same : ∀ a b, D.circleAt (modeSmoothings m) a = D.circleAt (modeSmoothings m) b →
      Relation.EqvGen (E.MeetAlong (T.state m) K) (E.circleAt (T.state m) (T.pt a))
        (E.circleAt (T.state m) (T.pt b)) := fun a b e => by
    rw [(h.1 a b).2 e]
    exact Relation.EqvGen.refl _
  intro P Q hPQ
  induction hPQ with
  | rel P Q hPQ =>
    intro a b ha hb
    obtain ⟨c, -, rfl, rfl⟩ := hPQ
    refine (same a (Sum.inl (c, 0)) ha).trans _ _ _ (Relation.EqvGen.trans _ _ _ ?_
      (same (Sum.inl (c, 2)) b hb.symm))
    by_cases hc : D.IsSelfMeet (modeSmoothings m) c
    · exact same _ _ hc
    · obtain ⟨k, hk, hkK⟩ := hK c hc
      obtain ⟨i, hi, hs, -⟩ := T.exists_step m hk
      have h' := T.sameCircles_state (Function.update m c i)
      rw [hi, hs] at h'
      exact h.eqvGen_meetAlong h' hc hkK
  | refl P => exact fun a b ha hb => same a b (ha.trans hb.symm)
  | symm P Q _ ih => exact fun a b ha hb => Relation.EqvGen.symm _ _ (ih b a hb ha)
  | trans P Q R _ _ ih ih' =>
    intro a b ha hb
    obtain ⟨x, hx⟩ := D.circleAt_surjective _ Q
    exact (ih a x ha hx).trans _ _ _ (ih' x b hx hb)

/-- **Knobs with the `0`-smoothing connect the circles of a good state.** -/
theorem exists_forward (hl : D.loops = 0) (hD : ∀ a b, D.Joined a b) {u : E.State}
    (hu : u ∈ T.good) : ∃ K : Finset E.Crossing, (∀ e ∈ K, u e = false) ∧
      ∀ A B, Relation.EqvGen (E.MeetAlong u K) A B := by
  classical
  obtain ⟨m, hm, rfl⟩ := hu
  refine ⟨Finset.univ.filter fun e => ∃ c k, T.knob c k = e ∧ k.castSucc = m c, fun e he => ?_,
    T.eqvGen_meetAlong m hl hD _ fun c _ => ?_⟩
  · obtain ⟨c, k, rfl, hk⟩ := (Finset.mem_filter.1 he).2
    simp [T.state_knob, hk]
  · obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 (hm c).1
    exact ⟨k, Or.inl hk, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, k, rfl, hk⟩⟩

/-- **Knobs with the `1`-smoothing connect the circles of a good state.** -/
theorem exists_backward (hl : D.loops = 0) (hD : ∀ a b, D.Joined a b) {u : E.State}
    (hu : u ∈ T.good) : ∃ K : Finset E.Crossing, (∀ e ∈ K, u e = true) ∧
      ∀ A B, Relation.EqvGen (E.MeetAlong u K) A B := by
  classical
  obtain ⟨m, hm, rfl⟩ := hu
  refine ⟨Finset.univ.filter fun e => ∃ c k, T.knob c k = e ∧ k.succ = m c, fun e he => ?_,
    T.eqvGen_meetAlong m hl hD _ fun c hc => ?_⟩
  · obtain ⟨c, k, rfl, hk⟩ := (Finset.mem_filter.1 he).2
    simp [T.state_knob, ← hk]
  · obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 fun h0 : m c = 0 => hc ((hm c).2 (Or.inl h0))
    exact ⟨k, Or.inr hk, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, k, rfl, hk⟩⟩

/-- The modes of the face: the third where the state has the `1`-smoothing, the second
elsewhere. -/
def faceModes (s : D.State) : D.Crossing → Fin 5 := fun c => if s c = true then 2 else 1

/-- The face shows the state. -/
theorem modeSmoothings_faceModes (s : D.State) : modeSmoothings (faceModes s) = s :=
  funext fun c => by
    unfold modeSmoothings faceModes
    rcases s c with _ | _ <;> decide

/-- The states of the face are good. -/
theorem state_faceModes_mem_good (s : D.State) : T.state (faceModes s) ∈ T.good :=
  ⟨_, fun c => by
    unfold faceModes
    split <;> simp, rfl⟩

/-- An edge of the face changes one knob. -/
theorem toggle_state_faceModes {s : D.State} {c : D.Crossing} (hc : s c = false) :
    toggle (T.state (faceModes s)) (T.knob c 1) = T.state (faceModes (toggle s c)) := by
  rw [T.toggle_state _ (show (1 : Fin 4).castSucc = faceModes s c by simp [faceModes, hc])]
  refine congrArg T.state (funext fun e => ?_)
  rcases eq_or_ne e c with rfl | he
  · simp [faceModes, toggle_self, hc]
  · simp [faceModes, Function.update_of_ne he, toggle_of_ne s he]

end Twins

end PD

end Diagram
