/-
Labels of the darts of a flyped diagram.
-/
import Canon.Diagram.Flype
import Canon.Lemmas.Diagram.StraightenedSingleton

/-!
# Labels of the darts of a flyped diagram

The arcs of a flyped diagram are read off a picture with one crossing more, in which the new
crossing has been put on the two points where the curve of the flype crosses the diagram
(`Diagram.PD.flypeInsert`).  This file collects what is needed to carry labels of the darts, such
as directions or over bits, from a diagram to its flype and back.

## Main results

* `Diagram.PD.flypeInsert_flypeInsert`: the arcs of the picture pair its darts.
* `Diagram.PD.flypeEdge_label`: a labelling of the picture that changes along every arc and
  across the old crossing changes along every arc of the flyped diagram.
* `Diagram.PD.exists_label_of_flypeThrough`: a labelling that changes along every path which
  passes a crossing at most twice extends to the darts of that crossing.
-/

namespace Diagram

namespace PD

/-- Turning the second tangle over twice gives back the darts. -/
theorem flypeReflect_flypeReflect (D : PD) (S : Finset D.Crossing) (d : D.Dart) :
    D.flypeReflect S (D.flypeReflect S d) = d := by
  unfold flypeReflect
  by_cases h : d.1 ∈ S
  · simp [h]
  · simp [h]

/-- The darts of a flyped diagram: the darts of the second tangle are turned over, and the crossings
are renamed. -/
def flypeDartEquiv {D D' : PD} (e : D.Crossing ≃ D'.Crossing) (S : Finset D.Crossing) :
    D.Dart ≃ D'.Dart where
  toFun d := (e (D.flypeReflect S d).1, (D.flypeReflect S d).2)
  invFun d := D.flypeReflect S (e.symm d.1, d.2)
  left_inv d := by simp [flypeReflect_flypeReflect]
  right_inv d := by simp [flypeReflect_flypeReflect]

/-- A strand that goes straight across a crossing does so in the flyped diagram as well. -/
theorem opp_flypeDartEquiv {D D' : PD} (e : D.Crossing ≃ D'.Crossing) (S : Finset D.Crossing)
    (d : D.Dart) : D'.opp (flypeDartEquiv e S d) = flypeDartEquiv e S (D.opp d) := by
  have k : ∀ a : ZMod 4, -a + 2 = -(a + 2) := by decide
  obtain ⟨x, a⟩ := d
  by_cases hx : x ∈ S
  · simp [flypeDartEquiv, flypeReflect, opp, hx, k]
  · simp [flypeDartEquiv, flypeReflect, opp, hx]

/-- The darts of a crossing outside the second tangle keep their numbers. -/
theorem flypeDartEquiv_of_notMem {D D' : PD} (e : D.Crossing ≃ D'.Crossing)
    {S : Finset D.Crossing} {x : D.Crossing} (hx : x ∉ S) (i : ZMod 4) :
    flypeDartEquiv e S (x, i) = (e x, i) := by
  simp [flypeDartEquiv, flypeReflect, hx]

namespace IsFlypeResult

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {S : Finset D.Crossing} {f : D.Dart → D.Dart}
  {n : ℕ}

/-- The over bit of a dart of the flyped diagram: that of the dart it comes from, changed at the
crossings of the second tangle. -/
theorem isOver_apply (h : D.IsFlypeResult D' e S f n) (d : D.Dart) :
    D'.isOver (flypeDartEquiv e S d) = (D.isOver d != decide (d.1 ∈ S)) := by
  have key : ∀ (i : ZMod 4) (b : Bool), (decide (-i = 1 ∨ -i = 3) == !b) =
      !(decide (i = 1 ∨ i = 3) == b) := by decide
  obtain ⟨x, i⟩ := d
  change D'.isOver (e (D.flypeReflect S (x, i)).1, (D.flypeReflect S (x, i)).2) = _
  rw [D'.isOver_eq, D.isOver_eq, h.1]
  by_cases hx : x ∈ S
  · simpa [flypeReflect, hx] using key i _
  · simp [flypeReflect, hx]

/-- A crossing whose darts keep their directions keeps its sign. -/
theorem sign_eq (h : D.IsFlypeResult D' e S f n) {o : D.Orientation} {o' : D'.Orientation}
    {x : D.Crossing} (hx : ∀ i, o'.out (flypeDartEquiv e S (x, i)) = o.out (x, i)) :
    D'.sign o' (e x) = D.sign o x := by
  have h0 := hx 0
  have h1 := hx 1
  unfold sign
  rw [h.1]
  by_cases hS : x ∈ S
  · have h3 : flypeDartEquiv e S (x, 1) = D'.opp (e x, 1) := by
      rw [show ((e x, 1) : D'.Dart) = flypeDartEquiv e S (x, 3) by
        simp [flypeDartEquiv, flypeReflect, hS]; decide, opp_flypeDartEquiv]
      rfl
    rw [h3, o'.out_opp] at h1
    rw [show flypeDartEquiv e S (x, 0) = (e x, 0) by
      simp [flypeDartEquiv, flypeReflect, hS]] at h0
    rw [h0, ← h1]
    simp only [hS, decide_true]
    cases o.out (x, 0) <;> cases o'.out (e x, 1) <;> cases D.oddOver x <;> rfl
  · rw [flypeDartEquiv_of_notMem e hS] at h0 h1
    rw [h0, h1]
    simp [hS]

end IsFlypeResult

/-- The new crossing is put on two different points, so the arcs of the new picture still pair the
darts: following an arc from its second end returns to its first end. -/
theorem flypeInsert_flypeInsert (D : PD) (j : ZMod 4) {y₁ y₂ : D.Dart} (h₁ : y₂ ≠ y₁) (b : Bool)
    (x : D.Dart ⊕ ZMod 4) : D.flypeInsert j y₁ y₂ b (D.flypeInsert j y₁ y₂ b x) = x := by
  have k : ∀ j : ZMod 4, j + 3 ≠ j + 1 ∧ j + 3 ≠ j ∧ j + 1 ≠ j ∧ j + 2 ≠ j + 3 ∧ j + 2 ≠ j + 1 ∧
      j + 2 ≠ j ∧ ∀ a, a ≠ j + 3 → a ≠ j + 1 → a ≠ j → a = j + 2 := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := k j
  have e3 := D.edge_ne y₁
  have e4 := D.edge_ne y₂
  by_cases h₂ : y₂ = D.edge y₁
  · subst h₂
    rcases x with d | a
    · by_cases c1 : d = y₁
      · cases b <;> simp [flypeInsert, c1]
      by_cases c2 : d = D.edge y₁
      · cases b <;> simp +decide [flypeInsert, c2, e3]
      have c5 : D.edge d ≠ y₁ := fun h => c2 (by rw [← h, D.edge_edge])
      have c6 : D.edge d ≠ D.edge y₁ := fun h => c1 (by rw [← D.edge_edge d, h, D.edge_edge])
      simp [flypeInsert, c1, c2, c5, c6, D.edge_edge]
    · by_cases c1 : a = j + 3
      · cases b <;> simp +decide [flypeInsert, c1]
      by_cases c2 : a = j + 1
      · cases b <;> simp +decide [flypeInsert, c2, e3]
      by_cases c3 : a = j
      · cases b <;> simp +decide [flypeInsert, c3, e3]
      · obtain rfl := k7 a c1 c2 c3
        cases b <;> simp +decide [flypeInsert]
  · have e1 : D.edge y₂ ≠ y₁ := fun h => h₂ (by rw [← h, D.edge_edge])
    have e2 : D.edge y₂ ≠ D.edge y₁ := fun h => h₁ (by rw [← D.edge_edge y₂, h, D.edge_edge])
    rcases x with d | a
    · by_cases c1 : d = y₁
      · simp [flypeInsert, c1, h₂]
      by_cases c2 : d = D.edge y₁
      · simp [flypeInsert, c2, k1.symm, e3, h₂]
      by_cases c3 : d = y₂
      · simp [flypeInsert, c3, k2.symm, k3.symm, h₁, h₂]
      by_cases c4 : d = D.edge y₂
      · simp [flypeInsert, c4, k4, k5, k6, e1, e2, e4, h₂]
      have c5 : D.edge d ≠ y₁ := fun h => c2 (by rw [← h, D.edge_edge])
      have c6 : D.edge d ≠ D.edge y₁ := fun h => c1 (by rw [← D.edge_edge d, h, D.edge_edge])
      have c7 : D.edge d ≠ y₂ := fun h => c4 (by rw [← h, D.edge_edge])
      have c8 : D.edge d ≠ D.edge y₂ := fun h => c3 (by rw [← D.edge_edge d, h, D.edge_edge])
      simp [flypeInsert, c1, c2, c3, c4, c5, c6, c7, c8, D.edge_edge, h₂]
    · by_cases c1 : a = j + 3
      · simp [flypeInsert, c1, h₂]
      by_cases c2 : a = j + 1
      · simp [flypeInsert, c2, k1.symm, e3, h₂]
      by_cases c3 : a = j
      · simp [flypeInsert, c3, k2.symm, k3.symm, h₁, h₂]
      · obtain rfl := k7 a c1 c2 c3
        simp [flypeInsert, k4, k5, k6, e1, e2, e4, h₂]

/-- Away from the ends of the arcs that are cut, the picture with the new crossing has the arcs
of the diagram. -/
theorem flypeInsert_inl_of_ne (D : PD) (j : ZMod 4) {y₁ y₂ d : D.Dart} (inner : Bool)
    (c1 : d ≠ y₁) (c2 : d ≠ D.edge y₁) (c3 : d ≠ y₂) (c4 : d ≠ D.edge y₂) :
    D.flypeInsert j y₁ y₂ inner (Sum.inl d) = Sum.inl (D.edge d) := by
  by_cases h₂ : y₂ = D.edge y₁
  · subst h₂
    simp [flypeInsert, c1, c3]
  · simp [flypeInsert, h₂, c1, c2, c3, c4]

/-- An end of an arc that is cut is joined to a dart of the new crossing. -/
theorem flypeInsert_inl_of_mem (D : PD) (j : ZMod 4) {y₁ y₂ d : D.Dart} (inner : Bool)
    (hd : d = y₁ ∨ d = D.edge y₁ ∨ d = y₂ ∨ d = D.edge y₂) :
    ∃ a, D.flypeInsert j y₁ y₂ inner (Sum.inl d) = Sum.inr a := by
  simp only [flypeInsert]
  split_ifs <;> first | exact ⟨_, rfl⟩ | (exfalso; simp_all [D.edge_edge])

/-- An arc of the picture with the new crossing that joins two darts of the diagram is an arc of
the diagram that is not cut. -/
theorem flypeInsert_inl_eq_inl (D : PD) (j : ZMod 4) {y₁ y₂ d d' : D.Dart} {inner : Bool}
    (h : D.flypeInsert j y₁ y₂ inner (Sum.inl d) = Sum.inl d') :
    d ≠ y₁ ∧ d ≠ D.edge y₁ ∧ d ≠ y₂ ∧ d ≠ D.edge y₂ ∧ d' = D.edge d := by
  have key : ¬ (d = y₁ ∨ d = D.edge y₁ ∨ d = y₂ ∨ d = D.edge y₂) := fun hd => by
    obtain ⟨a, ha⟩ := D.flypeInsert_inl_of_mem j inner hd
    rw [ha] at h
    exact absurd h (by simp)
  have c1 : d ≠ y₁ := fun e => key (Or.inl e)
  have c2 : d ≠ D.edge y₁ := fun e => key (Or.inr (Or.inl e))
  have c3 : d ≠ y₂ := fun e => key (Or.inr (Or.inr (Or.inl e)))
  have c4 : d ≠ D.edge y₂ := fun e => key (Or.inr (Or.inr (Or.inr e)))
  rw [D.flypeInsert_inl_of_ne j inner c1 c2 c3 c4] at h
  exact ⟨c1, c2, c3, c4, (Sum.inl.inj h).symm⟩

/-- The arcs off `c` when the crossing goes over to a component without crossings: they go straight
across `c`. -/
theorem flypeEdgeLoop_of_ne (D : PD) {c : D.Crossing} (j : ZMod 4) {d : D.Dart} (hd : d.1 ≠ c) :
    D.flypeEdgeLoop c j d = D.goStraight c (D.goStraight c (D.edge d)) :=
  (if_neg hd).trans (D.straightened_singleton c hd)

/-- Two darts of the crossing `c` on one side of the curve are the darts `j` and `j + 3`, or the
darts `j + 1` and `j + 2`. -/
theorem eq_of_flypeSide_eq {D : PD} {c : D.Crossing} {S : Finset D.Crossing} (hc : c ∉ S)
    {j a b : ZMod 4} (hne : b ≠ a) (h : D.flypeSide c j S (c, b) = D.flypeSide c j S (c, a)) :
    (a = j + 3 ∧ b = j) ∨ (a = j ∧ b = j + 3) ∨ (a = j + 1 ∧ b = j + 2) ∨
      (a = j + 2 ∧ b = j + 1) := by
  have side : ∀ i, D.flypeSide c j S (c, i) = (decide (i = j + 1) || decide (i = j + 2)) :=
    fun i => by simp [flypeSide, hc]
  rw [side, side] at h
  have key : ∀ j a b : ZMod 4, b ≠ a →
      (decide (b = j + 1) || decide (b = j + 2)) = (decide (a = j + 1) || decide (a = j + 2)) →
      (a = j + 3 ∧ b = j) ∨ (a = j ∧ b = j + 3) ∨ (a = j + 1 ∧ b = j + 2) ∨
        (a = j + 2 ∧ b = j + 1) := by decide
  exact key j a b hne h

/-- An arc that joins two darts of `c` and that the curve does not cross stays on one side of the
curve. -/
theorem IsFlypeTangle.flypeInsert_inl_self {D : PD} {c : D.Crossing} {j : ZMod 4} {y₁ y₂ : D.Dart}
    {S : Finset D.Crossing} (ht : D.IsFlypeTangle c j y₁ y₂ S) (inner : Bool) (a b : ZMod 4)
    (hab : D.flypeInsert j y₁ y₂ inner (Sum.inl (c, a)) = Sum.inl (c, b)) :
    (a = j + 3 ∧ b = j) ∨ (a = j ∧ b = j + 3) ∨ (a = j + 1 ∧ b = j + 2) ∨
      (a = j + 2 ∧ b = j + 1) := by
  obtain ⟨c1, c2, c3, c4, hab⟩ := D.flypeInsert_inl_eq_inl j hab
  have hs := ht.2.1 (c, a) c1 c3 c2 c4
  rw [← hab] at hs
  exact eq_of_flypeSide_eq ht.1 (fun hba => D.edge_ne (c, a) (by rw [← hab, hba])) hs

/-- Two darts of the new crossing are joined to each other only when the curve crosses one arc
twice: then they are the two darts that point out of the second tangle, or the two darts that
point into it. -/
theorem flypeInsert_inr_eq (D : PD) (j : ZMod 4) (y₁ y₂ : D.Dart) (b : Bool) {a a' : ZMod 4}
    (h : D.flypeInsert j y₁ y₂ b (Sum.inr a) = Sum.inr a') :
    y₂ = D.edge y₁ ∧ ((b = true ∧ (a = j + 1 ∧ a' = j + 2 ∨ a = j + 2 ∧ a' = j + 1)) ∨
      (b = false ∧ (a = j ∧ a' = j + 3 ∨ a = j + 3 ∧ a' = j))) := by
  have k : ∀ j a : ZMod 4, (a ≠ j + 3 → a ≠ j → a ≠ j + 1 → a = j + 2) ∧
      (a ≠ j + 2 → a ≠ j + 1 → a ≠ j → a = j + 3) := by decide
  obtain ⟨k1, k2⟩ := k j a
  simp only [flypeInsert] at h
  split_ifs at h with c1 c2 c3 c4 c5 c6 c7 c8
  · exact ⟨c1, Or.inl ⟨c2, Or.inl ⟨c5, (Sum.inr.inj h).symm⟩⟩⟩
  · exact ⟨c1, Or.inl ⟨c2, Or.inr ⟨k1 c3 c4 c5, (Sum.inr.inj h).symm⟩⟩⟩
  · exact ⟨c1, Or.inr ⟨by simpa using c2, Or.inl ⟨c8, (Sum.inr.inj h).symm⟩⟩⟩
  · exact ⟨c1, Or.inr ⟨by simpa using c2, Or.inr ⟨k2 c6 c7 c8, (Sum.inr.inj h).symm⟩⟩⟩

/-- No dart is joined to itself when the new crossing is put on the two points. -/
theorem flypeInsert_ne (D : PD) (j : ZMod 4) (y₁ y₂ : D.Dart) (b : Bool) (x : D.Dart ⊕ ZMod 4) :
    D.flypeInsert j y₁ y₂ b x ≠ x := by
  have k : ∀ j : ZMod 4, j + 1 ≠ j + 2 ∧ j ≠ j + 3 := by decide
  rcases x with d | a
  · simp only [flypeInsert]
    split_ifs <;> simp [D.edge_ne]
  · intro h
    obtain ⟨-, ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩ :=
      D.flypeInsert_inr_eq j y₁ y₂ b h
    · exact (k j).1 (h1.symm.trans h2)
    · exact (k j).1 (h2.symm.trans h1)
    · exact (k j).2 (h1.symm.trans h2)
    · exact (k j).2 (h2.symm.trans h1)

/-- A path through the old crossing `c`: from an old dart of `c` it goes on along the arc that
leaves at the opposite dart. -/
theorem flypeThrough_inl_self (D : PD) (c : D.Crossing) (j : ZMod 4) (y₁ y₂ : D.Dart) (b : Bool)
    (i : ZMod 4) : D.flypeThrough c j y₁ y₂ b (Sum.inl (c, i)) =
      D.flypeInsert j y₁ y₂ b (Sum.inl (c, i + 2)) := by
  simp [flypeThrough, opp]

/-- A path that starts at a dart of the new picture other than the old darts of `c`, follows an
arc and passes straight across `c` at most twice does not end at an old dart of `c`: no strand
passes through `c` three times. -/
theorem flypeThrough_flypeThrough_ne (D : PD) (c : D.Crossing) (j : ZMod 4) {y₁ y₂ : D.Dart}
    (h₁ : y₂ ≠ y₁) (b : Bool) {x : D.Dart ⊕ ZMod 4} (hx : ∀ i, x ≠ Sum.inl (c, i))
    (i : ZMod 4) :
    D.flypeThrough c j y₁ y₂ b (D.flypeThrough c j y₁ y₂ b (D.flypeInsert j y₁ y₂ b x)) ≠
      Sum.inl (c, i) := by
  have ff := D.flypeInsert_flypeInsert j h₁ b
  have fne := D.flypeInsert_ne j y₁ y₂ b
  have tc : ∀ i, D.flypeThrough c j y₁ y₂ b (Sum.inl (c, i)) =
      D.flypeInsert j y₁ y₂ b (Sum.inl (c, i + 2)) := fun i => by simp [flypeThrough, opp]
  have tn : ∀ z, (∀ i, z ≠ Sum.inl (c, i)) → D.flypeThrough c j y₁ y₂ b z = z := by
    rintro (d | a) hz
    · have : d.1 ≠ c := fun h => hz d.2 (by rw [← h])
      simp [flypeThrough, this]
    · rfl
  have key : ∀ i₁ i₂ i : ZMod 4,
      ¬ (i₂ ≠ i₁ ∧ i₂ ≠ i₁ + 2 ∧ i ≠ i₁ ∧ i ≠ i₁ + 2 ∧ i ≠ i₂ ∧ i ≠ i₂ + 2) := by decide
  have k2 : ∀ a : ZMod 4, a ≠ a + 2 := by decide
  by_cases c1 : ∀ i₁, D.flypeInsert j y₁ y₂ b x ≠ Sum.inl (c, i₁)
  · rw [tn _ c1, tn _ c1]
    exact c1 i
  obtain ⟨i₁, e₁⟩ := not_forall_not.1 c1
  rw [e₁, tc]
  by_cases c2 : ∀ i₂, D.flypeInsert j y₁ y₂ b (Sum.inl (c, i₁ + 2)) ≠ Sum.inl (c, i₂)
  · rw [tn _ c2]
    exact c2 i
  obtain ⟨i₂, e₂⟩ := not_forall_not.1 c2
  rw [e₂, tc]
  intro e₃
  have e₁' : D.flypeInsert j y₁ y₂ b (Sum.inl (c, i₁)) = x := by rw [← e₁, ff]
  have e₂' : D.flypeInsert j y₁ y₂ b (Sum.inl (c, i₂)) = Sum.inl (c, i₁ + 2) := by rw [← e₂, ff]
  have e₃' : D.flypeInsert j y₁ y₂ b (Sum.inl (c, i)) = Sum.inl (c, i₂ + 2) := by rw [← e₃, ff]
  refine key i₁ i₂ i ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact hx _ (e₁'.symm.trans e₂')
  · rintro rfl
    exact fne _ e₂
  · rintro rfl
    exact hx _ (e₁'.symm.trans e₃')
  · rintro rfl
    have := e₂.symm.trans e₃'
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
    exact k2 _ this
  · rintro rfl
    have := e₂'.symm.trans e₃'
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, add_left_inj] at this
    subst this
    exact hx _ (e₁'.symm.trans e₃')
  · rintro rfl
    exact fne _ e₃

/-- The dart `d` in the picture with the new crossing, whose darts take the names of the darts of
the crossing `c`. -/
def flypeStart (D : PD) (c : D.Crossing) (d : D.Dart) : D.Dart ⊕ ZMod 4 :=
  if d.1 = c then Sum.inr d.2 else Sum.inl d

/-- A labelling of the darts of the picture with the new crossing that takes different values at
the two ends of every arc, and at the two ends of each strand through `c`, takes different values
at the two ends of every arc of the flyped diagram. -/
theorem flypeEdge_label (D : PD) (c : D.Crossing) (j : ZMod 4) {y₁ y₂ : D.Dart} (h₁ : y₂ ≠ y₁)
    (b : Bool) (l : D.Dart ⊕ ZMod 4 → Bool)
    (hl : ∀ x, l (D.flypeInsert j y₁ y₂ b x) = !l x)
    (hc : ∀ i, l (Sum.inl (c, i + 2)) = !l (Sum.inl (c, i))) (d : D.Dart) :
    l (D.flypeStart c (D.flypeEdge c j y₁ y₂ b d)) = !l (D.flypeStart c d) := by
  have ht : ∀ z, l (D.flypeThrough c j y₁ y₂ b z) = l z := by
    rintro (⟨x, i⟩ | a)
    · by_cases hx : x = c
      · subst hx
        simp [flypeThrough, opp, hl, hc]
      · simp [flypeThrough, hx]
    · rfl
  have hs : ∀ i, D.flypeStart c d ≠ Sum.inl (c, i) := by
    intro i
    unfold flypeStart
    split_ifs with h
    · simp
    · intro h'
      exact h (by simpa using congrArg (Sum.elim (fun d : D.Dart => d.1) fun _ => c) h')
  have hw := D.flypeThrough_flypeThrough_ne c j h₁ b hs
  have e : D.flypeStart c (D.flypeEdge c j y₁ y₂ b d) = D.flypeThrough c j y₁ y₂ b
      (D.flypeThrough c j y₁ y₂ b (D.flypeInsert j y₁ y₂ b (D.flypeStart c d))) := by
    unfold flypeEdge
    change D.flypeStart c (Sum.elim id (fun a => (c, a)) (D.flypeThrough c j y₁ y₂ b
      (D.flypeThrough c j y₁ y₂ b (D.flypeInsert j y₁ y₂ b (D.flypeStart c d))))) = _
    generalize D.flypeThrough c j y₁ y₂ b (D.flypeThrough c j y₁ y₂ b
      (D.flypeInsert j y₁ y₂ b (D.flypeStart c d))) = w at hw ⊢
    rcases w with d₁ | a
    · have : d₁.1 ≠ c := fun h => hw d₁.2 (by rw [← h])
      simp [flypeStart, this]
    · simp [flypeStart]
  rw [e, ht, ht, hl]

/-- A labelling of the picture with the new crossing that changes along every arc from an old
dart, and between two darts of the new crossing that are joined to each other, changes along
every arc. -/
theorem flypeInsert_label (D : PD) (j : ZMod 4) {y₁ y₂ : D.Dart} (h₁ : y₂ ≠ y₁) (b : Bool)
    (l : D.Dart ⊕ ZMod 4 → Bool)
    (hl : ∀ d, l (D.flypeInsert j y₁ y₂ b (Sum.inl d)) = !l (Sum.inl d))
    (hr : ∀ a a', D.flypeInsert j y₁ y₂ b (Sum.inr a) = Sum.inr a' →
      l (Sum.inr a') = !l (Sum.inr a)) (x : D.Dart ⊕ ZMod 4) :
    l (D.flypeInsert j y₁ y₂ b x) = !l x := by
  rcases x with d | a
  · exact hl d
  · rcases hd : D.flypeInsert j y₁ y₂ b (Sum.inr a) with d | a'
    · have := hl d
      rw [← hd, D.flypeInsert_flypeInsert j h₁] at this
      rw [this, Bool.not_not, hd]
    · exact hr a a' hd

/-- Labels along paths that pass a crossing.  On a set `X` of darts let `ins` pair the two ends of
every arc, let `old` name the four darts of one crossing, which lie in two pairs `j + 3`, `j` and
`j + 1`, `j + 2` that an arc can join, and let `thr` carry a path that arrives at one of these four
darts straight across the crossing and along the next arc.  A labelling `lab` of the other darts
that changes along every path which passes the crossing at most twice extends to a labelling of
all darts that changes along every arc and across the crossing. -/
theorem exists_label_of_flypeThrough {X : Type*} (ins thr : X → X) (old : ZMod 4 → X) (j : ZMod 4)
    (lab : X → Bool) (hinj : Function.Injective old) (hii : ∀ x, ins (ins x) = x)
    (tc : ∀ i, thr (old i) = ins (old (i + 2))) (tn : ∀ z, (∀ i, z ≠ old i) → thr z = z)
    (hF : ∀ a b, ins (old a) = old b → (a = j + 3 ∧ b = j) ∨ (a = j ∧ b = j + 3) ∨
      (a = j + 1 ∧ b = j + 2) ∨ (a = j + 2 ∧ b = j + 1))
    (hw : ∀ z, (∀ i, z ≠ old i) → ∀ i, thr (thr (ins z)) ≠ old i)
    (hE : ∀ z, (∀ i, z ≠ old i) → lab (thr (thr (ins z))) = !lab z) :
    ∃ m : X → Bool, (∀ z, (∀ i, z ≠ old i) → m z = lab z) ∧ (∀ x, m (ins x) = !m x) ∧
      ∀ i, m (old (i + 2)) = !m (old i) := by
  classical
  let W : X → X := fun z => thr (thr (ins z))
  let m : X → Bool := fun z =>
    if ∀ i, W z ≠ old i then !lab (W z) else decide (z = old (j + 1) ∨ z = old j)
  have mW : ∀ z, (∀ i, W z ≠ old i) → m z = !lab (W z) := fun z hz => if_pos hz
  have mO : ∀ i, (¬ ∀ k, W (old i) ≠ old k) → m (old i) = decide (i = j + 1 ∨ i = j) := by
    intro i hi
    show (if ∀ k, W (old i) ≠ old k then !lab (W (old i))
      else decide (old i = old (j + 1) ∨ old i = old j)) = _
    rw [if_neg hi]
    simp [hinj.eq_iff]
  have ma : ∀ z, (∀ i, z ≠ old i) → m z = lab z := by
    intro z hz
    rw [mW z (hw z hz)]
    show (!lab (thr (thr (ins z)))) = _
    rw [hE z hz, Bool.not_not]
  have add22 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  -- arcs with an end that is not a dart of the crossing
  have L1 : ∀ x, (∀ i, x ≠ old i) → m (ins x) = !m x := by
    intro x hx
    rw [ma x hx]
    by_cases hx' : ∀ i, ins x ≠ old i
    · rw [ma _ hx']
      have := hE x hx
      rwa [tn _ hx', tn _ hx'] at this
    · obtain ⟨k, hk⟩ := not_forall_not.1 hx'
      have hWk : W (old k) = x := by
        show thr (thr (ins (old k))) = x
        rw [← hk, hii, tn _ hx, tn _ hx]
      rw [hk, mW (old k) (by rw [hWk]; exact hx), hWk]
  have Lb : ∀ x, m (ins x) = !m x := by
    intro x
    by_cases hx : ∀ i, x ≠ old i
    · exact L1 x hx
    obtain ⟨i, rfl⟩ := not_forall_not.1 hx
    by_cases hx' : ∀ k, ins (old i) ≠ old k
    · have := L1 _ hx'
      rw [hii] at this
      rw [this, Bool.not_not]
    obtain ⟨k, hk⟩ := not_forall_not.1 hx'
    have hk' : ins (old k) = old i := by rw [← hk, hii]
    rw [hk]
    have Wi : W (old i) = thr (ins (old (k + 2))) := by
      show thr (thr (ins (old i))) = _
      rw [hk, tc]
    have Wk : W (old k) = thr (ins (old (i + 2))) := by
      show thr (thr (ins (old k))) = _
      rw [hk', tc]
    by_cases hq : ∀ l, ins (old (k + 2)) ≠ old l
    · by_cases hq' : ∀ l, ins (old (i + 2)) ≠ old l
      · rw [tn _ hq] at Wi
        rw [tn _ hq'] at Wk
        rw [mW (old i) (by rw [Wi]; exact hq), mW (old k) (by rw [Wk]; exact hq'), Wi, Wk]
        have := hE _ hq'
        rw [hii, tc, add22, hk, tc] at this
        rw [this, Bool.not_not]
      · exfalso
        obtain ⟨l, hl⟩ := not_forall_not.1 hq'
        have := hw _ hq l
        rw [hii, tc, add22, hk', tc] at this
        exact this hl
    · obtain ⟨l, hl⟩ := not_forall_not.1 hq
      by_cases hq' : ∀ l, ins (old (i + 2)) ≠ old l
      · exfalso
        have := hw _ hq' l
        rw [hii, tc, add22, hk, tc] at this
        exact this hl
      · obtain ⟨l', hl'⟩ := not_forall_not.1 hq'
        have key : ∀ j i k l : ZMod 4,
            ((i = j + 3 ∧ k = j) ∨ (i = j ∧ k = j + 3) ∨ (i = j + 1 ∧ k = j + 2) ∨
              (i = j + 2 ∧ k = j + 1)) →
            ((k + 2 = j + 3 ∧ l = j) ∨ (k + 2 = j ∧ l = j + 3) ∨ (k + 2 = j + 1 ∧ l = j + 2) ∨
              (k + 2 = j + 2 ∧ l = j + 1)) →
            l + 2 = i ∧ (decide (k = j + 1 ∨ k = j) = !decide (i = j + 1 ∨ i = j)) := by decide
        obtain ⟨e1, e2⟩ := key j i k l (hF i k hk) (hF _ l hl)
        obtain ⟨e1', -⟩ := key j k i l' (hF k i hk') (hF _ l' hl')
        have Wi' : W (old i) = old k := by rw [Wi, hl, tc, e1, hk]
        have Wk' : W (old k) = old i := by rw [Wk, hl', tc, e1', hk']
        rw [mO i (by rw [Wi']; exact fun h => h k rfl), mO k (by rw [Wk']; exact fun h => h i rfl),
          e2]
  -- strands through the crossing one of whose arcs leaves the crossing
  have L2 : ∀ i, (∀ k, ins (old i) ≠ old k) → m (old (i + 2)) = !m (old i) := by
    intro i hp
    have Wi : W (old i) = ins (old i) := by
      show thr (thr (ins (old i))) = _
      rw [tn _ hp, tn _ hp]
    have hE' := hE _ hp
    have hw' := hw _ hp
    rw [hii, tc] at hE' hw'
    have Wi2 : W (old (i + 2)) = thr (ins (old (i + 2))) := tn _ hw'
    rw [mW (old i) (by rw [Wi]; exact hp), Wi, mW (old (i + 2)) (by rw [Wi2]; exact hw'), Wi2, hE']
  have Lc : ∀ i, m (old (i + 2)) = !m (old i) := by
    intro i
    by_cases hp : ∀ k, ins (old i) ≠ old k
    · exact L2 i hp
    by_cases hp' : ∀ k, ins (old (i + 2)) ≠ old k
    · have := L2 (i + 2) hp'
      rw [add22] at this
      rw [this, Bool.not_not]
    obtain ⟨k, hk⟩ := not_forall_not.1 hp
    obtain ⟨l, hl⟩ := not_forall_not.1 hp'
    have key : ∀ j i k l : ZMod 4,
        ((i = j + 3 ∧ k = j) ∨ (i = j ∧ k = j + 3) ∨ (i = j + 1 ∧ k = j + 2) ∨
          (i = j + 2 ∧ k = j + 1)) →
        ((i + 2 = j + 3 ∧ l = j) ∨ (i + 2 = j ∧ l = j + 3) ∨ (i + 2 = j + 1 ∧ l = j + 2) ∨
          (i + 2 = j + 2 ∧ l = j + 1)) →
        l = k + 2 ∧ (decide (i + 2 = j + 1 ∨ i + 2 = j) = !decide (i = j + 1 ∨ i = j)) := by
      decide
    obtain ⟨rfl, e2⟩ := key j i k l (hF i k hk) (hF _ l hl)
    have hk' : ins (old k) = old i := by rw [← hk, hii]
    have hl' : ins (old (k + 2)) = old (i + 2) := by rw [← hl, hii]
    have Wi : W (old i) = old k := by
      show thr (thr (ins (old i))) = _
      rw [hk, tc, hl', tc, add22, hk]
    have Wi2 : W (old (i + 2)) = old (k + 2) := by
      show thr (thr (ins (old (i + 2)))) = _
      rw [hl, tc, add22, hk', tc, hl]
    rw [mO i (by rw [Wi]; exact fun h => h k rfl),
      mO (i + 2) (by rw [Wi2]; exact fun h => h _ rfl), e2]
  exact ⟨m, ma, Lb, Lc⟩

end PD

end Diagram
