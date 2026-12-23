/-
The directions of the circles of a state by the parity of their nesting.
-/
import Canon.Diagram.TuraevGenus.RibbonGraph
import Canon.Lemmas.Diagram.GroupPotential
import Canon.Lemmas.Diagram.PlanarityCriterion

/-!
# Nested circles of a state

Let a connected link diagram be drawn in the plane, with a white exterior in a checkerboard
colouring.  A circle of a state that has white regions on its right runs anticlockwise when it is
inside an even number of the other circles and clockwise when it is inside an odd number: this is
the direction by the parity of the nesting.  It holds for the all-`A` ribbon graph in particular.

* `Checks.StateNesting.SameSide`: two corners lie on the same side of a circle.
* `Checks.StateNesting.sameSide_iff_even`: the parity.
* `Checks.StateNesting.allARibbonGraph_direction`: the directions of the all-`A` ribbon graph.
-/

open Diagram Diagram.PD

namespace Checks.StateNesting

variable {D : PD} {s : D.State} {χ : D.Dart → Bool}

/-- The corners `a` and `b` of the diagram `D` lie in one part of the complement of the circle `C`
of the state `s`: one passes from `a` to `b` around the regions of `D`, through the gaps that `s`
opens at the crossings, and across arcs that do not lie on `C`. -/
def SameSide (D : PD) (s : D.State) (C : D.Circle s) : D.Dart → D.Dart → Prop :=
  Relation.EqvGen fun a b => b = D.nextCorner a ∨ (D.smooth s a = D.rot a ∧ b = D.opp a) ∨
    (D.dartCircle s a ≠ C ∧ b = D.edge a)

/-- A corner lies on the same side of a circle as itself. -/
theorem SameSide.refl (C : D.Circle s) (a : D.Dart) : SameSide D s C a a :=
  Relation.EqvGen.refl a

/-- If `a` lies on the same side of a circle as `b`, then `b` lies on the same side as `a`. -/
theorem SameSide.symm {C : D.Circle s} {a b : D.Dart} (h : SameSide D s C a b) :
    SameSide D s C b a := Relation.EqvGen.symm _ _ h

/-- Two corners that lie on the same side of a circle as a third one lie on the same side as each
other. -/
theorem SameSide.trans {C : D.Circle s} {a b c : D.Dart} (h : SameSide D s C a b)
    (h' : SameSide D s C b c) : SameSide D s C a c := Relation.EqvGen.trans _ _ _ h h'

/-- Neighbouring corners of a region lie on the same side of every circle. -/
theorem sameSide_nextCorner (C : D.Circle s) (a : D.Dart) : SameSide D s C a (D.nextCorner a) :=
  .rel _ _ (Or.inl rfl)

/-- Opposite corners that the state joins at a crossing lie on the same side of every circle. -/
theorem sameSide_opp (C : D.Circle s) {a : D.Dart} (h : D.smooth s a = D.rot a) :
    SameSide D s C a (D.opp a) := .rel _ _ (Or.inr (Or.inl ⟨h, rfl⟩))

/-- The corners on the two sides of an arc that is not on the circle `C` lie on the same side of
`C`. -/
theorem sameSide_edge {C : D.Circle s} {a : D.Dart} (h : D.dartCircle s a ≠ C) :
    SameSide D s C a (D.edge a) := .rel _ _ (Or.inr (Or.inr ⟨h, rfl⟩))

/-- The corner after the other end of the arc at `a` is the next one around the crossing from `a`.
-/
theorem nextCorner_edge (D : PD) (a : D.Dart) : D.nextCorner (D.edge a) = D.rot a :=
  congrArg D.rot (D.edge_edge a)

/-- Two steps around a crossing lead to the opposite corner. -/
theorem rot_rot (D : PD) (a : D.Dart) : D.rot (D.rot a) = D.opp a :=
  Prod.ext rfl (show a.2 + 1 + 1 = a.2 + 2 by rw [add_assoc, one_add_one_eq_two])

/-- The state joins each end at a crossing to the next end around it or to the one before. -/
theorem smooth_eq_rot_or (s : D.State) (a : D.Dart) :
    D.smooth s a = D.rot a ∨ D.rot (D.smooth s a) = a := by
  unfold smooth
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Prod.ext rfl (sub_add_cancel a.2 1))

/-- In a connected diagram a property that passes around regions and across arcs holds for all
corners or for none. -/
theorem corner_induction (hc : D.IsConnected) {P : D.Dart → Prop}
    (hface : ∀ d, P d ↔ P (D.nextCorner d)) (hedge : ∀ d, P d → P (D.edge d)) {a : D.Dart}
    (ha : P a) (b : D.Dart) : P b := by
  have hcycle : ∀ x y, D.nextCorner.SameCycle x y → (P x ↔ P y) := by
    rintro x _ ⟨n, rfl⟩
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [ih, hface, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
    | pred n ih =>
      rw [ih, hface ((D.nextCorner ^ (-(n : ℤ) - 1)) x), ← Equiv.Perm.mul_apply, ← zpow_one_add]
      simp
  have key : ∀ F, Relation.ReflTransGen (fun a b => ∃ x : D.Dart, True ∧
      (⟦x⟧ : Quotient (Equiv.Perm.SameCycle.setoid D.nextCorner)) = b ∧ ⟦D.edge x⟧ = a) ⟦a⟧ F →
      ∀ y, ⟦y⟧ = F → P y := by
    intro F h
    induction h with
    | refl => exact fun y hy => (hcycle _ _ (Quotient.exact hy)).2 ha
    | tail _ h ih =>
      obtain ⟨x, -, rfl, hx⟩ := h
      intro y hy
      have h1 := hedge _ (ih _ hx)
      rw [D.edge_edge] at h1
      exact (hcycle _ _ (Quotient.exact hy)).2 h1
  exact key _ (reflTransGen_regions hc a ⟦b⟧) b rfl

/-- The flow around a circle of a state, along the arcs with white on the right. -/
def circleFlow (χ : D.Dart → Bool) (C : D.Circle s) (d : D.Dart) : ℤ :=
  if D.dartCircle s d = C then (if χ d then -1 else 1) else 0

/-- The flow around a circle runs into a crossing and out of it again: the ends that the state joins
have opposite values. -/
theorem circleFlow_smooth (hχ : D.IsCheckerboardColouring χ) (C : D.Circle s) (d : D.Dart) :
    circleFlow χ C (D.smooth s d) = -circleFlow χ C d := by
  unfold circleFlow
  rw [D.dartCircle_smooth, hχ.apply_smooth]
  cases χ d <;> split_ifs <;> simp_all

/-- The flow around a circle has no source at a crossing. -/
theorem sum_circleFlow (hχ : D.IsCheckerboardColouring χ) (C : D.Circle s) (c : D.Crossing) :
    ∑ i : ZMod 4, circleFlow χ C (c, i) = 0 := by
  have hfst : ∀ i, D.smooth s (c, i) = (c, (D.smooth s (c, i)).2) := fun i => by
    unfold smooth
    split_ifs <;> rfl
  have hinv : Function.Involutive fun i : ZMod 4 => (D.smooth s (c, i)).2 := fun i => by
    show (D.smooth s (c, (D.smooth s (c, i)).2)).2 = i
    rw [← hfst, D.smooth_involutive]
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ hinv) fun i => circleFlow χ C (c, i)
  have h2 : ∀ i, circleFlow χ C (c, Function.Involutive.toPerm _ hinv i) =
      -circleFlow χ C (c, i) := fun i => by
    rw [← circleFlow_smooth hχ, hfst i]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_neg_distrib] at h
  omega

/-- The flow around a circle has a potential on the regions. -/
theorem exists_potential (hχ : D.IsCheckerboardColouring χ) (C : D.Circle s) :
    ∃ g : D.Dart → ℚ, (∀ d, g (D.nextCorner d) = g d) ∧
      ∀ d, g (D.edge d) = g d - circleFlow χ C d := by
  obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential (circleFlow χ C) (fun d => by
    unfold circleFlow
    rw [D.dartCircle_edge, hχ.2]
    cases χ d <;> split_ifs <;> simp_all) (sum_circleFlow hχ C)
  exact ⟨g, h1, fun d => by rw [h2]; ring⟩

section Potential

variable {C : D.Circle s} {g : D.Dart → ℚ}

/-- A potential of the flow around `C` takes one value on each side of `C`. -/
theorem eq_of_sameSide (hχ : D.IsCheckerboardColouring χ) (h1 : ∀ d, g (D.nextCorner d) = g d)
    (h2 : ∀ d, g (D.edge d) = g d - circleFlow χ C d) {a b : D.Dart} (h : SameSide D s C a b) :
    g a = g b := by
  have hrot : ∀ d, g (D.rot d) = g d - circleFlow χ C d := fun d => by
    rw [← h2, ← h1 (D.edge d), nextCorner_edge]
  induction h with
  | rel a b hab =>
    rcases hab with rfl | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact (h1 a).symm
    · rw [← rot_rot, hrot, hrot, ← e, circleFlow_smooth hχ]
      push_cast
      ring
    · rw [h2, circleFlow, if_neg e]
      simp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Between the arcs of a circle that meet at a crossing the right side stays on one side, and so
does the left side. -/
theorem sameSide_smooth (C : D.Circle s) (a : D.Dart) :
    SameSide D s C (D.edge (D.smooth s a)) a ∧ SameSide D s C (D.edge a) (D.smooth s a) := by
  have key : ∀ x y : D.Dart, D.smooth s x = y → SameSide D s C (D.edge x) y := by
    rintro x _ rfl
    have h := sameSide_nextCorner C (D.edge x)
    rw [nextCorner_edge] at h
    refine h.trans ?_
    rcases smooth_eq_rot_or s x with e | e
    · rw [e]
      exact .refl _ _
    · have h' := sameSide_opp C (a := D.smooth s x) (by rw [D.smooth_involutive, e])
      rw [← rot_rot, e] at h'
      exact h'.symm
  exact ⟨key _ _ (D.smooth_involutive s a), key _ _ rfl⟩

/-- Along a circle the right sides of the arcs, directed with white on the right, lie on one side of
it, and so do the left sides. -/
theorem sameSide_of_circle (hχ : D.IsCheckerboardColouring χ) {a b : D.Dart}
    (ha : χ a = false) (hb : χ b = false) (hab : D.dartCircle s a = D.dartCircle s b) :
    SameSide D s C a b ∧ SameSide D s C (D.edge a) (D.edge b) := by
  -- the end at which an arc leaves
  set r : D.Dart → D.Dart := fun d => if χ d then D.edge d else d
  have hr : ∀ d, χ (D.edge d) = !χ d := hχ.2
  have h := (D.dartCircle_eq_iff_circleSetoid s a b).1 hab
  have key : SameSide D s C (r a) (r b) ∧ SameSide D s C (D.edge (r a)) (D.edge (r b)) := by
    change Relation.EqvGen _ a b at h
    clear ha hb hab
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · have e : r (D.edge a) = r a := by
          simp only [r, hr]
          cases χ a <;> simp [D.edge_edge]
        rw [e]
        exact ⟨.refl _ _, .refl _ _⟩
      · have hs := hχ.apply_smooth s a
        obtain ⟨h1, h2⟩ := sameSide_smooth C a
        obtain ⟨h3, h4⟩ := sameSide_smooth C (D.smooth s a)
        rw [D.smooth_involutive] at h3 h4
        cases hca : χ a <;> simp only [r, hs, hca, Bool.not_true, Bool.not_false, if_true,
          Bool.false_eq_true, if_false, D.edge_edge]
        · exact ⟨h1.symm, h2⟩
        · exact ⟨h2, h1.symm⟩
    | refl => exact ⟨.refl _ _, .refl _ _⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  simpa [r, ha, hb] using key

/-- In a connected diagram every corner lies on the right or on the left of a circle `C`, and the
potential is smaller by one on the left. -/
theorem side_cases (hc : D.IsConnected) (hχ : D.IsCheckerboardColouring χ)
    (h1 : ∀ d, g (D.nextCorner d) = g d) (h2 : ∀ d, g (D.edge d) = g d - circleFlow χ C d)
    {a : D.Dart} (ha : χ a = false) (hC : D.dartCircle s a = C) (b : D.Dart) :
    (SameSide D s C a b ∧ g b = g a) ∨ (SameSide D s C (D.edge a) b ∧ g b = g a - 1) := by
  have hga : g (D.edge a) = g a - 1 := by
    rw [h2, circleFlow, if_pos hC, ha]
    simp
  suffices h : SameSide D s C a b ∨ SameSide D s C (D.edge a) b from
    h.imp (fun h => ⟨h, (eq_of_sameSide hχ h1 h2 h).symm⟩)
      fun h => ⟨h, by rw [← eq_of_sameSide hχ h1 h2 h, hga]⟩
  refine corner_induction hc (P := fun b => SameSide D s C a b ∨ SameSide D s C (D.edge a) b)
    (fun d => ?_) (fun d hd => ?_) (Or.inl (.refl _ a)) b
  · have h := sameSide_nextCorner C d
    exact ⟨Or.imp (·.trans h) (·.trans h), Or.imp (·.trans h.symm) (·.trans h.symm)⟩
  · by_cases hdC : D.dartCircle s d = C
    · cases hd' : χ d
      · exact Or.inr (sameSide_of_circle hχ ha hd' (hC.trans hdC.symm)).2
      · have h := (sameSide_of_circle (C := C) hχ ha (b := D.edge d) (by rw [hχ.2, hd']; rfl)
          (by rw [D.dartCircle_edge, hC, hdC])).1
        exact Or.inl h
    · exact hd.imp (·.trans (sameSide_edge hdC)) (·.trans (sameSide_edge hdC))

end Potential

/-- Two corners are on the same side of a circle exactly when a potential of its flow agrees
there. -/
theorem sameSide_iff (hc : D.IsConnected) (hχ : D.IsCheckerboardColouring χ) {C : D.Circle s}
    {g : D.Dart → ℚ} (h1 : ∀ d, g (D.nextCorner d) = g d)
    (h2 : ∀ d, g (D.edge d) = g d - circleFlow χ C d) (a b : D.Dart) :
    (SameSide D s C a b ↔ g a = g b) ∧ (g b - g a = 0 ∨ g b - g a = 1 ∨ g b - g a = -1) := by
  by_cases hC : ∃ d, D.dartCircle s d = C
  · obtain ⟨d, hdC, hd⟩ : ∃ d, D.dartCircle s d = C ∧ χ d = false := by
      obtain ⟨d, hd⟩ := hC
      cases h : χ d
      · exact ⟨d, hd, h⟩
      · exact ⟨D.edge d, by rw [D.dartCircle_edge, hd], by rw [hχ.2, h]; rfl⟩
    rcases side_cases hc hχ h1 h2 hd hdC a with ⟨ha, ea⟩ | ⟨ha, ea⟩ <;>
      rcases side_cases hc hχ h1 h2 hd hdC b with ⟨hb, eb⟩ | ⟨hb, eb⟩
    · exact ⟨iff_of_true (ha.symm.trans hb) (ea.trans eb.symm), Or.inl (by linarith)⟩
    · exact ⟨⟨eq_of_sameSide hχ h1 h2, fun h => absurd h (by rw [ea, eb]; linarith)⟩,
        Or.inr (Or.inr (by linarith))⟩
    · exact ⟨⟨eq_of_sameSide hχ h1 h2, fun h => absurd h (by rw [ea, eb]; linarith)⟩,
        Or.inr (Or.inl (by linarith))⟩
    · exact ⟨iff_of_true (ha.symm.trans hb) (ea.trans eb.symm), Or.inl (by linarith)⟩
  · have h : SameSide D s C a b := corner_induction hc (P := SameSide D s C a)
      (fun d => ⟨fun h => h.trans (sameSide_nextCorner C d),
        fun h => h.trans (sameSide_nextCorner C d).symm⟩)
      (fun d h => h.trans (sameSide_edge fun e => hC ⟨d, e⟩)) (.refl _ a) b
    have e := eq_of_sameSide hχ h1 h2 h
    exact ⟨iff_of_true h e, Or.inl (by linarith)⟩

/-- Two white corners are separated by an even number of circles of a state. -/
theorem even_card_separating (hc : D.IsConnected) (hχ : D.IsCheckerboardColouring χ) {a b : D.Dart}
    (ha : χ a = false) (hb : χ b = false) :
    Even (Nat.card {C : D.Circle s // ¬ SameSide D s C a b}) := by
  classical
  choose g h1 h2 using exists_potential (s := s) hχ
  have hside := fun C => sameSide_iff hc hχ (h1 C) (h2 C) a b
  -- the sum of the potentials jumps as the colour does
  have hsum : ∑ C, (g C b - g C a) = 0 := by
    have key : ∑ C, g C b - (if χ b then 0 else 1) = ∑ C, g C a - (if χ a then 0 else 1) := by
      refine corner_induction hc (P := fun d => ∑ C, g C d - (if χ d then 0 else 1) =
        ∑ C, g C a - (if χ a then 0 else 1)) (fun d => ?_) (fun d hd => ?_) rfl b
      · simp only [h1, hχ.1]
      · rw [← hd, Finset.sum_congr rfl fun C _ => h2 C d, Finset.sum_sub_distrib, hχ.2]
        have e : ∑ C : D.Circle s, ((circleFlow χ C d : ℤ) : ℚ) = if χ d then -1 else 1 := by
          simp only [circleFlow]
          push_cast
          simp
        rw [e]
        cases χ d <;> simp
    rw [ha, hb] at key
    rw [Finset.sum_sub_distrib]
    linarith
  have hcard : (Nat.card {C : D.Circle s // ¬ SameSide D s C a b} : ℚ) =
      2 * (Finset.univ.filter fun C => g C b - g C a = -1).card := by
    have e : ∀ C : D.Circle s, (if ¬ SameSide D s C a b then (1 : ℚ) else 0) =
        (g C b - g C a) + 2 * (if g C b - g C a = -1 then 1 else 0) := fun C => by
      obtain ⟨h3, h4⟩ := hside C
      rcases h4 with h4 | h4 | h4
      · rw [if_neg (not_not.2 (h3.2 (by linarith))), h4]
        norm_num
      · rw [if_pos fun h => by linarith [h3.1 h], h4]
        norm_num
      · rw [if_pos fun h => by linarith [h3.1 h], h4]
        norm_num
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [Finset.sum_congr rfl fun C _ => e C, Finset.sum_add_distrib, hsum, zero_add,
      Finset.mul_sum]
  refine ⟨(Finset.univ.filter fun C => g C b - g C a = -1).card, ?_⟩
  rw [← two_mul]
  exact_mod_cast hcard

/-- **The direction of a circle by its nesting.**  Let the exterior of a connected diagram, with the
corner `x`, be white.  A circle of a state through the dart `d`, directed with white on the right,
has the exterior on its right, so that it runs anticlockwise, exactly when it is inside an even
number of the other circles, those which separate it from the exterior. -/
theorem sameSide_iff_even (hc : D.IsConnected) (hχ : D.IsCheckerboardColouring χ) {x d : D.Dart}
    (hx : χ x = false) (hd : χ d = false) :
    SameSide D s (D.dartCircle s d) x d ↔
      Even (Nat.card {C : D.Circle s // C ≠ D.dartCircle s d ∧ ¬ SameSide D s C x d}) := by
  classical
  have h := even_card_separating (s := s) hc hχ hx hd
  have e : Nat.card {C : D.Circle s // ¬ SameSide D s C x d} =
      Nat.card {C : D.Circle s // C ≠ D.dartCircle s d ∧ ¬ SameSide D s C x d} +
        if SameSide D s (D.dartCircle s d) x d then 0 else 1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    split_ifs with h0
    · rw [add_zero]
      refine congrArg _ (Finset.filter_congr fun C _ => ⟨fun hC => ⟨?_, hC⟩, And.right⟩)
      rintro rfl
      exact hC h0
    · rw [← Finset.card_insert_of_notMem (a := D.dartCircle s d) (by simp)]
      refine congrArg _ (Finset.ext fun C => ?_)
      by_cases hC : C = D.dartCircle s d
      · simp [hC, h0]
      · simp [hC]
  rw [e] at h
  split_ifs at h with h0
  · exact iff_of_true h0 h
  · exact iff_of_false h0 fun h' => by
      obtain ⟨m, hm⟩ := h
      obtain ⟨n, hn⟩ := h'
      omega

/-- The circles of the all-`A` ribbon graph run anticlockwise inside an even number of the other
circles, and clockwise inside an odd number, when the exterior is white. -/
theorem allARibbonGraph_direction (hc : D.IsConnected) (hχ : D.IsCheckerboardColouring χ)
    {x : D.Dart} (hx : χ x = false) (h : {d : D.Dart // χ d = false}) :
    SameSide D (fun _ => false) ((D.allARibbonGraph χ hχ).vert h) x h.1 ↔
      Even (Nat.card {C : D.Circle fun _ => false // C ≠ (D.allARibbonGraph χ hχ).vert h ∧
        ¬ SameSide D (fun _ => false) C x h.1}) :=
  sameSide_iff_even hc hχ hx h.2

end Checks.StateNesting
