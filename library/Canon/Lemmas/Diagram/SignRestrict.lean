/-
Signs at the crossings that alternate along the arcs, carried along the Reidemeister moves.
-/
import Canon.Diagram.Linking
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.Erase
import Mathlib.Algebra.Group.Int.Units

/-!
# Sign assignments under erasing crossings

Let signs at the crossings of a diagram change along an arc exactly when the arc is over at both
ends or under at both ends.  Pulling a strand straight through one crossing spoils this, through
two crossings keeps it.  So the signs restrict to the diagram with the crossings of a curl or of a
bigon erased.

## Main results

* `Diagram.PD.ErasesVia.signs_of_closed`: the criterion, by a set of darts closed under the arcs
  that holds one end of each strand at the erased crossings.
* `Diagram.PD.ErasesVia.signs_of_curl`, `Diagram.PD.ErasesVia.signs_of_bigon`: curls and bigons.
* `Diagram.PD.signs_of_relabel`: relabellings.
* `Diagram.PD.componentOf_eq_ite`: the component at a dart is that of the over or under strand.
* `Diagram.PD.label_overComponent_of_carried`, `Diagram.PD.label_underComponent_of_carried`: the
  labels of the two strands at a crossing are carried by a relabelling that carries the labels.
-/

namespace Diagram

/-- Cutting out of a pairing with alternating values a pair with opposite values keeps the values
alternating. -/
theorem detach_alternating {α : Type*} [DecidableEq α] {e : α → α} (he : ∀ x, e (e x) = x)
    (hne : ∀ x, e x ≠ x) {ψ : α → ℤˣ} (h : ∀ x, ψ (e x) = -ψ x) {a b : α} (hab : a ≠ b)
    (hψ : ψ b = -ψ a) (x : α) : ψ (detach e a b x) = -ψ x := by
  by_cases hxa : x = a
  · rw [hxa, detach_left he hne hab, hψ]
  by_cases hxb : x = b
  · rw [hxb, detach_right hne hab, hψ, neg_neg]
  by_cases hea : e x = a
  · rw [detach_apply_of_eq_left he hne hab hea, h, hψ, ← hea, h, neg_neg]
  by_cases heb : e x = b
  · rw [detach_apply_of_eq_right he hne hab heb, h, ← h x, heb, hψ]
  rw [detach_apply_of_ne_of_ne he hxa hxb hea heb, h]

namespace PD

variable {D D' : PD}

/-- Values that alternate along the arcs and across the crossings of a list alternate along the
arcs pulled straight through these crossings. -/
theorem straightened_alternating {ψ : D.Dart → ℤˣ} (hedge : ∀ d, ψ (D.edge d) = -ψ d)
    (cs : List D.Crossing) (hopp : ∀ d : D.Dart, d.1 ∈ cs → ψ (D.opp d) = -ψ d) (d : D.Dart) :
    ψ (D.straightened cs d) = -ψ d := by
  induction cs generalizing d with
  | nil => exact hedge d
  | cons c cs ih =>
    have ih' := fun x => ih (fun d hd => hopp d (List.mem_cons_of_mem _ hd)) x
    have he := D.straightened_straightened cs
    have hne := D.straightened_ne cs
    have h02 : ((c, 0) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    have h13 : ((c, 1) : D.Dart) ≠ (c, 3) := mk_ne_mk_of_ne c (by decide)
    exact detach_alternating (detach_detach he _ _) (detach_ne hne _ _)
      (detach_alternating he hne ih' h02 (hopp (c, 0) List.mem_cons_self)) h13
      (hopp (c, 1) List.mem_cons_self) d

/-- **Restricting signs to a diagram with crossings erased.**  Let the signs `s` of `D'` change
along an arc exactly when it is over at both ends or under at both ends, and let the set `τ` of
darts at the erased crossings be closed under the arcs and hold one end of each strand through
an erased crossing.  Then the signs restricted to `D` have the same property. -/
theorem ErasesVia.signs_of_closed {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) {s : D'.Crossing → ℤˣ}
    (hs : ∀ d : D'.Dart,
      s d.1 * s (D'.edge d).1 = if D'.isOver d = D'.isOver (D'.edge d) then -1 else 1)
    (τ : D'.Dart → Bool) (hedge : ∀ d, τ (D'.edge d) = τ d)
    (hopp : ∀ d : D'.Dart, d.1 ∈ cs → τ (D'.opp d) = !τ d)
    (hout : ∀ d : D'.Dart, d.1 ∉ cs → τ d = false) (d : D.Dart) :
    s (f d.1) * s (f (D.edge d).1) = if D.isOver d = D.isOver (D.edge d) then -1 else 1 := by
  let ψ : D'.Dart → ℤˣ := fun x => s x.1 * (if D'.isOver x = τ x then -1 else 1)
  have h1 : ∀ x, ψ (D'.edge x) = -ψ x := fun x => by
    have hx := hs x
    show s (D'.edge x).1 * _ = -(s x.1 * _)
    rw [hedge]
    rcases Int.units_eq_one_or (s x.1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (s (D'.edge x).1) with h2 | h2 <;>
      cases h3 : D'.isOver x <;> cases h4 : D'.isOver (D'.edge x) <;> cases τ x <;>
      simp [h1, h2, h3, h4] at hx ⊢
  have h2 : ∀ x : D'.Dart, x.1 ∈ cs → ψ (D'.opp x) = -ψ x := fun x hx => by
    show s x.1 * _ = -(s x.1 * _)
    have ho : D'.isOver (D'.opp x) = D'.isOver x := by
      rw [← rot_rot]
      show D'.isOver (x.1, x.2 + 1 + 1) = D'.isOver x
      rw [D'.isOver_rot, D'.isOver_rot, Bool.not_not]
    rw [hopp x hx, ho]
    cases D'.isOver x <;> cases τ x <;> simp
  obtain ⟨c, i⟩ := d
  have key := straightened_alternating h1 cs h2 (f c, i + r c)
  rw [h.2.2.2.1] at key
  have hn : ∀ x, f x ∉ cs := fun x hx => (h.2.2.1 _).1 hx x rfl
  have e1 := h.2.2.2.2 c i
  have e2 := h.2.2.2.2 (D.edge (c, i)).1 (D.edge (c, i)).2
  simp only [ψ, hout (f c, i + r c) (hn c),
    hout (f (D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1) (hn _), e1, e2] at key
  show s (f c) * _ = _
  rcases Int.units_eq_one_or (s (f c)) with h3 | h3 <;>
    rcases Int.units_eq_one_or (s (f (D.edge (c, i)).1)) with h4 | h4 <;>
    cases h5 : D.isOver (c, i) <;> cases h6 : D.isOver (D.edge (c, i)) <;>
    simp [h3, h4, h5, h6] at key ⊢

/-- Signs restrict to the diagram with the crossing of a curl erased. -/
theorem ErasesVia.signs_of_curl {d : D'.Dart} (hd : D'.edge d = D'.rot d)
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia [d.1] D f r)
    {s : D'.Crossing → ℤˣ}
    (hs : ∀ x : D'.Dart,
      s x.1 * s (D'.edge x).1 = if D'.isOver x = D'.isOver (D'.edge x) then -1 else 1)
    (x : D.Dart) :
    s (f x.1) * s (f (D.edge x).1) = if D.isOver x = D.isOver (D.edge x) then -1 else 1 := by
  have hd' : D'.edge (D'.rot d) = d := by rw [← hd, D'.edge_edge]
  have key : ∀ i j : ZMod 4,
      decide (i + 2 = j ∨ i + 2 = j + 1) = !decide (i = j ∨ i = j + 1) := by decide
  refine h.signs_of_closed hs (fun y => decide (y = d ∨ y = D'.rot d)) (fun y => ?_)
    (fun y hy => ?_)
    (fun y hy => ?_) x
  · refine decide_eq_decide.2 ⟨?_, ?_⟩
    · rintro (e | e) <;> have e' := congrArg D'.edge e <;> rw [D'.edge_edge] at e' <;>
        simp only [hd, hd'] at e'
      · exact Or.inr e'
      · exact Or.inl e'
    · rintro (rfl | rfl)
      · exact Or.inr hd
      · exact Or.inl hd'
  · obtain ⟨c, i⟩ := y
    obtain ⟨c', j⟩ := d
    obtain rfl : c = c' := List.mem_singleton.1 hy
    simp only [opp, rot, Prod.mk.injEq, true_and]
    exact key i j
  · simp only [decide_eq_false_iff_not]
    rintro (rfl | rfl) <;> exact hy List.mem_cons_self

/-- Signs restrict to the diagram with the crossings of a bigon erased. -/
theorem ErasesVia.signs_of_bigon {a b : D'.Dart} (hne : a.1 ≠ b.1)
    (hab : D'.edge (D'.rot a) = b) (hba : D'.edge (D'.rot b) = a)
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia [a.1, b.1] D f r)
    {s : D'.Crossing → ℤˣ}
    (hs : ∀ x : D'.Dart,
      s x.1 * s (D'.edge x).1 = if D'.isOver x = D'.isOver (D'.edge x) then -1 else 1)
    (x : D.Dart) :
    s (f x.1) * s (f (D.edge x).1) = if D.isOver x = D.isOver (D.edge x) then -1 else 1 := by
  have hab' : D'.edge b = D'.rot a := by rw [← hab, D'.edge_edge]
  have hba' : D'.edge a = D'.rot b := by rw [← hba, D'.edge_edge]
  have key : ∀ i j : ZMod 4,
      decide (i + 2 = j ∨ i + 2 = j + 1) = !decide (i = j ∨ i = j + 1) := by decide
  refine h.signs_of_closed hs
    (fun y => decide (y = a ∨ y = D'.rot a ∨ y = b ∨ y = D'.rot b)) (fun y => ?_) (fun y hy => ?_)
    (fun y hy => ?_) x
  · refine decide_eq_decide.2 ⟨?_, ?_⟩
    · rintro (e | e | e | e) <;> have e' := congrArg D'.edge e <;> rw [D'.edge_edge] at e' <;>
        simp only [hab, hba, hab', hba'] at e'
      exacts [Or.inr (Or.inr (Or.inr e')), Or.inr (Or.inr (Or.inl e')), Or.inr (Or.inl e'),
        Or.inl e']
    · rintro (rfl | rfl | rfl | rfl)
      exacts [Or.inr (Or.inr (Or.inr hba')), Or.inr (Or.inr (Or.inl hab)),
        Or.inr (Or.inl hab'), Or.inl hba]
  · obtain ⟨c, i⟩ := y
    obtain ⟨ca, ia⟩ := a
    obtain ⟨cb, ib⟩ := b
    have hne' : ca ≠ cb := hne
    rcases List.mem_pair.1 hy with e | e <;> obtain rfl := e <;>
      simp only [opp, rot, Prod.mk.injEq, hne', hne'.symm, false_and, or_false, false_or,
        true_and]
    · exact key i ia
    · exact key i ib
  · simp only [decide_eq_false_iff_not]
    rintro (rfl | rfl | rfl | rfl) <;> exact hy (List.mem_pair.2 (by simp [rot]))

/-- Signs are carried along a relabelling. -/
theorem signs_of_relabel {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (hedge : ∀ c i, D'.edge (f c, i + r c) =
      (f (D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1))
    (hover : ∀ c i, D'.isOver (f c, i + r c) = D.isOver (c, i)) {s : D'.Crossing → ℤˣ}
    (hs : ∀ d : D'.Dart,
      s d.1 * s (D'.edge d).1 = if D'.isOver d = D'.isOver (D'.edge d) then -1 else 1)
    (d : D.Dart) :
    s (f d.1) * s (f (D.edge d).1) = if D.isOver d = D.isOver (D.edge d) then -1 else 1 := by
  have h := hs (f d.1, d.2 + r d.1)
  rwa [hedge, hover, hover] at h

/-- The component at a dart is that of the over strand or of the under strand at its crossing. -/
theorem componentOf_eq_ite (D : PD) (d : D.Dart) :
    D.componentOf d = if D.isOver d then D.overComponent d.1 else D.underComponent d.1 := by
  obtain ⟨c, i⟩ := d
  have h02 : D.componentOf (c, 2) = D.componentOf (c, 0) := D.componentOf_opp (c, 0)
  have h13 : D.componentOf (c, 3) = D.componentOf (c, 1) := D.componentOf_opp (c, 1)
  rw [D.isOver_eq]
  unfold overComponent underComponent
  rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl | rfl | rfl | rfl <;>
    cases D.oddOver c <;> simp (config := { decide := true }) [h02, h13]

variable {β : Type*} {lab : D.Component → β} {lab' : D'.Component → β}

/-- The label of the over strand is carried along a relabelling of the darts at a crossing that
carries over strands to over strands and labels to labels. -/
theorem label_overComponent_of_carried {c : D.Crossing} {c' : D'.Crossing} {k : ZMod 4}
    (hover : ∀ i, D'.isOver (c', i + k) = D.isOver (c, i))
    (hlab : ∀ i, lab' (D'.componentOf (c', i + k)) = lab (D.componentOf (c, i))) :
    lab' (D'.overComponent c') = lab (D.overComponent c) := by
  have hi : D.isOver (c, if D.oddOver c then 1 else 0) = true := by
    rw [D.isOver_eq]
    cases D.oddOver c <;> decide
  have h := hlab (if D.oddOver c then 1 else 0)
  rwa [componentOf_eq_ite, componentOf_eq_ite, hover, hi, if_pos rfl, if_pos rfl] at h

/-- The label of the under strand is carried along such a relabelling. -/
theorem label_underComponent_of_carried {c : D.Crossing} {c' : D'.Crossing} {k : ZMod 4}
    (hover : ∀ i, D'.isOver (c', i + k) = D.isOver (c, i))
    (hlab : ∀ i, lab' (D'.componentOf (c', i + k)) = lab (D.componentOf (c, i))) :
    lab' (D'.underComponent c') = lab (D.underComponent c) := by
  have hi : D.isOver (c, if D.oddOver c then 0 else 1) = false := by
    rw [D.isOver_eq]
    cases D.oddOver c <;> decide
  have h := hlab (if D.oddOver c then 0 else 1)
  rwa [componentOf_eq_ite, componentOf_eq_ite, hover, hi, if_neg Bool.false_ne_true,
    if_neg Bool.false_ne_true] at h

end PD

end Diagram
