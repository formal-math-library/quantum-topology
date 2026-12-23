/-
Arcs and nodes of a frame.
-/
import Canon.Lemmas.Diagram.Layout.Frame

/-!
# Arcs and nodes

The ends of the arcs of a frame are its nodes.  Every point of the circles is a node or lies
inside exactly one arc; every node is the first end of one arc and the last end of one arc; to be
one node is an equivalence relation of parameters.

## Main results

* `Diagram.Layout.Frame.exists_inArc_or_isNode`, `Diagram.Layout.Frame.InArc.unique`.
* `Diagram.Layout.Frame.exists_endPoint_true`: every node is a last end.
* `Diagram.Layout.Frame.SameNode.trans`.
-/

open Set

noncomputable section

namespace Diagram.Layout.Frame

variable {k : ℕ} {F : Frame k}

/-- The parameter is an end of an arc. -/
def IsNode (F : Frame k) (x : CirclePoint k) : Prop :=
  ∃ e, SamePoint x (F.endPoint e false)

/-- The first end of an arc is at its starting parameter. -/
theorem endPoint_false (e : F.Arc) : F.endPoint e false = (F.comp e, F.start e) := rfl

/-- The last end of an arc is at its stopping parameter. -/
theorem endPoint_true (e : F.Arc) : F.endPoint e true = (F.comp e, F.stop e) := rfl

/-- Lying inside an arc depends only on the point of the circles. -/
theorem InArc.congr {e : F.Arc} {x y : CirclePoint k} (h : SamePoint x y) (hy : F.InArc e y) :
    F.InArc e x := by
  obtain ⟨hc, m, hm⟩ := h
  obtain ⟨hn, n, h1, h2⟩ := hy
  exact ⟨hc.trans hn, n - m, by push_cast; linarith, by push_cast; linarith⟩

/-- Being a node depends only on the point of the circles. -/
theorem IsNode.congr {x y : CirclePoint k} (h : SamePoint x y) (hy : F.IsNode y) : F.IsNode x :=
  hy.imp fun _ he => h.trans he

/-- A first end is a node. -/
theorem isNode_endPoint_false (e : F.Arc) : F.IsNode (F.endPoint e false) :=
  ⟨e, SamePoint.refl _⟩

/-- The interior of an arc lies in no other arc. -/
theorem InArc.unique {e e' : F.Arc} {x : CirclePoint k} (h : F.InArc e x) (h' : F.InArc e' x) :
    e = e' :=
  (F.cover x).unique (h.2.imp fun _ hn => ⟨h.1, hn.1.le, hn.2⟩)
    (h'.2.imp fun _ hn => ⟨h'.1, hn.1.le, hn.2⟩)

/-- A multiple of the period strictly between `0` and one period does not exist. -/
theorem not_between_periods {n : ℤ} (h1 : 0 < (n : ℝ) * (2 * Real.pi))
    (h2 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi) : False := by
  have h0 : (0 : ℝ) < n := (mul_pos_iff_of_pos_right (by positivity)).1 h1
  have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h0' : 0 < n := by exact_mod_cast h0
  have h3' : n < 1 := by exact_mod_cast h3
  omega

/-- An end is not inside an arc. -/
theorem IsNode.not_inArc {x : CirclePoint k} (hx : F.IsNode x) (e : F.Arc) : ¬ F.InArc e x := by
  intro h
  obtain ⟨e', he'⟩ := hx
  obtain rfl : e = e' := by
    refine (F.cover (F.endPoint e' false)).unique ?_
      ⟨0, rfl, by simp [endPoint_false], by simp [endPoint_false, F.start_lt_stop e']⟩
    exact ((h.congr he'.symm).2).imp fun _ hn => ⟨(h.congr he'.symm).1, hn.1.le, hn.2⟩
  obtain ⟨-, n, h1, h2⟩ := h.congr he'.symm
  simp only [endPoint_false] at h1 h2
  exact not_between_periods (n := n) (by linarith) (by linarith [F.stop_le e])

/-- Every point is a node or inside an arc. -/
theorem exists_inArc_or_isNode (x : CirclePoint k) : (∃ e, F.InArc e x) ∨ F.IsNode x := by
  obtain ⟨e, ⟨n, hc, h1, h2⟩, -⟩ := F.cover x
  rcases h1.eq_or_lt with h | h
  · exact Or.inr ⟨e, hc, -n, by rw [endPoint_false]; push_cast; linarith⟩
  · exact Or.inl ⟨e, hc, n, h, h2⟩

/-- A point inside an arc near its last end lies on that arc only. -/
theorem eq_of_stop_eq {e e' : F.Arc} (h : SamePoint (F.endPoint e true) (F.endPoint e' true)) :
    e = e' := by
  set d := min (F.stop e - F.start e) (F.stop e' - F.start e') / 2 with hd
  have hd0 : 0 < d := by
    have := lt_min (sub_pos.2 (F.start_lt_stop e)) (sub_pos.2 (F.start_lt_stop e'))
    linarith
  have h1 := min_le_left (F.stop e - F.start e) (F.stop e' - F.start e')
  have h2 := min_le_right (F.stop e - F.start e) (F.stop e' - F.start e')
  obtain ⟨hc, m, hm⟩ := h
  simp only [endPoint_true] at hc hm
  refine InArc.unique (x := (F.comp e, F.stop e - d)) ⟨rfl, 0, ?_, ?_⟩ ⟨hc, -m, ?_, ?_⟩ <;>
    push_cast <;> simp <;> linarith

/-- A last end is a node. -/
theorem isNode_endPoint_true (e : F.Arc) : F.IsNode (F.endPoint e true) := by
  refine (exists_inArc_or_isNode _).resolve_left ?_
  rintro ⟨e', hc, n, h1, h2⟩
  simp only [endPoint_true] at hc h1 h2
  set d := min (F.stop e + n * (2 * Real.pi) - F.start e') (F.stop e - F.start e) / 2 with hd
  have hd0 : 0 < d := by
    have := lt_min (sub_pos.2 h1) (sub_pos.2 (F.start_lt_stop e))
    linarith
  have hd1 := min_le_left (F.stop e + n * (2 * Real.pi) - F.start e') (F.stop e - F.start e)
  have hd2 := min_le_right (F.stop e + n * (2 * Real.pi) - F.start e') (F.stop e - F.start e)
  obtain rfl : e = e' := by
    refine InArc.unique (x := (F.comp e, F.stop e - d)) ⟨rfl, 0, ?_, ?_⟩ ⟨hc, n, ?_, ?_⟩ <;>
      push_cast <;> linarith
  refine not_between_periods (n := -n) (by push_cast; linarith) ?_
  push_cast
  linarith [F.stop_le e]

/-- Both ends of an arc are nodes. -/
theorem isNode_endPoint (e : F.Arc) : ∀ v, F.IsNode (F.endPoint e v)
  | false => isNode_endPoint_false e
  | true => isNode_endPoint_true e

/-- Every node is the last end of an arc. -/
theorem exists_endPoint_true {x : CirclePoint k} (hx : F.IsNode x) :
    ∃ e, SamePoint x (F.endPoint e true) := by
  choose σ hσ using fun e : F.Arc => isNode_endPoint_true e
  have hinj : Function.Injective σ := fun e e' he =>
    eq_of_stop_eq ((hσ e).trans (he ▸ (hσ e').symm))
  obtain ⟨e, he⟩ := hx
  obtain ⟨e', rfl⟩ := (Finite.injective_iff_surjective.1 hinj) e
  exact ⟨e', he.trans (hσ e').symm⟩

/-- Points of a closed arc lie inside it or at one of its ends. -/
theorem onStretch_cases {e : F.Arc} {x : CirclePoint k}
    (h : F.OnStretch e (F.start e) (F.stop e) x) :
    F.InArc e x ∨ ∃ v, SamePoint x (F.endPoint e v) := by
  obtain ⟨hc, n, h1, h2⟩ := h
  rcases h1.eq_or_lt with h1 | h1
  · exact Or.inr ⟨false, hc, -n, by rw [endPoint_false]; push_cast; linarith⟩
  rcases h2.eq_or_lt with h2 | h2
  · exact Or.inr ⟨true, hc, -n, by rw [endPoint_true]; push_cast; linarith⟩
  exact Or.inl ⟨hc, n, h1, h2⟩

/-- Pairing of parameters at a crossing is symmetric. -/
theorem IsPair.symm {x y : CirclePoint k} (h : F.IsPair x y) : F.IsPair y x :=
  h.imp fun _ h => h.symm.imp And.symm And.symm

/-- Pairing depends only on the points of the circles. -/
theorem IsPair.congr {x x' y y' : CirclePoint k} (hx : SamePoint x' x) (hy : SamePoint y' y)
    (h : F.IsPair x y) : F.IsPair x' y' :=
  h.imp fun _ h =>
    h.imp (fun h => ⟨hx.trans h.1, hy.trans h.2⟩) fun h => ⟨hx.trans h.1, hy.trans h.2⟩

/-- A paired parameter is a node. -/
theorem IsPair.isNode {x y : CirclePoint k} (h : F.IsPair x y) : F.IsNode x := by
  obtain ⟨c, h | h⟩ := h
  · exact (F.over_eq_start c).imp fun e he => h.1.trans he
  · exact (F.under_eq_start c).imp fun e he => h.1.trans he

/-- A parameter has one partner. -/
theorem IsPair.unique {x y y' : CirclePoint k} (h : F.IsPair x y) (h' : F.IsPair x y') :
    SamePoint y y' := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain rfl := (F.branch_inj c c').1 (h1.symm.trans h3)
    exact h2.trans h4.symm
  · exact ((F.branch_inj c c').2.2 (h1.symm.trans h3)).elim
  · exact ((F.branch_inj c' c).2.2 (h3.symm.trans h1)).elim
  · obtain rfl := (F.branch_inj c c').2.1 (h1.symm.trans h3)
    exact h2.trans h4.symm

/-- Every parameter is the same node as itself. -/
theorem SameNode.refl (x : CirclePoint k) : F.SameNode x x :=
  Or.inl (SamePoint.refl x)

/-- Being one node is symmetric. -/
theorem SameNode.symm {x y : CirclePoint k} (h : F.SameNode x y) : F.SameNode y x :=
  h.imp SamePoint.symm IsPair.symm

/-- Being one node is transitive. -/
theorem SameNode.trans {x y z : CirclePoint k} (h : F.SameNode x y) (h' : F.SameNode y z) :
    F.SameNode x z := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h'.congr h (SamePoint.refl z))
  · exact Or.inr (h.congr (SamePoint.refl x) h'.symm)
  · exact Or.inl (h.symm.unique h')

/-- A parameter of the same node as a node is a node. -/
theorem SameNode.isNode {x y : CirclePoint k} (h : F.SameNode x y) (hy : F.IsNode y) :
    F.IsNode x :=
  h.elim (fun h => hy.congr h) IsPair.isNode

/-- A node is prohibited. -/
theorem IsNode.prohibited {η : ℝ} (hη : 0 ≤ η) {x : CirclePoint k} (hx : F.IsNode x) :
    F.Prohibited η x := by
  obtain ⟨e, hc, n, hn⟩ := hx
  rw [endPoint_false] at hc hn
  exact Or.inl ⟨e, Or.inl ⟨hc, -n, by push_cast; linarith, by push_cast; linarith⟩⟩

/-- The interior of an arc of the forest is prohibited. -/
theorem InArc.prohibited {η : ℝ} {e : F.Arc} {x : CirclePoint k} (he : e ∈ F.tree)
    (hx : F.InArc e x) : F.Prohibited η x :=
  Or.inr ⟨e, he, hx.1, hx.2.imp fun _ hn => ⟨hn.1.le, hn.2.le⟩⟩

end Diagram.Layout.Frame
