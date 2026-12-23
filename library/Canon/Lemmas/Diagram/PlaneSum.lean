/-
The code of a knot diagram made of two knot diagrams side by side.
-/
import Canon.Lemmas.Diagram.LinkSum

/-!
# The code of a sum of two knot diagrams

Let `D₁`, `D₂` and `D` be knot diagrams such that `D₁` has its crossings at parameters with
`cos t < 0`, `D₂` has its crossings at parameters with `cos t > 0`, and `D` follows `D₁` near the
crossings of `D₁` and `D₂` near the crossings of `D₂`, and has no other crossings
(`Diagram.PlaneDiagram.IsPlaneSum`).  This is the picture of a connected sum: the two summands are
drawn side by side and `D` runs through the tangle of the first and then through the tangle of the
second.

## Main results

* `Diagram.PlaneDiagram.IsPlaneSum.presents_left`, `Diagram.PlaneDiagram.IsPlaneSum.presents_right`:
  if one of the two diagrams has no crossing, a code of the other one is a code of `D`.
* `Diagram.PlaneDiagram.IsPlaneSum.exists_presents_connectSum`: if codes of `D₁` and `D₂` both have
  crossings, their connected sum along two suitable arcs, `Diagram.PD.connectSum`, is a code of
  `D`.
-/

namespace Diagram

/-- The same parameter point has the same cosine. -/
theorem SameParam.cos_eq {n : ℕ} {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) :
    Real.cos s = Real.cos t := by
  obtain ⟨-, m, hm⟩ := h
  have hs : s = t + m * (2 * Real.pi) := by linarith
  rw [hs, Real.cos_add_int_mul_two_pi]

namespace PlaneDiagram

/-- Through a crossing passes a second branch of the diagram. -/
theorem exists_not_sameParam_of_mem_crossings {n : ℕ} (D : PlaneDiagram n) {i : Fin n} {s : ℝ}
    (h : D i s ∈ D.crossings) : ∃ j t, D j t = D i s ∧ ¬ SameParam i j s t := by
  obtain ⟨i₁, i₂, s₁, s₂, h1, h2, hne⟩ := h
  by_cases hs : SameParam i i₁ s s₁
  · exact ⟨i₂, s₂, h2, fun h' => hne (hs.symm.trans h')⟩
  · exact ⟨i₁, s₁, h1, hs⟩

/-- The knot diagram `D` is made of the knot diagrams `D₁` and `D₂` side by side: the curve of
`D₁` passes through its crossings at parameters with `cos t < 0`, that of `D₂` at parameters with
`cos t > 0`; the crossings of `D` are met at the crossing parameters of `D₁` and at those of `D₂`,
and there `D` agrees with `D₁`, or with `D₂`, in its point, its tangent vector and its
overcrossing. -/
structure IsPlaneSum (D₁ D₂ D : PlaneDiagram 1) : Prop where
  /-- The crossings of the first diagram are met at parameters of the left half of the circle. -/
  cos_neg : ∀ t, D₁ 0 t ∈ D₁.crossings → Real.cos t < 0
  /-- The crossings of the second diagram are met at parameters of the right half of the circle. -/
  cos_pos : ∀ t, D₂ 0 t ∈ D₂.crossings → 0 < Real.cos t
  /-- The crossing parameters of the sum are those of the two diagrams. -/
  mem_crossings_iff : ∀ t, D 0 t ∈ D.crossings ↔ D₁ 0 t ∈ D₁.crossings ∨ D₂ 0 t ∈ D₂.crossings
  /-- At the crossing parameters of the first diagram the sum agrees with it. -/
  left : ∀ t, D₁ 0 t ∈ D₁.crossings →
    D 0 t = D₁ 0 t ∧ deriv (D 0) t = deriv (D₁ 0) t ∧ (D.IsOver 0 t ↔ D₁.IsOver 0 t)
  /-- At the crossing parameters of the second diagram the sum agrees with it. -/
  right : ∀ t, D₂ 0 t ∈ D₂.crossings →
    D 0 t = D₂ 0 t ∧ deriv (D 0) t = deriv (D₂ 0) t ∧ (D.IsOver 0 t ↔ D₂.IsOver 0 t)

namespace IsPlaneSum

variable {D₁ D₂ D : PlaneDiagram 1}

/-- A crossing of the first diagram and a crossing of the second are different points of the
plane. -/
theorem apply_ne (h : IsPlaneSum D₁ D₂ D) {s t : ℝ} (hs : D₁ 0 s ∈ D₁.crossings)
    (ht : D₂ 0 t ∈ D₂.crossings) : D₁ 0 s ≠ D₂ 0 t := by
  intro heq
  obtain ⟨j, s', hs', hne⟩ := D₁.exists_not_sameParam_of_mem_crossings hs
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hs'' : D₁ 0 s' ∈ D₁.crossings := hs' ▸ hs
  have e1 : D 0 s = D 0 s' := by rw [(h.left s hs).1, (h.left s' hs'').1, hs']
  have e2 : D 0 s' = D 0 t := by rw [(h.left s' hs'').1, (h.right t ht).1, hs', heq]
  have c1 := h.cos_neg s hs
  have c2 := h.cos_neg s' hs''
  have c3 := h.cos_pos t ht
  rcases D.no_triple e1 e2 with h1 | h1 | h1
  · exact hne h1
  · have := h1.cos_eq
    linarith
  · have := h1.cos_eq
    linarith

/-- If the second diagram has no crossing, a code of the first diagram is a code of the sum. -/
theorem presents_left (h : IsPlaneSum D₁ D₂ D) (h₂ : D₂.crossings = ∅) {P : PD}
    {o : P.Orientation} (hP : P.Presents o D₁) : P.Presents o D := by
  obtain ⟨comp, par, hm⟩ := hP
  refine ⟨comp, par, hm.of_agree (fun i t ht => ?_) fun i t => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h.left t ht
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h.mem_crossings_iff, h₂]
    simp

/-- If the first diagram has no crossing, a code of the second diagram is a code of the sum. -/
theorem presents_right (h : IsPlaneSum D₁ D₂ D) (h₁ : D₁.crossings = ∅) {P : PD}
    {o : P.Orientation} (hP : P.Presents o D₂) : P.Presents o D := by
  obtain ⟨comp, par, hm⟩ := hP
  refine ⟨comp, par, hm.of_agree (fun i t ht => ?_) fun i t => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h.right t ht
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h.mem_crossings_iff, h₁]
    simp

/-- Two knot diagrams side by side are a sum of diagrams along their only components. -/
theorem isLinkSum (h : IsPlaneSum D₁ D₂ D) : IsLinkSum D₁ D₂ D (.refl _) (.refl _) 0 0 := by
  have h0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  refine ⟨fun i t ht => ?_, fun i t ht => ?_, ?_, Set.disjoint_left.2 fun p hp hp' => ?_,
    fun i j => by simp [h0 i, h0 j], rfl, h.cos_neg, h.cos_pos⟩
  · rw [h0 i] at ht ⊢
    exact h.left t ht
  · rw [h0 i] at ht ⊢
    exact h.right t ht
  · ext p
    constructor
    · intro hp
      obtain ⟨i, -, t, -, rfl, -⟩ := id hp
      rw [h0 i] at hp ⊢
      rcases (h.mem_crossings_iff t).1 hp with ht | ht
      · exact .inl ((h.left t ht).1 ▸ ht)
      · exact .inr ((h.right t ht).1 ▸ ht)
    · rintro (hp | hp) <;> obtain ⟨i, -, t, -, rfl, -⟩ := id hp <;> rw [h0 i] at hp ⊢
      · exact (h.left t hp).1 ▸ (h.mem_crossings_iff t).2 (.inl hp)
      · exact (h.right t hp).1 ▸ (h.mem_crossings_iff t).2 (.inr hp)
  · obtain ⟨i, -, s, -, hs, -⟩ := id hp
    obtain ⟨j, -, t, -, ht, -⟩ := id hp'
    rw [h0 i] at hs
    rw [h0 j] at ht
    exact h.apply_ne (hs ▸ hp) (ht ▸ hp') (hs.trans ht.symm)

/-- **The code of a sum of two knot diagrams.**  Let the knot diagram `D` be made of the knot
diagrams `D₁` and `D₂` side by side, and let `(P₁, o₁)` be a code of `D₁` and `(P₂, o₂)` a code of
`D₂`, both with at least one crossing.  Then a connected sum of the two codes, along an arc that
leaves a crossing of `P₁` at a dart `a` and an arc that leaves a crossing of `P₂` at a dart `b`,
is a code of `D`.  The darts `a` and `b` are those along which the curves leave the last crossing
they meet on their halves of the circle. -/
theorem exists_presents_connectSum (h : IsPlaneSum D₁ D₂ D) {P₁ P₂ : PD} {o₁ : P₁.Orientation}
    {o₂ : P₂.Orientation} (h₁ : P₁.Presents o₁ D₁) (h₂ : P₂.Presents o₂ D₂)
    (hP₁ : P₁.numCrossings ≠ 0) (hP₂ : P₂.numCrossings ≠ 0) :
    ∃ (a : P₁.Dart) (b : P₂.Dart) (ha : o₁.out a = true) (hb : o₂.out b = true),
      (P₁.connectSum a P₂ b).Presents (o₁.connectSum o₂ (ha.trans hb.symm)) D := by
  have key : ∀ {D : PlaneDiagram 1} {P : PD} {o : P.Orientation}, P.Presents o D →
      P.numCrossings ≠ 0 → ∃ t, D 0 t ∈ D.crossings := fun {D} {P} {o} hP h0 => by
    obtain ⟨comp, par, hm⟩ := hP
    have := hm.mem_crossings (⟨0, Nat.pos_of_ne_zero h0⟩, 0)
    exact ⟨_, by rwa [Subsingleton.elim (comp _) 0] at this⟩
  exact h.isLinkSum.exists_presents_connectSum h₁ h₂ (key h₁ hP₁) (key h₂ hP₂)

end IsPlaneSum

end PlaneDiagram

end Diagram
