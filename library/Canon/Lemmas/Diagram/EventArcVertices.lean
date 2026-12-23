/-
The double points of the arcs of a kink or of a bigon lie on the open arcs.
-/
import Canon.Lemmas.Diagram.EventCurves

/-!
# Double points of the arcs of a kink and of a bigon

The patterns `Diagram.IsKinkPair` and `Diagram.IsBigonPair` describe what one arc, or two arcs,
of two systems of closed plane curves look like: where they are injective and where they meet.
For systems of period `2π` this file reads off that no double point of such arcs has one of its
parameter points at an end of an arc: a double point of two parameter points of the closed arcs
has its parameter points on the open arcs.

* `Diagram.IsKinkPair.inArc_of_eq`: the statement for a kink.
* `Diagram.IsBigonPair.inArc_of_eq`: the statement for a bigon.
-/

open Set

namespace Diagram

variable {n : ℕ}

open PlaneDiagram

/-- Two parameters whose translates by multiples of `2π` agree are the same point of the
circle. -/
theorem sameParam_of_add_eq_add {i : Fin n} {u v : ℝ} {k k' : ℤ}
    (h : u + k * (2 * Real.pi) = v + k' * (2 * Real.pi)) : SameParam i i u v :=
  ⟨rfl, k' - k, by push_cast; linarith⟩

/-- **No double point of a kink pattern lies at an end of the arc.**  Let the arc `[a, b]` of the
`i`-th curve of the system `D` have no double point and the same arc of the system `H` exactly
one, at parameters of the open arc, both systems of period `2π`.  If two different points of the
circles on the closed arc have the same image under `D`, or under `H`, then the first of them
lies on the open arc.  (Under `D` there are no such points at all.) -/
theorem IsKinkPair.inArc_of_eq {D H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {i : Fin n}
    {a b : ℝ} {z : ℝ × ℝ} (hk : IsKinkPair D H i a b z)
    (hD : ∀ l, Function.Periodic (D l) (2 * Real.pi))
    (hH : ∀ l, Function.Periodic (H l) (2 * Real.pi)) {l m : Fin n} {u v : ℝ}
    (hne : ¬ SameParam l m u v) (hu : OnArc i a b l u) (hv : OnArc i a b m v) :
    (D l u = D m v → InArc i a b l u) ∧ (H l u = H m v → InArc i a b l u) := by
  obtain ⟨hl, k, hk₁⟩ := hu
  obtain ⟨hm, k', hk₂⟩ := hv
  subst l m
  have hne' : u + k * (2 * Real.pi) ≠ v + k' * (2 * Real.pi) := fun h =>
    hne (sameParam_of_add_eq_add h)
  constructor
  · intro heq
    have h1 : D i (u + k * (2 * Real.pi)) = D i (v + k' * (2 * Real.pi)) := by
      rw [(hD i).int_mul k u, (hD i).int_mul k' v, heq]
    exact absurd (hk.injOn hk₁ hk₂ h1) hne'
  · intro heq
    have h1 : H i (u + k * (2 * Real.pi)) = H i (v + k' * (2 * Real.pi)) := by
      rw [(hH i).int_mul k u, (hH i).int_mul k' v, heq]
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · obtain ⟨e1, -⟩ := (hk.eq_iff _ hk₁ _ hk₂ hlt).1 h1
      exact ⟨rfl, k, e1 ▸ hk.mem₁⟩
    · obtain ⟨-, e2⟩ := (hk.eq_iff _ hk₂ _ hk₁ hlt).1 h1.symm
      exact ⟨rfl, k, e2 ▸ hk.mem₂⟩

/-- **No common point of a bigon pattern lies at an end of an arc.**  Let the arcs `[a, b]` of
the `i`-th curve and `[a', b']` of the `j`-th curve have no double points in the systems `D` and
`H`, be disjoint in `D` and meet in `H` exactly at two points with parameters in the open arcs,
both systems of period `2π`.  If two different points of the circles on the closed arcs have the
same image under `D`, or under `H`, then the first of them lies on one of the open arcs.  (Under
`D` there are no such points at all.) -/
theorem IsBigonPair.inArc_of_eq {D H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {i j : Fin n}
    {a b a' b' : ℝ} {z₁ z₂ : ℝ × ℝ} (hb : IsBigonPair D H i j a b a' b' z₁ z₂)
    (hD : ∀ l, Function.Periodic (D l) (2 * Real.pi))
    (hH : ∀ l, Function.Periodic (H l) (2 * Real.pi)) {l m : Fin n} {u v : ℝ}
    (hne : ¬ SameParam l m u v) (hu : OnArc i a b l u ∨ OnArc j a' b' l u)
    (hv : OnArc i a b m v ∨ OnArc j a' b' m v) :
    (D l u = D m v → InArc i a b l u ∨ InArc j a' b' l u) ∧
      (H l u = H m v → InArc i a b l u ∨ InArc j a' b' l u) := by
  have hper : ∀ (Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ l, Function.Periodic (Q l) (2 * Real.pi)) → ∀ {l m : Fin n} {u v : ℝ} (k k' : ℤ),
      Q l u = Q m v → Q l (u + k * (2 * Real.pi)) = Q m (v + k' * (2 * Real.pi)) := by
    intro Q hQ l m u v k k' heq
    rw [(hQ l).int_mul k u, (hQ m).int_mul k' v, heq]
  rcases hu with ⟨hl, k, hk₁⟩ | ⟨hl, k, hk₁⟩ <;> rcases hv with ⟨hm, k', hk₂⟩ | ⟨hm, k', hk₂⟩ <;>
    subst l m
  · -- both points on the first arc
    have hne' : u + k * (2 * Real.pi) ≠ v + k' * (2 * Real.pi) := fun h =>
      hne (sameParam_of_add_eq_add h)
    exact ⟨fun heq => absurd (hb.injOn_left₁ hk₁ hk₂ (hper D hD k k' heq)) hne',
      fun heq => absurd (hb.injOn_right₁ hk₁ hk₂ (hper H hH k k' heq)) hne'⟩
  · -- the first point on the first arc, the second on the second arc
    refine ⟨fun heq => absurd (hper D hD k k' heq) (hb.ne _ hk₁ _ hk₂), fun heq => ?_⟩
    rcases (hb.eq_iff _ hk₁ _ hk₂).1 (hper H hH k k' heq) with h1 | h1
    · have e1 : u + k * (2 * Real.pi) = z₁.1 := congrArg Prod.fst h1
      exact Or.inl ⟨rfl, k, e1 ▸ hb.mem₁.1⟩
    · have e1 : u + k * (2 * Real.pi) = z₂.1 := congrArg Prod.fst h1
      exact Or.inl ⟨rfl, k, e1 ▸ hb.mem₂.1⟩
  · -- the first point on the second arc, the second on the first arc
    refine ⟨fun heq => absurd (hper D hD k' k heq.symm) (hb.ne _ hk₂ _ hk₁), fun heq => ?_⟩
    rcases (hb.eq_iff _ hk₂ _ hk₁).1 (hper H hH k' k heq.symm) with h1 | h1
    · have e1 : u + k * (2 * Real.pi) = z₁.2 := congrArg Prod.snd h1
      exact Or.inr ⟨rfl, k, e1 ▸ hb.mem₁.2⟩
    · have e1 : u + k * (2 * Real.pi) = z₂.2 := congrArg Prod.snd h1
      exact Or.inr ⟨rfl, k, e1 ▸ hb.mem₂.2⟩
  · -- both points on the second arc
    have hne' : u + k * (2 * Real.pi) ≠ v + k' * (2 * Real.pi) := fun h =>
      hne (sameParam_of_add_eq_add h)
    exact ⟨fun heq => absurd (hb.injOn_left₂ hk₁ hk₂ (hper D hD k k' heq)) hne',
      fun heq => absurd (hb.injOn_right₂ hk₁ hk₂ (hper H hH k k' heq)) hne'⟩

end Diagram
