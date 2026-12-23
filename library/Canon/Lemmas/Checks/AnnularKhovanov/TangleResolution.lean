/-
The components of a resolution of a tangle diagram, and the resolutions that backtrack.
-/
import Canon.Lemmas.TemperleyLieb.Ops
import Canon.Lemmas.TemperleyLieb.Rank
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.Tangle.MatchingPlanar

/-!
# Resolutions that backtrack

A resolution of a tangle diagram consists of circles and of arcs between the end points.  It
backtracks if some arc has both ends on the top line.  For a diagram with as many end points below
as above, the arcs of a resolution that does not backtrack join every end point of the bottom line
to the end point above it, since the arcs do not cross.

## Main results

* `Checks.TangleComplex.component_endPoint_eq_iff`: the two ends of an arc.
* `Checks.TangleComplex.component_top_eq_bottom`: the arcs of a resolution that does not backtrack.
-/

namespace Checks.TangleComplex

open TangleB Equiv

variable {a b n : ℕ}

/-- The points of a tangle diagram from which the components of its resolutions are named: the
ends of strands at the crossings, the end points, and the components without crossings. -/
abbrev Point (D : PD a b) : Type := D.Dart ⊕ Fin D.loops

/-- The end point `p` of a diagram. -/
abbrev endPoint (D : PD a b) (p : Fin a ⊕ Fin b) : Point D := Sum.inl (Sum.inr p)

/-- Two points lie on one component of the resolution `s`: they are joined by arcs of the diagram
and the arcs that replace the crossings. -/
def componentSetoid (D : PD a b) (s : D.State) : Setoid (Point D) :=
  Relation.EqvGen.setoid fun x y =>
    (∃ d, x = Sum.inl d ∧ y = Sum.inl (D.edge d)) ∨
      ∃ w, x = Sum.inl (Sum.inl w) ∧ y = Sum.inl (Sum.inl (D.smooth s w))

/-- The components of the resolution `s`, circles and arcs. -/
abbrev Component (D : PD a b) (s : D.State) : Type := Quotient (componentSetoid D s)

/-- The component of the resolution `s` through a point. -/
def component (D : PD a b) (s : D.State) (x : Point D) : Component D s :=
  Quotient.mk _ x

/-- A component is an arc if it has an end point of the diagram; otherwise it is a circle. -/
def IsArc {D : PD a b} {s : D.State} (T : Component D s) : Prop :=
  ∃ p, component D s (endPoint D p) = T

/-- A resolution backtracks if some arc of it has both its ends on the top line. -/
def Backtracks (D : PD a b) (s : D.State) : Prop :=
  ∃ i j, i ≠ j ∧ component D s (endPoint D (Sum.inr i)) = component D s (endPoint D (Sum.inr j))

variable {D : PD a b} {s : D.State}

/-- The two ends of an arc of the diagram lie on one component. -/
theorem component_edge (d : D.Dart) :
    component D s (Sum.inl (D.edge d)) = component D s (Sum.inl d) :=
  Eq.symm <| Quotient.sound <| show componentSetoid D s _ _ from
    Relation.EqvGen.rel _ _ (Or.inl ⟨d, rfl, rfl⟩)

/-- The two ends of an arc that replaces a crossing lie on one component. -/
theorem component_smooth (w : D.Crossing × ZMod 4) :
    component D s (Sum.inl (Sum.inl (D.smooth s w))) = component D s (Sum.inl (Sum.inl w)) :=
  Eq.symm <| Quotient.sound <| show componentSetoid D s _ _ from
    Relation.EqvGen.rel _ _ (Or.inr ⟨w, rfl, rfl⟩)

/-- A map of the points that is constant along the arcs is constant on the components. -/
theorem eq_of_component_eq {α : Type*} {f : Point D → α}
    (he : ∀ d, f (Sum.inl (D.edge d)) = f (Sum.inl d))
    (hs : ∀ w, f (Sum.inl (Sum.inl (D.smooth s w))) = f (Sum.inl (Sum.inl w))) {x y : Point D}
    (h : component D s x = component D s y) : f x = f y := by
  have h' : Relation.EqvGen _ x y := Quotient.exact h
  clear h
  induction h' with
  | rel x y h =>
    rcases h with ⟨d, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
    · exact (he d).symm
    · exact (hs w).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The ends of an arc.**  The end points on the component of an end point are this point and its
partner. -/
theorem component_endPoint_eq_iff (p q : Fin a ⊕ Fin b) :
    component D s (endPoint D p) = component D s (endPoint D q) ↔ q = p ∨ q = D.partner s p := by
  have hE := D.toRaw.sameCycle_walkPerm_inr_edge_iff s p
  have hS := fun w => D.toRaw.sameCycle_walkPerm_smooth_iff s (Sum.inr p) (Sum.inl w)
  have hP := D.toRaw.sameCycle_walkPerm_inr_iff' s p q
  constructor
  · intro h
    refine hP.1 ?_
    have := eq_of_component_eq (s := s)
      (f := fun x : Point D => Sum.elim (fun d => (D.toRaw.walkPerm s).SameCycle (Sum.inr p) d)
        (fun _ => False) x)
      (fun d => propext (hE d)) (fun w => propext (hS w)) h
    exact this.mp (Perm.SameCycle.refl _ _)
  · intro h
    obtain ⟨i, hi⟩ := (hP.2 h).exists_nat_pow_eq
    have key : ∀ k : ℕ, component D s (Sum.inl ((D.toRaw.walkPerm s ^ k) (Sum.inr p))) =
        component D s (endPoint D p) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ← ih,
          ← component_edge ((D.toRaw.walkPerm s ^ k) (Sum.inr p))]
        rcases h : D.edge ((D.toRaw.walkPerm s ^ k) (Sum.inr p)) with w | q'
        · rw [D.toRaw.walkPerm_of_edge_inl s h]
          exact component_smooth w
        · rw [D.toRaw.walkPerm_of_edge_inr s h]
          rfl
    rw [← key i, hi]
    rfl

/-- **The arcs of a resolution that does not backtrack.**  Each of them joins an end point of the
bottom line to the end point above it. -/
theorem component_top_eq_bottom {D : PD n n} {s : D.State} (h : ¬ Backtracks D s) (i : Fin n) :
    component D s (endPoint D (Sum.inr i)) = component D s (endPoint D (Sum.inl i)) := by
  have hflip : TemperleyLiebB.flipPartner (D.partner s) = TemperleyLiebB.idPartner n := by
    refine (D.partner_isDiagram s).flipPartner.eq_idPartner fun j k hjk => h ⟨j, k, ?_, ?_⟩
    · rintro rfl
      exact (D.partner_isDiagram s).flipPartner.2.1 _ hjk
    · refine (component_endPoint_eq_iff _ _).2 (Or.inr ?_)
      have := congrArg Sum.swap hjk
      simpa [TemperleyLiebB.flipPartner] using this.symm
  refine (component_endPoint_eq_iff _ _).2 (Or.inr ?_)
  have := congrArg Sum.swap (congrFun hflip (Sum.inl i))
  simpa [TemperleyLiebB.flipPartner, TemperleyLiebB.idPartner] using this.symm

/-- No two end points of the bottom line lie on one arc, unless the resolution backtracks. -/
theorem component_bottom_injective {D : PD n n} {s : D.State} (h : ¬ Backtracks D s) :
    Function.Injective fun i => component D s (endPoint D (Sum.inl i)) := by
  intro i j hij
  by_contra hne
  exact h ⟨i, j, hne, by rwa [component_top_eq_bottom h, component_top_eq_bottom h]⟩

end Checks.TangleComplex
