/-
Tests of the disjoint union of cobordisms.
-/
import Canon.BarNatan.DisjointUnion
import Canon.Lemmas.BarNatan.IntervalGeneration

/-!
# Tests of the disjoint union of cobordisms

Worked examples, the algebraic laws, and the additivity of the weight.
-/

namespace BarNatan.DisjointUnionSanity

/-- Two cylinders side by side stay two components. -/
theorem cylinders_separate :
    ¬ ((Cobordism.id (Smoothing.circles 1)).disjointUnion
        (Cobordism.id (Smoothing.circles 1))).rel.r
      (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))) (Sum.inr (Sum.inl (Sum.inr (0 : Fin 1)))) :=
  id

/-- A cylinder keeps its two ends together inside a disjoint union. -/
theorem cylinder_joined :
    ((Cobordism.id (Smoothing.circles 1)).disjointUnion
        (Cobordism.id (Smoothing.circles 1))).rel.r
      (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))) (Sum.inr (Sum.inr (Sum.inl (0 : Fin 1)))) :=
  rfl

/-- The closed components of both parts are kept: a sphere beside a sphere gives two spheres. -/
theorem spheres_closed :
    ((Cobordism.elementary 0 0).disjointUnion (Cobordism.elementary 0 0)).closed = {0, 0} :=
  rfl

/-- Disjoint union is functorial in both arguments. -/
theorem functorial {k : ℕ} {A A' A'' : Smoothing 0} {B B' B'' : Smoothing k}
    (C : Cobordism A A') (D : Cobordism B B') (C' : Cobordism A' A'') (D' : Cobordism B' B'') :
    (C.disjointUnion D).comp (C'.disjointUnion D') = (C.comp C').disjointUnion (D.comp D') ∧
      (Cobordism.id A).disjointUnion (Cobordism.id B) = Cobordism.id (A.union B) :=
  ⟨Cobordism.disjointUnion_comp C D C' D', Cobordism.disjointUnion_id A B⟩

/-- The empty surface beside a surface is that surface. -/
theorem empty_disjointUnion {k : ℕ} {B B' : Smoothing k} (D : Cobordism B B') :
    ((Cobordism.id (Smoothing.circles 0)).disjointUnion D).transport (Smoothing.emptyUnion B)
      (Smoothing.emptyUnion B') = D :=
  Cobordism.transport_emptyUnion D

/-- Regrouping three surfaces gives the same surface. -/
theorem regroup {k : ℕ} {A A' B B' : Smoothing 0} {X X' : Smoothing k} (C : Cobordism A A')
    (D : Cobordism B B') (E : Cobordism X X') :
    ((C.disjointUnion D).disjointUnion E).transport (Smoothing.unionAssoc A B X)
      (Smoothing.unionAssoc A' B' X') = C.disjointUnion (D.disjointUnion E) :=
  Cobordism.transport_unionAssoc C D E

/-- The Euler characteristics of the pieces with boundary add up: the total weight is additive. -/
theorem weight_additive {k : ℕ} {A A' : Smoothing 0} {B B' : Smoothing k} (C : Cobordism A A')
    (D : Cobordism B B') :
    (C.disjointUnion D).totalWeight = C.totalWeight + D.totalWeight :=
  Cobordism.totalWeight_disjointUnion C D

/-- A circle of the first part lies on a component of the same genus as before. -/
theorem genus_first_part {k : ℕ} {A A' : Smoothing 0} {B B' : Smoothing k} (C : Cobordism A A')
    (D : Cobordism B B') (l : A'.Loop) :
    (C.disjointUnion D).genus (Sum.inr (Sum.inr (Sum.inl l))) = C.genus (Sum.inr (Sum.inr l)) :=
  rfl

/-- Every component keeps its genus. -/
theorem genus_kept {k : ℕ} {A A' : Smoothing 0} {B B' : Smoothing k} (C : Cobordism A A')
    (D : Cobordism B B') (p : Port A A') (q : Port B B') :
    (C.disjointUnion D).genus (Cobordism.leftPort A A' B B' p) = C.genus p ∧
      (C.disjointUnion D).genus (Cobordism.rightPort A A' B B' q) = D.genus q := by
  constructor <;> rw [Cobordism.disjointUnion_genus]
  · rw [Cobordism.unionSide_leftPort]; rfl
  · rw [Cobordism.unionSide_rightPort]; rfl

end BarNatan.DisjointUnionSanity
