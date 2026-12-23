import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism
import Canon.CobordismProgram.CobordismCategory.Embedded

/-!
# The graphs of the morphisms of the cobordism category

A morphism of the cobordism category is determined by its two times and its graph, and the graph of
a composite is the union of the graphs.

## Main definitions

* `ComparisonTheorems.CobordismCategory.Hom.graph`: the graph of a morphism.

## Main results

* `ComparisonTheorems.CobordismCategory.Hom.graph_comp`
* `ComparisonTheorems.CobordismCategory.Hom.ext_graph`
* `ComparisonTheorems.CobordismCategory.arrow_ext`
-/

open CategoryTheory Set

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-- Every point of `ℝ^∞` has a time and further coordinates. -/
theorem exists_atTime (v : ℕ →₀ ℝ) : ∃ w, atTime (v 0) w = v :=
  ⟨v.comapDomain Nat.succ Nat.succ_injective.injOn, Finsupp.ext fun
    | 0 => atTime_zero _ _
    | i + 1 => atTime_succ _ _ i⟩

/-- Moving a point in time. -/
theorem atTime_add_single (t c : ℝ) (v : ℕ →₀ ℝ) :
    atTime t v + Finsupp.single 0 c = atTime (t + c) v := by
  rw [atTime, atTime, add_right_comm, ← Finsupp.single_add]

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}
  {x y z : Obj θ}

/-- The graph of a morphism; that of an identity is the graph of its object. -/
def Hom.graph : ∀ {x y : Obj θ}, Hom x y → Set ((ℕ →₀ ℝ) × B)
  | _, _, .id x => x.graph
  | _, _, .cobordism f => f.graph

/-- A morphism does not go back in time. -/
theorem Hom.time_le (f : Hom x y) : x.time ≤ y.time := by
  cases f with
  | id => exact le_rfl
  | cobordism f => exact f.time_lt.le

/-- The points of a morphism lie between its walls. -/
theorem Hom.time_mem (f : Hom x y) {q : (ℕ →₀ ℝ) × B} (hq : q ∈ Hom.graph f) :
    q.1 0 ∈ Icc x.time y.time := by
  cases f with
  | id => exact ⟨(x.time_eq hq).ge, (x.time_eq hq).le⟩
  | cobordism f => exact f.time_mem hq

/-- The points of a morphism in the incoming wall are its source. -/
theorem Hom.graph_source (f : Hom x y) : Hom.graph f ∩ {q | q.1 0 = x.time} = x.graph := by
  cases f with
  | id => exact inter_eq_left.2 fun q hq ↦ x.time_eq hq
  | cobordism f => exact f.graph_source

/-- The points of a morphism in the outgoing wall are its target. -/
theorem Hom.graph_target (f : Hom x y) : Hom.graph f ∩ {q | q.1 0 = y.time} = y.graph := by
  cases f with
  | id => exact inter_eq_left.2 fun q hq ↦ x.time_eq hq
  | cobordism f => exact f.graph_target

/-- Every point of a morphism has one structure. -/
theorem Hom.injOn_graph (f : Hom x y) : InjOn Prod.fst (Hom.graph f) := by
  intro z hz z' hz' h
  refine Prod.ext h ?_
  cases f with
  | id => exact x.eq_of_mem hz (by rw [h]; exact hz')
  | cobordism f => exact f.eq_of_mem hz (by rw [h]; exact hz')

/-- The graph of a composite is the union of the graphs. -/
theorem Hom.graph_comp (f : x ⟶ y) (g : y ⟶ z) :
    Hom.graph (f ≫ g) = Hom.graph f ∪ Hom.graph g := by
  change Hom x y at f
  change Hom y z at g
  cases f with
  | id => exact (union_eq_right.2 ((Hom.graph_source g).ge.trans inter_subset_left)).symm
  | cobordism f =>
    cases g with
    | id => exact (union_eq_left.2 (f.graph_target.ge.trans inter_subset_left)).symm
    | cobordism g => rfl

/-- The first part of a composite. -/
theorem Hom.restrict_comp_left (f : x ⟶ y) (g : y ⟶ z) :
    GMTW.restrict (Hom.graph (f ≫ g)) x.time y.time = Hom.graph f := by
  rw [Hom.graph_comp]
  refine subset_antisymm ?_ fun q hq ↦ ⟨.inl hq, Hom.time_mem f hq⟩
  rintro q ⟨hq | hq, ht⟩
  · exact hq
  · exact ((Hom.graph_target f).ge.trans inter_subset_left)
      ((Hom.graph_source g).le ⟨hq, le_antisymm ht.2 (Hom.time_mem g hq).1⟩)

/-- The second part of a composite. -/
theorem Hom.restrict_comp_right (f : x ⟶ y) (g : y ⟶ z) :
    GMTW.restrict (Hom.graph (f ≫ g)) y.time z.time = Hom.graph g := by
  rw [Hom.graph_comp]
  refine subset_antisymm ?_ fun q hq ↦ ⟨.inr hq, Hom.time_mem g hq⟩
  rintro q ⟨hq | hq, ht⟩
  · exact ((Hom.graph_source g).ge.trans inter_subset_left)
      ((Hom.graph_target f).le ⟨hq, le_antisymm (Hom.time_mem f hq).2 ht.1⟩)
  · exact hq

/-- Morphisms with equal ends and the same graph are equal. -/
theorem Hom.heq_of_graph {x' y' : Obj θ} (hx : x = x') (hy : y = y') {f : Hom x y} {g : Hom x' y'}
    (h : Hom.graph f = Hom.graph g) : f ≍ g := by
  subst hx hy
  refine heq_of_eq ?_
  cases f with
  | id =>
    cases g with
    | id => rfl
    | cobordism g => exact absurd g.time_lt (lt_irrefl _)
  | cobordism f =>
    cases g with
    | id => exact absurd f.time_lt (lt_irrefl _)
    | cobordism g => exact congrArg Hom.cobordism (Cobordism.ext h)

/-- Morphisms with the same ends and the same graph are equal. -/
theorem Hom.ext_graph {f g : x ⟶ y} (h : Hom.graph f = Hom.graph g) : f = g :=
  eq_of_heq (Hom.heq_of_graph rfl rfl h)

/-- The times and the graph of a morphism determine it. -/
theorem arrow_ext {f g : Arrow (Obj θ)} (h₁ : f.left.time = g.left.time)
    (h₂ : f.right.time = g.right.time) (h : Hom.graph f.hom = Hom.graph g.hom) : f = g := by
  have hl : f.left = g.left := Obj.ext h₁ <| by
    rw [← Hom.graph_source f.hom, ← Hom.graph_source g.hom, h, h₁]
  have hr : f.right = g.right := Obj.ext h₂ <| by
    rw [← Hom.graph_target f.hom, ← Hom.graph_target g.hom, h, h₂]
  obtain ⟨x, y, f⟩ := f
  obtain ⟨x', y', g⟩ := g
  obtain rfl : x = x' := hl
  obtain rfl : y = y' := hr
  exact congrArg Arrow.mk (Hom.ext_graph h)

end ComparisonTheorems.CobordismCategory
