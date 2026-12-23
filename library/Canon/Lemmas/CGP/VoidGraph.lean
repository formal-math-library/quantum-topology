/-
Decorated cobordisms without ribbons.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Decorated cobordisms without ribbons

Between two decorated surfaces without marked points every bordism carries the ribbon graph
without ribbons and coupons.  With the zero class it is a decorated cobordism as soon as every
component of the bordism meets the incoming end.  These are the simplest decorated cobordisms on
a manifold with points; the cylinder over a sphere without marked points is one.

## Main definitions

* `CGP.CobordismGraph.void`: the ribbon graph without ribbons and coupons.
* `CGP.DecoratedCobordism.ofVoid`: a bordism with the graph without ribbons, the zero class and
  a weight.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

namespace CobordismGraph

/-- The ribbon graph without ribbons and coupons in a bordism between two decorated surfaces
without marked points. -/
def void (hS : S.marks = ∅) (hS' : S'.marks = ∅) (W : BordismB S.surface S'.surface) :
    CobordismGraph (S := S) (S' := S') W where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := Diagram.void rfl rfl
  nhd := ∅
  chart h := (Set.not_nonempty_empty h).elim
  isOpen_nhd := isOpen_empty
  support_subset_nhd := by
    rintro p ⟨hp, -⟩
    rcases hp with hp | hp
    · obtain ⟨_, ⟨ρ, rfl⟩, -⟩ := hp
      exact ρ.elim0
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  contMDiffOn_chart h := (Set.not_nonempty_empty h).elim
  injOn_chart h := (Set.not_nonempty_empty h).elim
  preservesAt_chart h := (Set.not_nonempty_empty h).elim
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := by rw [hS] at hp; exact (Set.notMem_empty p hp).elim
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := by rw [hS'] at hp; exact (Set.notMem_empty p hp).elim

/-- The graph without ribbons has no points. -/
theorem support_void (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) : (void hS hS' W).support = ∅ := by
  rw [CobordismGraph.support, hS, hS']
  simp only [Set.image_empty, Set.union_empty]
  rw [Set.iUnion_eq_empty]
  intro h
  exact (Set.not_nonempty_empty h).elim

/-- The figure of the graph without ribbons is empty. -/
theorem figure_void (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) : (void hS hS' W).figure = (∅, ∅) := by
  rw [CobordismGraph.figure]
  have : IsEmpty (void hS hS' W).nhd.Nonempty := ⟨Set.not_nonempty_empty⟩
  rw [iSup_of_empty]
  rfl

end CobordismGraph

omit [NeZero r] in
/-- The image of a figure under the identity map is the figure. -/
theorem ManifoldFigure.map_id {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : ManifoldFigure r X) : T.map id = T := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' T.1 = T.1
    convert Set.image_id T.1 using 2
    simp only [mfderiv_id]
    rfl
  · change (fun w => _) '' T.2 = T.2
    exact Set.image_id T.2

namespace DecoratedCobordism

/-- The inclusion of the incoming end of a bordism, as a map into the complement of the graph
without ribbons. -/
def voidIn (hS : S.marks = ∅) (hS' : S'.marks = ∅) (W : BordismB S.surface S'.surface) :
    C(↥(MarkedPoint.pt '' S.marks)ᶜ, ↥((CobordismGraph.void hS hS' W).support)ᶜ) :=
  ⟨fun x => ⟨W.inEnd x.1,
      fun h => Set.notMem_empty _ ((CobordismGraph.support_void hS hS' W).subset h)⟩,
    (W.inEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of the outgoing end of a bordism, as a map into the complement of the graph
without ribbons. -/
def voidOut (hS : S.marks = ∅) (hS' : S'.marks = ∅) (W : BordismB S.surface S'.surface) :
    C(↥(MarkedPoint.pt '' S'.marks)ᶜ, ↥((CobordismGraph.void hS hS' W).support)ᶜ) :=
  ⟨fun x => ⟨W.outEnd x.1,
      fun h => Set.notMem_empty _ ((CobordismGraph.support_void hS hS' W).subset h)⟩,
    (W.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A bordism between two decorated surfaces without marked points and with the zero class,
with the graph without ribbons, the zero class and the weight `n`, is a decorated cobordism as
soon as every connected component of it meets the incoming end. -/
def ofVoid (hS : S.marks = ∅) (hS' : S'.marks = ∅) (hω : S.cohomologyClass = 0)
    (hω' : S'.cohomologyClass = 0) (W : BordismB S.surface S'.surface)
    (hW : ∀ x : W.carrier, ¬ Disjoint (connectedComponent x) (range W.inEnd)) (n : ℤ) :
    DecoratedCobordism S S' where
  toBordismB := W
  graph := CobordismGraph.void hS hS' W
  cohomologyClass := 0
  restrict_in :=
    ⟨voidIn hS hS' W, fun x hx => Or.inl ⟨x.1, hx, rfl⟩, fun _ => rfl, by rw [map_zero, hω]⟩
  restrict_out :=
    ⟨voidOut hS hS' W, fun x hx => Or.inr ⟨x.1, hx, rfl⟩, fun _ => rfl, by rw [map_zero, hω']⟩
  compatible ρ := ρ.elim0
  weight := n
  admissible x hx := absurd hx (hW x)

end DecoratedCobordism

end CGP
