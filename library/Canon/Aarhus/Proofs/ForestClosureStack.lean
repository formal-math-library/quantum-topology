import Canon.Jacobi.StackDiagram
import Canon.Aarhus.Proofs.GaussRecursion
import Canon.Aarhus.Proofs.JacobiIota

/-!
# The graph of a stack of diagrams, and of a diagram of struts

In the spaces of legged graphs the graph of a product of two diagrams is the disjoint union of
their graphs, each leg keeping its site, and a diagram without vertices is a set of struts. This
carries the exponential of a quadratic form in the struts to the weighted struts beside a graph.

## Main results

* `Jacobi.TangleDiagram.legged_stack`: the graph of a stack is the disjoint union.
* `Jacobi.TangleDiagram.site_stack_inl`, `Jacobi.TangleDiagram.site_stack_inr`: the sites.
* `Jacobi.TangleDiagram.legged_eq_struts`: a diagram without vertices is a set of struts.
* `Jacobi.TangleDiagram.balancedSum_stack_struts`: the balanced sum of a stack with struts.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Jacobi.TangleDiagram

variable {R : Type} [CommRing R] {k : ℕ}

/-- The site of a leg is the one in whose list it stands. -/
theorem site_eq (D : TangleDiagram (Fin k)) {l : D.L} {i : Fin k} (h : l ∈ D.legs i) :
    (D.legPlaces.symm l).1 = i := by
  obtain ⟨a, rfl⟩ := List.get_of_mem h
  exact congrArg Sigma.fst (D.legPlaces.symm_apply_apply ⟨i, a⟩)

/-- A leg of the upper diagram of a stack keeps its site. -/
theorem site_stack_inl (D E : TangleDiagram (Fin k)) (l : D.L) :
    ((D.stack E).legPlaces.symm (Sum.inl l)).1 = (D.legPlaces.symm l).1 := by
  obtain ⟨i, hi⟩ := D.legs_cover l
  rw [site_eq D hi]
  exact site_eq (D.stack E) (List.mem_append_left _ (List.mem_map_of_mem hi))

/-- A leg of the lower diagram of a stack keeps its site. -/
theorem site_stack_inr (D E : TangleDiagram (Fin k)) (l : E.L) :
    ((D.stack E).legPlaces.symm (Sum.inr l)).1 = (E.legPlaces.symm l).1 := by
  obtain ⟨i, hi⟩ := E.legs_cover l
  rw [site_eq E hi]
  exact site_eq (D.stack E) (List.mem_append_right _ (List.mem_map_of_mem hi))

/-- The graph of a stack is the disjoint union of the two graphs. -/
theorem legged_stack (D E : TangleDiagram (Fin k)) :
    Space.legged R (D.L ⊕ E.L) ((D.stack E).graph.cls R) =
      unionCls R (Space.legged R D.L (D.graph.cls R)) (Space.legged R E.L (E.graph.cls R)) := by
  rw [← Space.legged_union, Space.union_cls_cls]
  rfl

/-- A diagram without vertices whose edges join the legs `e (j, 0)` and `e (j, 1)` is the diagram
of `m` struts. -/
theorem legged_eq_struts (E : TangleDiagram (Fin k)) [IsEmpty E.V] {m : ℕ}
    (e : Fin m × Fin 2 ≃ E.L)
    (he : ∀ j, E.graph.pair (Sum.inr (e (j, 0))) = Sum.inr (e (j, 1))) :
    Space.legged R E.L (E.graph.cls R) = mapLegsCls R e (cls R (struts m)) := by
  rw [Space.legged_cls, mapLegsCls_cls,
    ← cls_mapVertices (R := R) ((struts m).mapLegs e) (Equiv.equivOfIsEmpty Empty E.V)]
  refine congrArg _ (LeggedGraph.eq_of_mate fun p => ?_)
  rcases p with ⟨v, -⟩ | l
  · exact isEmptyElim v
  · obtain ⟨x, rfl⟩ := e.surjective l
    have h : E.graph.pair (Sum.inr (e x)) = Sum.inr (e (x.1, Equiv.swap 0 1 x.2)) := by
      obtain ⟨j, i⟩ := x
      fin_cases i
      · exact he j
      · exact (E.graph.pair_eq_iff.1 (he j)).symm
    refine Eq.trans h ?_
    have h₁ : ((struts m).mapLegs e).mate (Sum.inr (e x)) =
        Sum.inr (e (x.1, Equiv.swap 0 1 x.2)) :=
      (map_mate ((Equiv.refl _).sumCongr e) _ (Sum.inr x)).trans
        (congrArg _ (struts_mate x))
    exact ((map_mate (((Equiv.equivOfIsEmpty Empty E.V).prodCongr (Equiv.refl _)).sumCongr
      (Equiv.refl _)) _ (Sum.inr (e x))).trans (congrArg _ h₁)).symm

/-- The balanced sum of a stack of a diagram and a diagram of struts, by the colours of their
ends. -/
theorem balancedSum_stack_struts {M : Type*} [AddCommGroup M] [Module R M]
    (φ : LeggedSpace R Empty →ₗ[R] M) (δ : R) (n : ℕ) (D E : TangleDiagram (Fin k))
    [IsEmpty E.V] {m : ℕ} (e : Fin m × Fin 2 ≃ E.L)
    (he : ∀ j, E.graph.pair (Sum.inr (e (j, 0))) = Sum.inr (e (j, 1)))
    (p : Fin m → Fin k × Fin k)
    (hp : ∀ j, (E.legPlaces.symm (e (j, 0))).1 = (p j).1 ∧
      (E.legPlaces.symm (e (j, 1))).1 = (p j).2) :
    balancedSum φ δ n (fun l : D.L ⊕ E.L => ((D.stack E).legPlaces.symm l).1)
        (Space.legged R (D.L ⊕ E.L) ((D.stack E).graph.cls R)) =
      balancedSum φ δ n (Sum.elim (fun l => (D.legPlaces.symm l).1) (strutColour p))
        (unionCls R (Space.legged R D.L (D.graph.cls R)) (cls R (struts m))) := by
  rw [legged_stack, legged_eq_struts E e he, ← balancedSum_mapLegsCls φ δ n
      ((Equiv.refl D.L).sumCongr e)
      (c := Sum.elim (fun l => (D.legPlaces.symm l).1) (strutColour p))
      (c' := fun l : D.L ⊕ E.L => ((D.stack E).legPlaces.symm l).1),
    ← unionCls_mapLegsCls, mapLegsCls_refl]
  rintro (l | ⟨j, i⟩)
  · exact site_stack_inl D E l
  · refine (site_stack_inr D E _).trans ?_
    fin_cases i
    · exact (hp j).1
    · exact (hp j).2

end Jacobi.TangleDiagram

end
