import Canon.Jacobi.SupportSpace
import Canon.Jacobi.SupportLift
import Canon.Lemmas.Jacobi.SupportLegLinked
import Canon.Lemmas.Jacobi.SupportSpace

/-!
# The boundary-connected projection of a space of Jacobi diagrams

A vacuum component of a Jacobi diagram on a skeleton is a connected component that does not meet
the skeleton. In the space `A(X)` of the diagrams with support `X`, `Jacobi.SupportSpace`, the
dashed graph of a diagram may have such components: they are the components without univalent
vertices. The boundary-connected projection kills every diagram with a vacuum component and
fixes the other diagrams, which are the boundary-connected ones; it maps `A(X)` onto its
boundary-connected part `A_bc(X)`.

## Main definitions

* `Jacobi.ListedDiagram.IsBoundaryConnected`: the diagram has no vacuum component.
* `Jacobi.SupportSpace.boundaryConnected k closed`: the boundary-connected part `A_bc(X)`.
* `Jacobi.SupportSpace.dropVacuum`: the linear map of `A(X)` to itself that kills the diagrams
  with a vacuum component and fixes the others.
* `Jacobi.SupportSpace.boundaryConnectedProjection`: the same map, as a map onto `A_bc(X)`.
-/

noncomputable section

namespace Jacobi

/-- A Jacobi diagram with support a 1-manifold is boundary-connected when it has no vacuum
component, that is, no connected component disjoint from the support: every trivalent vertex is
joined by a chain of edges to a univalent vertex. The univalent vertices are the points where
the dashed graph meets the support. -/
def ListedDiagram.IsBoundaryConnected {X : Type} (D : ListedDiagram X) : Prop :=
  ∀ v : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl v) (Sum.inr l)

namespace SupportSpace

open ListedDiagram

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool)

/-- The boundary-connected part `A_bc(X)` of the space `A(X)`: the subspace spanned by the
classes of the boundary-connected diagrams. -/
def boundaryConnected : Submodule k (SupportSpace k closed) :=
  Submodule.span k {a | ∃ D : ListedDiagram X, D.IsBoundaryConnected ∧ of k closed D = a}

open Classical in
/-- The linear map of the space `A(X)` to itself that sends the class of a diagram to itself
when the diagram is boundary-connected, that is, has no vacuum component, and to zero when it
has a vacuum component. -/
def dropVacuum : SupportSpace k closed →ₗ[k] SupportSpace k closed :=
  lift (fun D => if D.IsBoundaryConnected then of k closed D else 0)
    (fun D E h => by
      have h1 : E.IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        forall_exists_linked_iff_of_iso h
      by_cases hD : D.IsBoundaryConnected
      · rw [if_pos hD, if_pos (h1.mpr hD), of_iso h]
      · rw [if_neg hD, if_neg fun hE => hD (h1.mp hE)])
    (fun D v i j hij => by
      have h1 : (D.swapSlots v i j).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        forall_exists_linked_swapSlots_iff D v i j
      by_cases hD : D.IsBoundaryConnected
      · rw [if_pos hD, if_pos (h1.mpr hD), of_swapSlots D v hij]
      · rw [if_neg hD, if_neg fun h => hD (h1.mp h), neg_zero])
    (fun D v w hvw hD => by
      have h1 : (D.ihxH v w).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        forall_exists_linked_ihxH_iff D hD
      have h2 : (D.ihxX v w).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        forall_exists_linked_ihxX_iff D hD
      by_cases h : D.IsBoundaryConnected
      · rw [if_pos h, if_pos (h1.mpr h), if_pos (h2.mpr h)]
        exact of_ihx D hvw hD
      · rw [if_neg h, if_neg fun h' => h (h1.mp h'), if_neg fun h' => h (h2.mp h'), sub_zero])
    (fun D x l₁ l₂ p q hpq hl => by
      have h1 : (D.fuse p q hpq).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        forall_exists_linked_fuse_iff D hpq
      have h2 : (D.permLegs (Equiv.swap p q)).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        Iff.rfl
      by_cases h : D.IsBoundaryConnected
      · rw [if_pos h, if_pos (h1.mpr h), if_pos (h2.mpr h)]
        exact of_stu D hpq hl
      · rw [if_neg h, if_neg fun h' => h (h1.mp h'), if_neg fun h' => h (h2.mp h'), sub_zero])

open Classical in
/-- The map `dropVacuum` on the class of a diagram. -/
theorem dropVacuum_of (D : ListedDiagram X) :
    dropVacuum k closed (of k closed D) = if D.IsBoundaryConnected then of k closed D else 0 :=
  lift_of _ _ _ _ _ D

/-- The map `dropVacuum` takes its values in the boundary-connected part. -/
theorem dropVacuum_mem (a : SupportSpace k closed) :
    dropVacuum k closed a ∈ boundaryConnected k closed := by
  classical
  induction a using induction_on with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hof D =>
    rw [dropVacuum_of]
    split_ifs with h
    · exact Submodule.subset_span ⟨D, h, rfl⟩
    · exact Submodule.zero_mem _
  | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hsmul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The boundary-connected projection `π^bc : A(X) → A_bc(X)` of the space of Jacobi diagrams
based on a skeleton `X` onto its boundary-connected part: the linear map that sends the class of
a diagram with at least one vacuum component to zero and the class of a diagram without vacuum
components to itself. A vacuum component is a connected component of a diagram that does not
meet the skeleton; the diagrams without vacuum components are the boundary-connected ones,
`Jacobi.ListedDiagram.IsBoundaryConnected`, and their classes span the subspace `A_bc(X)`,
`Jacobi.SupportSpace.boundaryConnected`. The space `A(X)` is `Jacobi.SupportSpace k closed`,
in which a diagram may have components without univalent vertices; the component `x` of `X` is
a circle when `closed x` is true and an interval otherwise. For one circle this is the
projection `π^bc : A → A_bc`.

See more: bar-natan-le-thurston-wheels p.24
See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.24
See more: bar-natan-le-thurston-wheels p.8
Convention: the skeleton has no free colours, so the vacuum components are the components of the dashed graph without univalent vertices; the spaces are taken before completion by degree; any commutative ring of coefficients and any set of components of the skeleton. -/
def boundaryConnectedProjection : SupportSpace k closed →ₗ[k] boundaryConnected k closed :=
  (dropVacuum k closed).codRestrict (boundaryConnected k closed) (dropVacuum_mem k closed)

open Classical in
/-- The boundary-connected projection on the class of a diagram: the class itself when the
diagram is boundary-connected, and zero otherwise. -/
theorem boundaryConnectedProjection_of (D : ListedDiagram X) :
    (boundaryConnectedProjection k closed (of k closed D) : SupportSpace k closed)
      = if D.IsBoundaryConnected then of k closed D else 0 :=
  dropVacuum_of k closed D

end SupportSpace

end Jacobi

end
