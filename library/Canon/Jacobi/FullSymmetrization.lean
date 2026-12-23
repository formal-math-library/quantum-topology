import Canon.Jacobi.FullOpenLift
import Canon.Lemmas.Jacobi.FullOpenSpace
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.ConnSum

/-!
# The symmetrization map on all open Jacobi diagrams

The symmetrization map `χ` of Bar-Natan, Le and Thurston sends an open Jacobi diagram, whose legs
are unordered, to the average, over all orders of its legs, of the diagrams obtained by attaching
the legs in that order to an oriented interval or, the interval being closed up, to an oriented
circle. A connected component of the open diagram without legs stays beside the skeleton, so the
values lie in the space `Jacobi.SupportSpace` of Le, Murakami and Ohtsuki.

## Main definitions

* `Jacobi.FullOpenSpace.placed D`: the graph `D` with its legs attached to one skeleton
  component in the order of their names.
* `Jacobi.FullOpenSpace.place k closed m`: the same on the space of graphs with `m` named legs.
* `Jacobi.FullOpenSpace.symmetrization k closed`: the symmetrization map `χ`.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

/-- The chord diagram, with support one component, whose dashed graph is a graph `D` with legs
`0, …, m - 1`: the legs are attached to the component in the order of their names. -/
def placed {n m : ℕ} (D : Diagram (Fin n) (Fin m)) : ListedDiagram Unit :=
  .mk (V := Fin n) (L := Fin m) (graph := D) (legs := fun _ => List.finRange m)
    (legs_nodup := fun _ => List.nodup_finRange m)
    (legs_disjoint := fun x y h => absurd (Subsingleton.elim x y) h)
    (legs_cover := fun l => ⟨(), List.mem_finRange l⟩)

variable (k : Type*) [CommRing k] (closed : Unit → Bool)

/-- Renaming the trivalent vertices of a graph does not change the class of the chord diagram in
which its legs are attached in the order of their names. -/
theorem of_placed_relabel {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (e : Equiv.Perm (Fin n)) :
    SupportSpace.of k closed (placed (D.relabel e)) = SupportSpace.of k closed (placed D) :=
  SupportSpace.of_iso (D := placed D) (E := placed (D.relabel e))
    ⟨e, Equiv.refl _, rfl, fun x => by
      change if closed x then (List.finRange m).IsRotated ((List.finRange m).map (Equiv.refl _))
        else List.finRange m = (List.finRange m).map (Equiv.refl _)
      rw [Equiv.coe_refl, List.map_id]
      split_ifs
      · exact List.IsRotated.refl _
      · rfl⟩

/-- Attaching the named legs of a graph to the skeleton component in the order of their names,
as a linear map from the space of graphs with `m` named legs to the space of chord diagrams with
support that component, an interval when `closed ()` is false and a circle when it is true. -/
def place (m : ℕ) : Space k (Fin m) →ₗ[k] SupportSpace k closed :=
  Space.lift (fun _ D => SupportSpace.of k closed (placed D))
    (fun _ D e => of_placed_relabel k closed D e)
    (fun _ D v _ _ hij => SupportSpace.of_swapSlots (placed D) v hij)
    (fun _ D _ _ hvw h => SupportSpace.of_ihx_add (placed D) hvw h)

variable {k closed} in
/-- On the class of a graph, `place` gives the class of the placed graph. -/
@[simp]
theorem place_of (n m : ℕ) (D : Diagram (Fin n) (Fin m)) :
    place k closed m (Space.of k n D) = SupportSpace.of k closed (placed D) :=
  Space.lift_of _ _ _ _ n D

/-- The sum over all orders of the legs of the placed graphs does not depend on the names of the
legs. -/
theorem sum_place_relabelLegs (m : ℕ) (σ : Equiv.Perm (Fin m)) (x : Space k (Fin m)) :
    (∑ τ : Equiv.Perm (Fin m), (place k closed m).comp (Space.relabelLegs k τ))
        (Space.relabelLegs k σ x) =
      (∑ τ : Equiv.Perm (Fin m), (place k closed m).comp (Space.relabelLegs k τ)) x := by
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Space.relabelLegs_relabelLegs]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => rfl

/-- The **symmetrization map** `χ : B → A` of Bar-Natan, Le and Thurston, from the space `B` of
open Jacobi diagrams, whose legs are unordered, to the space `A` of Jacobi diagrams whose legs
are ordered along an oriented line, over a field `k` of characteristic zero: the class of a graph
with `m` legs goes to the average, over the `m!` orders of the legs, of the diagrams in which the
legs are attached in that order to the skeleton component. That component is an oriented
interval when `closed ()` is false and an oriented circle, the interval closed up, when it is
true.

See more: bar-natan-le-thurston-wheels p.4
Convention: the spaces are taken before completion, as the map keeps the degree. A component of a graph without legs stays beside the skeleton, in the space of Le, Murakami and Ohtsuki. The skeleton is the interval of the source or the circle with which the source identifies it. -/
def symmetrization (k : Type*) [Field k] [CharZero k] (closed : Unit → Bool) :
    FullOpenSpace k →ₗ[k] SupportSpace k closed :=
  liftSpace
    (fun m => (m.factorial : k)⁻¹ •
      ∑ σ : Equiv.Perm (Fin m), (place k closed m).comp (Space.relabelLegs k σ))
    (fun m σ x => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, sum_place_relabelLegs])

end FullOpenSpace

end Jacobi

end
