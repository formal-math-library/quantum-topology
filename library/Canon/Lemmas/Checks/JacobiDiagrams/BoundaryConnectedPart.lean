/-
The diagrams that meet the skeleton in every component span the boundary-connected part.
-/
import Canon.Jacobi.BoundaryConnectedProjection

/-!
# The boundary-connected part of a space of diagrams

A diagram on a skeleton may have components that do not meet the skeleton. If this is forbidden
from the start, the relations are imposed on fewer diagrams, and the space could be larger than
the subspace that the same diagrams span among all. It is not: the two are isomorphic.

## Main results

* `Checks.BoundaryConnectedPart.exists_linearEquiv`: for any skeleton of intervals and circles.
* `Checks.BoundaryConnectedPart.exists_linearEquiv_closedSpace`: for the Wilson loop.
-/

noncomputable section

open Jacobi

namespace Checks.BoundaryConnectedPart

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool}

/-- A boundary-connected diagram as a diagram all of whose components meet the skeleton. -/
def toTangle (D : ListedDiagram X) (h : D.IsBoundaryConnected) : TangleDiagram X where
  V := D.V
  L := D.L
  graph := D.graph
  legs := D.legs
  legs_nodup := D.legs_nodup
  legs_disjoint := D.legs_disjoint
  legs_cover := D.legs_cover
  linked_leg := h

open Classical in
variable (k closed) in
/-- The class of a diagram among those whose components meet the skeleton; zero if one does not. -/
def value (D : ListedDiagram X) : TangleSpace k (skeletonKinds closed) :=
  if h : D.IsBoundaryConnected then TangleSpace.of k _ (toTangle D h) else 0

/-- The value changes sign when two half-edges at one vertex are exchanged, as AS asks. -/
theorem value_swapSlots (D : ListedDiagram X) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    value k closed (D.swapSlots v i j) = -value k closed D := by
  have h1 : (D.swapSlots v i j).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
    ListedDiagram.forall_exists_linked_swapSlots_iff D v i j
  by_cases h : D.IsBoundaryConnected
  · rw [value, value, dif_pos h, dif_pos (h1.2 h)]
    exact TangleSpace.of_swapSlots (toTangle D h) v hij
  · rw [value, value, dif_neg h, dif_neg fun h' => h (h1.1 h'), neg_zero]

/-- The value satisfies the relation IHX. -/
theorem value_ihx (D : ListedDiagram X) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    value k closed D = value k closed (D.ihxH v w) - value k closed (D.ihxX v w) := by
  have h1 := value_swapSlots (k := k) (closed := closed)
    ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).swapSlots v 1 2) w
    (i := 1) (j := 2) (by decide)
  have h2 := value_swapSlots (k := k) (closed := closed)
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) v (i := 1) (j := 2) (by decide)
  have h3 := value_swapSlots (k := k) (closed := closed)
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w (i := 1) (j := 2) (by decide)
  have h4 : (D.ihxH v w).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
    ListedDiagram.forall_exists_linked_ihxH_iff D hD
  have h5 : (D.ihxX v w).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
    ListedDiagram.forall_exists_linked_ihxX_iff D hD
  by_cases h : D.IsBoundaryConnected
  · rw [ListedDiagram.ihxH, h1, h2, neg_neg, ListedDiagram.ihxX, h3, sub_neg_eq_add, add_comm]
    have key := TangleSpace.of_ihx (k := k) (κ := skeletonKinds closed) (toTangle D h) hD hvw
    have h6 : (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).IsBoundaryConnected :=
      ((toTangle D h).ihxSwap v w 1 hD (by decide)).linked_leg
    have h7 : (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).IsBoundaryConnected :=
      ((toTangle D h).ihxSwap v w 2 hD (by decide)).linked_leg
    rw [value, value, value, dif_pos h, dif_pos h6, dif_pos h7]
    exact key
  · rw [value, value, value, dif_neg h, dif_neg fun h' => h (h4.1 h'),
      dif_neg fun h' => h (h5.1 h'), sub_zero]

variable (k closed) in
/-- Dropping the diagrams with a component that does not meet the skeleton. -/
def drop : SupportSpace k closed →ₗ[k] TangleSpace k (skeletonKinds closed) :=
  SupportSpace.lift (value k closed)
    (fun D E h => by
      have h1 : E.IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_iff_of_iso h
      by_cases hD : D.IsBoundaryConnected
      · rw [value, value, dif_pos hD, dif_pos (h1.2 hD)]
        obtain ⟨f, g, hg, hl⟩ := h
        refine TangleSpace.of_iso ⟨f, g, hg, fun x => ?_⟩
        have hx := hl x
        unfold skeletonKinds
        cases hc : closed x <;> rw [hc] at hx <;> exact hx
      · rw [value, value, dif_neg hD, dif_neg fun hE => hD (h1.1 hE)])
    (fun D v _ _ hij => value_swapSlots D v hij)
    (fun D _ _ hvw hD => value_ihx D hvw hD)
    (fun D x l₁ l₂ p q hpq hl => by
      have h1 : (D.fuse p q hpq).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_fuse_iff D hpq
      have h2 : (D.permLegs (Equiv.swap p q)).IsBoundaryConnected ↔ D.IsBoundaryConnected :=
        Iff.rfl
      by_cases h : D.IsBoundaryConnected
      · rw [value, value, value, dif_pos h, dif_pos (h1.2 h), dif_pos (h2.2 h)]
        refine TangleSpace.of_stu (toTangle D h) hpq ?_ hl
        unfold skeletonKinds
        cases closed x
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [value, value, value, dif_neg h, dif_neg fun h' => h (h1.1 h'),
          dif_neg fun h' => h (h2.1 h'), sub_zero])

/-- A combination of diagrams whose components meet the skeleton is unchanged when the other
diagrams are dropped. -/
theorem drop_ofTangle (x : TangleSpace k (skeletonKinds closed)) :
    drop k closed (SupportSpace.ofTangle x) = x := by
  refine LinearMap.congr_fun (TangleSpace.hom_ext (f := (drop k closed).comp SupportSpace.ofTangle)
    (g := LinearMap.id) fun D => ?_) x
  rw [LinearMap.comp_apply, SupportSpace.ofTangle_of]
  exact (SupportSpace.lift_of _ _ _ _ _ _).trans (dif_pos D.linked_leg)

/-- The combinations of diagrams whose components meet the skeleton lie in the boundary-connected
part. -/
theorem ofTangle_mem (x : TangleSpace k (skeletonKinds closed)) :
    SupportSpace.ofTangle x ∈ SupportSpace.boundaryConnected k closed := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | hof D =>
    rw [SupportSpace.ofTangle_of]
    exact Submodule.subset_span ⟨D.toSupport, D.linked_leg, rfl⟩
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Every element of the boundary-connected part comes from diagrams whose components meet the
skeleton. -/
theorem exists_ofTangle_eq {a : SupportSpace k closed}
    (ha : a ∈ SupportSpace.boundaryConnected k closed) : ∃ x, SupportSpace.ofTangle x = a := by
  refine (Submodule.span_le (p := LinearMap.range
    (SupportSpace.ofTangle (k := k) (closed := closed)))).2 ?_ ha
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨TangleSpace.of k _ (toTangle D hD), SupportSpace.ofTangle_of _⟩

/-- **The boundary-connected part.**  On any skeleton of intervals and circles, the space of the
diagrams whose components all meet the skeleton is the subspace that they span among all
diagrams. -/
theorem exists_linearEquiv : ∃ e : TangleSpace k (skeletonKinds closed) ≃ₗ[k]
    SupportSpace.boundaryConnected k closed, ∀ D : TangleDiagram X,
      (e (TangleSpace.of k _ D) : SupportSpace k closed) =
        SupportSpace.of k closed D.toSupport := by
  refine ⟨LinearEquiv.ofBijective
    (SupportSpace.ofTangle.codRestrict (SupportSpace.boundaryConnected k closed) ofTangle_mem)
    ⟨fun x y h => ?_, fun a => ?_⟩, fun D => SupportSpace.ofTangle_of D⟩
  · rw [← drop_ofTangle x, ← drop_ofTangle y]
    exact congrArg _ (congrArg Subtype.val h)
  · obtain ⟨x, hx⟩ := exists_ofTangle_eq a.2
    exact ⟨x, Subtype.ext hx⟩

/-- **The Wilson loop.**  The space of closed diagrams is the subspace that the diagrams all of
whose components meet the circle span among all diagrams on the circle. -/
theorem exists_linearEquiv_closedSpace : ∃ e : ClosedSpace k ≃ₗ[k]
    SupportSpace.boundaryConnected k (fun _ : Unit => true), ∀ D : TangleDiagram Unit,
      (e (TangleSpace.of k _ D) : SupportSpace k fun _ : Unit => true) =
        SupportSpace.of k _ D.toSupport :=
  exists_linearEquiv (closed := fun _ : Unit => true)

end Checks.BoundaryConnectedPart

end
