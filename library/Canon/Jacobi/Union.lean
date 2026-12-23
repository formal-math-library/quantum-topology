import Canon.Jacobi.Connected
import Canon.Lemmas.Jacobi.Sum

/-!
# Disjoint union on the spaces of Jacobi diagrams

The disjoint union of uni-trivalent graphs is a bilinear operation on the spaces of diagrams
modulo AS and IHX.

## Main definitions

* `Jacobi.Diagram.nil`: the graph without vertices and without legs.
* `Jacobi.Space.union`: the disjoint union `A(L) × A(M) → A(L ⊕ M)`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W L M : Type*}

/-- The graph without vertices and without legs, on any empty sets of names. -/
def nil (V L : Type*) [IsEmpty V] [IsEmpty L] : Diagram V L where
  pair := Equiv.refl _
  pair_pair _ := rfl
  pair_ne x := by rcases x with ⟨v, _⟩ | l <;> [exact isEmptyElim v; exact isEmptyElim l]

end Diagram

variable (R : Type*) [CommRing R] {L M : Type*} [DecidableEq L] [DecidableEq M]

namespace Space

/-- The disjoint union with a fixed graph on the left, on the space of diagrams. -/
def unionLeft (n : ℕ) (D : Diagram (Fin n) L) : Space R M →ₗ[R] Space R (L ⊕ M) :=
  Space.lift (fun _ E => (D.sum E).cls R)
    (fun _ E f => by rw [Diagram.sum_relabel_right, Diagram.cls_relabel])
    (fun _ E v i j hij => by
      rw [Diagram.sum_conj_swap_right]
      exact Diagram.cls_swap_slots _ _ hij)
    (fun _ E v w hvw h => by
      rw [Diagram.sum_conj_swap_right, Diagram.sum_conj_swap_right]
      refine Diagram.cls_ihx _ (fun h' => hvw (Sum.inr_injective h')) ?_
      exact (Diagram.sum_pair_inr D E (Sum.inl (v, 0))).trans (by rw [h]; rfl))

theorem unionLeft_of (n : ℕ) (D : Diagram (Fin n) L) (m : ℕ) (E : Diagram (Fin m) M) :
    unionLeft R n D (Space.of R m E) = (D.sum E).cls R :=
  Space.lift_of _ _ _ _ m E

/-- The disjoint union of uni-trivalent graphs, as a bilinear map on the spaces of diagrams: the
classes of two graphs with legs `L` and `M` go to the class of the graph that consists of both,
whose legs are the points of `L` and of `M`, named by the disjoint union `L ⊕ M`. -/
def union : Space R L →ₗ[R] Space R M →ₗ[R] Space R (L ⊕ M) :=
  Space.lift (fun n D => unionLeft R n D)
    (fun n D f => Space.hom_ext fun m E => by
      rw [unionLeft_of, unionLeft_of, Diagram.sum_relabel_left, Diagram.cls_relabel])
    (fun n D v i j hij => Space.hom_ext fun m E => by
      rw [LinearMap.neg_apply, unionLeft_of, unionLeft_of, Diagram.sum_conj_swap_left]
      exact Diagram.cls_swap_slots _ _ hij)
    (fun n D v w hvw h => Space.hom_ext fun m E => by
      rw [LinearMap.add_apply, unionLeft_of, unionLeft_of, unionLeft_of,
        Diagram.sum_conj_swap_left, Diagram.sum_conj_swap_left]
      refine Diagram.cls_ihx _ (fun h' => hvw (Sum.inl_injective h')) ?_
      exact (Diagram.sum_pair_inl D E (Sum.inl (v, 0))).trans (by rw [h]; rfl))

theorem union_of_of (n : ℕ) (D : Diagram (Fin n) L) (m : ℕ) (E : Diagram (Fin m) M) :
    union R (Space.of R n D) (Space.of R m E) = (D.sum E).cls R := by
  rw [union, Space.lift_of, unionLeft_of]

/-- The union of the classes of two graphs, on any finite sets of vertices, is the class of their
disjoint union. -/
theorem union_cls_cls {V W : Type*} [Fintype V] [Fintype W] (D : Diagram V L) (E : Diagram W M) :
    union R (D.cls R) (E.cls R) = (D.sum E).cls R := by
  rw [Diagram.cls, Diagram.cls, union_of_of, Diagram.sum_relabel_left, Diagram.sum_relabel_right,
    Diagram.cls_relabel, Diagram.cls_relabel]

/-- Renaming the legs of the class of a graph, on any finite set of vertices. -/
theorem relabelLegs_cls {V : Type*} [Fintype V] (e : L ≃ M) (D : Diagram V L) :
    Space.relabelLegs R e (D.cls R) = (D.relabelLegs e).cls R := by
  rw [Diagram.cls, Space.relabelLegs_of, Diagram.relabelLegs_relabel]
  rfl

end Space

end Jacobi

end
