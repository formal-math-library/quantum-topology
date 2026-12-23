import Canon.Jacobi.SupportSpace

/-!
# The universal property of the space of chord diagrams with support a 1-manifold

A linear map out of `Jacobi.SupportSpace k closed` is given by a function on chord diagrams that
takes equal values on identified diagrams and respects the relations AS, IHX and STU.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open Finsupp

variable {k : Type*} [CommRing k] {X : Type} {closed : X → Bool}
variable {M : Type*} [AddCommGroup M] [Module k M]

/-- A linear map out of the space `A(X)` of chord diagrams is given by a function on chord
diagrams that takes equal values on identified diagrams and respects the relations AS, IHX
(`I = H - X`) and STU (`S = T - U`). -/
def lift (f : ListedDiagram X → M)
    (hiso : ∀ D E, ListedDiagram.Iso closed D E → f E = f D)
    (has : ∀ (D : ListedDiagram X) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : ListedDiagram X) (v w : D.V), v ≠ w →
      D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → f D = f (D.ihxH v w) - f (D.ihxX v w))
    (hstu : ∀ (D : ListedDiagram X) (x : X) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      D.legs x = l₁ ++ p :: q :: l₂ →
      f (D.fuse p q hpq) = f D - f (D.permLegs (Equiv.swap p q))) :
    SupportSpace k closed →ₗ[k] M :=
  Submodule.liftQ _ (Finsupp.lift M k (ListedDiagram X) f) <| by
    rw [Submodule.span_le]
    rintro r (((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hvw, hD, rfl⟩) |
      ⟨D, x, l₁, l₂, p, q, hpq, hl, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, hiso D E h, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, has D v i j hij, neg_add_cancel]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      rw [hihx D v w hvw hD, sub_sub_cancel_left, neg_add_cancel]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, hstu D x l₁ l₂ p q hpq hl]
      rw [sub_right_comm, sub_self, zero_sub, neg_add_cancel]

end SupportSpace

end Jacobi
