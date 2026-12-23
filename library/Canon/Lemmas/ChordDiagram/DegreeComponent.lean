/-
The homogeneous components of an element of the space of chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.DegreeQuotient

/-!
# The components of the grading of the space of chord diagrams

The four-term relations are homogeneous, so that the space of chord diagrams of all orders is
the direct sum of its parts `ChordDiagram.Space.degree R k n`. This file gives the projection
`ChordDiagram.Space.component R k n` onto the part of degree `n`: the linear map that sends the
class of a diagram of order `n` to itself and the class of a diagram of another order to zero.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable (R : Type*) [CommRing R] (k n : ℕ)

/-- The component of degree `n` of an element of the space of chord diagrams: the projection
that keeps the classes of the diagrams of order `n` and sends the classes of the diagrams of the
other orders to zero. -/
def Space.component : Space R k →ₗ[R] Space R k :=
  Space.ofOrderMap R k n ∘ₗ
    (fourTerm R k).mapQ (fourTermOfOrder R k n) (ofOrderProj R k n)
      fun _ hx => ofOrderProj_mem_fourTermOfOrder n hx

variable {R k n}

/-- The component of degree `n` of the class of a chord diagram of order `n` is that class. -/
theorem Space.component_of_of_order_eq {D : OnCircles k} (h : D.order = n) :
    Space.component R k n (Space.of R D) = Space.of R D := by
  change Space.ofOrderMap R k n (Submodule.Quotient.mk (ofOrderProj R k n (single D 1))) = _
  rw [ofOrderProj_single_of_order_eq h, Space.ofOrderMap_single]

/-- The component of degree `n` of the class of a chord diagram of another order is zero. -/
theorem Space.component_of_of_order_ne {D : OnCircles k} (h : D.order ≠ n) :
    Space.component R k n (Space.of R D) = 0 := by
  change Space.ofOrderMap R k n (Submodule.Quotient.mk (ofOrderProj R k n (single D 1))) = _
  rw [ofOrderProj_single_of_order_ne h, Submodule.Quotient.mk_zero, map_zero]

/-- The component of degree `n` lies in the part of degree `n`. -/
theorem Space.component_mem_degree (x : Space R k) :
    Space.component R k n x ∈ Space.degree R k n := by
  rw [← Space.range_ofOrderMap]
  exact ⟨_, rfl⟩

/-- The component of degree `n` of an element of the part of degree `n` is the element. -/
theorem Space.component_of_mem_degree {x : Space R k} (hx : x ∈ Space.degree R k n) :
    Space.component R k n x = x := by
  have hle : Space.degree R k n ≤ LinearMap.ker (Space.component R k n - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      Space.component_of_of_order_eq hD, sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hx))

/-- The component of degree `n` of an element of the part of another degree is zero. -/
theorem Space.component_of_mem_degree_ne {m : ℕ} (h : m ≠ n) {x : Space R k}
    (hx : x ∈ Space.degree R k m) : Space.component R k n x = 0 := by
  have hle : Space.degree R k m ≤ LinearMap.ker (Space.component R k n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    exact LinearMap.mem_ker.mpr (Space.component_of_of_order_ne (hD.trans_ne h))
  exact LinearMap.mem_ker.mp (hle hx)

end ChordDiagram

end
