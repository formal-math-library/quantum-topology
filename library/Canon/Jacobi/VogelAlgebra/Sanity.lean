import Canon.Jacobi.VogelAlgebra
import Canon.Lemmas.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.TriangleSquare

/-!
# Tests of Vogel's algebra

The unit of Vogel's algebra is the class of the tripod, and the rational numbers embed in the
algebra as the multiples of the tripod. The product of `x` and `y` is `y` inserted at any
trivalent vertex of any connected diagram representing `x`, and also `x` inserted at any
trivalent vertex of any connected diagram representing `y`; inserted against the cyclic order,
with two of its legs exchanged, `y` gives minus the product. The linear identification with the
space `Λ` carries this product and this unit to the product and the unit of the ring `Λ`.

The triangle, three trivalent vertices joined in a cycle and carrying one leg each, is an element
of the algebra. Its square is the class of the triangle with a triangle in place of a vertex, a
diagram with five trivalent vertices, and it is not zero. The weight system of the alternating
tensor on three colours, for the legs coloured `0`, `1`, `2`, takes the value `1` on the unit,
`-1` on the triangle and `1` on its square.
-/

namespace Jacobi

namespace VogelAlgebraSanity

open Diagram VogelAlgebra

/-- The unit of Vogel's algebra is the class of the tripod. -/
theorem val_one : Lambda.val (toLambda (1 : VogelAlgebra)) = tripod.cls ℚ := rfl

/-- The rational number `c` is the element `c` times the tripod of Vogel's algebra. -/
theorem val_algebraMap (c : ℚ) :
    Lambda.val (toLambda (algebraMap ℚ VogelAlgebra c)) = c • tripod.cls ℚ := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, val_one]

/-- The rational numbers embed in Vogel's algebra: it is not the zero ring. -/
theorem algebraMap_injective : Function.Injective (algebraMap ℚ VogelAlgebra) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  have h : c • tripod.cls ℚ = 0 := by rw [← val_algebraMap, hc, map_zero, map_zero]
  exact (smul_eq_zero.mp h).resolve_right (cls_tripod_ne_zero ℚ)

/-- The product of `x` and `y` is `y` inserted at a trivalent vertex of a connected diagram
representing `x`, whichever diagram and whichever vertex are taken. -/
theorem val_mul_eq_insertAt (x y : VogelAlgebra) {V : Type} [Fintype V] [DecidableEq V]
    (D : Diagram V (Fin 3)) (hD : D.Connected) (hx : Lambda.val (toLambda x) = D.cls ℚ) (v : V) :
    Lambda.val (toLambda (x * y)) = D.insertAt ℚ v (Lambda.val (toLambda y)) := by
  rw [← Lambda.act_cls (toLambda y) D hD v, ← hx]
  rfl

/-- The product of `x` and `y` is also `x` inserted at a trivalent vertex of a connected diagram
representing `y`: the product does not depend on the order of the factors. -/
theorem val_mul_eq_insertAt_right (x y : VogelAlgebra) {V : Type} [Fintype V] [DecidableEq V]
    (D : Diagram V (Fin 3)) (hD : D.Connected) (hy : Lambda.val (toLambda y) = D.cls ℚ) (v : V) :
    Lambda.val (toLambda (x * y)) = D.insertAt ℚ v (Lambda.val (toLambda x)) := by
  rw [mul_comm, val_mul_eq_insertAt y x D hD hy v]

/-- Inserted against the cyclic order at the vertex, that is with two of its legs exchanged, `y`
gives minus the product of `x` and `y`: the product follows the cyclic order. -/
theorem insertAt_swap_eq_neg_val_mul (x y : VogelAlgebra) {V : Type} [Fintype V] [DecidableEq V]
    (D : Diagram V (Fin 3)) (hD : D.Connected) (hx : Lambda.val (toLambda x) = D.cls ℚ) (v : V) :
    D.insertAt ℚ v (Space.relabelLegs ℚ (Equiv.swap 0 1) (Lambda.val (toLambda y))) =
      -Lambda.val (toLambda (x * y)) := by
  rw [Lambda.relabelLegs_val, Equiv.Perm.sign_swap (by decide), Units.neg_smul, one_smul, map_neg,
    val_mul_eq_insertAt x y D hD hx v]

/-- The identification with the space `Λ` carries the product of Vogel's algebra to the product
of the ring `Λ`. -/
theorem toLambda_mul (x y : VogelAlgebra) : toLambda (x * y) = toLambda x * toLambda y :=
  Lambda.mul_comm (toLambda y) (toLambda x)

/-- The identification with the space `Λ` carries the unit of Vogel's algebra to the unit of the
ring `Λ`. -/
theorem toLambda_one : toLambda (1 : VogelAlgebra) = 1 := rfl

/-- Vogel's algebra and the ring `Λ` are the same algebra over the rationals. -/
theorem exists_algEquiv_lambda :
    ∃ e : VogelAlgebra ≃ₐ[ℚ] Lambda, ∀ x : VogelAlgebra, e x = toLambda x :=
  ⟨AlgEquiv.ofLinearEquiv toLambda toLambda_one toLambda_mul, fun _ => rfl⟩

/-- The class of the triangle is the class of an element of Vogel's algebra. -/
theorem exists_val_eq_triangle :
    ∃ t : VogelAlgebra, Lambda.val (toLambda t) = triangle.cls ℚ :=
  ⟨toLambda.symm ⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩, rfl⟩

/-- The square of the triangle is the class of the triangle with a triangle inserted at its
vertex `0`. -/
theorem val_triangle_mul_triangle (t : VogelAlgebra)
    (ht : Lambda.val (toLambda t) = triangle.cls ℚ) :
    Lambda.val (toLambda (t * t)) =
      (triangle.replaceVertex 0 triangle triangle_legsOnVertices).cls ℚ := by
  rw [val_mul_eq_insertAt t t triangle triangle_connected ht 0, ht, insertAt_cls,
    insertCls_of_legsOnVertices _ _ triangle_legsOnVertices]

/-- The square of the triangle is the class of the diagram with five vertices in which the
vertices `0`, `1`, `2` form a triangle and the vertices `3` and `4`, joined by an edge, carry the
legs `1` and `2`. -/
theorem val_triangle_mul_triangle_eq (t : VogelAlgebra)
    (ht : Lambda.val (toLambda t) = triangle.cls ℚ) :
    Lambda.val (toLambda (t * t)) = triangleSquare.cls ℚ := by
  rw [val_triangle_mul_triangle t ht, ← triangle_replaceVertex_triangle, cls_relabel]

/-- The square of the triangle is not zero: the product is not zero on the elements other than
the multiples of the unit. -/
theorem triangle_mul_triangle_ne_zero (t : VogelAlgebra)
    (ht : Lambda.val (toLambda t) = triangle.cls ℚ) : t * t ≠ 0 := by
  intro h
  have h1 := val_triangle_mul_triangle_eq t ht
  rw [h, map_zero, map_zero] at h1
  exact cls_triangleSquare_ne_zero ℚ h1.symm

/-- The weight system of the alternating tensor on three colours takes the value `1` on the
unit of Vogel's algebra, for the legs coloured `0`, `1`, `2`. -/
theorem epsilonWeight_one :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (Lambda.val (toLambda (1 : VogelAlgebra))) = 1 := by
  rw [val_one, Space.epsilonWeight_cls, stateSum_epsilonInt_tripod, epsilonInt_zero_one_two]
  norm_num

/-- The weight system of the alternating tensor takes the value `-1` on the triangle and the
value `1` on its square. -/
theorem epsilonWeight_triangle_mul_triangle (t : VogelAlgebra)
    (ht : Lambda.val (toLambda t) = triangle.cls ℚ) :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (Lambda.val (toLambda t)) = -1 ∧
      Space.epsilonWeight ℚ (fun l : Fin 3 => l) (Lambda.val (toLambda (t * t))) = 1 := by
  rw [val_triangle_mul_triangle_eq t ht, ht, Space.epsilonWeight_cls, Space.epsilonWeight_cls,
    stateSum_epsilonInt_triangle, stateSum_epsilonInt_triangleSquare]
  norm_num

/-- The triangle is an element of Vogel's algebra, and the only one with its class: its class is
antisymmetric under the permutations of the three legs. Its square in the algebra is the class
of the diagram with five vertices, it is not zero, and the weight system of the alternating
tensor takes the value `-1` on the triangle and `1` on its square. -/
theorem existsUnique_triangle_mul_triangle :
    ∃! t : VogelAlgebra, Lambda.val (toLambda t) = triangle.cls ℚ ∧
      Lambda.val (toLambda (t * t)) = triangleSquare.cls ℚ ∧ t * t ≠ 0 ∧
      Space.epsilonWeight ℚ (fun l : Fin 3 => l) (Lambda.val (toLambda t)) = -1 ∧
      Space.epsilonWeight ℚ (fun l : Fin 3 => l) (Lambda.val (toLambda (t * t))) = 1 := by
  obtain ⟨t, ht⟩ := exists_val_eq_triangle
  refine ⟨t, ⟨ht, val_triangle_mul_triangle_eq t ht, triangle_mul_triangle_ne_zero t ht,
    epsilonWeight_triangle_mul_triangle t ht⟩, fun s hs => ?_⟩
  exact toLambda.injective (Subtype.ext (hs.1.trans ht.symm))

end VogelAlgebraSanity

end Jacobi
