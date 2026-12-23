import Canon.Jacobi.FullOpenAlgebra
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Jacobi.FullOpenAlgebra
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.FinCases

/-!
# Tests for the algebra `B` of open Jacobi diagrams

The strut and the theta graph, which has no leg, are elements of degree one of the completed
algebra, and the wheel with `2 * n` spokes is one of degree `2 * n`; a strut placed in degree
zero or in degree two is not an element. The sum of all the
powers of the strut, an infinite sum none of whose terms vanishes, is an element, and it is the
inverse of one minus the strut. The product of two diagrams is their disjoint union, the unit is
the empty diagram and the product is commutative.
-/

namespace Jacobi

namespace FullOpenAlgebraTest

open FullOpenSpace OpenGraph PowerSeries

/-! ### Elements -/

/-- A graph with `2 * d` vertices, trivalent and univalent together, is an element of degree
`d`. -/
theorem monomial_of_mem {n m d : ℕ} (h : n + m = 2 * d) (D : Diagram (Fin n) (Fin m)) :
    monomial d (FullOpenSpace.of ℚ n m D) ∈ Completed ℚ := fun e => by
  rw [coeff_monomial]
  split_ifs with he
  · subst he
    exact of_mem_degreePart h D
  · exact zero_mem _

/-- The strut has two vertices: it is an element of degree one. -/
theorem monomial_strut_mem : monomial 1 (FullOpenSpace.of ℚ 0 2 strut) ∈ Completed ℚ :=
  monomial_of_mem rfl strut

/-- The theta graph has no leg and two vertices: it is an element of degree one, and it is not
zero. -/
theorem monomial_theta_mem :
    monomial 1 (FullOpenSpace.of ℚ 2 0 theta) ∈ Completed ℚ ∧
      monomial 1 (FullOpenSpace.of ℚ 2 0 theta) ≠ 0 := by
  refine ⟨monomial_of_mem rfl theta, fun h => ?_⟩
  have h1 := congrArg (coeff 1) h
  rw [coeff_monomial_same, map_zero] at h1
  have h2 := closedPart_of_theta (R := ℚ)
  rw [h1, map_zero] at h2
  exact cls_theta_ne_zero ℚ h2.symm

/-- The wheel with `2 * n` spokes, a circle of `2 * n` trivalent vertices each of which carries
a leg, has `4 * n` vertices: it is an element of degree `2 * n`. -/
theorem monomial_wheel_mem (n : ℕ) :
    monomial (2 * n) (FullOpenSpace.of ℚ (2 * n) (2 * n) (wheelGraph (2 * n))) ∈ Completed ℚ :=
  monomial_of_mem (by omega) (wheelGraph (2 * n))

/-- A strut placed in degree zero is not an element: the term of degree zero of an element is a
combination of graphs without vertices. -/
theorem C_strut_not_mem : C (FullOpenSpace.of ℚ 0 2 strut) ∉ Completed ℚ := by
  intro h
  have h0 : ∀ x ∈ degreePart ℚ 0, strutCoeff ℚ 1 x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, m, D, hD, rfl⟩ := hx
      rw [strutCoeff_of, if_neg]
      omega
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  have h1 := h0 _ (h 0)
  rw [coeff_C, if_pos rfl, strutCoeff_of, if_pos ⟨rfl, rfl⟩] at h1
  exact one_ne_zero h1

/-- A strut placed in degree two is not an element: the degree of a graph is half the number of
its vertices, not the number of its vertices. -/
theorem monomial_two_strut_not_mem :
    monomial 2 (FullOpenSpace.of ℚ 0 2 strut) ∉ Completed ℚ := by
  intro h
  have h0 : ∀ x ∈ degreePart ℚ 2, strutCoeff ℚ 1 x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, m, D, hD, rfl⟩ := hx
      rw [strutCoeff_of, if_neg]
      omega
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  have h1 := h0 _ (h 2)
  rw [coeff_monomial_same, strutCoeff_of, if_pos ⟨rfl, rfl⟩] at h1
  exact one_ne_zero h1

/-- The sum of all the powers of the strut is an element of the completed algebra, and none of
its terms vanishes: the algebra contains infinite sums. -/
theorem strut_series_mem :
    PowerSeries.mk (fun d => FullOpenSpace.of ℚ 0 2 strut ^ d) ∈ Completed ℚ ∧
      ∀ d, FullOpenSpace.of ℚ 0 2 strut ^ d ≠ 0 := by
  refine ⟨fun d => ?_, fun d h => ?_⟩
  · rw [coeff_mk]
    exact strut_pow_mem_degreePart d
  · have h1 := strutCoeff_strut_pow (R := ℚ) d
    rw [h, map_zero] at h1
    exact zero_ne_one h1

/-- Every formal sum of homogeneous terms is an element: the `d`-th term is any combination of
graphs with `2 * d` vertices. -/
theorem mk_mem (f : ℕ → FullOpenSpace ℚ)
    (hf : ∀ d, f d ∈ Submodule.span ℚ {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
      n + m = 2 * d ∧ x = FullOpenSpace.of ℚ n m D}) :
    PowerSeries.mk f ∈ Completed ℚ := fun d => by
  rw [coeff_mk]
  exact hf d

/-- The term of degree `d` of an element is a combination of graphs with `2 * d` vertices. -/
theorem coeff_mem (x : Completed ℚ) (d : ℕ) :
    coeff d (x : PowerSeries (FullOpenSpace ℚ)) ∈
      Submodule.span ℚ {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
        n + m = 2 * d ∧ x = FullOpenSpace.of ℚ n m D} :=
  x.2 d

/-! ### The product -/

/-- The product of two diagrams is their disjoint union. -/
theorem diagram_mul_diagram {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype M]
    (D : Diagram V L) (E : Diagram W M) (d e : ℕ) (h : Fintype.card V + Fintype.card L = 2 * d)
    (h' : Fintype.card W + Fintype.card M = 2 * e) :
    Completed.diagram ℚ D d h * Completed.diagram ℚ E e h' =
      Completed.diagram ℚ (D.sum E) (d + e)
        (by rw [Fintype.card_sum, Fintype.card_sum]; omega) :=
  Completed.diagram_mul_diagram D E d e h h'

/-- The square of the strut is the diagram made of two struts, in degree two. -/
theorem strut_mul_strut :
    Completed.diagram ℚ strut 1 (by simp) * Completed.diagram ℚ strut 1 (by simp) =
      Completed.diagram ℚ
        (struts (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) (by decide) (by decide)) 2
        (by simp) := by
  rw [Completed.diagram_mul_diagram]
  refine Subtype.ext ?_
  rw [Completed.coe_diagram, Completed.coe_diagram,
    cls_eq_of (strut.sum strut) (Equiv.sumEmpty (Fin 0) (Fin 0)) finSumFinEquiv, cls_fin]
  congr 2
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, _⟩ | l
  · exact v.elim0
  · fin_cases l <;> rfl

/-- The unit is the empty diagram, in degree zero. -/
theorem one_eq_diagram : (1 : Completed ℚ) = Completed.diagram ℚ empty 0 (by simp) :=
  Completed.one_eq_diagram

/-- The product is commutative. -/
theorem mul_comm_completed (x y : Completed ℚ) : x * y = y * x :=
  mul_comm x y

/-- Infinite sums are multiplied term by term: the sum of all the powers of the strut is the
inverse of one minus the strut. -/
theorem one_sub_strut_mul :
    ((1 : Completed ℚ) - Completed.diagram ℚ strut 1 (by simp)) *
      ⟨PowerSeries.mk (fun d => FullOpenSpace.of ℚ 0 2 strut ^ d), strut_series_mem.1⟩ = 1 := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one, Completed.coe_diagram, cls_fin]
  have h := congrArg (rescale (FullOpenSpace.of ℚ 0 2 strut))
    (mk_one_mul_one_sub_eq_one (FullOpenSpace ℚ))
  rw [map_mul, map_sub, map_one, rescale_X, rescale_mk] at h
  simp only [Pi.one_apply, mul_one] at h
  have e : monomial 1 (FullOpenSpace.of ℚ 0 2 strut) = C (FullOpenSpace.of ℚ 0 2 strut) * X := by
    rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [e, mul_comm, h]

end FullOpenAlgebraTest

end Jacobi
