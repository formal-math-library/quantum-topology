import Canon.Jacobi.CompletedOpenAlgebra
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.ProductLaws

/-!
# Tests for the completed algebra of open Jacobi diagrams under disjoint union

* The elements are the series whose term of degree `d` is a combination of diagrams of degree
  `d`: the underlying space is the product of the parts of given degree of the space of open
  diagrams, its completion. A diagram is an element, in its degree and in no other: the strut
  has degree one, so it is not a term of degree zero or two.
* The product of two diagrams is their disjoint union, the unit is the empty diagram, and the
  term of degree `d` of a product is the sum of the disjoint unions of the terms of degrees
  `i` and `j` with `i + j = d`. The product is commutative and continuous for the degree: a
  term of a product depends only on the terms of the factors of at most that degree.
* The space is completed: the series `1 + s + s² + ⋯` of the disjoint unions of struts, none of
  whose terms vanishes over the rationals, is an element, and it is the inverse of `1 - s`.
-/

noncomputable section

namespace Jacobi

namespace CompletedOpenAlgebraSanity

open SmallDiagram TangleDiagram TangleSpace PowerSeries

/-! ### Small facts on diagrams used below -/

/-- The disjoint union of `d` struts. -/
def struts : ℕ → TangleDiagram Unit
  | 0 => empty Unit
  | d + 1 => unionAt () strut (struts d)

/-- A disjoint union of struts has no trivalent vertex. -/
theorem card_struts_V (d : ℕ) : Fintype.card (struts d).V = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card (strut.V ⊕ (struts d).V) = 0
    rw [Fintype.card_sum, ih]
    rfl

section general

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- The `d`-th power of the strut in the algebra of open diagrams is the class of the disjoint
union of `d` struts. -/
theorem of_strut_pow (d : ℕ) :
    (of k (fun _ : Unit => SiteKind.asterisk) strut) ^ d = of k _ (struts d) := by
  induction d with
  | zero => rw [pow_zero, OpenSpace.one_def]; rfl
  | succ d ih => rw [pow_succ', ih, OpenSpace.of_mul_of]; rfl

/-- The `d`-th power of the strut has degree `d`. -/
theorem of_strut_pow_mem (d : ℕ) :
    (of k (fun _ : Unit => SiteKind.asterisk) strut) ^ d ∈ degreePart k _ d := by
  induction d with
  | zero => rw [pow_zero]; exact SetLike.GradedOne.one_mem
  | succ d ih =>
    rw [pow_succ]
    exact SetLike.mul_mem_graded ih (of_mem_degreePart k _ strut)

/-! ### The elements -/

/-- The elements are the series whose term of degree `d` is a combination of open diagrams of
degree `d`. -/
theorem mem_completedOpenAlgebra_iff (f : PowerSeries (OpenSpace k)) :
    f ∈ completedOpenAlgebra k ↔
      ∀ d, coeff d f ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d :=
  Iff.rfl

/-- The underlying space is the completion of the space of open diagrams by the degree: the
product of its parts of given degree, an element being the family of its terms. -/
theorem exists_linearEquiv_pi :
    ∃ e : completedOpenAlgebra k ≃ₗ[k]
        ∀ d, degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      ∀ (x : completedOpenAlgebra k) (d : ℕ),
        (e x d : OpenSpace k) = coeff d (x : PowerSeries (OpenSpace k)) :=
  ⟨GradedCompletion.equivPi _, fun _ _ => rfl⟩

/-- The class of an open diagram is an element: the series with this one term, in the degree of
the diagram, half the number of its vertices. -/
theorem monomial_of_mem (D : TangleDiagram Unit) :
    monomial D.degree (of k (fun _ : Unit => SiteKind.asterisk) D) ∈ completedOpenAlgebra k := by
  intro d
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ of_mem_degreePart k _ D
  · exact Submodule.zero_mem _

/-- The series `1 + s + s² + ⋯` of the disjoint unions of struts is an element: infinite sums
of diagrams of increasing degrees are allowed. -/
theorem mk_of_strut_pow_mem :
    PowerSeries.mk (fun d => (of k (fun _ : Unit => SiteKind.asterisk) strut) ^ d) ∈
      completedOpenAlgebra k := by
  intro d
  rw [coeff_mk]
  exact of_strut_pow_mem k d

/-! ### The product -/

/-- The term of degree `d` of a product is the sum of the disjoint unions of the terms of
degrees `i` and `j` of the factors with `i + j = d`: the disjoint union extended bilinearly and
to the series. -/
theorem coeff_mul_eq_sum_union (x y : completedOpenAlgebra k) (d : ℕ) :
    coeff d ((x * y : completedOpenAlgebra k) : PowerSeries (OpenSpace k)) =
      ∑ p ∈ Finset.antidiagonal d,
        union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)
          (coeff p.1 (x : PowerSeries (OpenSpace k)))
          (coeff p.2 (y : PowerSeries (OpenSpace k))) :=
  PowerSeries.coeff_mul d _ _

/-- The product of two open diagrams is their disjoint union. -/
theorem mul_eq_monomial_of_unionAt (C D : TangleDiagram Unit) (x y : completedOpenAlgebra k)
    (hx : (x : PowerSeries (OpenSpace k)) = monomial C.degree (of k _ C))
    (hy : (y : PowerSeries (OpenSpace k)) = monomial D.degree (of k _ D)) :
    ((x * y : completedOpenAlgebra k) : PowerSeries (OpenSpace k)) =
      monomial (unionAt () C D).degree (of k _ (unionAt () C D)) := by
  rw [Subalgebra.coe_mul, hx, hy, monomial_mul_monomial, OpenSpace.of_mul_of, degree_unionAt]

/-- The empty diagram is the unit. -/
theorem coe_one_eq_monomial_of_empty :
    ((1 : completedOpenAlgebra k) : PowerSeries (OpenSpace k)) =
      monomial 0 (of k _ (empty Unit)) := by
  rw [Subalgebra.coe_one, ← OpenSpace.one_def, monomial_zero_eq_C_apply, map_one]

/-- The product is commutative. -/
theorem mul_comm_completedOpenAlgebra (x y : completedOpenAlgebra k) : x * y = y * x :=
  mul_comm x y

/-- The product is continuous for the degree: if the terms of `x` vanish below degree `m` and
those of `y` below degree `n`, the terms of `x y` vanish below degree `m + n`. -/
theorem coeff_mul_eq_zero_of_lt (x y : completedOpenAlgebra k) (m n : ℕ)
    (hx : ∀ d < m, coeff d (x : PowerSeries (OpenSpace k)) = 0)
    (hy : ∀ d < n, coeff d (y : PowerSeries (OpenSpace k)) = 0) :
    ∀ d < m + n, coeff d ((x * y : completedOpenAlgebra k) : PowerSeries (OpenSpace k)) = 0 := by
  intro d hd
  rw [Subalgebra.coe_mul, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h : p.1 < m
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

/-- The term of degree `d` of a product depends only on the terms of the factors of degree at
most `d`. -/
theorem coeff_mul_congr (x x' y : completedOpenAlgebra k) (d : ℕ)
    (h : ∀ e ≤ d, coeff e (x : PowerSeries (OpenSpace k)) =
      coeff e (x' : PowerSeries (OpenSpace k))) :
    coeff d ((x * y : completedOpenAlgebra k) : PowerSeries (OpenSpace k)) =
      coeff d ((x' * y : completedOpenAlgebra k) : PowerSeries (OpenSpace k)) := by
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [h p.1 (by omega)]

/-- The series `1 + s + s² + ⋯` of the disjoint unions of struts is the inverse of `1 - s`. -/
theorem one_sub_strut_mul (x y : completedOpenAlgebra k)
    (hx : (x : PowerSeries (OpenSpace k)) =
      1 - monomial 1 (of k (fun _ : Unit => SiteKind.asterisk) strut))
    (hy : (y : PowerSeries (OpenSpace k)) =
      PowerSeries.mk fun d => (of k (fun _ : Unit => SiteKind.asterisk) strut) ^ d) :
    x * y = 1 := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, hx, hy, Subalgebra.coe_one]
  ext d
  have hm : monomial 1 (of k (fun _ : Unit => SiteKind.asterisk) strut) =
      C (of k (fun _ : Unit => SiteKind.asterisk) strut) * X := by
    rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [sub_mul, one_mul, map_sub, coeff_mk, hm, mul_comm (C _) X, mul_assoc, mul_comm X,
    coeff_one]
  cases d with
  | zero => rw [coeff_zero_mul_X, pow_zero, sub_zero, if_pos rfl]
  | succ d =>
    rw [coeff_succ_mul_X, coeff_C_mul, coeff_mk, ← pow_succ', sub_self,
      if_neg (Nat.succ_ne_zero d)]

end general

/-! ### Over the rationals, the ground field of the source -/

/-- The strut lies in the part of degree one only. -/
theorem of_strut_notMem_degreePart {n : ℕ} (hn : n ≠ 1) :
    of ℚ (fun _ : Unit => SiteKind.asterisk) strut ∉ degreePart ℚ _ n := by
  intro h0
  have h1 : degreePart ℚ (fun _ : Unit => SiteKind.asterisk) n ≤
      LinearMap.ker (vertexFree ℚ (fun _ : Unit => SiteKind.asterisk) 2) := by
    rw [degreePart, Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
    rintro ⟨hV, hL⟩
    unfold TangleDiagram.degree at hD
    omega
  have h2 := h1 h0
  rw [LinearMap.mem_ker, vertexFree_of] at h2
  revert h2
  simp [strut]

/-- The strut is an element in degree one. -/
theorem monomial_one_of_strut_mem :
    monomial 1 (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) ∈ completedOpenAlgebra ℚ :=
  monomial_of_mem ℚ strut

/-- The strut, of degree one, is not a term of degree zero. -/
theorem monomial_zero_of_strut_notMem :
    monomial 0 (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) ∉ completedOpenAlgebra ℚ := by
  intro h
  have h0 := h 0
  rw [coeff_monomial, if_pos rfl] at h0
  exact of_strut_notMem_degreePart (by decide) h0

/-- The strut, of degree one, is not a term of degree two. -/
theorem monomial_two_of_strut_notMem :
    monomial 2 (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) ∉ completedOpenAlgebra ℚ := by
  intro h
  have h0 := h 2
  rw [coeff_monomial, if_pos rfl] at h0
  exact of_strut_notMem_degreePart (by decide) h0

/-- Over the rationals no term of the series `1 + s + s² + ⋯` of the disjoint unions of struts
vanishes. -/
theorem of_strut_pow_ne_zero (d : ℕ) :
    (of ℚ (fun _ : Unit => SiteKind.asterisk) strut) ^ d ≠ 0 := by
  rw [of_strut_pow]
  exact of_ne_zero_of_card_eq_zero ℚ _ _ (card_struts_V d)

/-- The space is completed: it has elements with a nonzero term in every degree. -/
theorem exists_forall_coeff_ne_zero :
    ∃ f ∈ completedOpenAlgebra ℚ, ∀ d, coeff d f ≠ 0 :=
  ⟨_, mk_of_strut_pow_mem ℚ, fun d => by rw [coeff_mk]; exact of_strut_pow_ne_zero d⟩

/-- The strut is not nilpotent for the disjoint union: the disjoint union of `n` struts is not
zero. -/
theorem pow_ne_zero_of_coe_eq_monomial_strut (x : completedOpenAlgebra ℚ)
    (hx : (x : PowerSeries (OpenSpace ℚ)) = monomial 1 (of ℚ _ strut)) (n : ℕ) : x ^ n ≠ 0 := by
  have h1 : ((x ^ n : completedOpenAlgebra ℚ) : PowerSeries (OpenSpace ℚ)) =
      monomial n ((of ℚ (fun _ : Unit => SiteKind.asterisk) strut) ^ n) := by
    rw [Subalgebra.coe_pow, hx]
    induction n with
    | zero => rw [pow_zero, pow_zero, monomial_zero_eq_C_apply, map_one]
    | succ n ih => rw [pow_succ, ih, monomial_mul_monomial, ← pow_succ]
  intro h
  have h2 := congrArg (fun y : completedOpenAlgebra ℚ => coeff n (y : PowerSeries (OpenSpace ℚ))) h
  simp only [h1, coeff_monomial_same, Subalgebra.coe_zero, map_zero] at h2
  exact of_strut_pow_ne_zero n h2

end CompletedOpenAlgebraSanity

end Jacobi

end
