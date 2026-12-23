import Canon.Jacobi.CompletedDiffOp
import Canon.Jacobi.Diagram.Sanity
import Canon.Lemmas.Jacobi.CompletedDiffOp
import Canon.Lemmas.Jacobi.FullOpenOfOpen
import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.WheelsPairing.SelfGlue
import Canon.Jacobi.Wheeling.Sanity

/-!
# Tests for the diagrammatic differential operators on the algebra of open Jacobi diagrams

The operator `Jacobi.FullOpenSpace.completedDiffOp` is checked against its description: on two
diagrams it is the sum over all gluings of every leg of the first to a leg of the second, it
vanishes when the first has more legs, the empty diagram acts as the identity, a diagram with
`k` legs and degree `m` shifts the degree by `m - k`, the sum over the degrees in its definition
is finite, and the operator of a disjoint union is the composite of the operators. The wheels are
strutless and the strut is not, and a series with infinitely many terms, such as the wheels
element, is strutless when its terms are.
-/

noncomputable section

namespace Jacobi

namespace CompletedDiffOpSanity

open GradedCompletion FullOpenSpace

variable (R : Type*) [CommRing R]

/-! ### The sum over the degrees is finite -/

/-- Only the pairs of degrees `m, j ≤ 4 n` contribute to the term of degree `n` of `∂_C D`: the
sum over all pairs of degrees is finite, and the bound in the definition of
`Jacobi.FullOpenSpace.completedDiffOp` leaves out no term. -/
theorem finite_support_diffOpTerm (n : ℕ) :
    (Function.support fun p : ℕ × ℕ => diffOpTerm R n p.1 p.2).Finite :=
  (Finset.finite_toSet _).subset (support_diffOpTerm_subset n)

/-- The term of degree `n` of `∂_C D` is the sum of the parts of degree `n` of the gluings of the
terms of `C` into the terms of `D`, over the degrees up to any bound `N ≥ 4 n`. -/
theorem component_completedDiffOp_eq_sum (C : strutlessSeries R) (D : Completed R) {n N : ℕ}
    (hN : 4 * n ≤ N) :
    component (degreePart R) n (completedDiffOp R C D) =
      ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        degreeTerm R n (FullOpenSpace.diffOp R (component (degreePart R) m C.1)
          (component (degreePart R) j D)) :=
  component_completedDiffOp_of_le C D hN

/-- The term of degree `n` of `∂_C D` is the sum over all pairs of degrees of the parts of degree
`n` of the gluings of the terms of `C` into the terms of `D`: the operator is the extension of
the gluing of diagrams that is linear in both series. -/
theorem component_completedDiffOp_eq_finsum_terms (C : strutlessSeries R) (D : Completed R)
    (n : ℕ) :
    component (degreePart R) n (completedDiffOp R C D) =
      ∑ᶠ p : ℕ × ℕ, degreeTerm R n (FullOpenSpace.diffOp R (component (degreePart R) p.1 C.1)
        (component (degreePart R) p.2 D)) :=
  component_completedDiffOp_eq_finsum C D n

/-! ### The operator on diagrams -/

section diagrams

variable {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L] [Fintype M] [DecidableEq V]
  [DecidableEq W] [DecidableEq L] [DecidableEq M]

/-- On two diagrams the operator is the sum of all ways of gluing every leg of the first to a
leg of the second: for a strutless graph `C` of degree `m` and a graph `D` of degree `j`,
`∂_C D` is the sum, over the injective maps `φ` from the legs of `C` to the legs of `D`, of the
graph in which each leg `l` of `C` is glued to the leg `φ l` of `D`. Each leg of `D` receives at
most one leg of `C`, and the legs of `D` outside the image of `φ` remain. -/
theorem completedDiffOp_diagram_diagram_eq_sum (C : Diagram V L) (D : Diagram W M) {m j n : ℕ}
    (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hj : Fintype.card W + Fintype.card M = 2 * j) (hn : n + Fintype.card L = m + j)
    (hC : Completed.diagram R C m hm ∈ strutlessSeries R) :
    completedDiffOp R ⟨Completed.diagram R C m hm, hC⟩ (Completed.diagram R D j hj) =
      ∑ φ : L ↪ M, Completed.diagram R ((C.sum D).glue (Diagram.matching φ)
        ((C.sum D).glueValid_of_involutive (Diagram.matching_matching φ))) n
        (Diagram.card_glue_sum hm hj hn φ) :=
  completedDiffOp_diagram_diagram C D hm hj hn hC

/-- When `C` has more legs than `D`, the value `∂_C D` is zero. -/
theorem completedDiffOp_diagram_diagram_eq_zero (C : Diagram V L) (D : Diagram W M) {m j : ℕ}
    (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hj : Fintype.card W + Fintype.card M = 2 * j)
    (hC : Completed.diagram R C m hm ∈ strutlessSeries R)
    (hlt : Fintype.card M < Fintype.card L) :
    completedDiffOp R ⟨Completed.diagram R C m hm, hC⟩ (Completed.diagram R D j hj) = 0 :=
  completedDiffOp_diagram_diagram_of_card_lt C D hm hj hC hlt

omit [DecidableEq V] [DecidableEq L] in
/-- The operator of a strutless graph `C` with `|L|` legs and degree `m` is an operator of degree
`m - |L|`: applied to an element `y` of degree `j`, its value has a term of degree `n` only when
`n + |L| = m + j`. -/
theorem component_completedDiffOp_diagram_ofHomogeneous (C : Diagram V L) {m : ℕ}
    (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hC : Completed.diagram R C m hm ∈ strutlessSeries R) (j : ℕ) (y : degreePart R j) {n : ℕ}
    (hn : n + Fintype.card L ≠ m + j) :
    component (degreePart R) n
      (completedDiffOp R ⟨Completed.diagram R C m hm, hC⟩ (ofHomogeneous (degreePart R) j y)) =
        0 := by
  by_cases hlt : n + Fintype.card L < m
  · exact component_completedDiffOp_diagram_eq_zero C hm hC _ hlt
  · rw [component_completedDiffOp_diagram C hm hC _ (j := n + Fintype.card L - m) (by omega),
      component_ofHomogeneous, if_neg (by omega), map_zero]

omit [DecidableEq V] [DecidableEq L] in
/-- In the degree `n` with `n + |L| = m + j`, the value of the operator of `C` on an element `y`
of degree `j` is the sum of the gluings of `C` into `y`. -/
theorem component_completedDiffOp_diagram_ofHomogeneous_self (C : Diagram V L) {m : ℕ}
    (hm : Fintype.card V + Fintype.card L = 2 * m)
    (hC : Completed.diagram R C m hm ∈ strutlessSeries R) (j : ℕ) (y : degreePart R j) {n : ℕ}
    (hn : n + Fintype.card L = m + j) :
    component (degreePart R) n
      (completedDiffOp R ⟨Completed.diagram R C m hm, hC⟩ (ofHomogeneous (degreePart R) j y)) =
        FullOpenSpace.diffOp R (cls R C) y := by
  rw [component_completedDiffOp_diagram C hm hC _ hn, component_ofHomogeneous_self]

end diagrams

/-- The operator of the unit, the empty diagram, is the identity. -/
theorem completedDiffOp_one_apply (h : (1 : Completed R) ∈ strutlessSeries R) (D : Completed R) :
    completedDiffOp R ⟨1, h⟩ D = D :=
  completedDiffOp_one h D

/-- The term of degree zero of `∂_C D` is the product of the terms of degree zero of `C` and of
`D`: gluing a strutless diagram never produces a circle, and a strutless diagram that is not
empty has a trivalent vertex, which no gluing removes. -/
theorem component_zero_completedDiffOp_eq_mul (C : strutlessSeries R) (D : Completed R) :
    component (degreePart R) 0 (completedDiffOp R C D) =
      component (degreePart R) 0 C.1 * component (degreePart R) 0 D :=
  component_zero_completedDiffOp C D

/-! ### The gluing operator before completion -/

section gluing

variable {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L] [Fintype M] [DecidableEq V]
  [DecidableEq W] [DecidableEq L] [DecidableEq M]

/-- The gluing operator on the classes of two graphs: the sum over the injective maps from the
legs of the first to the legs of the second. -/
theorem diffOp_cls_cls_eq_sum (C : Diagram V L) (D : Diagram W M) :
    FullOpenSpace.diffOp R (cls R C) (cls R D) =
      ∑ φ : L ↪ M, cls R ((C.sum D).glue (Diagram.matching φ)
        ((C.sum D).glueValid_of_involutive (Diagram.matching_matching φ))) :=
  diffOp_cls_cls C D

/-- Each graph of the sum has the trivalent vertices of both graphs, and its legs, with the
legs of the first graph, are as many as the legs of the second. -/
theorem card_legs_glue (φ : L ↪ M) :
    Fintype.card {x : L ⊕ M // Diagram.matching φ x = x} + Fintype.card L = Fintype.card M :=
  Diagram.card_matching_fixed φ

/-- A graph without legs acts on a graph by disjoint union: `∂_C D = C ⊔ D` when `C` is a
trivalent graph without legs. -/
theorem diffOp_cls_cls_of_isEmpty [IsEmpty L] (C : Diagram V L) (D : Diagram W M) :
    FullOpenSpace.diffOp R (cls R C) (cls R D) = cls R C * cls R D := by
  have φ₀ : L ↪ M := ⟨fun c => isEmptyElim c, fun c => isEmptyElim c⟩
  have hfix : ∀ x : L ⊕ M, Diagram.matching φ₀ x = x := by
    rintro (c | l)
    · exact isEmptyElim c
    · exact Diagram.matching_inr_of_isEmpty φ₀ l
  have e : ∀ y : HalfEdge (V ⊕ W) (L ⊕ M),
      Diagram.glueIncl (Diagram.matching φ₀)
        (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (V ⊕ W)) (Equiv.refl (Fin 3)))
          (Equiv.subtypeUnivEquiv hfix).symm y) = y := by
    rintro (⟨v, i⟩ | l) <;> rfl
  rw [diffOp_cls_cls, Fintype.sum_eq_single φ₀
    (fun φ hφ => absurd (DFunLike.ext _ _ fun c => isEmptyElim c) hφ), cls_mul_cls,
    ← cls_map (C.sum D) (Equiv.refl (V ⊕ W)) (Equiv.subtypeUnivEquiv hfix).symm]
  congr 1
  ext x
  obtain ⟨y, rfl⟩ := (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (V ⊕ W)) (Equiv.refl (Fin 3)))
    (Equiv.subtypeUnivEquiv hfix).symm).surjective x
  rw [Diagram.map_pair_apply]
  apply Diagram.glueIncl_injective (Diagram.matching φ₀)
  rw [Diagram.glueIncl_glue_pair, Diagram.glueEnd,
    Diagram.chase_of_fixed _ _ _ (Diagram.legMap_matching_of_isEmpty φ₀ _), e, e]

/-- No circle arises when a strutless graph is glued into a graph: each chain of glued edges
ends at a trivalent vertex or at a leg that is not glued. So the factor by which a circle would
count plays no role: with any factor `δ`, the gluing along `φ` of the disjoint union of a
strutless graph `C` and a graph `D` is the class of the glued graph. -/
theorem contract_sum_of_legsOnVertices {C : Diagram V L} (hC : C.LegsOnVertices) (D : Diagram W M)
    (φ : L ↪ M) (δ : R) :
    (C.sum D).GlueProper (Diagram.matching φ) ∧
      Space.contract R δ (Diagram.matching φ) (Diagram.matching_matching φ) ((C.sum D).cls R) =
        ((C.sum D).glue (Diagram.matching φ)
          ((C.sum D).glueValid_of_involutive (Diagram.matching_matching φ))).cls R := by
  refine ⟨Diagram.glueProper_sum_matching hC D φ, ?_⟩
  rw [Space.contract_cls,
    Diagram.glueLoops_eq_zero_of_glueProper (Diagram.glueProper_sum_matching hC D φ), pow_zero,
    one_smul]

/-- The part of degree `n` of a combination of diagrams of degree `n` is the combination, and
its part of any other degree is zero. -/
theorem degreeTerm_eq_of_mem {j : ℕ} {x : FullOpenSpace R} (hx : x ∈ degreePart R j) (n : ℕ) :
    degreeTerm R n x = if j = n then x else 0 :=
  degreeTerm_of_mem hx n

end gluing

/-! ### Strutless diagrams -/

/-- Every wheel is strutless: each leg is the end of a spoke. -/
theorem legsOnVertices_wheelGraph (n : ℕ) : (wheelGraph n).LegsOnVertices :=
  fun l => ⟨(l, 0), rfl⟩

/-- The wheel with `n` spokes is a strutless element of the completed algebra, of degree `n`. -/
theorem wheel_mem_strutlessSeries (n : ℕ) :
    Completed.diagram R (wheelGraph n) n (by simp [two_mul]) ∈ strutlessSeries R :=
  diagram_mem_strutlessSeries (legsOnVertices_wheelGraph n) n _

/-- The strut is not strutless. -/
theorem not_legsOnVertices_strut : ¬ OpenGraph.strut.LegsOnVertices := fun h => by
  obtain ⟨p, -⟩ := h 0
  exact p.1.elim0

/-- A combination of strutless diagrams has no term made of struts only. -/
theorem strutCoeff_eq_zero_of_mem_strutlessSpan {x : FullOpenSpace R} (hx : x ∈ strutlessSpan R)
    (j : ℕ) : strutCoeff R (j + 1) x = 0 := by
  refine Submodule.span_induction (p := fun x _ => strutCoeff R (j + 1) x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, m, D, hD, rfl⟩
    rw [strutCoeff_of, if_neg]
    rintro ⟨rfl, rfl⟩
    obtain ⟨p, -⟩ := hD ⟨0, by omega⟩
    exact p.1.elim0
  · rw [map_zero]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro r x _ hx
    rw [map_smul, hx, smul_zero]

/-- The strut is not a strutless element of the completed algebra: the operator `∂_C` is not
defined for `C` the strut. -/
theorem strut_notMem_strutlessSeries [Nontrivial R] :
    Completed.diagram R OpenGraph.strut 1 (by simp) ∉ strutlessSeries R := by
  intro h
  have h1 := strutCoeff_eq_zero_of_mem_strutlessSpan R (h 1) 0
  rw [component_diagram, if_pos rfl, cls_fin, strutCoeff_of, if_pos ⟨rfl, rfl⟩] at h1
  exact one_ne_zero h1

/-- A trivalent graph without legs is strutless: the theta graph, which has no leg at all, is a
strutless element of the completed algebra. -/
theorem theta_mem_strutlessSeries :
    Completed.diagram R OpenGraph.theta 1 (by simp) ∈ strutlessSeries R :=
  diagram_mem_strutlessSeries (fun l => l.elim0) 1 _

/-- The term of degree `d` of a strutless element is a combination of strutless diagrams of
degree `d`, those with `2 d` vertices, legs included. -/
theorem component_mem_span_of_mem_strutlessSeries {C : Completed R} (hC : C ∈ strutlessSeries R)
    (d : ℕ) :
    component (degreePart R) d C ∈ Submodule.span R {y | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
      n + m = 2 * d ∧ D.LegsOnVertices ∧ y = of R n m D} := by
  have h := degreeTerm_mem_span_of_mem_strutlessSpan (hC d) d
  rwa [degreeTerm_of_mem (component_mem d C), if_pos rfl] at h

/-- A series is a strutless element of the completed algebra as soon as its term of each degree
`d` is a combination of strutless diagrams of degree `d`: infinitely many of the terms may be
non-zero. -/
theorem mem_strutlessSeries_of_component_mem_span {C : Completed R}
    (h : ∀ d, component (degreePart R) d C ∈
      Submodule.span R {y | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
        n + m = 2 * d ∧ D.LegsOnVertices ∧ y = of R n m D}) :
    C ∈ strutlessSeries R := by
  intro d
  refine Submodule.span_mono ?_ (h d)
  rintro _ ⟨n, m, D, -, hD, rfl⟩
  exact ⟨n, m, D, hD, rfl⟩

/-- The wheels element of Bar-Natan, Le and Thurston, the exponential of an infinite series of
wheels, is a strutless element of the completed algebra. -/
theorem wheels_mem_strutlessSeries_of_field (k : Type*) [Field k] [CharZero k] :
    wheels k ∈ strutlessSeries k :=
  wheels_mem_strutlessSeries k

/-- The product of two strutless elements is strutless, and so is the unit. -/
theorem mul_mem_strutlessSeries_of_mem {C C' : Completed R} (hC : C ∈ strutlessSeries R)
    (hC' : C' ∈ strutlessSeries R) :
    C * C' ∈ strutlessSeries R ∧ (1 : Completed R) ∈ strutlessSeries R :=
  ⟨mul_mem_strutlessSeries hC hC', one_mem_strutlessSeries⟩

/-! ### The operator of a product -/

/-- The terms of `∂_c y` for a strutless `c` come from the terms of `y` of low degrees: the part
of degree `n` of `∂_c y` is the sum of the parts of degree `n` of the gluings of `c` into the
terms of `y` of the degrees up to `4 n`. -/
theorem sum_degreeTerm_diffOp_degreeTerm {c : FullOpenSpace R} {m : ℕ} (hc : c ∈ strutlessSpan R)
    (hcm : c ∈ degreePart R m) (n : ℕ) (y : FullOpenSpace R) :
    ∑ i ∈ Finset.range (4 * n + 1), degreeTerm R n (FullOpenSpace.diffOp R c (degreeTerm R i y)) =
      degreeTerm R n (FullOpenSpace.diffOp R c y) := by
  induction y using FullOpenSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
  | hsmul r a ha => simp only [map_smul, ← Finset.smul_sum, ha]
  | hof t l D =>
    obtain ⟨j, hj⟩ := DiagramSanity.even_card_vertices D
    rw [Fintype.card_fin, Fintype.card_fin] at hj
    have hD : of R t l D ∈ degreePart R j := Submodule.subset_span ⟨t, l, D, by omega, rfl⟩
    simp only [degreeTerm_of_mem hD, apply_ite (FullOpenSpace.diffOp R c), map_zero,
      apply_ite (degreeTerm R n), Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (degreeTerm_diffOp_eq_zero hc hcm hD (Or.inr (by omega))).symm

/-- Multiplication corresponds to composition: the operator of a disjoint union is the composite
of the operators, `∂_{C ⊔ C'} = ∂_C ∘ ∂_{C'}`. -/
theorem completedDiffOp_mul_eq_comp (C C' : strutlessSeries R) :
    completedDiffOp R ⟨C.1 * C'.1, mul_mem_strutlessSeries C.2 C'.2⟩ =
      completedDiffOp R C ∘ₗ completedDiffOp R C' := by
  refine LinearMap.ext fun D => GradedCompletion.ext fun n => ?_
  set G : ℕ → ℕ → FullOpenSpace R := fun a b => ∑ j ∈ Finset.range (4 * n + 1),
    degreeTerm R n (FullOpenSpace.diffOp R
      (component (degreePart R) a C.1 * component (degreePart R) b C'.1)
      (component (degreePart R) j D)) with hG
  have h0 : ∀ a b j, 4 * n < a + b ∨ 4 * n < j → degreeTerm R n (FullOpenSpace.diffOp R
      (component (degreePart R) a C.1 * component (degreePart R) b C'.1)
      (component (degreePart R) j D)) = 0 := fun a b j h =>
    degreeTerm_diffOp_eq_zero (mul_mem_strutlessSpan (C.2 a) (C'.2 b))
      (SetLike.GradedMul.mul_mem (component_mem a C.1) (component_mem b C'.1))
      (component_mem j D) h
  have hR : ∀ a, ∑ i ∈ Finset.range (4 * n + 1), degreeTerm R n (FullOpenSpace.diffOp R
      (component (degreePart R) a C.1) (component (degreePart R) i (completedDiffOp R C' D))) =
      ∑ b ∈ Finset.range (16 * n + 1), G a b := by
    intro a
    have h1 : ∀ i ∈ Finset.range (4 * n + 1), degreeTerm R n (FullOpenSpace.diffOp R
        (component (degreePart R) a C.1) (component (degreePart R) i (completedDiffOp R C' D))) =
        ∑ b ∈ Finset.range (16 * n + 1), ∑ j ∈ Finset.range (16 * n + 1),
          degreeTerm R n (FullOpenSpace.diffOp R (component (degreePart R) a C.1)
            (degreeTerm R i (FullOpenSpace.diffOp R (component (degreePart R) b C'.1)
              (component (degreePart R) j D)))) := fun i hi => by
      rw [component_completedDiffOp_of_le C' D (N := 16 * n)
        (by have := Finset.mem_range.1 hi; omega)]
      simp only [map_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, hG]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_subset
      (Finset.range_subset_range.2 (by omega : 4 * n + 1 ≤ 16 * n + 1)) fun j _ hj =>
        h0 a b j (Or.inr (by rw [Finset.mem_range] at hj; omega))).symm
    rw [sum_degreeTerm_diffOp_degreeTerm R (C.2 a) (component_mem a C.1), ← FullOpenSpace.diffOp_mul]
  rw [LinearMap.comp_apply, component_completedDiffOp, component_completedDiffOp]
  simp only [hR]
  have hL : ∀ m, ∑ j ∈ Finset.range (4 * n + 1), degreeTerm R n (FullOpenSpace.diffOp R
      (component (degreePart R) m (C.1 * C'.1)) (component (degreePart R) j D)) =
      ∑ a ∈ Finset.range (m + 1), G a (m - a) := fun m => by
    simp only [component_mul, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ G]
  simp only [hL]
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_subset
    (Finset.range_subset_range.2 (by omega)) fun b _ hb => Finset.sum_eq_zero fun j _ =>
      h0 a b j (Or.inl (by rw [Finset.mem_range] at hb; omega))

/-! ### Values -/

/-- The example of Bar-Natan, Le and Thurston: `∂_{ω₄} (ω₂) = 0`, the wheel with four spokes
having more legs than the wheel with two spokes. -/
theorem completedDiffOp_wheel_four_wheel_two :
    completedDiffOp R ⟨Completed.diagram R (wheelGraph 4) 4 (by simp),
        wheel_mem_strutlessSeries R 4⟩ (Completed.diagram R (wheelGraph 2) 2 (by simp)) = 0 :=
  completedDiffOp_diagram_diagram_of_card_lt _ _ _ _ _ (by simp)

/-- The wheel with two spokes has two legs and the empty diagram none: `∂_{ω₂} (1) = 0`. -/
theorem completedDiffOp_wheel_two_one :
    completedDiffOp R ⟨Completed.diagram R (wheelGraph 2) 2 (by simp),
        wheel_mem_strutlessSeries R 2⟩ 1 = 0 := by
  rw [Completed.one_eq_diagram]
  exact completedDiffOp_diagram_diagram_of_card_lt _ _ _ _ _ (by simp)

/-! ### The operator on the diagrams with a leg on every component -/

section link

variable {k : Type*} [CommRing k] [Invertible (2 : k)]

open Classical in
/-- The operator `Jacobi.diffOp` on the space of the open diagrams with a leg on every component
keeps, of the sum over all ways of gluing, the gluings whose result has a leg on every
component. -/
theorem ofOpen_diffOp_of_of (C D : TangleDiagram Unit) :
    ofOpen k (_root_.Jacobi.diffOp k () (Or.inl rfl) (TangleSpace.of k _ C)
        (TangleSpace.of k _ D)) =
      ∑ φ : C.L ↪ D.L, if C.GlueAdmissible D φ then
        cls k ((C.graph.sum D.graph).glue (Diagram.matching φ)
          ((C.graph.sum D.graph).glueValid_of_involutive (Diagram.matching_matching φ)))
        else 0 := by
  rw [_root_.Jacobi.diffOp_of_of]
  unfold TangleDiagram.diffOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hφ : C.GlueAdmissible D φ
  · rw [dif_pos ⟨fun l => (D.legs_cover (φ l)).elim fun _ hl => hl, hφ⟩, if_pos hφ, ofOpen_of]
    rfl
  · rw [dif_neg fun h => hφ h.2, if_neg hφ, map_zero]

/-- The two operators agree on a pair of diagrams when every way of gluing the first into the
second leaves a leg on every component: the operator on all open diagrams extends the operator
`Jacobi.diffOp` of the diagrams with a leg on every component. -/
theorem ofOpen_diffOp_eq_diffOp (C D : TangleDiagram Unit)
    (h : ∀ φ : C.L ↪ D.L, C.GlueAdmissible D φ) :
    ofOpen k (_root_.Jacobi.diffOp k () (Or.inl rfl) (TangleSpace.of k _ C)
        (TangleSpace.of k _ D)) =
      FullOpenSpace.diffOp k (ofOpen k (TangleSpace.of k _ C))
        (ofOpen k (TangleSpace.of k _ D)) := by
  classical
  rw [ofOpen_diffOp_of_of, ofOpen_of, ofOpen_of, diffOp_cls_cls]
  exact Finset.sum_congr rfl fun φ _ => if_pos (h φ)

end link

/-- The example of Bar-Natan, Le and Thurston: `∂_{ω₂} (ω₄)` is eight times the diagram in which
`ω₂` sits on two neighbouring spokes of `ω₄` plus four times the diagram in which it sits on two
opposite spokes. -/
theorem diffOp_wheel_two_wheel_four :
    FullOpenSpace.diffOp ℚ (cls ℚ (wheelGraph 2)) (cls ℚ (wheelGraph 4)) =
      8 • cls ℚ GlueSanity.wheelOnSide.graph + 4 • cls ℚ GlueSanity.wheelAcross.graph := by
  have hadm : ∀ φ : (wheelDiagram 2).L ↪ (wheelDiagram 4).L,
      (wheelDiagram 2).GlueAdmissible (wheelDiagram 4) φ := by
    intro φ
    have hφ : φ = GlueSanity.gluing (wheelDiagram 2) (wheelDiagram 4)
        ![φ (0 : Fin 2), φ (1 : Fin 2)]
        (GlueSanity.injective_pair (φ.injective.ne (by decide : (0 : Fin 2) ≠ 1))) := by
      ext i
      fin_cases i <;> rfl
    rw [hφ]
    exact WheelingSanity.diffOp_wheel_two_wheel_four.1 _ _
      (φ.injective.ne (by decide : (0 : Fin 2) ≠ 1))
  have h := ofOpen_diffOp_eq_diffOp (k := ℚ) (wheelDiagram 2) (wheelDiagram 4) hadm
  rw [ofOpen_of, ofOpen_of] at h
  refine Eq.trans h.symm ?_
  have h2 := WheelingSanity.diffOp_wheel_two_wheel_four.2
  rw [wheel, wheel] at h2
  rw [h2, map_add, map_nsmul, map_nsmul, ofOpen_of, ofOpen_of]

/-- The value of this example is ten times the diagram in which `ω₂` sits on two neighbouring
spokes of `ω₄`. -/
theorem diffOp_wheel_two_wheel_four_eq :
    FullOpenSpace.diffOp ℚ (cls ℚ (wheelGraph 2)) (cls ℚ (wheelGraph 4)) =
      10 • cls ℚ GlueSanity.wheelOnSide.graph := by
  have h := congrArg (ofOpen ℚ) (WheelingSanity.of_wheelOnSide _)
  rw [map_nsmul, ofOpen_of, ofOpen_of] at h
  rw [diffOp_wheel_two_wheel_four, h]
  module

/-- The same example in the completed algebra: `∂_{ω₂} (ω₄) = 8 X + 4 Y`, of degree four. -/
theorem completedDiffOp_wheel_two_wheel_four :
    completedDiffOp ℚ ⟨Completed.diagram ℚ (wheelGraph 2) 2 (by simp),
        wheel_mem_strutlessSeries ℚ 2⟩ (Completed.diagram ℚ (wheelGraph 4) 4 (by simp)) =
      8 • Completed.diagram ℚ GlueSanity.wheelOnSide.graph 4 (by decide) +
        4 • Completed.diagram ℚ GlueSanity.wheelAcross.graph 4 (by decide) := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_completedDiffOp_diagram _ _ _ _ (j := n) (by simp; omega), map_add, map_nsmul,
    map_nsmul, component_diagram, component_diagram, component_diagram]
  split_ifs with hn
  · exact diffOp_wheel_two_wheel_four
  · rw [map_zero, smul_zero, smul_zero, add_zero]

end CompletedDiffOpSanity

end Jacobi

end
