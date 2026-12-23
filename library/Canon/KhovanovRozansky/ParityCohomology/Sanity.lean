/-
Tests for the cohomology of a closed graph in the parity of the graph.
-/
import Canon.KhovanovRozansky.ParityCohomology
import Canon.KhovanovRozansky.ClosedGraph.Sanity
import Canon.Lemmas.KhovanovRozansky.ClosedGraphCohomology

/-!
# Tests for the cohomology `H(Γ)`

* The link with the notions of the library: the part of `H(Γ)` in the degree `j` is
  `KhovanovRozansky.ClosedGraph.cohomology Γ n j`, the cohomology of `C(Γ)` in the parity `p(Γ)`
  and the degree `j`.
* For `n = 2`, a graph without loops without marks, with `w` wide edges and `k` circles left when
  the wide edges are deleted, and `p(Γ)` of the parity of `w + k`: the sum of the parts of `H(Γ)`
  is the `k`-th tensor power of `ℚ[X]/(X²)`, of dimension `2 ^ k`.
* Values: the circle with one mark or with two marks, the graph with one wide edge whose leaving
  edges return on the same side, the graph of the closure of the braid `σ₁σ₂`: total dimension
  `2` for `n = 2`; the empty graph: a line in the degree `0` for every `n`; the circle for every
  `n`: a line in each of the degrees `1 - n, 3 - n, …, n - 1`, for `n = 2` in the degrees `-1`
  and `1`; a loop without marks: the same; two loops without marks: the tensor square, for
  `n = 2` of the dimensions `1`, `2`, `1` in the degrees `-2`, `0`, `2`.
* The other parity: for `n = 2` the complex of the circle has no cohomology in the parity `0`
  and that of the graph with one wide edge has none in the parity `1`, so `H(Γ)` is all the
  cohomology of `C(Γ)` there, and the cohomology in the other parity is not `H(Γ)`.
-/

namespace KhovanovRozansky

namespace ClosedGraph

namespace ParityCohomologySanity

open MatrixFactorization

open scoped DirectSum TensorProduct

variable {M : Type}

/-! ### The notions of the library -/

/-- The part of `H(Γ)` in the degree `j` is `KhovanovRozansky.ClosedGraph.cohomology`: the
cohomology of `C(Γ)` in the parity `p(Γ)` and the degree `j`. -/
theorem parityCohomology_apply (Γ : ClosedGraph M) (n : ℕ) (j : ℤ) :
    Γ.parityCohomology n j = Γ.cohomology n j :=
  rfl

/-- The part of `H(Γ)` in the degree `j` is the cohomology of the graded factorization `C(Γ)` in
the parity `p(Γ)` and the degree `j`. -/
theorem parityCohomology_apply_eq (Γ : ClosedGraph M) (n : ℕ) (j : ℤ) :
    Γ.parityCohomology n j =
      ModuleCat.of ℚ ((Γ.factorization n).cohomology ((Γ.parity : ℕ) : ZMod 2) j) :=
  rfl

/-! ### The cohomology for `n = 2` -/

/-- For `n = 2` and a graph without loops without marks whose parity is that of the number of
wide edges plus the number `k` of circles left when the wide edges are deleted, the sum of the
parts of `H(Γ)` is the `k`-th tensor power of `ℚ[X]/(X²)`. -/
theorem nonempty_parityCohomology_linearEquiv (Γ : ClosedGraph M) (hl : Γ.loops = 0)
    (hp : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) = (Γ.parity : ZMod 2)) :
    Nonempty ((⨁ j : ℤ, Γ.parityCohomology 2 j) ≃ₗ[ℚ]
      ⨂[ℚ]^(Γ.numCirclesDeletingWideEdges) (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) :=
  Γ.nonempty_cohomology_linearEquiv hl hp

/-- In that case `H(Γ)` has total dimension `2 ^ k`. -/
theorem finrank_parityCohomology_two (Γ : ClosedGraph M) (hl : Γ.loops = 0)
    (hp : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) = (Γ.parity : ZMod 2)) :
    Module.finrank ℚ (⨁ j : ℤ, Γ.parityCohomology 2 j) = 2 ^ Γ.numCirclesDeletingWideEdges := by
  obtain ⟨e⟩ := nonempty_parityCohomology_linearEquiv Γ hl hp
  exact e.finrank_eq.trans (finite_and_finrank_tensorPower_cohomologyRing _).2

/-! ### Values -/

/-- The circle: a closed graph with one mark, without wide edges and without loops without
marks, has for `n = 2` the cohomology of total dimension `2`, that of `ℚ[X]/(X²)`. -/
theorem finrank_parityCohomology_circle (Γ : ClosedGraph Unit) (hw : Γ.wide = [])
    (hl : Γ.loops = 0) : Module.finrank ℚ (⨁ j : ℤ, Γ.parityCohomology 2 j) = 2 := by
  obtain ⟨ha, -⟩ := arcs_and_parity_of_unit Γ hw
  have hΓ : Γ = circle := ext_of_pieces Γ circle hw ha hl
  subst hΓ
  rw [finrank_parityCohomology_two circle rfl
    (by rw [numCirclesDeletingWideEdges_circle, parity_circle]; rfl),
    numCirclesDeletingWideEdges_circle]
  rfl

/-- The closed graph with one wide edge whose two leaving edges return to it on the same side,
the edge through the mark `true` on the left: for `n = 2` its cohomology has total dimension
`2`.  Its parity is `2`, and one circle is left when the wide edge is deleted. -/
theorem finrank_parityCohomology_theta (Γ : ClosedGraph Bool)
    (hw : Γ.wide = [![true, false, false, true]]) (hl : Γ.loops = 0) :
    Module.finrank ℚ (⨁ j : ℤ, Γ.parityCohomology 2 j) = 2 := by
  have hc := natCard_marks Γ
  rw [hw, Nat.card_eq_fintype_card, Fintype.card_bool] at hc
  have ha : Γ.arcs = [] := List.eq_nil_of_length_eq_zero (by simpa using hc.symm)
  have hΓ : Γ = theta := ext_of_pieces Γ theta hw ha hl
  subst hΓ
  exact finrank_cohomology_theta

/-- The graph of the closure of the braid `σ₁σ₂` with both crossings made wide: for `n = 2` its
cohomology has total dimension `2`. -/
theorem finrank_parityCohomology_braidGraph :
    Module.finrank ℚ (⨁ j : ℤ, braidGraph.parityCohomology 2 j) = 2 :=
  finrank_cohomology_braidGraph

/-- The cohomology does not depend on the marks: the circle with two marks has, for `n = 2`,
the cohomology of total dimension `2` of the circle with one mark. -/
theorem finrank_parityCohomology_circleTwoMarks :
    Module.finrank ℚ (⨁ j : ℤ, circleTwoMarks.parityCohomology 2 j) = 2 := by
  have hp : circleTwoMarks.parity = 1 := by
    have h : Nat.card (Quot circleTwoMarks.Follows) = 1 := by
      refine natCard_quot_eq_one _ true fun a => ?_
      cases a
      · exact Relation.EqvGen.rel _ _ (by simp [Follows, circleTwoMarks])
      · exact Relation.EqvGen.refl _
    rw [parity, h]
    rfl
  rw [finrank_parityCohomology_two circleTwoMarks rfl
    (by rw [numCirclesDeletingWideEdges_circleTwoMarks, hp]; rfl),
    numCirclesDeletingWideEdges_circleTwoMarks]
  rfl

/-- The grading of `H(Γ)`: for the circle with one mark and every `n`, the part of `H(Γ)` in the
degree `j` is a line for `j = 1 - n, 3 - n, …, n - 1` and is zero for the other `j`, as for the
graded vector space `A⟨1⟩` with `A = ℚ[X]/(Xⁿ)`. -/
theorem finrank_parityCohomology_circle_apply (n : ℕ) (j : ℤ) :
    Module.finrank ℚ (circle.parityCohomology n j)
      = if ∃ i : ℕ, i < n ∧ j = 2 * i + 1 - n then 1 else 0 :=
  finrank_cohomology_circle n j

/-- For `n = 2` the cohomology of the circle with one mark is a line in the degree `-1`, a line
in the degree `1`, and zero in the degree `0`. -/
theorem finrank_parityCohomology_circle_two :
    Module.finrank ℚ (circle.parityCohomology 2 (-1)) = 1 ∧
      Module.finrank ℚ (circle.parityCohomology 2 1) = 1 ∧
        Module.finrank ℚ (circle.parityCohomology 2 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_parityCohomology_circle_apply, if_pos ⟨0, by norm_num, by norm_num⟩]
  · rw [finrank_parityCohomology_circle_apply, if_pos ⟨1, by norm_num, by norm_num⟩]
  · rw [finrank_parityCohomology_circle_apply, if_neg]
    rintro ⟨i, -, hi⟩
    push_cast at hi
    omega

/-- The empty graph, for every `n`: the part of `H(Γ)` in the degree `j` is a line for `j = 0`
and is zero for the other `j`: the cohomology of the empty graph is the ground field, in the
degree `0`. -/
theorem finrank_parityCohomology_empty (Γ : ClosedGraph Empty) (hl : Γ.loops = 0)
    (n : ℕ) (j : ℤ) :
    Module.finrank ℚ (Γ.parityCohomology n j) = if j = 0 then 1 else 0 :=
  finrank_cohomology_of_loops_eq_zero Γ hl n j

/-- A loop without marks, for every `n`: its parity is `1`, and the part of `H(Γ)` in the degree
`j` is a line for `j = 1 - n, 3 - n, …, n - 1` and is zero for the other `j`, as for the circle
with one mark. -/
theorem finrank_parityCohomology_loop (Γ : ClosedGraph Empty) (hl : Γ.loops = 1) (n : ℕ)
    (j : ℤ) :
    Module.finrank ℚ (Γ.parityCohomology n j) =
      if ∃ i : ℕ, i < n ∧ j = 2 * i + 1 - n then 1 else 0 :=
  finrank_cohomology_of_loops_eq_one Γ hl n j

/-- Two loops without marks, for every `n`: the parity is `2`, and the dimension of the part of
`H(Γ)` in the degree `j` is the number of pairs `i, i' < n` with
`(2i + 1 - n) + (2i' + 1 - n) = j`, as for the tensor square of the cohomology of a loop. -/
theorem finrank_parityCohomology_two_loops (Γ : ClosedGraph Empty) (hl : Γ.loops = 2) (n : ℕ)
    (j : ℤ) :
    Module.finrank ℚ (Γ.parityCohomology n j) =
      Nat.card {p : Fin n × Fin n // (2 * (p.1 : ℤ) + 1 - n) + (2 * (p.2 : ℤ) + 1 - n) = j} := by
  have hΓ := eq_unmarkedLoops Γ
  rw [hl] at hΓ
  have hp : ((Γ.parity : ℕ) : ZMod 2) = 0 := by
    rw [hΓ, parity_unmarkedLoops]
    rfl
  exact (finrank_cohomology_factorization_of_loops_eq_two Γ hl n _ j).trans (if_pos hp)

/-- Two loops without marks for `n = 2`: the parts of `H(Γ)` in the degrees `-2`, `0` and `2`
have the dimensions `1`, `2` and `1`. -/
theorem finrank_parityCohomology_two_loops_two (Γ : ClosedGraph Empty) (hl : Γ.loops = 2) :
    Module.finrank ℚ (Γ.parityCohomology 2 (-2)) = 1 ∧
      Module.finrank ℚ (Γ.parityCohomology 2 0) = 2 ∧
      Module.finrank ℚ (Γ.parityCohomology 2 2) = 1 := by
  simp only [finrank_parityCohomology_two_loops Γ hl, Nat.card_eq_fintype_card]
  decide

/-! ### The other parity -/

/-- For `n = 2` the complex of the circle with one mark, of parity `1`, has no cohomology in the
parity `0`: there `H(Γ)` is all the cohomology of `C(Γ)`, as the source says. -/
theorem subsingleton_factorizationCohomology_circle (j : ℤ) :
    Subsingleton (circle.factorizationCohomology 2 0 j) :=
  circle.subsingleton_cohomology_of_ne rfl
    (by rw [numCirclesDeletingWideEdges_circle]; decide) j

/-- For `n = 2` the complex of the graph with one wide edge whose leaving edges return on the
same side, of parity `2`, has no cohomology in the parity `1`. -/
theorem subsingleton_factorizationCohomology_theta (j : ℤ) :
    Subsingleton (theta.factorizationCohomology 2 1 j) :=
  theta.subsingleton_cohomology_of_ne rfl
    (by rw [numCirclesDeletingWideEdges_theta]; decide) j

/-- Non-example: the cohomology of the complex of the circle in the parity `0`, a fixed parity
and the parity `p(Γ) + 1`, is not `H(Γ)`: for `n = 2` it is zero in the degree `1`, where `H(Γ)`
is a line. -/
theorem finrank_factorizationCohomology_circle_ne :
    Module.finrank ℚ (circle.factorizationCohomology 2 0 1) ≠
      Module.finrank ℚ (circle.parityCohomology 2 1) := by
  have := subsingleton_factorizationCohomology_circle 1
  rw [Module.finrank_zero_of_subsingleton, finrank_parityCohomology_circle_two.2.1]
  decide

end ParityCohomologySanity

end ClosedGraph

end KhovanovRozansky
