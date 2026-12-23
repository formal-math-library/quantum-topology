/-
The terms of low degree of the series `λ(x, y; r)`.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.BCH
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.SymmetrizationLegCount

/-!
# The terms of low degree of `λ(x, y; r)`

In degree `0` the series is the empty diagram, in degree `1` the two struts to `r`, and in degree
`2` half the square of their sum plus half the tree with the legs `x`, `y` and `r`.

## Main results

* `BCHLowDegree.component_zero`, `component_one`, `component_two`.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace BCHLowDegree

open Jacobi TangleSpace TangleDiagram

/-- The term of degree `d` of the series is the element whose symmetrisation at `r` is the term of
the product of the exponentials. -/
theorem component_eq (d : ℕ) (x : TangleSpace ℚ (colourKinds 3))
    (hx : lineEquiv x = lineExponential d) :
    GradedCompletion.component _ d bchSeries = x := by
  rw [bchSeries, GradedCompletion.component_mk]
  exact (LinearEquiv.symm_apply_eq _).2 hx.symm

/-- A diagram with at most one leg on `r` is carried to itself. -/
theorem lineEquiv_of (D : TangleDiagram (Colour 3)) (h : D.numLegs 2 ≤ 1) :
    lineEquiv (of ℚ (colourKinds 3) D) = of ℚ lineKinds D := by
  exact symmetrization_of_of_numLegs_le_one (k := ℚ) (κ := colourKinds 3)
    (κ' := lineKinds) (l := [2]) (List.nodup_singleton _)
    (fun s hs => by
      obtain rfl := List.mem_singleton.1 hs
      exact ⟨rfl, Function.update_self _ _ _⟩)
    (fun t ht => Function.update_of_ne (fun e => ht (by simp [e])) _ _) D fun s hs => by
    obtain rfl := List.mem_singleton.1 hs
    exact h

/-- The term of degree `0` is the empty diagram. -/
theorem component_zero : GradedCompletion.component _ 0 bchSeries = 1 := by
  refine component_eq 0 _ ?_
  change lineEquiv (of ℚ (colourKinds 3) (empty _)) = _
  rw [lineEquiv_of _ (by exact Nat.zero_le _)]
  simp only [lineExponential, chordPower, Nat.zero_add, Finset.sum_range_one, Function.iterate_zero_apply, stack_empty_left, Nat.factorial_zero, Nat.sub_self, mul_one, Nat.cast_one, inv_one, one_smul]

/-- The term of degree `1`: the struts from `x` and from `y` to `r`. -/
theorem component_one :
    GradedCompletion.component _ 1 bchSeries = colouredStrut ℚ 0 2 + colouredStrut ℚ 1 2 := by
  refine component_eq 1 _ ?_
  rw [map_add, colouredStrut, colouredStrut, lineEquiv_of _ (by decide),
    lineEquiv_of _ (by decide)]
  simp only [lineExponential, chordPower, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_self, Nat.sub_zero, Function.iterate_zero_apply, Function.iterate_one, stack_empty_left,
    stack_empty_right, Nat.factorial_zero, Nat.factorial_one, mul_one, Nat.cast_one, inv_one,
    one_smul]
  abel

/-- Two chords stacked on `r` in either order, of the colours `a` and `b`. -/
abbrev twoChords (a b : Colour 3) : TangleDiagram (Colour 3) :=
  (SmallDiagram.strandChord a 2).stack (SmallDiagram.strandChord b 2)

/-- The end on `r` of the first of two chords. -/
abbrev firstEnd (a b : Colour 3) : (twoChords a b).L :=
  Sum.inl (1 : Fin 2)

/-- The end on `r` of the second of two chords. -/
abbrev secondEnd (a b : Colour 3) : (twoChords a b).L :=
  Sum.inr (1 : Fin 2)

/-- The two ends on `r` follow each other. -/
theorem legs_two (a b : Colour 3) (ha : a ≠ 2) (hb : b ≠ 2) :
    (twoChords a b).legs 2 = [firstEnd a b, secondEnd a b] := by
  fin_cases a <;> fin_cases b <;> first | contradiction | rfl

/-- The symmetrisation of two struts to `r` is the average of the two orders. -/
theorem lineEquiv_two (a b : Colour 3) (ha : a ≠ 2) (hb : b ≠ 2) :
    lineEquiv (of ℚ (colourKinds 3) (twoChords a b)) =
      (2 : ℚ)⁻¹ • (of ℚ lineKinds (twoChords a b) + of ℚ lineKinds (twoChords b a)) := by
  have h : lineEquiv (of ℚ (colourKinds 3) (twoChords a b)) =
      ([2].map fun s => (((twoChords a b).numLegs s).factorial : ℚ)⁻¹).prod •
        (((twoChords a b).reorderings [2]).map fun E => of ℚ lineKinds E).sum :=
    Jacobi.symmetrization_of ℚ [2] (colourKinds 3) lineKinds (List.nodup_singleton _)
      (fun s hs => by
        obtain rfl := List.mem_singleton.1 hs
        exact ⟨rfl, Function.update_self _ _ _⟩)
      (fun t ht => Function.update_of_ne (fun e => ht (by simp [e])) _ _) _
  have hl := legs_two a b ha hb
  have hp : ((twoChords a b).legs 2).permutations =
      [[firstEnd a b, secondEnd a b], [secondEnd a b, firstEnd a b]] := by
    rw [hl]; simp [List.permutations, List.permutationsAux, List.permutationsAux.rec,
      List.permutationsAux2]
  have hn : (twoChords a b).numLegs 2 = 2 := (congrArg List.length hl).trans rfl
  have hsame : TangleDiagram.Iso lineKinds (twoChords a b)
      ((twoChords a b).setLegs 2 [firstEnd a b, secondEnd a b]) := by
    refine ⟨Equiv.refl _, Equiv.refl _, Jacobi.Diagram.ext fun x => ?_, fun s => ?_⟩
    · change (twoChords a b).graph.pair x = _
      rcases x with ⟨v, -⟩ | l
      · rcases v with v | v <;> exact v.elim
      · rcases l with l | l <;> fin_cases l <;> rfl
    · fin_cases a <;> fin_cases b <;> (first | contradiction | skip) <;>
        fin_cases s <;> first | rfl | decide | (change List.Perm _ _; decide) | (change _ = _; decide)
  have hswap : TangleDiagram.Iso lineKinds (twoChords b a)
      ((twoChords a b).setLegs 2 [secondEnd a b, firstEnd a b]) := by
    refine ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, Jacobi.Diagram.ext fun x => ?_, fun s => ?_⟩
    · change (twoChords a b).graph.pair x = _
      rcases x with ⟨v, -⟩ | l
      · rcases v with v | v <;> exact v.elim
      · rcases l with l | l <;> fin_cases l <;> rfl
    · fin_cases a <;> fin_cases b <;> (first | contradiction | skip) <;>
        fin_cases s <;> first | rfl | decide | (change List.Perm _ _; decide) | (change _ = _; decide)
  rw [h]
  simp only [reorderings, List.foldr_cons, List.foldr_nil, List.flatMap_singleton, hp,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, hn,
    add_zero, mul_one, of_iso hsame, of_iso hswap]
  norm_num

/-- The fused diagram is the difference of the two orders of the two chords on `r`. -/
theorem fuse_eq : of ℚ lineKinds ((twoChords 0 1).fuse (firstEnd 0 1) (secondEnd 0 1) Sum.inl_ne_inr) =
    of ℚ lineKinds (twoChords 0 1) - of ℚ lineKinds (twoChords 1 0) := by
  have h := of_stu (k := ℚ) (κ := lineKinds) (twoChords 0 1) (s := 2) (l₁ := []) (l₂ := [])
    (p := firstEnd 0 1) (q := secondEnd 0 1) Sum.inl_ne_inr (Or.inl rfl)
    (legs_two 0 1 (by decide) (by decide))
  rw [h]
  congr 1
  refine of_iso ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, Jacobi.Diagram.ext fun x => ?_, fun s => ?_⟩
  · rcases x with ⟨v, -⟩ | l
    · rcases v with v | v <;> exact v.elim
    · rcases l with l | l <;> fin_cases l <;> rfl
  · fin_cases s <;> first | rfl | decide | (change List.Perm _ _; decide) | (change _ = _; decide)

/-- Stacking the empty diagram below changes no class. -/
theorem of_stack_empty (D : TangleDiagram (Colour 3)) :
    of ℚ lineKinds (D.stack (empty _)) = of ℚ lineKinds D :=
  (of_iso (iso_stack_empty D)).symm

/-- On the interval the term of degree `2` is `½ xx + xy + ½ yy`, the ends of `x` before those
of `y`. -/
theorem component_two_line :
    lineEquiv (GradedCompletion.component _ 2 bchSeries) =
      (2 : ℚ)⁻¹ • of ℚ lineKinds ((SmallDiagram.strandChord 1 (2 : Colour 3)).stack (SmallDiagram.strandChord 1 2)) +
        of ℚ lineKinds ((SmallDiagram.strandChord 0 (2 : Colour 3)).stack (SmallDiagram.strandChord 1 2)) +
        (2 : ℚ)⁻¹ • of ℚ lineKinds ((SmallDiagram.strandChord 0 (2 : Colour 3)).stack (SmallDiagram.strandChord 0 2)) := by
  rw [bchSeries, GradedCompletion.component_mk]
  change lineEquiv (lineEquiv.symm (lineExponential 2)) = _
  rw [LinearEquiv.apply_symm_apply]
  simp only [lineExponential, chordPower, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.iterate_succ_apply', Function.iterate_zero_apply, stack_empty_left,
    stack_empty_right, Nat.factorial]
  simp [stack_of_of, of_stack_empty]

/-- The term of degree `2`: the square of the two struts, and half the tree with the legs `x`, `y`
and `r`, with the sign of `½ [x, y]` in the logarithm of `exp x exp y`. -/
theorem component_two :
    GradedCompletion.component _ 2 bchSeries =
      (2 : ℚ)⁻¹ • ((colouredStrut ℚ 0 2 + colouredStrut ℚ 1 2) *
          (colouredStrut ℚ 0 2 + colouredStrut ℚ 1 2) +
        of ℚ (colourKinds 3) ((twoChords 0 1).fuse (firstEnd 0 1) (secondEnd 0 1) Sum.inl_ne_inr)) := by
  refine component_eq 2 _ ?_
  have hm : ∀ a b : Colour 3, colouredStrut ℚ a 2 * colouredStrut ℚ b 2 =
      of ℚ (colourKinds 3) (twoChords a b) :=
    fun a b => stack_of_of ℚ (colourKinds 3) (colourKinds_free 3) _ _
  have h10 := component_two_line
  rw [bchSeries, GradedCompletion.component_mk] at h10
  change lineEquiv (lineEquiv.symm (lineExponential 2)) = _ at h10
  rw [LinearEquiv.apply_symm_apply] at h10
  rw [h10, mul_add, add_mul, add_mul, hm, hm, hm, hm]
  simp only [map_smul, map_add]
  rw [lineEquiv_two 0 0 (by decide) (by decide), lineEquiv_two 0 1 (by decide) (by decide),
    lineEquiv_two 1 0 (by decide) (by decide), lineEquiv_two 1 1 (by decide) (by decide),
    lineEquiv_of _ (by decide), fuse_eq]
  module

end BCHLowDegree

end FiniteTypeFoundations

end
