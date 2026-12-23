import Canon.Jacobi.StrandSymmetrization
import Canon.Jacobi.SymmetrizationAt.Sanity
import Canon.Lemmas.Jacobi.TwoChordsStrand

/-!
# Tests for the symmetrization map onto an interval component

* The value on a diagram is the sum of the diagrams with the legs labelled `x` in all orders
  along the interval, divided by the number of orders; the total coefficient of the diagrams
  without trivalent vertices is `1`.
* A diagram with at most one leg labelled `x` goes to itself, and a diagram with two such legs
  goes to half the sum of the two diagrams with the legs in the two orders.
* The map keeps the degree, it is the diagram itself up to diagrams with fewer legs on the
  interval, it is onto, and it is a bijection when no other label carries link relations.
* Closing the interval to a circle afterwards gives the symmetrization onto a circle.
* With one label: the strut goes to the strand with one chord, which is not zero; two struts go
  to one third of the sum of the three chord diagrams with two chords on a strand, side by
  side, nested and crossing, which is not the diagram with the legs in their own order.
-/

noncomputable section

namespace Jacobi

namespace StrandSymmetrizationSanity

open TangleSpace TangleDiagram SymmetrizationAtSanity

section general

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  {x : S} (hx : κ x = SiteKind.asterisk)

/-- The value on a diagram with `n` legs labelled `x`: the sum of the diagrams with these legs
on the interval in all `n!` orders, divided by `n!`. -/
theorem strandSymmetrization_of (D : TangleDiagram S) :
    strandSymmetrization k κ x hx (of k κ D) =
      ((D.numLegs x).factorial : k)⁻¹ •
        ((D.legs x).permutations.map fun l =>
          of k (Function.update κ x SiteKind.interval) (D.setLegs x l)).sum :=
  symmetrizationAt_of _ _ D

/-- The total coefficient of the diagrams without trivalent vertices in the value on such a
diagram is `1`: an average is taken, not a sum. -/
theorem vertexFree_strandSymmetrization_of (D : TangleDiagram S) (hD : Fintype.card D.V = 0) :
    vertexFree k (Function.update κ x SiteKind.interval) (Fintype.card D.L)
      (strandSymmetrization k κ x hx (of k κ D)) = 1 :=
  vertexFree_symmetrizationAt_of _ _ D hD

/-- A diagram with at most one leg labelled `x` is sent to itself. -/
theorem strandSymmetrization_of_numLegs_le_one (D : TangleDiagram S) (hn : D.numLegs x ≤ 1) :
    strandSymmetrization k κ x hx (of k κ D) =
      of k (Function.update κ x SiteKind.interval) D :=
  symmetrizationAt_of_numLegs_le_one _ _ D hn

/-- Two legs `a`, `b` labelled `x`: the value is half the sum of the two diagrams with the legs
on the interval in the orders `a, b` and `b, a`. -/
theorem strandSymmetrization_of_two_legs (D : TangleDiagram S) {a b : D.L}
    (hab : D.legs x = [a, b]) :
    strandSymmetrization k κ x hx (of k κ D) =
      (2 : k)⁻¹ • (of k (Function.update κ x SiteKind.interval) D +
        of k (Function.update κ x SiteKind.interval) (D.setLegs x [b, a])) :=
  symmetrizationAt_of_two_legs _ _ D hab

/-- The map keeps the degree: the part of degree `n` goes into the part of degree `n`. -/
theorem strandSymmetrization_mem_degreePart (n : ℕ) (y : TangleSpace k κ)
    (hy : y ∈ degreePart k κ n) :
    strandSymmetrization k κ x hx y ∈
      degreePart k (Function.update κ x SiteKind.interval) n :=
  symmetrizationAt_mem_degreePart_of_mem _ _ n y hy

/-- Up to diagrams with fewer legs on the interval, the value on a diagram is the diagram
itself, with its legs labelled `x` placed on the interval in their own order. -/
theorem strandSymmetrization_of_sub_of_mem (D : TangleDiagram S) :
    strandSymmetrization k κ x hx (of k κ D) -
        of k (Function.update κ x SiteKind.interval) D ∈
      Submodule.span k {y | ∃ E : TangleDiagram S, E.numLegs x < D.numLegs x ∧
        y = of k (Function.update κ x SiteKind.interval) E} :=
  symmetrizationAt_of_sub_of_mem _ _ D

/-- The map is onto. -/
theorem strandSymmetrization_surjective :
    Function.Surjective (strandSymmetrization k κ x hx) :=
  symmetrizationAt_surjective _ _

/-- When no label carries link relations, as for the family of the source, the map is a
bijection, hence an isomorphism of vector spaces: this is the Poincaré–Birkhoff–Witt theorem for
diagrams. -/
theorem strandSymmetrization_bijective (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    Function.Bijective (strandSymmetrization k κ x hx) :=
  symmetrizationAt_bijective_of_interval _ ⟨hx, Function.update_self x SiteKind.interval κ⟩
    fun t => by
      by_cases ht : t = x
      · subst ht
        rw [Function.update_self]
        exact fun h => by cases h
      · rw [Function.update_of_ne ht]
        exact hno t

/-- Closing the interval `x` to a circle after the map gives the symmetrization onto a circle:
the average over all orders of the legs, placed on the circle. -/
theorem closeIntervalAt_strandSymmetrization (y : TangleSpace k κ) :
    closeIntervalAt k x (Function.update κ x SiteKind.interval)
        (Function.update κ x SiteKind.circle) (Function.update_self x _ κ)
        (Function.update_self x _ κ)
        (fun t ht => by rw [Function.update_of_ne ht, Function.update_of_ne ht])
        (strandSymmetrization k κ x hx y) =
      symmetrizationAt k x κ (Function.update κ x SiteKind.circle)
        (Or.inr ⟨Or.inl hx, Function.update_self x _ κ⟩)
        (fun _ ht => Function.update_of_ne ht _ κ) y :=
  closeIntervalAt_symmetrizationAt hx _ _ _ _ y

end general

section examples

/-- One label: the strut goes to the strand with one chord, the two orders of its legs giving
the same diagram. -/
theorem strandSymmetrization_strut :
    strandSymmetrization ℚ (fun _ : Unit => SiteKind.asterisk) () rfl
      (of ℚ _ SmallDiagram.strut) = of ℚ _ SmallDiagram.strut :=
  calc strandSymmetrization ℚ (fun _ : Unit => SiteKind.asterisk) () rfl
        (of ℚ _ SmallDiagram.strut)
      = (2 : ℚ)⁻¹ • (of ℚ _ SmallDiagram.strut +
          of ℚ _ (SmallDiagram.strut.setLegs () ([1, 0] : List (Fin 2)))) :=
        strandSymmetrization_of_two_legs rfl SmallDiagram.strut (a := (0 : Fin 2))
          (b := (1 : Fin 2)) rfl
    _ = of ℚ _ SmallDiagram.strut := by
        rw [of_setLegs_strut_of_interval (Function.update_self () _ _), ← two_smul ℚ, smul_smul]
        norm_num

/-- The image of the strut, the strand with one chord, is not zero. -/
theorem strandSymmetrization_strut_ne_zero :
    strandSymmetrization ℚ (fun _ : Unit => SiteKind.asterisk) () rfl
      (of ℚ _ SmallDiagram.strut) ≠ 0 := by
  rw [strandSymmetrization_strut]
  exact of_ne_zero_of_card_eq_zero ℚ _ SmallDiagram.strut rfl

/-- Two struts have four legs, hence twenty-four orders along the interval: eight give two
chords side by side, eight give two nested chords and eight give two crossing chords, so the
value is one third of the sum of the three chord diagrams. -/
theorem strandSymmetrization_parallelChords :
    strandSymmetrization ℚ (fun _ : Unit => SiteKind.asterisk) () rfl
      (of ℚ _ SmallDiagram.parallelChords) =
      (1 / 3 : ℚ) • (of ℚ _ SmallDiagram.parallelChords + of ℚ _ SmallDiagram.nestedChords +
        of ℚ _ SmallDiagram.crossedChords) := by
  rw [strandSymmetrization_of, ← orderingSum_factorial_inv,
    orderingSum_parallelChords_of_interval (Function.update_self () _ _), smul_add, smul_add,
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    smul_smul, smul_smul, smul_add, smul_add]
  norm_num [Nat.factorial]

/-- Two struts have four legs, so twenty-four orders are averaged; the total coefficient of the
chord diagrams in the value is `1`. -/
theorem vertexFree_strandSymmetrization_parallelChords :
    vertexFree ℚ _ 4 (strandSymmetrization ℚ (fun _ : Unit => SiteKind.asterisk) () rfl
      (of ℚ _ SmallDiagram.parallelChords)) = 1 :=
  vertexFree_strandSymmetrization_of rfl SmallDiagram.parallelChords rfl

/-- The value on two struts is not the diagram of the two struts with the legs on the interval
in their own order: the map is not the placement of the legs in a chosen order. -/
theorem strandSymmetrization_parallelChords_ne :
    strandSymmetrization ℚ (fun _ : Unit => SiteKind.asterisk) () rfl
      (of ℚ _ SmallDiagram.parallelChords) ≠ of ℚ _ SmallDiagram.parallelChords := by
  intro h
  have e : ∀ D : TangleDiagram Unit,
      closeIntervalAt ℚ () (Function.update (fun _ : Unit => SiteKind.asterisk) ()
        SiteKind.interval) (fun _ => SiteKind.circle) (Function.update_self () _ _) rfl
        (fun t ht => absurd (Subsingleton.elim t ()) ht) (of ℚ _ D) = of ℚ _ D :=
    fun D => lift_of _ _ _ _ _ _ D
  have h2 := congrArg (closeIntervalAt ℚ () (Function.update (fun _ : Unit => SiteKind.asterisk)
    () SiteKind.interval) (fun _ => SiteKind.circle) (Function.update_self () _ _) rfl
    (fun t ht => absurd (Subsingleton.elim t ()) ht)) h
  rw [strandSymmetrization_parallelChords, map_smul, map_add, map_add, e, e, e,
    of_iso iso_parallelChords_nestedChords] at h2
  refine of_parallelChords_sub_of_crossedChords_ne_zero ℚ ?_
  linear_combination (norm := module) (-3 : ℚ) • h2

end examples

end StrandSymmetrizationSanity

end Jacobi

end
