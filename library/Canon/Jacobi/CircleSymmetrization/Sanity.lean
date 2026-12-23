import Canon.Jacobi.CircleSymmetrization
import Canon.Jacobi.Wheeling.Sanity
import Canon.Lemmas.Jacobi.Wheeling.Bijective

/-!
# Tests for the symmetrization map onto a circle component

* The value on a diagram is the sum of the diagrams with the legs of the colour `y` in all
  orders on the circle, divided by the number of orders; orders that differ by a rotation give
  the same diagram, so this is the average over the cyclic orders. The total coefficient of the
  diagrams without trivalent vertices is `1`.
* A diagram with at most two legs of the colour `y` goes to itself: two points on a circle have
  one cyclic order.
* The map keeps the degree, it is the diagram itself up to diagrams with fewer legs on the
  circle, it is onto, and it is a bijection when every other site is a colour with link
  relations.
* With one colour: the strut goes to the circle with one chord, which is not zero; two struts go
  to two thirds of the two chords side by side plus one third of the two crossing chords, which
  is not the diagram with the legs in their own order; the wheel with two spokes goes to twice
  the difference of the two chord diagrams.
* With two colours that carry link relations: the edge between the colours goes to itself, and
  a strut of the colour `y` together with an edge between the colours goes to a chord together
  with the foot of the edge, all six orders of the three legs giving this diagram.
-/

noncomputable section

namespace Jacobi

namespace CircleSymmetrizationSanity

open TangleSpace TangleDiagram SymmetrizationAtSanity

section general

/-- On a circle `y`, two orders of the legs that differ by a rotation give the same class: only
the cyclic order of the legs matters, and each cyclic order of `n` legs is counted `n` times
among the `n!` orders. -/
theorem of_setLegs_eq_of_isRotated {k : Type*} [CommRing k] {S : Type} [DecidableEq S] {y : S}
    {κ' : S → SiteKind} (hy' : κ' y = SiteKind.circle) (D : TangleDiagram S) {l : List D.L}
    (hl : l.Perm (D.legs y)) (hr : l.IsRotated (D.legs y)) :
    of k κ' (D.setLegs y l) = of k κ' D :=
  of_iso (Iso.setLegs_of_isRotated D hy' hl hr)

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {y : S}
  {κ κ' : S → SiteKind} (hy : κ y = SiteKind.circledAsterisk) (hy' : κ' y = SiteKind.circle)
  (hκ : ∀ t, t ≠ y → κ' t = κ t)

/-- The value on a diagram with `n` legs of the colour `y`: the sum of the diagrams with these
legs on the circle in all `n!` orders, divided by `n!`. -/
theorem circleSymmetrization_of (D : TangleDiagram S) :
    circleSymmetrization k y κ κ' hy hy' hκ (of k κ D) =
      ((D.numLegs y).factorial : k)⁻¹ •
        ((D.legs y).permutations.map fun l => of k κ' (D.setLegs y l)).sum :=
  symmetrizationAt_of _ hκ D

/-- The total coefficient of the diagrams without trivalent vertices in the value on such a
diagram is `1`: an average is taken, not a sum. -/
theorem vertexFree_circleSymmetrization_of (D : TangleDiagram S) (hD : Fintype.card D.V = 0) :
    vertexFree k κ' (Fintype.card D.L)
      (circleSymmetrization k y κ κ' hy hy' hκ (of k κ D)) = 1 :=
  vertexFree_symmetrizationAt_of _ hκ D hD

/-- A diagram with at most two legs of the colour `y` is sent to itself: two points on a circle
have only one cyclic order. -/
theorem circleSymmetrization_of_numLegs_le_two (D : TangleDiagram S) (hn : D.numLegs y ≤ 2) :
    circleSymmetrization k y κ κ' hy hy' hκ (of k κ D) = of k κ' D :=
  symmetrizationAt_of_numLegs_le_two _ hκ hy' D hn

/-- The map keeps the degree: the part of degree `n` goes into the part of degree `n`. -/
theorem circleSymmetrization_mem_degreePart (n : ℕ) (x : TangleSpace k κ)
    (hx : x ∈ degreePart k κ n) :
    circleSymmetrization k y κ κ' hy hy' hκ x ∈ degreePart k κ' n :=
  symmetrizationAt_mem_degreePart_of_mem _ hκ n x hx

/-- Up to diagrams with fewer legs on the circle, the value on a diagram is the diagram itself,
with its legs of the colour `y` placed on the circle in their own order. -/
theorem circleSymmetrization_of_sub_of_mem (D : TangleDiagram S) :
    circleSymmetrization k y κ κ' hy hy' hκ (of k κ D) - of k κ' D ∈
      Submodule.span k
        {x | ∃ E : TangleDiagram S, E.numLegs y < D.numLegs y ∧ x = of k κ' E} :=
  symmetrizationAt_of_sub_of_mem _ hκ D

/-- The map is onto. -/
theorem circleSymmetrization_surjective :
    Function.Surjective (circleSymmetrization k y κ κ' hy hy' hκ) :=
  Jacobi.symmetrizationAt_surjective _ hκ

/-- When every other site is a colour with link relations, the map is a bijection, hence an
isomorphism of vector spaces. -/
theorem circleSymmetrization_bijective (hall : ∀ t, t ≠ y → κ t = SiteKind.circledAsterisk) :
    Function.Bijective (circleSymmetrization k y κ κ' hy hy' hκ) :=
  symmetrizationAt_bijective_of_circle ⟨Or.inr hy, hy'⟩ hκ hall

end general

section examples

/-- One colour with link relations: the strut goes to the circle with one chord. -/
theorem circleSymmetrization_strut :
    circleSymmetrization ℚ () (fun _ => SiteKind.circledAsterisk) (fun _ => SiteKind.circle)
      rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht) (of ℚ _ SmallDiagram.strut) =
        of ℚ _ SmallDiagram.strut :=
  circleSymmetrization_of_numLegs_le_two _ rfl _ SmallDiagram.strut (by decide)

/-- The image of the strut, the circle with one chord, is not zero. -/
theorem circleSymmetrization_strut_ne_zero :
    circleSymmetrization ℚ () (fun _ => SiteKind.circledAsterisk) (fun _ => SiteKind.circle)
      rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht) (of ℚ _ SmallDiagram.strut) ≠
        0 := by
  rw [circleSymmetrization_strut]
  exact of_ne_zero_of_card_eq_zero ℚ _ SmallDiagram.strut rfl

/-- Two struts have four legs, hence six cyclic orders: four of them give two chords side by
side and two give two crossing chords, so the value is two thirds of the first chord diagram
plus one third of the second. -/
theorem circleSymmetrization_twoStruts :
    circleSymmetrization ℚ () (fun _ => SiteKind.circledAsterisk) (fun _ => SiteKind.circle)
      rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht) (of ℚ _ twoStruts) =
      (2 / 3 : ℚ) • of ℚ _ twoStruts + (1 / 3 : ℚ) • of ℚ _ crossedStruts := by
  rw [circleSymmetrization_of, ← orderingSum_factorial_inv, twoStruts_eq, crossedStruts_eq,
    orderingSum_parallelChords, smul_add, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul]
  norm_num [Nat.factorial]

/-- The value on two struts is not the diagram of the two struts with the legs on the circle in
their own order: the map is not the placement of the legs in a chosen order. -/
theorem circleSymmetrization_twoStruts_ne :
    circleSymmetrization ℚ () (fun _ => SiteKind.circledAsterisk) (fun _ => SiteKind.circle)
      rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht) (of ℚ _ twoStruts) ≠
      of ℚ _ twoStruts := by
  rw [circleSymmetrization_twoStruts]
  intro h
  refine of_twoStruts_sub_of_crossedStruts_ne_zero ?_
  linear_combination (norm := module) (-3 : ℚ) • h

/-- The wheel with two spokes goes to twice the difference of the two chord diagrams with two
chords. -/
theorem circleSymmetrization_wheelDiagram_two :
    circleSymmetrization ℚ () (fun _ => SiteKind.circledAsterisk) (fun _ => SiteKind.circle)
      rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht) (of ℚ _ (wheelDiagram 2)) =
      (2 : ℚ) • (of ℚ _ twoStruts - of ℚ _ crossedStruts) := by
  rw [circleSymmetrization_of_numLegs_le_two _ rfl _ (wheelDiagram 2) (by decide), twoStruts_eq,
    crossedStruts_eq, of_wheelDiagram_two, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat]

/-- With one colour the map is an isomorphism from the open diagrams onto the diagrams on a
circle. -/
theorem circleSymmetrization_unit_bijective :
    Function.Bijective (circleSymmetrization ℚ () (fun _ => SiteKind.circledAsterisk)
      (fun _ => SiteKind.circle) rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht)) :=
  circleSymmetrization_bijective _ _ _ fun t ht => absurd (Subsingleton.elim t ()) ht

/-- Two colours with link relations, the first of which is placed on a circle: the edge between
the two colours is sent to itself. -/
theorem circleSymmetrization_mixedStrut :
    circleSymmetrization ℚ (0 : Fin 2) WheelingSanity.link2 WheelingSanity.circleLink rfl rfl
      (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
      (of ℚ _ mixedStrut) = of ℚ _ mixedStrut :=
  circleSymmetrization_of_numLegs_le_two _ rfl _ mixedStrut (by decide)

/-- Two colours with link relations: a strut of the first colour together with an edge between
the two colours has three legs of the first colour; all their orders on the circle give the same
diagram, a chord and the foot of the edge, and this is the value. -/
theorem circleSymmetrization_strutMixed :
    circleSymmetrization ℚ (0 : Fin 2) WheelingSanity.link2 WheelingSanity.circleLink rfl rfl
      (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
      (of ℚ WheelingSanity.link2 GlueSanity.strutMixed) =
      of ℚ WheelingSanity.circleLink GlueSanity.strutMixed :=
  WheelingSanity.symmetrizationAt_strutMixed

/-- Two colours with link relations: the map that places the first colour on a circle is a
bijection. -/
theorem circleSymmetrization_link_bijective :
    Function.Bijective (circleSymmetrization ℚ (0 : Fin 2) WheelingSanity.link2
      WheelingSanity.circleLink rfl rfl
      (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)) :=
  circleSymmetrization_bijective _ _ _
    (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)

end examples

end CircleSymmetrizationSanity

end Jacobi

end
