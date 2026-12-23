import Canon.Anyon.MeasurementOnly.Layout.Row
import Canon.Anyon.MeasurementOnly.Points
import Mathlib.Analysis.Convex.Independent

/-!
# Computational anyons and ancillary pairs on a line

A layout lists, from left to right, computational anyons and ancillary pairs created from the
vacuum; preparing it puts every pair in total charge `1` next to the computational state.

## Main definitions

* `Anyon.prepare`: the preparation of a layout.
* `Anyon.segmentBraid`, `Anyon.segmentProj`, `Anyon.segmentEffect`: measurements of the pairs of
  anyons in convex position.
* `Anyon.ConvexArrangement`: four points of the plane in convex position.
* `Anyon.createPair`, `Anyon.exchange`: the creation of the ancillary pair and the half twist of
  the computational anyons.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

section Layout

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The preparation of a layout: every ancillary pair is created from the vacuum in the normalised
state `coev / √d` of total charge `1`, beside the computational anyons. The states prepared are
exactly those with every pair in the vacuum (`Anyon.existsUnique_prepare_iff`). Preparing is an
isometry (`Anyon.prepare_comp_dagger`).

Convention: the source's `d` is positive; for `d ≤ 0`, which does not occur in a C*-fusion category, the scalar and with it the value is the default `0`.

See more: bfn-measurement-only-topological p.7
See more: bfn-measurement-only-topological p.3 -/
noncomputable def prepare : (l : List (Slot C)) →
    (chargeTensor (computationalCharges l) ⟶ chargeTensor (allCharges l))
  | [] => 𝟙 (𝟙_ C)
  | .anyon (x := x) _ :: l => x ◁ prepare l
  | .pair (x := x) hx p :: l =>
    prepare l ≫ (λ_ _).inv ≫
      ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev) ▷ chargeTensor (allCharges l) ≫
        (α_ x p.dual (chargeTensor (allCharges l))).hom
  | .pairDualFirst (x := x) hx p :: l =>
    prepare l ≫ (λ_ _).inv ≫
      ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev') ▷ chargeTensor (allCharges l) ≫
        (α_ p.dual x (chargeTensor (allCharges l))).hom

end Layout

section Four

/-- Twice the signed area of the triangle `p q r` of the plane: positive when its corners run
counterclockwise. -/
def turn (p q r : ℂ) : ℝ :=
  (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)

/-- Four points `p₁, p₂, p₃, p₄` (labelled `0, 1, 2, 3`) of the plane in convex position: none
lies in the convex hull of the other three. Four labelled points carry exactly one such structure if
they are in convex position, and none otherwise: `Anyon.existsUnique_convexArrangement_iff`. Nothing
else is asked of them. With them come their places `0, 1, 2, 3` in a row, which the points
determine: they number the corners counterclockwise round the quadrilateral, and the count starts so
that `p₃`, the point of charge `ā`, has the place `1`, as in the source's row `a, ā, a, a`. Every
four points in convex position have such places (`FurtherTheory.exists_counterclockwise_order`);
when these run from left to right, the segment between two of the points passes above the points in
between (`FurtherTheory.exists_above_segment`).

Convention: generalises the source's row `p₁, p₃, p₄, p₂` of charges `a, ā, a, a` to any four labelled points in convex position. `place` numbers them counterclockwise; `place 2 = 1` only fixes where the count starts (`ā` comes second, as in the source), once for each four points, and excludes none. In full: a generalisation to any four labelled points in convex position, in any order; the source's row `a, ā, a, a` of `p₁, p₃, p₄, p₂`, read left to right on a shallow convex arc with segment `2 4` passing behind `3`, has its own order as places; what is built uses only places.

Counting the places from another corner would change no measurement of two of the anyons
(`Anyon.exists_rotate_segmentProj`).

See more: bfn-measurement-only-topological p.7
See more: bfn-measurement-only-topological p.1
See more: bfn-measurement-only-topological p.6
See more: standard textbooks -/
structure ConvexArrangement where
  /-- The place of each point in the row. -/
  place : Equiv.Perm (Fin 4)
  /-- The count of the places starts one before `p₃`. -/
  place_two : place 2 = 1
  /-- The points of the plane. -/
  point : Fin 4 → ℂ
  /-- None of the points lies in the convex hull of the others. -/
  convexIndependent : ConvexIndependent ℝ point
  /-- In the order of their places the points run counterclockwise. -/
  counterclockwise : ∀ i j k, place i < place j → place j < place k →
    0 < turn (point i) (point j) (point k)

/-- The braid that carries the small curve around the places `i`, `i + 1` onto the boundary of a
thin neighbourhood of the segment from the place `i` to the place `j` of `N` points on a convex
arc, for `i < j < N`: the segment passes above the points in between, as the source's measurement
of the anyons `2`, `4` passes behind the anyon `3`. It is the inverse `σ_{j-1}⁻¹ ⋯ σ_{i+1}⁻¹` of
the braid that brings the point at `j` to `i + 1` above them. In Artin's action on the loops `xₖ`
round the points it fixes `xᵢ` and takes `xᵢ₊₁` to `xⱼ`
(`FurtherTheory.artinRepresentation_segmentBraid`), so the small curve `xᵢ xᵢ₊₁` goes to `xᵢ xⱼ`. In
its geometric braid the moved point stays above all others
(`FurtherTheory.exists_word_segmentBraid`).

Convention: `σ k` exchanges counterclockwise points `k`, `k + 1` of an arc read left to right; the segment passes above (behind, in the source) those between, so `σ_{j-1}⁻¹ ⋯ σ_{i+1}⁻¹` carries `i + 1` above them to `j`; outside the domain `i < j < N`, where the places span no segment, it is `1`.

See more: bfn-measurement-only-topological p.7
See more: bfn-measurement-only-topological p.6
See more: standard textbooks -/
def segmentBraid (N i j : ℕ) : Braid.BraidGroup N :=
  if h : i < j ∧ j < N then
    ((List.ofFn fun k : Fin (j - (i + 1)) =>
      Braid.BraidGroup.σ ⟨i + 1 + k.val, by omega⟩).prod)⁻¹
  else 1

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {a : C} [Simple a]

/-- The projection onto total charge `c` of the two anyons at the places `i` and `j` of anyons of
charges `x` on a convex arc: that of the measurement along the boundary of a thin neighbourhood of
the straight segment between them. For total charge `1` and the places of an ancillary pair this is
the projection onto the state of the pair: `Anyon.segmentProj_eq`. For two anyons of multiplicity at
most one it is the source's diagram (`Checks.SegmentProjection.segmentProj_zero_one_comp`). For
neighbouring places it is the projection of the pair tensored with the identities of the others
(`Checks.SegmentProjection.segmentProj_eq_adjacentProj`).

Convention: the segment passes above the anyons between, by `Anyon.segmentBraid`; for two neighbours this is the source's projector `Π_c^(12)` at those places; for `i = j`, outside the domain, the value is the default `0`.

See more: bfn-measurement-only-topological p.2
See more: bfn-measurement-only-topological p.7
See more: standard textbooks -/
noncomputable def segmentProj {N : ℕ} (c : SimpleClass C) (x : Fin N → C) (i j : Fin N) :
    chargeObj x ⟶ chargeObj x :=
  if h : i = j then 0 else
    curveProj c
      (segmentBraid N (min i.val j.val) (max i.val j.val),
        ⟨min i.val j.val, by have := Fin.val_ne_of_ne h; omega⟩)
      x

/-- The effect of the outcome `c` of the measurement of the anyons at the places `i`, `j` on the
states of a system that also holds the anyons `y` on one side and `z` on the other: the
projection of the two anyons, with the identities of all others. The effects of the outcomes form a
projective measurement (`Anyon.segmentEffect_isProjective`).

Convention: this is the projector `Π_c` applied to the state, unnormalised: the probability and the renormalised state of the measurement are `outcomeProbability` and `postMeasurement` of it.

See more: bfn-measurement-only-topological p.2
See more: standard textbooks -/
noncomputable def segmentEffect {N : ℕ} (c : SimpleClass C) (x : Fin N → C) (i j : Fin N)
    {t y z : C} (φ : t ⟶ y ⊗ (chargeObj x ⊗ z)) : t ⟶ y ⊗ (chargeObj x ⊗ z) :=
  φ ≫ y ◁ (segmentProj c x i j ▷ z)

omit [BraidedCategory C] in
/-- The braid of the segment between the second and the fourth place keeps the row's charges. -/
theorem rowCharges_segmentBraid (p : UnitaryDual a) (i : Fin 4) :
    rowCharges p (Braid.BraidGroup.toPerm 4 (segmentBraid 4 1 3) i) = rowCharges p i := by
  have h : segmentBraid 4 1 3 = (Braid.BraidGroup.σ (2 : Fin 3))⁻¹ := by simp [segmentBraid]
  rw [h, map_inv, Braid.BraidGroup.toPerm, Braid.BraidGroup.lift_σ]
  fin_cases i <;> rfl

/-- The ancillary pair created in the row of the charges `a, ā, a, a`, beside two computational
anyons: its charge `ā` has the place `1` and its charge `a` the place `j`. -/
noncomputable def pairInRow (p : UnitaryDual a) : Fin 4 →
    (chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (rowCharges p))
  | 0 => prepare [.pair ‹Simple a› p, .anyon ‹Simple a›, .anyon ‹Simple a›]
  | 1 | 2 => prepare [.anyon ‹Simple a›, .pairDualFirst ‹Simple a› p, .anyon ‹Simple a›]
  | 3 => prepare [.anyon ‹Simple a›, .pairDualFirst ‹Simple a› p, .anyon ‹Simple a›] ≫
      braidMor (segmentBraid 4 1 3) (rowCharges p) (rowCharges p) (rowCharges_segmentBraid p)

/-- The combined state of an ancillary pair created from the vacuum and of the anyons that were
there before. These are exactly the states in which a measurement of the two places is sure to find
total charge `0` (`Anyon.existsUnique_createPair_iff`). In a row of four anyons of charges
`a, ā, a, a` the pair, in its normalised state of total charge `0`, has the place `1` and the place
`j`, and `ψ` is the state of the two computational anyons, at the other places in the same order,
and of the further anyons `y` and `z` on both sides of the row. For `j = 2` the pair is created
between the computational anyons, as in the source. For `j = 0` it is created beside them, and for
`j = 3` its `a` passes behind the anyon in between. Between the computational anyons it is the cup
of the charge divided by `√d_a` (`Anyon.createPair_two_eq_smul_coev`). The pair is normalised
(`Anyon.pairInRow_isometry`), and the measurement of its two places finds total charge `0` and
leaves the state as it is (`Anyon.pairInRow_comp_segmentProj`).

Convention: `j = 2` is the source's `|ā, a; 0⟩₂₃` in its row `1 2 3 4`, with `ψ` the state of `1` and `4`; the other `j` generalise to every pair of places that contains `ā`, as four points in convex position need; `j = 1`, outside the domain, counts as `2`.

See more: bfn-measurement-only-topological p.6
See more: bfn-measurement-only-topological p.3
See more: bfn-measurement-only-topological p.7
See more: standard textbooks -/
noncomputable def createPair (p : UnitaryDual a) (j : Fin 4) {t y z : C}
    (ψ : t ⟶ y ⊗ (chargeObj (fun _ : Fin 2 => a) ⊗ z)) :
    t ⟶ y ⊗ (chargeObj (rowCharges p) ⊗ z) :=
  ψ ≫ y ◁ (pairInRow p j ▷ z)

/-- The half twist `R` of the two computational anyons of charge `a` when `ε = true`, and `R⁻¹`
when `ε = false`. It is the braiding of `a` with itself and its inverse
(`Anyon.exchange_eq_conj_braiding`).

Convention: `R` is the counterclockwise exchange, given by the braiding of the category.

See more: bfn-measurement-only-topological p.5 -/
noncomputable def exchange (a : C) (ε : Bool) :
    chargeObj (fun _ : Fin 2 => a) ⟶ chargeObj (fun _ : Fin 2 => a) :=
  braidMor (if ε then Braid.BraidGroup.σ 0 else (Braid.BraidGroup.σ 0)⁻¹) _ _ (fun _ => rfl)

end Four

end Anyon
