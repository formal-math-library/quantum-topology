/-
Tests for the saddle map between the two smoothings of a crossing.
-/
import Canon.Khovanov.Saddle
import Canon.Lemmas.Khovanov.SaddleMap
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for `KhovanovB.saddleMap`

The saddle map goes from the chains of the `0`-smoothing of a crossing to the chains of its
`1`-smoothing.  The tests give its values where it merges two circles (the diagram of the unknot
with one positive crossing: the multiplication of `A`), where it splits a circle (the diagram
with one negative crossing: the comultiplication) and on the Hopf link diagram smoothed at its
second crossing, where both occur; and they prove that inside the chains of the diagram it is the
map of the edges of the cube, that it has degree `-1`, the Euler characteristic of a saddle, and
that it commutes with the differentials of the two smoothed diagrams.  The last test is for
diagrams with directions that agree at the ends of the disc: the shifts of the two Khovanov
complexes are then the same.
-/

namespace KhovanovB

namespace SaddleSanity

open Diagram Diagram.Example

/-! ### Values -/

set_option maxRecDepth 100000 in
/-- Value: a merge.  The `0`-smoothing of the diagram `kink` is two circles and its
`1`-smoothing is one circle, so the saddle at its crossing merges two circles.  The chain
`(3 + 5 x) ⊗ (2 + 7 x)` goes to the product `6 + 31 x` in `A`. -/
theorem saddleMap_kink :
    ∀ x : EnhancedState (kink.resolve (0 : Fin 1) true),
      saddleMap ℤ kink (0 : Fin 1)
          (fun S =>
            (if S.label ((kink.resolve (0 : Fin 1) false).loopCircle S.state ⟨0, by decide⟩) = true
              then 5 else 3) *
            (if S.label ((kink.resolve (0 : Fin 1) false).loopCircle S.state ⟨1, by decide⟩) = true
              then 7 else 2)) x =
        if x.label ((kink.resolve (0 : Fin 1) true).loopCircle x.state ⟨0, by decide⟩) = true
          then 31 else 6 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value: `x² = 0`.  The merge of two circles labelled `x` is zero. -/
theorem saddleMap_kink_x_x :
    ∀ x : EnhancedState (kink.resolve (0 : Fin 1) true),
      saddleMap ℤ kink (0 : Fin 1)
          (fun S =>
            if S.label ((kink.resolve (0 : Fin 1) false).loopCircle S.state ⟨0, by decide⟩) = true ∧
                S.label ((kink.resolve (0 : Fin 1) false).loopCircle S.state ⟨1, by decide⟩) = true
              then 1 else 0) x = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value: a split.  The `0`-smoothing of the diagram `kinkNeg` is one circle and its
`1`-smoothing is two circles, so the saddle at its crossing splits a circle.  The chain `3 + 5 x`
goes to `3 (1 ⊗ x + x ⊗ 1) + 5 (x ⊗ x)`. -/
theorem saddleMap_kinkNeg :
    ∀ x : EnhancedState (kinkNeg.resolve (0 : Fin 1) true),
      saddleMap ℤ kinkNeg (0 : Fin 1)
          (fun S =>
            if S.label ((kinkNeg.resolve (0 : Fin 1) false).loopCircle S.state ⟨0, by decide⟩) =
                true then 5 else 3) x =
        if x.label ((kinkNeg.resolve (0 : Fin 1) true).loopCircle x.state ⟨0, by decide⟩) = true
        then
          (if x.label ((kinkNeg.resolve (0 : Fin 1) true).loopCircle x.state ⟨1, by decide⟩) =
              true then 5 else 3)
        else
          (if x.label ((kinkNeg.resolve (0 : Fin 1) true).loopCircle x.state ⟨1, by decide⟩) =
              true then 3 else 0) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value: no signs.  The Hopf link diagram smoothed at its second crossing has one crossing
left.  Over its `1`-smoothing the `0`-smoothing of the second crossing is one circle and the
`1`-smoothing is two circles, through the darts `0` and `2` of the crossing that is left.  The
chain `3 + 5 x` over the `1`-smoothing goes to `3 (1 ⊗ x + x ⊗ 1) + 5 (x ⊗ x)` over the
`1`-smoothing, with the sign `+`, although the edge of the cube of the Hopf link diagram that
changes the second crossing there has the sign `-`. -/
theorem saddleMap_hopf :
    ∀ x : EnhancedState (hopf.resolve (1 : Fin 2) true),
      saddleMap ℤ hopf (1 : Fin 2)
          (fun S =>
            if S.state (0 : Fin 1) = true then
              (if S.label ((hopf.resolve (1 : Fin 2) false).dartCircle S.state
                  ((0 : Fin 1), (0 : ZMod 4))) = true then 5 else 3)
            else 0) x =
        if x.state (0 : Fin 1) = true then
          (if x.label ((hopf.resolve (1 : Fin 2) true).dartCircle x.state
              ((0 : Fin 1), (0 : ZMod 4))) = true
          then
            (if x.label ((hopf.resolve (1 : Fin 2) true).dartCircle x.state
                ((0 : Fin 1), (2 : ZMod 4))) = true then 5 else 3)
          else
            (if x.label ((hopf.resolve (1 : Fin 2) true).dartCircle x.state
                ((0 : Fin 1), (2 : ZMod 4))) = true then 3 else 0))
        else 0 := by
  decide +kernel

/-! ### What fails -/

/-- What fails.  The saddle map is not injective where it merges: the chain of two circles
labelled `x` is not zero and goes to zero. -/
theorem not_injective_saddleMap_kink : ¬ Function.Injective (saddleMap ℤ kink (0 : Fin 1)) := by
  intro h
  have h0 := h ((funext saddleMap_kink_x_x).trans (map_zero (saddleMap ℤ kink (0 : Fin 1))).symm)
  have h1 := congrFun h0 ⟨fun _ => true, fun _ => true⟩
  rw [if_pos ⟨rfl, rfl⟩] at h1
  exact one_ne_zero h1

/-! ### The saddle in the cube of smoothings -/

/-- Inside the chains of `D` the saddle map is the map of the edges of the cube of smoothings
that change the crossing, without signs. -/
theorem resolveIncl_saddleMap {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (y : EnhancedState (D.resolve c false) → R) :
    resolveIncl R D c true (saddleMap R D c y) = edgeMap R D c (resolveIncl R D c false y) :=
  KhovanovB.resolveIncl_saddleMap R y

/-- The saddle map has degree `-1`, the Euler characteristic of a saddle: it keeps the height and
lowers the degree by one. -/
theorem saddleMap_mem_bracketPiece {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    {y : EnhancedState (D.resolve c false) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D.resolve c false) i j) :
    saddleMap R D c y ∈ bracketPiece R (D.resolve c true) i (j - 1) :=
  KhovanovB.saddleMap_mem_bracketPiece R hy

/-- The saddle map is a map of complexes: at every crossing of a diagram it commutes with the
Khovanov differentials of the two smoothed diagrams. -/
theorem differential_comp_saddleMap {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) :
    differential R (D.resolve c true) ∘ₗ saddleMap R D c =
      saddleMap R D c ∘ₗ differential R (D.resolve c false) :=
  LinearMap.ext fun y => differential_saddleMap R y

/-! ### The diagrams with directions -/

/-- The source's setting back.  The page speaks of diagrams with directions, which agree at the
four ends of the disc, and of their Khovanov complexes, which carry the shifts by the numbers of
positive and negative crossings.  For orientations of the two smoothings that agree on the darts,
the two diagrams have as many positive and as many negative crossings, so the shifts are the same
and the saddle map is a map between the shifted complexes, of degree `-1`: it carries the chains
of the first diagram in the height and degree of `H^{i,j}` to chains of the second in the height
and degree of `H^{i,j-1}`. -/
theorem saddleMap_mem_bracketPiece_shifted {R : Type*} [CommRing R] (D : PD) (c : D.Crossing)
    (o₀ : (D.resolve c false).Orientation) (o₁ : (D.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) {y : EnhancedState (D.resolve c false) → R} {i j : ℤ}
    (hy : y ∈ bracketPiece R (D.resolve c false)
      (i + (Finset.univ.filter fun k : (D.resolve c false).Crossing =>
        (D.resolve c false).sign o₀ k = -1).card)
      (j - (Finset.univ.filter fun k : (D.resolve c false).Crossing =>
          (D.resolve c false).sign o₀ k = 1).card +
        2 * (Finset.univ.filter fun k : (D.resolve c false).Crossing =>
          (D.resolve c false).sign o₀ k = -1).card)) :
    saddleMap R D c y ∈ bracketPiece R (D.resolve c true)
      (i + (Finset.univ.filter fun k : (D.resolve c true).Crossing =>
        (D.resolve c true).sign o₁ k = -1).card)
      (j - 1 - (Finset.univ.filter fun k : (D.resolve c true).Crossing =>
          (D.resolve c true).sign o₁ k = 1).card +
        2 * (Finset.univ.filter fun k : (D.resolve c true).Crossing =>
          (D.resolve c true).sign o₁ k = -1).card) := by
  rw [card_sign_resolve_eq o₀ o₁ ho 1, card_sign_resolve_eq o₀ o₁ ho (-1)]
  have h := KhovanovB.saddleMap_mem_bracketPiece R hy
  have e : j - 1 - ((Finset.univ.filter fun k : (D.resolve c false).Crossing =>
          (D.resolve c false).sign o₀ k = 1).card : ℤ) +
        2 * ((Finset.univ.filter fun k : (D.resolve c false).Crossing =>
          (D.resolve c false).sign o₀ k = -1).card : ℤ) =
      j - ((Finset.univ.filter fun k : (D.resolve c false).Crossing =>
          (D.resolve c false).sign o₀ k = 1).card : ℤ) +
        2 * ((Finset.univ.filter fun k : (D.resolve c false).Crossing =>
          (D.resolve c false).sign o₀ k = -1).card : ℤ) - 1 := by ring
  rw [e]
  exact h

end SaddleSanity

end KhovanovB
