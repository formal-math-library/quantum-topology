import Canon.Jacobi.LinkDiffOp
import Canon.Jacobi.Wheeling.Sanity
import Canon.Lemmas.Jacobi.OpenInLink

/-!
# Tests for the diagrammatic differential operators for links with two components

* On the classes of two diagrams the operator `(∂_C)_x` is the sum over the ways of gluing all
  the legs of `C` to distinct legs of the colour `x`, the ways that leave a component without
  legs left out.
* The operator of the empty diagram is the identity, the operator of a disjoint union is the
  composite of the operators, and the operators of any two elements commute.
* On the diagrams with all legs of the colour `x` it is the operator `∂_C` of the space `B` of
  open diagrams: the operator of the strut sends two struts to eight struts, which is not zero,
  and a single strut to zero, the gluing closing a circle.
* Legs of the colour `y` are not used: the operator of the strut kills two struts of the colour
  `y`.
* The link relations enter: the wheel with two spokes can be glued in four ways into a strut of
  the colour `x` together with an edge between the two colours, each way gives the wheel with
  one leg of each colour, and this wheel is zero by a link relation.
-/

namespace Jacobi

namespace LinkDiffOpSanity

open TangleSpace GlueSanity WheelingSanity

/-- On the classes of an open diagram `C` and of a diagram `D` with legs of two colours, the
operator `(∂_C)_x` is the sum, over the ways of gluing all the legs of `C` to distinct legs of
`D` of the colour `x = 0`, of the classes of the diagrams obtained, those with a connected
component without legs left out. -/
theorem linkDiffOp_of_of (k : Type*) [CommRing k] [Invertible (2 : k)] (C : TangleDiagram Unit)
    (D : TangleDiagram (Fin 2)) :
    linkDiffOp k (of k _ C) (of k link2 D)
      = ∑ φ : C.L ↪ D.L,
        if h : (∀ l, φ l ∈ D.legs 0) ∧ C.GlueAdmissible D φ then
          of k link2 (C.glueInto D φ h.2)
        else 0 := by
  rw [linkDiffOp, diffOp_of_of]
  unfold TangleDiagram.diffOp
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h : (∀ l, φ l ∈ D.legs 0) ∧ C.GlueAdmissible D φ
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

/-- The operator of the empty diagram, the unit of the algebra of open diagrams, is the
identity. -/
theorem linkDiffOp_one (k : Type*) [CommRing k] [Invertible (2 : k)]
    (x : TangleSpace k link2) : linkDiffOp k 1 x = x :=
  WheelingSanity.diffOp_one k (0 : Fin 2) (Or.inr rfl) x

/-- The operator of a disjoint union is the composite of the operators:
`(∂_{C₁ ⊔ C₂})_x = (∂_{C₁})_x ∘ (∂_{C₂})_x`. -/
theorem linkDiffOp_mul (k : Type*) [CommRing k] [Invertible (2 : k)] (c₁ c₂ : OpenSpace k)
    (x : TangleSpace k link2) :
    linkDiffOp k (c₁ * c₂) x = linkDiffOp k c₁ (linkDiffOp k c₂ x) :=
  WheelingSanity.diffOp_mul k (0 : Fin 2) (Or.inr rfl) c₁ c₂ x

/-- The operators of any two elements of the algebra of open diagrams commute. -/
theorem linkDiffOp_comm (k : Type*) [CommRing k] [Invertible (2 : k)] (c₁ c₂ : OpenSpace k)
    (x : TangleSpace k link2) :
    linkDiffOp k c₁ (linkDiffOp k c₂ x) = linkDiffOp k c₂ (linkDiffOp k c₁ x) :=
  WheelingSanity.diffOp_comm k (0 : Fin 2) (Or.inr rfl) c₁ c₂ x

/-- On the open diagrams with all legs of the colour `x` the operator `(∂_C)_x` is the operator
`∂_C` of the space `B` of open diagrams. -/
theorem linkDiffOp_linkOfOpen (k : Type*) [CommRing k] [Invertible (2 : k)]
    (c b : OpenSpace k) :
    linkDiffOp k c (linkOfOpen k 0 b) = linkOfOpen k 0 (diffOp k () (Or.inl rfl) c b) :=
  diffOp_linkOfOpen k 0 (Or.inr rfl) c b

/-- The operator of the strut on two struts with all four legs of the colour `x`: of the twelve
ways of gluing the two legs of the strut to two of the four legs, the eight that use both struts
count, and each gives a strut of the colour `x`. -/
theorem linkDiffOp_strut_twoStruts :
    linkDiffOp ℚ (of ℚ _ SmallDiagram.strut)
        (of ℚ link2 (SmallDiagram.parallelChords.embedSites (isPartialInv_colourInv 0)))
      = 8 • of ℚ link2 (SmallDiagram.strut.embedSites (isPartialInv_colourInv 0)) := by
  rw [← linkOfOpen_of, ← linkOfOpen_of, linkDiffOp_linkOfOpen, diffOp_of_of,
    SmallDiagram.diffOp_strut_parallelChords, map_nsmul]

/-- Eight struts of the colour `x` are not zero: the value of the operator of the strut on two
struts of the colour `x` does not vanish. -/
theorem linkDiffOp_strut_twoStruts_ne_zero :
    linkDiffOp ℚ (of ℚ _ SmallDiagram.strut)
        (of ℚ link2 (SmallDiagram.parallelChords.embedSites (isPartialInv_colourInv 0))) ≠ 0 := by
  rw [linkDiffOp_strut_twoStruts, ← Nat.cast_smul_eq_nsmul ℚ]
  intro h
  rcases smul_eq_zero.mp h with h8 | h0
  · norm_num at h8
  · exact of_ne_zero_of_card_eq_zero ℚ _ _ rfl h0

/-- A strut glued onto a strut of the colour `x` closes a circle, which does not count: the
operator of the strut kills the strut of the colour `x`. -/
theorem linkDiffOp_strut_strut :
    linkDiffOp ℚ (of ℚ _ strut) (of ℚ link2 (strut.embedSites (isPartialInv_colourInv 0)))
      = 0 := by
  rw [← linkOfOpen_of, linkDiffOp_linkOfOpen]
  exact (congrArg (linkOfOpen ℚ 0) WheelingSanity.diffOp_strut_strut.2).trans (map_zero _)

/-- Legs of the colour `y` are not used: the operator of the strut kills two struts with all
four legs of the colour `y`. -/
theorem linkDiffOp_strut_twoStruts_other :
    linkDiffOp ℚ (of ℚ _ SmallDiagram.strut)
        (of ℚ link2 (SmallDiagram.parallelChords.embedSites (isPartialInv_colourInv 1)))
      = 0 := by
  have : Nonempty SmallDiagram.strut.L := ⟨(0 : Fin 2)⟩
  rw [← linkOfOpen_of]
  exact diffOp_linkOfOpen_of_ne ℚ (by decide) (Or.inr rfl) SmallDiagram.strut _

/-- The link relations enter. The wheel with two spokes, glued into a strut of the colour `x`
together with an edge between the two colours, gives four times the wheel with one leg of each
colour; this wheel is zero by a link relation, and so is the value of the operator. -/
theorem linkDiffOp_wheel_two_strutMixed :
    linkDiffOp ℚ (wheel ℚ 2) (of ℚ link2 strutMixed) = 4 • of ℚ link2 mixedWheel ∧
      linkDiffOp ℚ (wheel ℚ 2) (of ℚ link2 strutMixed) = 0 := by
  have h := (diffOp_wheel_two_strutMixed link2 (Or.inr rfl)).2
  refine ⟨h, ?_⟩
  rw [linkDiffOp, h, of_mixedWheel_eq_zero, smul_zero]

end LinkDiffOpSanity

end Jacobi
