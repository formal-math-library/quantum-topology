import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Value.Cut
import Canon.Lemmas.BordismPresentation.StringNet.Words.Glue

/-!
# Values of parallel strands at cuts

Two strands on the two sides of a cut are two parallel strands, and a cut with parallel strands on
one side does not change the value of the other side.

## Main results

* `BordismPresentation.StringNets.IsCutLegs.hasValue_nested`: two strands.
* `BordismPresentation.StringNets.IsCutLegs.hasValue_parallel`: parallel strands on one side.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Autonomous
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {n : ℂ} {b : ℝ}

/-- **Two strands on the two sides of a cut are parallel strands.** -/
theorem IsCutLegs.hasValue_nested {a c : C × Bool} {A A' B B' : ℂ}
    (hc : IsCutLegs Q n b [⟨A', opposite a⟩, ⟨A, a⟩] [] [⟨B, c⟩, ⟨B', opposite c⟩])
    (h₁ : HasValue G h (Q ∩ lowerSide n b) [⟨A', opposite a⟩, ⟨A, a⟩] (linePairing.cup [a]))
    (h₂ : HasValue G h (Q ∩ upperSide n b) [⟨B', opposite c⟩, ⟨B, c⟩] (linePairing.cup [c])) :
    HasValue G h Q [⟨B', opposite c⟩, ⟨A', opposite a⟩, ⟨A, a⟩, ⟨B, c⟩]
      (linePairing.cup [a, c]) := by
  have h₂' := hasValue_turn (U := [⟨B', opposite c⟩]) (V := [⟨B, c⟩]) (a := [opposite c])
    (b := [c]) rfl rfl (x := linePairing.cup [c]) (by
      erw [Category.comp_id]
      exact h₂)
  have hv := HasValue.cut (G := G) (h := h) (Q := Q) n b
    (U := [⟨A', opposite a⟩, ⟨A, a⟩]) (X := []) (W := [⟨B, c⟩, ⟨B', opposite c⟩])
    (L₁ := [⟨A', opposite a⟩, ⟨A, a⟩]) (L₂ := [⟨B, c⟩, ⟨B', opposite c⟩]) rfl rfl hc.ne_zero
    hc.interior_line hc.off_line hc.ascending hc.order h₁ h₂'
  have h3 := hasValue_turn (U := [⟨A', opposite a⟩, ⟨A, a⟩, ⟨B, c⟩]) (V := [⟨B', opposite c⟩])
    (a := [opposite a, a, c]) (b := [opposite c]) rfl rfl (Eq.mp (by
      congr 1) hv)
  refine Eq.mp ?_ h3
  congr 1
  have key := linePairing.idv_append linePairing_isCyclic [a] [c]
    (L := [opposite a, a, c, opposite c]) (L' := [opposite c, opposite a, a, c]) rfl rfl rfl rfl
    rfl rfl
  rw [show linePairing.cup [a, c] = _ from key]
  erw [Category.comp_id, Category.comp_id]
  erw [glueLines_eq [opposite a, a] [] [c, opposite c] _ _ rfl rfl rfl, Category.comp_id,
    Category.comp_id, Category.comp_id, LetterPairing.bend_nil, Category.comp_id]
  rfl

/-- **Parallel strands on one side of a cut do not change the value of the other side.** -/
theorem IsCutLegs.hasValue_parallel {U X W : List (Leg C)} {uc Z : List (C × Bool)}
    (hc : IsCutLegs Q n b U X W) (eU : U.map Leg.colour = uc) (eX : X.map Leg.colour = Z)
    (eW : W.map Leg.colour = Z) (x : 𝟙_ C ⟶ lineObj (uc ++ Z))
    (h₁ : HasValue G h (Q ∩ lowerSide n b) (U ++ X) (x ≫ castLine (by simp [eU, eX])))
    (h₂ : HasValue G h (Q ∩ upperSide n b)
      ((X.map fun y => ⟨y.point, opposite y.colour⟩).reverse ++ W)
      (linePairing.cup Z ≫ castLine (by simp [revFlip, eW, ← eX, Function.comp_def]))) :
    HasValue G h Q (U ++ W) (x ≫ castLine (by simp [eU, eW])) := by
  have hv := HasValue.cut (G := G) (h := h) (Q := Q) n b rfl rfl hc.ne_zero hc.interior_line
    hc.off_line hc.ascending hc.order h₁ h₂
  refine hasValue_congr hv rfl x _ ((comp_castLine_heq _ _).trans ?_)
  refine (glueLines_heq eU eX eW ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _))
    ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _))).trans ?_
  exact heq_of_eq ((glueLines_eq _ _ _ _ _ rfl (by simp) (by simp)).trans
    (linePairing.glue_idv uc Z x))

end BordismPresentation.StringNets
