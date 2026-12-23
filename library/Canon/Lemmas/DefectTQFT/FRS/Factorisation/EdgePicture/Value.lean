/-
The turned straight picture has the value of the edge.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.EdgePicture.Good

/-!
# The value of the turned straight picture

## Main results

* `DefectTQFT.FRS.presentedVal_edgeTurnFamily`: the turned picture has the value of the edge.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB CompactFamily
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A M N : C}

/-- The curves at the end of the family are the turned ribbons. -/
theorem edgeTurnFamily_one_curve (r : Fin 6) (s : ℝ) : (edgeTurnFamily 1).curve r s =
    ((edgeTurnPoint (straightPoint r s)).1 / 40, (edgeTurnPoint (straightPoint r s)).2 / 40) := by
  simp [edgeTurnFamily, gridCurves, familyAcross, familyHeight, turnedAcross, turnedHeight]

/-- The rectangles at the end of the family are those after the turn. -/
theorem edgeTurnFamily_one_square (c : Fin 3) (q : ℝ × ℝ) : (edgeTurnFamily 1).square c q =
    (((turnBox c).left + (turnBox c).width * q.1) / 40,
      ((turnBox c).bottom + (turnBox c).height * q.2) / 40) := by
  have e : familyBox 1 = turnBox := funext fun c => by simp [familyBox]
  rw [edgeTurnFamily, e]
  exact square_gridCurves (G := edgeGraph) c q

/-- The turned picture has the value of the edge. -/
theorem presentedVal_edgeTurnFamily (hθ : TensorCat.IsRibbon θ) (vM : M ⟶ A ⊗ M) (vN : N ⟶ A ⊗ N)
    (p : A ⊗ A ⟶ 𝟙_ C) (T : Diagram (stripEnds M N) (stripEnds M N))
    (hT : T.shape = (edgeTurnFamily 1).shape (edgeColouring vM vN p)) :
    T.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      (edgeDrawing vM vN p).presentedVal hθ (isCentred_stripEnds M N)
        (isCentred_stripEnds M N) := by
  refine (PlanarCurves.presentedVal_eq_of_family hθ edgeTurnFamily (fun r => ?_) (fun c => ?_)
    (fun c => ?_) (fun c => ?_) (fun a ha => edgeTurnFamily_isGood ha vM vN p) _ _ ?_ hT).symm
  · exact ((((contDiff_const.sub contDiff_fst).mul
        ((contDiff_edgeAcross r).comp contDiff_snd)).add (contDiff_fst.mul
        ((contDiff_turnedAcross r).comp contDiff_snd))).div_const 40).prodMk
      ((((contDiff_const.sub contDiff_fst).mul ((contDiff_edgeHeight r).comp contDiff_snd)).add
        (contDiff_fst.mul ((contDiff_turnedHeight r).comp contDiff_snd))).div_const 40)
  · simp only [edgeTurnFamily, gridCurves, familyBox]
    fun_prop
  · simp only [edgeTurnFamily, gridCurves, familyBox]
    fun_prop
  · simp only [edgeTurnFamily, gridCurves, familyBox]
    fun_prop
  · rw [edgeTurnFamily_zero]
    rfl

end DefectTQFT.FRS

end
