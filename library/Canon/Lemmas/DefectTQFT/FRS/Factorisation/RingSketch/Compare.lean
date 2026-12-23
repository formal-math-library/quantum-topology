/-
The value of a picture of the ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.ApartSquares
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.ApartTurn
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Column

/-!
# The value of a picture of the ring

A diagram on the graph of the ring column whose curves and rectangles are a picture of the ring
stays apart from the ring column in the three stages of a comparison, so it has its value: the
cap with the coupon `h` inside the ring.

## Main results

* `DefectTQFT.FRS.presentedVal_ringPicture`: the value.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.FrobeniusNetwork.Standard (up)
open RibbonDiagramB (boundary isCentred_boundary rowEval)
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The free bases of the column stand at the four feet. -/
theorem ringColumnStrand_feet :
    ringColumnStrand 0 0 = (1 / 2, 1 / 4, 0) ∧ ringColumnStrand 1 0 = (1 / 2, 3 / 4, 0) ∧
      ringColumnStrand 3 1 = (1 / 2, 1 / 4, 1) ∧ ringColumnStrand 6 1 = (1 / 2, 3 / 4, 1) := by
  have hp : ∀ r e, ringColumnStrand r (level e) =
      (1 / 2, ringPlace (ringEndPlace r e), ringLevel (ringColumnHeight r (level e))) :=
    fun r e => Prod.ext (ringColumn_still r e).self_of_nhds.1
      (Prod.ext (congrArg ringPlace (ringColumn_still r e).self_of_nhds.2) rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hp 0 false
    simp only [level, Bool.false_eq_true, if_false] at this
    rw [this]
    norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
      RingRibbon.levels, ringStart]
  · have := hp 1 false
    simp only [level, Bool.false_eq_true, if_false] at this
    rw [this]
    norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff]
  · have := hp 3 true
    simp only [level, if_true] at this
    rw [this]
    norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
      RingRibbon.levels, ringStart]
  · have := hp 6 true
    simp only [level, if_true] at this
    rw [this]
    norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
      RingRibbon.levels, ringStart]

/-- The rectangles of the column are upright. -/
theorem isUprightBox_ringColumnSquare (c : Fin 5) :
    IsUprightBox (ringColumnSquare c)
      (fun x => ringPlace ((ringColumnRect c).1.1 +
        ((ringColumnRect c).1.2 - (ringColumnRect c).1.1) * x))
      (fun t => ringLevel ((ringColumnRect c).2.1 +
        ((ringColumnRect c).2.2 - (ringColumnRect c).2.1) * t)) := by
  obtain ⟨-, h1, -, -, h2, -⟩ := ringColumnRect_bounds c
  refine ⟨fun _ => rfl, ⟨by unfold ringPlace; fun_prop, by unfold ringLevel; fun_prop⟩,
    fun x _ => ?_, fun x _ => ?_⟩
  · refine lt_of_lt_of_eq ?_
      ((((hasDerivAt_id' x).const_mul _).const_add _).add_const _ |>.div_const _).deriv.symm
    rw [_root_.mul_one]
    exact div_pos (sub_pos.2 h1) (by norm_num)
  · refine lt_of_lt_of_eq ?_
      ((((hasDerivAt_id' x).const_mul _).const_add _).add_const _ |>.div_const _).deriv.symm
    rw [_root_.mul_one]
    exact div_pos (sub_pos.2 h2) (by norm_num)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {V V' : C} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a picture of the ring.** -/
theorem presentedVal_ringPicture (h : V ⟶ (V'ᘁ : C)) {γ : Fin 8 → ℝ → ℝ × ℝ × ℝ}
    {κ : Fin 5 → ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z : Fin 5 → ℝ → ℝ} {P₀ M z₀ : ℝ}
    (hP : IsRingPicture γ κ Q Z P₀ M z₀)
    (hfeet : γ 0 0 = (1 / 2, 1 / 4, 0) ∧ γ 1 0 = (1 / 2, 3 / 4, 0) ∧
      γ 3 1 = (1 / 2, 1 / 4, 1) ∧ γ 6 1 = (1 / 2, 3 / 4, 1))
    (d : Diagram (boundary (up V ⊗ up V')) (boundary (up A ⊗ up A)))
    (hd : d.shape =
      ⟨ringColumnGraph, ringColumnColouring A V V' h, γ, fun _ _ => (1, 0, 0), κ⟩) :
    d.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval (up V ⊗ up V')).hom ≫ ringArch A (h ▷ V' ≫ ε_ V' (V'ᘁ : C)) ≫
        (rowEval (up A ⊗ up A)).inv := by
  rw [← presentedVal_ringColumn A V V' hθ h, ← Diagram.ofShape_eq d _ hd]
  set D := d.ofShape _ hd
  have hγ : ∀ r, ContDiff ℝ ∞ (γ r) := D.strand_contDiff
  refine presentedVal_eq_of_stagewise hθ (isCentred_boundary _) (isCentred_boundary _) D
    (ringColumn A V V' h) (fun _ => rfl) ringColumnStrand ringColumnSquare rfl (fun _ _ => rfl)
    (fun b hb => ?_) (fun r r' s hs t ht hne => hP.apart r r' hs ht hne)
    (fun r s hs => hP.steep hγ r hs) Q Z _ _
    (fun c => ⟨hP.box c, isUprightBox_ringColumnSquare c⟩)
    (fun c c' hne q hq q' hq' => hP.squares_apart hne hq hq')
    (fun r c s hs q hq => hP.avoid r c hs hq)
  obtain ⟨r, e⟩ := b
  have hm := (isFree_ringColumn (r, e)).1 hb
  obtain ⟨f0, f1, f3, f6⟩ := ringColumnStrand_feet
  obtain ⟨g0, g1, g3, g6⟩ := hfeet
  simp only [ringFreeEnds, List.mem_cons, List.not_mem_nil, or_false] at hm
  show ringColumnStrand r (level e) = γ r (level e)
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [level, Bool.false_eq_true, if_false, f0, g0]
  · simp only [level, Bool.false_eq_true, if_false, f1, g1]
  · simp only [level, if_true, f3, g3]
  · simp only [level, if_true, f6, g6]

end DefectTQFT.FRS

end
