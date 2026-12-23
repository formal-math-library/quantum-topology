/-
Nested and stripped stairs as two layers seen from the front.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.StairRuns
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairRibbons
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Oriented

/-!
# From stairs to two layers seen from the front

A diagram with nested and stripped stairs has the value of one that is seen from the front as two
layers: its middle is made straight by a move that rests at the turns and at the coupons of the
runs, and outside the middle the moved stairs are the four runs.

## Main results

* `FurtherProofs.Orbifold.exists_layerPicture`: the diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open scoped ContDiff

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {g : ℕ}

/-- **Nested and stripped stairs give two layers seen from the front, the upper one outside.** -/
theorem exists_layerPicture (D : SpecialOrbifoldDatum k θ) (hθ : TensorCat.IsRibbon θ)
    {A : Boundary C} (hA : A.IsCentred) (E : Diagram A A) {sl : Fin g → C}
    (S : StairPicture E.figure D.T sl fun x c =>
      Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c)))
    (hn : S.IsNested) (hs : S.IsStripped) :
    ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
      ∃ (z : Fin 4 → ℝ) (X : Fin 4 → Boundary C), IsLayerPicture D sl E' 1 z X := by
  obtain ⟨D₁, hfig, hdir⟩ := E.exists_dir_eq_true
  obtain ⟨S₁, hn₁, hs₁⟩ : ∃ S₁ : StairPicture D₁.figure D.T sl fun x c =>
      Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c)),
      S₁.IsNested ∧ S₁.IsStripped := by
    rw [hfig]
    exact ⟨S, hn, hs⟩
  obtain ⟨U, hU, hcut, hmid, hapex, -, hbox⟩ := S₁.exists_cutTimes
  obtain ⟨D₀, β, ξ, F, E₀, hE, X, hfig₀, hdir₀, hβ, hξ, hslope, hoff, -, hview, hval, hX, hcutX,
    houter, hinner, hstraight⟩ := exists_straightStairs hθ hA hA D D₁ S₁ hn₁ hs₁ hU hcut hmid
  obtain ⟨P, hnP, ecut, eapex⟩ : ∃ P : StairPicture D₀.figure D.T sl fun x c =>
      Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c)),
      P.IsNested ∧ P.cut = S₁.cut ∧ P.apex = S₁.apex := by
    rw [hfig₀]
    exact ⟨S₁, hn₁, rfl, rfl⟩
  have hM : P.IsRunMove (E₀.ofShape _ hE) (cutMove β ξ 1) := by
    refine isRunMove_cutMove hE hβ hξ hslope hview (hdir₀ hdir) hoff
      (fun h i t ht => by rw [eapex]; exact hapex h i t ht) fun c q hq hU' q' hq' => ?_
    obtain ⟨c', hc'⟩ : (unitSquare.domRestrict (D₀.plaque c),
        Arrow.mk (D₀.colouring.coupon c)) ∈ D₁.figure.2 := hfig₀ ▸ ⟨c, rfl⟩
    have hpl : ∀ q ∈ unitSquare, D₁.plaque c' q = D₀.plaque c q := fun q hq =>
      congrFun (congrArg Prod.fst hc') ⟨q, hq⟩
    rw [ecut, ← hpl q' hq']
    exact hbox c' q hq (hpl q hq ▸ hU') q' hq'
  have hann : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D₀.strand r s).2.2 ∈ P.outerTimes →
      D₀.graph.annular r = false := fun r s hs hz =>
    (P.outside_pass r hs fun h => hz.elim (fun h' => h.1.not_ge h'.2) fun h' =>
      h.2.not_ge h'.1).1
  have hsteep : ∀ h i, ∀ n ≤ (regionOrder g).length, IsSteepLevel D₀ (P.step h i n) :=
    fun h i n hn => P.isSteepLevel_step h i hn
  have below := hM.exists_runBelow hnP hA hA hann hsteep
  have above := hM.exists_runAbove hnP hA hA hann hsteep
  refine ⟨E₀.ofShape _ hE, ?_, P.cut, X, P.cut_mono, (P.cut_mem 0).1, (P.cut_mem 3).2, hX, ?_,
    houter, hinner, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ofShape_eq, hval]
    exact presentedVal_eq_of_figure_eq hθ hA hA hfig
  · rw [ecut]
    exact hcutX
  · obtain ⟨W, hW⟩ := below 1
    refine ⟨W, P.step false 1, ?_⟩
    simpa [StairPicture.runEnd, StairPicture.runWord, P.step_zero false 1] using hW
  · obtain ⟨W, hW⟩ := below 0
    refine ⟨W, P.step false 0, ?_⟩
    simpa [StairPicture.runEnd, StairPicture.runWord, P.step_zero false 0] using hW
  · rw [ecut]
    exact hstraight
  · obtain ⟨W, hW⟩ := above 0
    refine ⟨W, P.step true 0, ?_⟩
    simpa [StairPicture.runEnd, StairPicture.runWord, P.step_zero true 0] using hW
  · obtain ⟨W, hW⟩ := above 1
    refine ⟨W, P.step true 1, ?_⟩
    simpa [StairPicture.runEnd, StairPicture.runWord, P.step_zero true 1] using hW

end FurtherProofs.Orbifold

end
