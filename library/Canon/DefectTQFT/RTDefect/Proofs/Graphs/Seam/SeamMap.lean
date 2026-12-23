/-
The map of the flip with bubbles in the columns of a seam.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Graphs.Substitution
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamGraph

/-!
# The flip as bubbles

The square of the copairing over a circle may become a bubble of two vertices, whose legs stay.
So the map of the flip is that of any graph with bubbles in all columns.

## Main results

* `FieldTheoryResults.RTDefect.flipMap_eq_bubbles`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open DGGPR.Spanning (column columnSlab columnSlab_subset_column)
open RibbonGraphB (Figure)
open DefectTQFT.RT (drawingColumn)
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Contents

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : BordismB.ExtendedSurface} (P : CircleModel θ S)

/-- Bubbles over the circles of a set, copairings over the others. -/
def mixedContent (s : Finset (Fin P.count)) (a : Fin P.count) : StraightData (P.algebra a).obj :=
  if a ∈ s then bubbleContent (P.algebra a).obj else cupContent (P.algebra a).obj

/-- They may stand in the columns. -/
theorem isSeamContent_mixedContent (s : Finset (Fin P.count)) (a : Fin P.count) :
    IsSeamContent (mixedContent P s a) := by
  rw [mixedContent]
  split
  · exact isSeamContent_bubbleContent _
  · exact isSeamContent_cupContent _

/-- What is outside one column. -/
def seamRest (T : ∀ a, StraightData (P.algebra a).obj) (a : Fin P.count) :
    BordismFigure C (BordismB.cylinder S.surface).carrier :=
  ({w ∈ (seamPart P a (T a)).1 | w.1 ∉ seamColumn P a '' columnSlab} ∪
      ⋃ b ∈ ({a}ᶜ : Set (Fin P.count)), (seamPart P b (T b)).1,
    ⋃ b ∈ ({a}ᶜ : Set (Fin P.count)), (seamPart P b (T b)).2)

variable {T : ∀ a, StraightData (P.algebra a).obj} (hT : ∀ a, IsSeamContent (T a))
include hT

/-- The figure is what is outside one column and the drawing in it. -/
theorem seamFigure_eq_sup (a : Fin P.count) :
    seamFigure P T = seamRest P T a ⊔ Figure.image (𝓡∂ (2 + 1)) (seamColumn P a)
      (drawingColumn ((T a).sketch.row 0 (hT a).isWindow.low)
        ((T a).sketch.row 1 (hT a).isWindow.high)
        ((T a).sketch.diagram (hT a).isWindow).figure) := by
  refine Prod.ext ?_ ?_
  · show ⋃ b, (seamPart P b (T b)).1 = (_ ∪ _) ∪ _
    rw [← sep_seamPart_inside P (hT a)]
    ext w
    simp only [mem_iUnion, mem_union, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
    refine ⟨fun ⟨b, hb⟩ => ?_, ?_⟩
    · by_cases h : b = a
      · subst h
        exact (em (w.1 ∈ seamColumn P b '' columnSlab)).elim (fun h => Or.inr ⟨hb, h⟩)
          fun h => Or.inl (Or.inl ⟨hb, h⟩)
      · exact Or.inl (Or.inr ⟨b, h, hb⟩)
    · rintro ((⟨h, -⟩ | ⟨b, -, h⟩) | ⟨h, -⟩) <;> exact ⟨_, h⟩
  · show ⋃ b, (seamPart P b (T b)).2 = _ ∪ _
    rw [← seamPart_snd P (hT a)]
    ext w
    simp only [seamRest, mem_iUnion, mem_union, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun ⟨b, hb⟩ => ?_, ?_⟩
    · by_cases h : b = a
      · exact Or.inr (h ▸ hb)
      · exact Or.inl ⟨b, h, hb⟩
    · rintro (⟨b, -, h⟩ | h) <;> exact ⟨_, h⟩

/-- The outside does not depend on the content of the column. -/
theorem seamRest_congr {T' : ∀ a, StraightData (P.algebra a).obj}
    (hT' : ∀ a, IsSeamContent (T' a)) {a : Fin P.count} (h : ∀ b ≠ a, T b = T' b) :
    seamRest P T a = seamRest P T' a := by
  refine Prod.ext ?_ (iUnion₂_congr fun b hb => by rw [h b hb])
  show _ ∪ _ = _ ∪ _
  rw [sep_seamPart_outside P (hT a), sep_seamPart_outside P (hT' a)]
  exact congrArg _ (iUnion₂_congr fun b hb => by rw [h b hb])

/-- The outside misses the column. -/
theorem seamRest_fst_notMem (a : Fin P.count) :
    ∀ z ∈ (seamRest P T a).1, z.1 ∉ seamColumn P a '' columnSlab := by
  rintro z (⟨-, h⟩ | h)
  · exact h
  · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
    exact fun hz => (seamPart_apart P (hT b) (Ne.symm hb)).1 z h
      (image_mono columnSlab_subset_column hz)

/-- The coupons outside miss the column. -/
theorem seamRest_snd_notMem (a : Fin P.count) :
    ∀ w ∈ (seamRest P T a).2, ∀ q, w.1 q ∉ seamColumn P a '' column := fun w hw => by
  obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 hw
  exact (seamPart_apart P (hT b) (Ne.symm hb)).2 w h

end Contents

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  {S : BordismB.ExtendedSurface} (P : CircleModel θ S)

include hθ hD

/-- One column may pass from the copairing to the bubble. -/
theorem map_seamGraph_insert {s : Finset (Fin P.count)} {a : Fin P.count} (ha : a ∉ s)
    {G G' : CobordismGraph (S := P.marked false) (S' := P.marked true)
      (BordismB.cylinder S.surface)} (hG : G.figure = seamFigure P (mixedContent P s))
    (hG' : G'.figure = seamFigure P (mixedContent P (insert a s))) :
    Z.map (S := P.marked false) (T := P.marked true) ⟨BordismB.cylinder S.surface, G, 0⟩ =
      Z.map (S := P.marked false) (T := P.marked true) ⟨BordismB.cylinder S.surface, G', 0⟩ := by
  have hne : ∀ b ≠ a, mixedContent P (insert a s) b = mixedContent P s b := fun b hb => by
    simp [mixedContent, hb]
  have key : ∀ T₀ T₁ : StraightData (P.algebra a).obj, T₀ = cupContent _ → T₁ = bubbleContent _ →
      ∀ (w₀ : T₀.sketch.IsWindow 0 1) (w₁ : T₁.sketch.IsWindow 0 1),
      ∃ (A A' : RibbonGraphB.Boundary C) (hA : A.IsCentred) (hA' : A'.IsCentred)
        (d₀ d₁ : RibbonGraphB.Diagram A A'),
        (∀ c, ∀ q ∈ RibbonGraphB.unitSquare, (d₀.plaque c q).1 = 1 / 2 ∧
          ∃ t : ℝ, 0 < t ∧ fderiv ℝ (d₀.plaque c) q (0, 1) = (0, 0, t)) ∧
        (∀ c, ∀ q ∈ RibbonGraphB.unitSquare, (d₁.plaque c q).1 = 1 / 2 ∧
          ∃ t : ℝ, 0 < t ∧ fderiv ℝ (d₁.plaque c) q (0, 1) = (0, 0, t)) ∧
        d₀.presentedVal hθ.1.2 hA hA' = d₁.presentedVal hθ.1.2 hA hA' ∧
        drawingColumn A A' d₀.figure = drawingColumn (T₀.sketch.row 0 w₀.low)
          (T₀.sketch.row 1 w₀.high) (T₀.sketch.diagram w₀).figure ∧
        drawingColumn A A' d₁.figure = drawingColumn (T₁.sketch.row 0 w₁.low)
          (T₁.sketch.row 1 w₁.high) (T₁.sketch.diagram w₁).figure := by
    rintro _ _ rfl rfl w₀ w₁
    have h := isSubstitute_cup (hθ := hθ.1.2) (P.algebra a).obj (1 / 3) (2 / 3) (by norm_num)
      (by norm_num) (by norm_num) (P.algebra a).separable
    obtain ⟨d, hd, he, hc⟩ := h.exists_diagram
    exact ⟨_, _, _, _, _, d, fun c q _ => plaque_diagram_upright _ h.window c q, hd, he, rfl, hc⟩
  have h0 := isSeamContent_mixedContent P s
  have h1 := isSeamContent_mixedContent P (insert a s)
  obtain ⟨A, A', hA, hA', d₀, d₁, hd₀, hd₁, he, hc₀, hc₁⟩ :=
    key (mixedContent P s a) (mixedContent P (insert a s) a) (by simp [mixedContent, ha])
      (by simp [mixedContent]) (h0 a).isWindow (h1 a).isWindow
  refine map_eq_of_presentedVal_eq Z hθ hD hA hA' hd₀ hd₁ he (G₀ := G) (G₁ := G')
    (isSpaceChart_seamColumn P a) column_subset_seamDomain
    (seamRest_fst_notMem P h0 a) (seamRest_snd_notMem P h0 a) ?_ ?_
  · rw [hc₀, hG]
    exact seamFigure_eq_sup P h0 a
  · rw [hc₁, hG', seamRest_congr P h0 h1 fun b hb => (hne b hb).symm]
    exact seamFigure_eq_sup P h1 a

/-- **The flip as bubbles**: every graph with bubbles in all columns has the map of the flip. -/
theorem flipMap_eq_bubbles {G : CobordismGraph (S := P.marked false) (S' := P.marked true)
      (BordismB.cylinder S.surface)}
    (hG : G.figure = seamFigure P fun a => bubbleContent (P.algebra a).obj) :
    flipMap Z P =
      Z.map (S := P.marked false) (T := P.marked true) ⟨BordismB.cylinder S.surface, G, 0⟩ := by
  have key : ∀ (s : Finset (Fin P.count))
      {G : CobordismGraph (S := P.marked false) (S' := P.marked true)
        (BordismB.cylinder S.surface)}, G.figure = seamFigure P (mixedContent P s) →
      flipMap Z P =
        Z.map (S := P.marked false) (T := P.marked true) ⟨BordismB.cylinder S.surface, G, 0⟩ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro G hG
      exact flipMap_eq P Z (seamFigure_cupContent P G
        (hG.trans (congrArg (seamFigure P) (funext fun a => if_neg (Finset.notMem_empty a)))))
    | insert a s ha ih =>
      intro G hG
      obtain ⟨G₀, h₀⟩ := exists_seamGraph P (isSeamContent_mixedContent P s)
      exact (ih h₀).trans (map_seamGraph_insert Z hθ hD P ha h₀ hG)
  exact key Finset.univ
    (hG.trans (congrArg (seamFigure P) (funext fun a => (if_pos (Finset.mem_univ a)).symm)))

end FieldTheoryResults.RTDefect

end
