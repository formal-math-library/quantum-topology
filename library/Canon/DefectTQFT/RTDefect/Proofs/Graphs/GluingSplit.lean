/-
A graph cut along the seam of a gluing.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.DGGPR.LawsHold.Support

/-!
# Gluing from a split figure

If a bordism is glued from two pieces and the figures of graphs in the pieces are the two parts
of the figure of a graph in it, which meets the seam in the marked points, then the decorated
cobordism is glued from the decorated pieces, with weights which only depend on the manifolds.

## Main results

* `FieldTheoryResults.RTDefect.exists_isGluing_of_split`.
-/

open CategoryTheory MonoidalCategory Set Function Manifold BordismB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S L S' : DecoratedSurface C} {E : BordismB S.surface L.surface}
  {W : BordismB L.surface S'.surface} {V : BordismB S.surface S'.surface}
  {j : E.carrier → V.carrier} {j₂ : W.carrier → V.carrier}

/-- **Gluing from a split figure.**  For each weight of the whole there is one weight of the
second piece serving all graphs whose figure is split between the pieces. -/
theorem exists_isGluing_of_split (hg : BordismB.IsGluing E W V j j₂) (n : ℤ) :
    ∃ n₂ : ℤ, ∀ (T₁ : CobordismGraph (S := S) (S' := L) E)
      (T₂ : CobordismGraph (S := L) (S' := S') W) (T : CobordismGraph (S := S) (S' := S') V),
      (T₁.figure.map j).1 = {z ∈ T.figure.1 | z.1 ∉ range j₂} →
      (T₂.figure.map j₂).1 = {z ∈ T.figure.1 | z.1 ∉ range j} →
      T.figure.2 = (T₁.figure.map j).2 ∪ (T₂.figure.map j₂).2 →
      Sigma.fst '' T.figure.1 ∩ (range j ∩ range j₂) =
        (j ∘ E.outEnd) '' (MarkedPoint.pt '' L.marks) →
      DecoratedCobordism.IsGluing (⟨E, T₁, 0⟩ : DecoratedCobordism S L)
        (⟨W, T₂, n₂⟩ : DecoratedCobordism L S') (⟨V, T, n⟩ : DecoratedCobordism S S') := by
  obtain ⟨β, hβ, -⟩ := L.isLagrangian
  refine ⟨n + β.maslovIndexB (E.pushLagrangian S.lagrangian) L.lagrangian
    (W.pullLagrangian S'.lagrangian), fun T₁ T₂ T h₁ h₂ hc hseam =>
      ⟨j, j₂, hg, ?_, ?_, hc, β, hβ, by simp⟩⟩
  · have himg : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
        (f : X → V.carrier) (F : BordismFigure C X),
        f '' (Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) =
          Sigma.fst '' (F.map f).1 ∪ ⋃ w ∈ (F.map f).2, range w.1 := by
      intro X _ _ f F
      simp only [BordismFigure.map, image_union, image_iUnion₂, biUnion_image, image_image,
        range_comp]
    have hcov : ∀ x, x ∈ range j ∨ x ∈ range j₂ := fun x =>
      (hg.range_union.symm ▸ mem_univ x : x ∈ range j ∪ range j₂)
    have a₁ : ∀ A, j '' (E.inEnd '' A) = V.inEnd '' A := fun A =>
      (image_image ..).trans (image_congr fun y _ => hg.apply_inEnd y)
    have a₂ : ∀ A, j₂ '' (W.outEnd '' A) = V.outEnd '' A := fun A =>
      (image_image ..).trans (image_congr fun y _ => hg.apply_outEnd y)
    have a₃ : ∀ A, j₂ '' (W.inEnd '' A) = (j ∘ E.outEnd) '' A := fun A =>
      (image_image ..).trans (image_congr fun y _ => (hg.seam y).symm)
    have a₄ : ∀ A, j '' (E.outEnd '' A) = (j ∘ E.outEnd) '' A := fun A => image_image ..
    simp only [CobordismGraph.support, T.iUnion_chart_image_support_eq,
      T₁.iUnion_chart_image_support_eq, T₂.iUnion_chart_image_support_eq]
    rw [image_union j, image_union j, image_union j₂, image_union j₂, himg j, himg j₂, a₁, a₂,
      a₃, a₄, h₁, h₂, hc, biUnion_union, ← hseam]
    ext x
    simp only [mem_union, mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (((⟨z, hz, rfl⟩ | hx | hx) | hx) | hx)
      · by_cases h₁' : z.1 ∈ range j
        · by_cases h₂' : z.1 ∈ range j₂
          · exact Or.inl (Or.inr ⟨⟨z, hz, rfl⟩, h₁', h₂'⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, ⟨hz, h₂'⟩, rfl⟩)))
        · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨z, ⟨hz, h₁'⟩, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inr (Or.inr hx)
    · rintro ((((⟨z, ⟨hz, -⟩, rfl⟩ | hx) | hx) | ⟨⟨z, hz, rfl⟩, -⟩) |
        (((⟨z, ⟨hz, -⟩, rfl⟩ | hx) | ⟨⟨z, hz, rfl⟩, -⟩) | hx))
      · exact Or.inl (Or.inl (Or.inl ⟨z, hz, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl (Or.inl ⟨z, hz, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨z, hz, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inl ⟨z, hz, rfl⟩))
      · exact Or.inr hx
  · have hlvl : range (j ∘ E.outEnd) = range j ∩ range j₂ := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨⟨E.outEnd y, rfl⟩, ⟨_, (hg.seam y).symm⟩⟩
      · rintro ⟨⟨w₁, rfl⟩, ⟨w₂, hw⟩⟩
        obtain ⟨y, rfl, -⟩ := (hg.eq_iff w₁ w₂).1 hw.symm
        exact ⟨y, rfl⟩
    show {z ∈ T.figure.1 | z.1 ∉ range (j ∘ E.outEnd)} =
      (T₁.figure.map j).1 ∪ (T₂.figure.map j₂).1
    rw [hlvl, h₁, h₂]
    ext z
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    tauto

end FieldTheoryResults.RTDefect

end
