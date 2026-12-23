/-
Two graphs and the flip between them.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.CollarInsert
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamMap
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr

/-!
# Two graphs and the flip between them

A graph in each of two glued bordisms and the flip between them compose to a graph of the glued
bordism: the first graph, the bubbles squeezed below a small depth of the collar of the second
bordism, and the second graph beyond.  Its figure counts only outside finitely many marks.

## Main definitions

* `FieldTheoryResults.RTDefect.flipMarks`, `FieldTheoryResults.RTDefect.flipPieces`: the marks and the three pieces.

## Main results

* `FieldTheoryResults.RTDefect.exists_flipComposite`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Pieces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' S'' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} (Q : CircleModel θ S') {R : CircleModel θ S''}
  {V : BordismB S.surface S'.surface} {V' : BordismB S'.surface S''.surface}
  {X : BordismB S.surface S''.surface}
  (j₁ : V.carrier → X.carrier) (j₂ : V'.carrier → X.carrier)

/-- The marks on the seam and those at a depth of the collar beyond it. -/
def flipMarks (η : ℝ) : Set X.carrier :=
  (j₁ ∘ V.outEnd) '' (MarkedPoint.pt '' (Q.marked false).marks) ∪
    (fun y => j₂ (V'.inCollar (halfLineMk η, y))) '' (MarkedPoint.pt '' (Q.marked true).marks)

/-- The figure of the first graph, of the squeezed bubbles and of the second graph beyond them. -/
def flipPieces (G : CobordismGraph (S := P.marked true) (S' := Q.marked false) V)
    (G' : CobordismGraph (S := Q.marked true) (S' := R.marked false) V') (η : ℝ) (φ : ℝ → ℝ) :
    BordismFigure C X.carrier :=
  G.figure.map j₁ ⊔
    (seamFigure Q fun a => bubbleContent (Q.algebra a).obj).map (j₂ ∘ collarInsert V' φ) ⊔
    BordismFigure.map j₂
      ({z ∈ G'.figure.1 | z.1 ∉ V'.inCollar '' {q | halfLineCoord q.1 ≤ η}}, G'.figure.2)

end Pieces

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  {S S' S'' : BordismB.ExtendedSurface} {P : CircleModel θ S} {Q : CircleModel θ S'}
  {R : CircleModel θ S''} {V : ExtendedBordismB S S'} {V' : ExtendedBordismB S' S''}
  {X : ExtendedBordismB S S''} {j₁ : V.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : V'.toBordismB.carrier → X.toBordismB.carrier}

include hθ hD

/-- **Two graphs and the flip between them**: every graph of the glued bordism which shows the
three pieces outside the marks has the composite of the maps. -/
theorem exists_flipComposite (hgl : V.IsGluing V' X j₁ j₂)
    (G : CobordismGraph (S := P.marked true) (S' := Q.marked false) V.toBordismB)
    (G' : CobordismGraph (S := Q.marked true) (S' := R.marked false) V'.toBordismB) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (η : ℝ) (φ : ℝ → ℝ), 0 < η ∧ η < δ ∧ ContDiff ℝ ∞ φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ φ 1 = η ∧
      (∀ t, 0 < deriv φ t) ∧ (∃ ε > η, G'.IsStraightBelow V'.toBordismB.inCollar false (Q.marked true).marks ε) ∧
      ∀ T : CobordismGraph (S := P.marked true) (S' := R.marked false) X.toBordismB,
        {z ∈ T.figure.1 | z.1 ∉ flipMarks Q j₁ j₂ η} = (flipPieces Q j₁ j₂ G G' η φ).1 →
        T.figure.2 = (flipPieces Q j₁ j₂ G G' η φ).2 →
        flipMarks Q j₁ j₂ η ⊆ Sigma.fst '' T.figure.1 →
          Z.map (S := P.marked true) (T := Q.marked false) ⟨V.toBordismB, G, V.weight⟩ ≫
              flipMap Z Q ≫
              Z.map (S := Q.marked true) (T := R.marked false)
                ⟨V'.toBordismB, G', V'.weight⟩ =
            Z.map (S := P.marked true) (T := R.marked false) ⟨X.toBordismB, T, X.weight⟩ := by
  obtain ⟨hg, β, hβ, hw⟩ := hgl
  obtain ⟨B, hB⟩ := exists_seamGraph Q fun a => isSeamContent_bubbleContent (Q.algebra a).obj
  obtain ⟨η, φ, hη, hηδ, hφ, hmono, hφ0, hφ1, hφd, hS, hins, T₂, hT₂, hT₂', hmarks, hdiff⟩ :=
    exists_collarInsert Q G' B hδ
  refine ⟨η, φ, hη, hηδ, hφ, hmono, hφ0, hφ1, hφd, hS, fun T h1 h2 h3 => ?_⟩
  set ι := collarInsert V'.toBordismB φ
  set c := V'.toBordismB.inCollar
  obtain ⟨M₂, hM₂⟩ := DecoratedCobordism.exists_isGluing
    (⟨BordismB.cylinder S'.surface, B, 0⟩ : DecoratedCobordism (Q.marked false) (Q.marked true))
    (⟨V'.toBordismB, G', V'.weight⟩ : DecoratedCobordism (Q.marked true) (R.marked false))
  obtain ⟨A⟩ := Gluing.exists_seams hg G T₂
  set T₀ := A.graph hg
  set M₀ : DecoratedCobordism (P.marked true) (R.marked false) := ⟨X.toBordismB, T₀, X.weight⟩
  have hX : DecoratedCobordism.IsGluing
      (⟨V.toBordismB, G, V.weight⟩ : DecoratedCobordism (P.marked true) (Q.marked false))
      (⟨V'.toBordismB, T₂, V'.weight⟩ : DecoratedCobordism (Q.marked false) (R.marked false))
      M₀ :=
    ⟨j₁, j₂, hg, A.support_graph hg, A.figure_graph_fst hg, A.figure_graph_snd hg, β, hβ, hw⟩
  rw [flipMap_eq_bubbles Z hθ hD Q hB, ← Z.isGraphTQFT.1.map_comp _ _ _ hM₂,
    Z.isGraphTQFT.1.map_congr _ _ (hdiff _ _ hM₂), ← Z.isGraphTQFT.1.map_comp _ _ _ hX]
  -- the figure of the bubbles
  have hBd : ∀ z ∈ B.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (ι z.1) :=
    fun z hz => by
      obtain ⟨z₂, hz₂, he⟩ : ∃ z₂ ∈ T₂.figure.1, z₂.1 = ι z.1 :=
        ⟨_, (hT₂.ge (Or.inl ⟨z, hz, rfl⟩)).1, rfl⟩
      rw [← he]
      exact (hg.isLocalDiffeomorphAt_right _
        (T₂.fst_mem_of_mem_figure hz₂).2.1).mdifferentiableAt (by simp)
  have hpieces : flipPieces Q j₁ j₂ G G' η φ = G.figure.map j₁ ⊔ BordismFigure.map j₂
      ({z ∈ T₂.figure.1 | z.1 ∉ (fun y => c (halfLineMk η, y)) ''
        (MarkedPoint.pt '' (Q.marked true).marks)}, T₂.figure.2) := by
    rw [flipPieces, ← hB, ← BordismFigure.map_map_of_mem ι j₂ B.figure hins hBd, sup_assoc,
      hT₂, hT₂']
    exact congrArg (G.figure.map j₁ ⊔ ·)
      (Prod.ext (image_union ..).symm (image_union ..).symm)
  -- the figure of the glued graph outside the marks
  have hoff : {z ∈ T₀.figure.1 | z.1 ∉ flipMarks Q j₁ j₂ η} =
      (flipPieces Q j₁ j₂ G G' η φ).1 := by
    have hf := A.figure_graph_fst hg
    rw [hpieces]
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      have hs : z.1 ∉ range (j₁ ∘ V.toBordismB.outEnd) := fun h => hn (Or.inl
        (DecoratedCobordism.fst_mem_of_mem_range_seam
          (M₁ := (⟨V.toBordismB, G, 0⟩ : DecoratedCobordism (P.marked true) (Q.marked false)))
          (M₂ := (⟨V'.toBordismB, T₂, 0⟩ :
            DecoratedCobordism (Q.marked false) (R.marked false))) hg T₀ (A.support_graph hg) hz h))
      rcases hf.le ⟨hz, hs⟩ with h | ⟨z₂, hz₂, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨z₂, ⟨hz₂, fun ⟨y, hy, e⟩ => hn (Or.inr ⟨y, hy, congrArg j₂ e⟩)⟩, rfl⟩
    · rintro (⟨z₁, hz₁, rfl⟩ | ⟨z₂, ⟨hz₂, hn⟩, rfl⟩)
      · obtain ⟨hz, hs⟩ := hf.ge (Or.inl ⟨z₁, hz₁, rfl⟩)
        refine ⟨hz, ?_⟩
        rintro (h | ⟨y, -, e⟩)
        · exact hs (image_subset_range _ _ h)
        · obtain ⟨y', h', -⟩ := (hg.eq_iff z₁.1 _).1 e.symm
          exact hs ⟨y', congrArg j₁ h'.symm⟩
      · obtain ⟨hz, hs⟩ := hf.ge (Or.inr ⟨z₂, hz₂, rfl⟩)
        refine ⟨hz, ?_⟩
        rintro (h | ⟨y, hy, e⟩)
        · exact hs (image_subset_range _ _ h)
        · exact hn ⟨y, hy, hg.injective_right e⟩
  -- the marks are points of both graphs
  have hsupp : flipMarks Q j₁ j₂ η ⊆ T₀.support := by
    rw [A.support_graph hg]
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Or.inl ⟨_, (G.outEnd_mem_support_iff y).2 hy, rfl⟩
    · exact Or.inr ⟨_, hmarks ⟨y, hy, rfl⟩, rfl⟩
  have hsnd : T₀.figure.2 = T.figure.2 := by
    rw [h2, hpieces, A.figure_graph_snd hg]
    rfl
  have hin : ∀ T' : CobordismGraph (S := P.marked true) (S' := R.marked false) X.toBordismB,
      T'.support = (Sigma.fst '' T'.figure.1 ∪ ⋃ w ∈ T'.figure.2, range w.1) ∪
        X.toBordismB.inEnd '' (MarkedPoint.pt '' (P.marked true).marks) ∪
        X.toBordismB.outEnd '' (MarkedPoint.pt '' (R.marked false).marks) := fun T' => by
    rw [← T'.iUnion_chart_image_support_eq]
    rfl
  have hfst : ∀ x ∉ flipMarks Q j₁ j₂ η,
      x ∈ Sigma.fst '' T₀.figure.1 ↔ x ∈ Sigma.fst '' T.figure.1 := by
    intro x hx
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ((hoff.trans h1.symm).le ⟨hz, hx⟩).1, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ((h1.trans hoff.symm).le ⟨hz, hx⟩).1, rfl⟩
  have hS₀ : T₀.support = T.support := by
    ext x
    by_cases hx : x ∈ flipMarks Q j₁ j₂ η
    · refine iff_of_true (hsupp hx) ?_
      obtain ⟨z, hz, rfl⟩ := h3 hx
      exact (T.fst_mem_of_mem_figure hz).1
    · rw [hin T₀, hin T, hsnd]
      simp only [mem_union, hfst x hx]
  have hfig : T₀.figure = T.figure := Prod.ext
    (T₀.figure_fst_eq_of_finite T
      ((((Q.marked false).finite_marks.image _).image _).union
        (((Q.marked true).finite_marks.image _).image _)) hS₀ (hoff.trans h1.symm)) hsnd
  exact Z.isGraphTQFT.1.map_congr M₀ ⟨X.toBordismB, T, X.weight⟩
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      (BordismFigure.map_id_eq T₀.figure).trans hfig, rfl⟩

end FieldTheoryResults.RTDefect

end
