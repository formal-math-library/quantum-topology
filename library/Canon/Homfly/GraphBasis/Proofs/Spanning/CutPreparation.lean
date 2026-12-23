/-
Every figure in the neighbourhood of a spine is a combination of figures straight at the cuts.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.MarkPreparation

/-!
# Preparation at the cuts

The value of a local function on a diagram in the neighbourhood of a spine is a combination of its
values on figures with one straight strand in every cut: that of the spine in a cut towards a mark,
and one with a colour of a dominating family in the others.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.cutPreparation`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type*} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S} {N : Type*}
  [AddCommGroup N] [Module k N] {v : DecoratedCobordism DecoratedSurface.empty S → N} {ι : Type*}
  {Vc : ι → C}

/-- **Straight strands in all cuts.** -/
theorem IsLocalFunction.cutPreparation (hv : IsLocalFunction k θ v)
    (hdom : TensorCat.Dominates k Vc) (F : SpineFrame M) (D : Diagram M.graph.bottom M.graph.top)
    (hD : D.support ∩ openCube ⊆ F.V) :
    figureValue v M (innerFigure D.figure) ∈ Submodule.span k {y | ∃ G', IsInFrame F G' ∧
      (∀ b : SpineCut M, M.graph.diagram.graph.IsFree b.1 →
        IsStraightAt F b (M.graph.diagram.colouring.ribbon b.1.1) G') ∧
      (∀ b : SpineCut M, ¬ M.graph.diagram.graph.IsFree b.1 → ∃ j, IsStraightAt F b (Vc j) G') ∧
      y = figureValue v M G'} := by
  have hbox : ∀ b : SpineCut M, overSquare (tubeHeights (cutFace M b)) = cutBox M b := fun b => by
    rw [tubeHeights, ← cutInterval_eq]
    rfl
  refine Submodule.span_mono ?_ (mem_closure_straight_tubes (M := M) (e := cutFace M) (K := F.cut)
    (U := F.cutDom) (O := F.V) (P := range Vc)
    (x := fun b => some (M.graph.diagram.colouring.ribbon b.1.1))
    (fun h hg => hv.figureValue_map h hg) (Submodule.gi k N).gc.closureOperator
    (fun X U K rest hK hrest hsh => hv.fusion hdom X hK hrest hsh)
    (fun b => by rw [hbox]; exact F.cut_chart b)
    (fun b b' h => by simpa only [hbox] using F.cut_disjoint h)
    F.isOpen_V F.V_subset (s := 1 / 2) (by norm_num) le_rfl
    (fun b p hp => (F.cut_mem b p (hbox b ▸ hp)).trans mem_openSquare_iff_abs)
    (fun b up hb => ⟨1, fun p hp => (F.V_subset hp).2.2.2.ne, fun η hη => ?_⟩)
    (isShown_innerFigure D fun x hx => (F.V_subset (hD hx)).1) ⟨fun z hz => hD ⟨?_, hz.2⟩, ?_⟩
    fun b up hb => exists_straightEnd F D hb)
  · rintro _ ⟨G', hG', hO, h1, h2, rfl⟩
    refine ⟨G', ⟨hG', hO.1, hO.2⟩, fun b hb => ?_, fun b hb => ?_, rfl⟩
    · have := h1 b (isSome_cutFace.2 hb)
      rwa [tubeWindow, ← cutInterval_eq] at this
    · obtain ⟨_, ⟨j, rfl⟩, h⟩ := h2 b
        (Option.not_isSome_iff_eq_none.1 fun h => hb (isSome_cutFace.1 h))
      rw [tubeWindow, ← cutInterval_eq] at h
      exact ⟨j, h⟩
  · obtain ⟨z₀, hz₀, h⟩ := F.exists_height_lt hb hη
    refine ⟨z₀, hz₀, fun p hp => abs_lt.2 ⟨by linarith [h p hp], ?_⟩⟩
    have := ((F.cut_chart b).2.2.2.2.1 ((F.cut_chart b).2.1
      (hbox b ▸ overSquare_mono inter_subset_left hp))).2.2.2
    linarith
  · exact D.fst_mem_support_of_mem_figure hz.1
  · rintro _ ⟨c, rfl⟩ q
    exact hD ⟨D.plaque_mem_support c q.2, D.plaque_mem_openCube c q q.2⟩

end SkeinStructure.GraphBasis

end
