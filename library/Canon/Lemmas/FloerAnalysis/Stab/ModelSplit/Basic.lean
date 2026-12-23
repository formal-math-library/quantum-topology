/-
The old circles and basepoints lie in the old piece.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The old circles and basepoints lie in the old piece

## Main results

* `FloerAnalysis.Stab.modelGenerator`: the generators of the model.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

include hc hdis in
/-- The old circles and basepoints lie in the old piece. -/
theorem mem_oldPiece_source_of_circles :
    (∀ i, range (D.lower i) ⊆ (oldPiece c).source) ∧
      (∀ i, range (D.upper i) ⊆ (oldPiece c).source) ∧ ∀ m, D.w m ∈ (oldPiece c).source := by
  obtain ⟨hl, hu, hw⟩ := notMem_coord_source D c hdis
  exact ⟨fun i => range_subset_iff.2 fun t => mem_oldPiece_source c hc (hl i t),
    fun i => range_subset_iff.2 fun t => mem_oldPiece_source c hc (hu i t),
    fun m => mem_oldPiece_source c hc (hw m)⟩

/-- The torus of a family of the model. -/
theorem torus_modelCircles (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus) :
    torus (fun i => range (modelCircles D c γ δ i)) =
      torus (Fin.cons (range (newMap c ∘ δ)) fun j => oldPiece c '' range (γ j)) := by
  rw [← torus_snoc]
  refine congrArg _ (funext fun i => ?_)
  refine i.lastCases ?_ fun j => ?_ <;> simp [modelCircles, range_comp, coe_oldPiece]

include hc hdis in
/-- The coordinate disc lies in the region of its centre. -/
theorem coord_source_subset_component :
    (c.coord 0).source ⊆
      connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (c.point 0) := by
  refine IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0) fun x hx hU => ?_
  · rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)
  · obtain ⟨hl, hu, -⟩ := notMem_coord_source D c hdis
    obtain ⟨j, hj⟩ := mem_iUnion.1 hU
    rcases hj with ⟨t, rfl⟩ | ⟨t, rfl⟩
    exacts [hl j t hx, hu j t hx]

variable (hreg : ∃ m, c.point 0 ∈
  connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))

include hc hdis hreg

variable {K₀ : Set D.Surface} {K₁ : Set (ModelSurface c)}
  {V : Set (SymmetricProductSpace D.Surface D.d)} {χ : ModelSurface c → ℝ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

omit hreg

/-- The generators of the model are the old generators with the crossing of the new circles. -/
theorem torus_inter_model :
    torus (range ∘ (modelDiagram D c hc hdis).lower) ∩
        torus (range ∘ (modelDiagram D c hc hdis).upper) =
      (fun x => gluePoint (oldPiece c) (x, newMap c (AngleTorus.mk 1 1))) ''
        (torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  show torus (fun i => range (modelCircles D c D.lower torusLower i)) ∩
    torus (fun i => range (modelCircles D c D.upper torusUpper i)) = _
  rw [torus_modelCircles, torus_modelCircles]
  refine torus_cons_inter (disjoint_oldPiece_torusBand c) hls hus
    (newMap_range_subset_torusBand c hc).1 (newMap_range_subset_torusBand c hc).2 ?_
  rw [range_comp (newMap c) torusLower, range_comp (newMap c) torusUpper,
    ← ((newMap c).injOn.mono (torusCircles_subset_source c hc)).image_inter subset_union_left
      subset_union_right, range_torusLower_inter_range_torusUpper, image_singleton]

variable (hc hdis) in
/-- The bijection of the generators of a diagram with those of its model. -/
def modelGenerator : D.Generator ≃ (modelDiagram D c hc hdis).Generator :=
  (Equiv.Set.imageOfInjOn _ _ fun _ hx _ hy h => congrArg Prod.fst
    (injOn_gluePoint (disjoint_oldPiece_torusBand c)
      (mem_piece_of_mem_torus (mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)).1 hx.1
        (newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1))
      (mem_piece_of_mem_torus (mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)).1 hy.1
        (newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1)) h)).trans
    (Equiv.setCongr torus_inter_model.symm)

/-- The value of the bijection of the generators. -/
theorem coe_modelGenerator (x : D.Generator) :
    (modelGenerator hc hdis x).1 =
      gluePoint (oldPiece c) ((x : SymmetricProductSpace D.Surface D.d),
        newMap c (AngleTorus.mk 1 1)) :=
  rfl

end FloerAnalysis.Stab
