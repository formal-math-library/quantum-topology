/-
Diagrams of a manifold with the basepoints moved inside their regions.
-/
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.CLS.Bridge

/-!
# Basepoints moved inside their regions, in a manifold

A diagram of a manifold stays one when its basepoints are moved inside their regions.

## Main results

* `FloerAnalysis.INV.isDiagramOf_moveBasepoints`.
-/

open Set Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Moved basepoints still give a diagram of the manifold. -/
theorem isDiagramOf_moveBasepoints {D : PointedDiagram} (h : D.IsDiagramOf o)
    {w' : Fin D.k → D.Surface} (hw' : ∀ i, w' i ∈
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i)) :
    (Grid.moveBasepoints D w' hw').IsDiagramOf o := by
  obtain ⟨H₁, H₂, ι, hc⟩ := h
  have hι := hc.complexStructure.isEmbedding
  set D' := Grid.moveBasepoints D w' hw'
  set cast' := Fin.cast D.genus_add_k_sub_one
  have hcast : Function.Surjective cast' := fun i => ⟨Fin.cast D.genus_add_k_sub_one.symm i, rfl⟩
  have hset : ∀ c : Fin D.d → Circle → D.Surface,
      Manifold3.circleSet (fun i => ι ∘ c (cast' i)) = ι '' ⋃ i, range (c i) := fun c => by
    rw [Manifold3.circleSet_comp]
    exact congrArg _ (hcast.iUnion_comp fun i => range (c i))
  have hdiff : ∀ c : Fin D.d → Circle → D.Surface,
      (H₁ ∩ H₂) \ Manifold3.circleSet (fun i => ι ∘ c (cast' i)) = ι '' (⋃ i, range (c i))ᶜ :=
    fun c => by
      rw [hset, image_compl_eq_range_sdiff_image hι.injective, hc.complexStructure.range_eq]
  have hcomp : ∀ c : Fin D.d → Circle → D.Surface,
      (∀ p ∉ ⋃ i, range (c i), ∃! m, w' m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) →
      ∀ x ∈ (H₁ ∩ H₂) \ Manifold3.circleSet (fun i => ι ∘ c (cast' i)),
        ∃! m, (ι ∘ w') m ∈ connectedComponentIn
          ((H₁ ∩ H₂) \ Manifold3.circleSet (fun i => ι ∘ c (cast' i))) x := fun c hc' x hx => by
    rw [hdiff c] at hx ⊢
    obtain ⟨p, hp, rfl⟩ := hx
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding hι rfl p]
    simpa only [Function.comp_apply, hι.injective.mem_set_image] using hc' p hp
  refine ⟨H₁, H₂, ι, { hc with isPointed := { hc.isPointed with
    basepoint_injective := hι.injective.comp D'.w_injective
    basepoint_mem := fun i => ⟨hc.complexStructure.range_eq ▸ mem_range_self _, ?_⟩
    lower_component := hcomp D.lower D'.lower_component
    upper_component := hcomp D.upper D'.upper_component } }⟩
  rw [hset, hset, ← image_union]
  simpa only [Function.comp_apply, hι.injective.mem_set_image] using D'.w_notMem i

end FloerAnalysis.INV
