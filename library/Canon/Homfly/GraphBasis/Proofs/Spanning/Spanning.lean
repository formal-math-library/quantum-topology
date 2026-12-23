/-
The fillings by the manifold of a spine lie in the span of its colourings.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.CutPreparation
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameExistence
import Canon.Homfly.GraphBasis.Proofs.Spanning.MarkPreparation
import Canon.Homfly.GraphBasis.Proofs.Spanning.Transfer
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexStage
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface

/-!
# The colourings of a spine span

For a dominating family with scalar endomorphisms and no other morphisms between different
members, every filling by the manifold of a spine has its vector in the span of the vectors of the
colourings of the spine: its graph is carried near the spine, made straight across every edge,
fused to one colour on each and to one morphism at each vertex.

## Main results

* `SkeinStructure.GraphBasis.IsLocalTheory.fillingVector_mem_span_spineVectors`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty} {θ : 𝟭 C ≅ 𝟭 C}
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S}
  {ι : Type*} {V : ι → C}

omit [BraidedCategory C] [Preadditive C] in
/-- A free end of a filling has the colour of a marked point. -/
theorem exists_mark_of_isFree {b : Fin M.graph.diagram.graph.ribbons × Bool}
    (hb : M.graph.diagram.graph.IsFree b) :
    ∃ p ∈ S.marks, M.graph.diagram.colouring.ribbon b.1 = p.colour := by
  obtain ⟨top, a, ha, hc, -⟩ := M.graph.diagram.free_end b hb
  cases top
  · obtain ⟨p, hp, -⟩ := M.graph.bottom_end a ha
    exact absurd hp (notMem_empty p)
  · obtain ⟨p, hp, h, hend⟩ := M.graph.top_end a ha
    exact ⟨p, hp, hc.trans hend.1⟩

/-- **The colourings of a spine span the fillings by its manifold.** -/
theorem IsLocalTheory.fillingVector_mem_span_spineVectors (hT : IsLocalTheory θ obj map μ u)
    (hS : HasDiagramSubstitution θ map u) (hdom : TensorCat.Dominates k V)
    (hend : ∀ a, ∀ f : V a ⟶ V a, ∃ c : k, f = c • 𝟙 (V a))
    (hoff : ∀ a b, a ≠ b → ∀ f : V a ⟶ V b, f = 0)
    (hmarks : ∀ p ∈ S.marks, p.colour ∈ range V) (hM : M.graph.IsSpine)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) M.toBordismB) (n : ℤ) :
    fillingVector map u (⟨M.toBordismB, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) ∈
      Submodule.span k (spineVectors map u V M) := by
  classical
  obtain ⟨F⟩ := exists_spineFrame hM
  obtain ⟨D, hD, hDV, c, hc⟩ := hT.exists_drawnFilling_smul hM T n F.isOpen_V F.V_subset
    F.support_subset F.tube_end
  rw [hc]
  refine Submodule.smul_mem _ c ?_
  have hv := hT.isLocalFunction hS S
  rw [← hv.figureValue_eq D hD (.refl _) (map_refl _).symm]
  refine Submodule.span_le.2 ?_ (hv.cutPreparation hdom F D hDV)
  rintro _ ⟨G', hG', hfree, hstraight, rfl⟩
  have hcol : ∀ b : SpineCut M, ∃ i, IsStraightAt F b (V i) G' ∧
      (M.graph.diagram.graph.IsFree b.1 → V i = M.graph.diagram.colouring.ribbon b.1.1) :=
    fun b => by
    by_cases hb : M.graph.diagram.graph.IsFree b.1
    · obtain ⟨p, hp, hpc⟩ := exists_mark_of_isFree hb
      obtain ⟨i, hi⟩ := hmarks p hp
      rw [← hpc] at hi
      exact ⟨i, hi ▸ hfree b hb, fun _ => hi⟩
    · obtain ⟨j, hj⟩ := hstraight b hb
      exact ⟨j, hj, fun h => absurd h hb⟩
  choose a ha hafree using hcol
  refine Submodule.span_le.2 ?_ (hv.edgeStage hend hoff F hG' ha)
  rintro _ ⟨χ, G'', hG'', hχ, rfl⟩
  refine hv.vertexStage (IsSpine.legs_bottom hM) F hG''
    (mem_edgeColourings fun b hb => ?_)
  have h := hχ ⟨b, fun h => absurd h (by simp [hb.1])⟩
  rw [h]
  exact hafree _ hb

end SkeinStructure.GraphBasis

end
