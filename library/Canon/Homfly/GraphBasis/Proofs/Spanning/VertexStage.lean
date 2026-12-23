/-
Figures on the edges of a spine are combinations of its colourings.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Ball
import Canon.Homfly.GraphBasis.Proofs.Spanning.EdgeStage
import Canon.Homfly.GraphBasis.Proofs.Spanning.RecolourVector
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexBall
import Canon.Homfly.GraphBasis.Proofs.Spanning.VertexDiagram
import Canon.Homfly.GraphBasis.Proofs.SpineVectors

/-!
# The vertices of a frame

What a figure on the edges of a spine shows round a vertex has the value of a morphism there, so
its value is a combination of the vectors of the recoloured spines.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.vertexStage`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty} {θ : 𝟭 C ≅ 𝟭 C}
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S} {G : Figure C}
  {ι : Type*} {Vc : ι → C}

/-- **The value at the vertices.** -/
theorem IsLocalFunction.vertexStage (hv : IsLocalFunction k θ (fillingVector map u (S := S)))
    (hlegs : ∀ c, M.graph.diagram.graph.legs c false = []) (F : SpineFrame M)
    {χ : Fin M.graph.diagram.graph.ribbons → ι} (hG : IsOnEdges F (fun r => Vc (χ r)) G)
    (hfree : χ ∈ M.edgeColourings Vc) :
    figureValue (fillingVector map u) M G ∈ Submodule.span k (spineVectors map u Vc M) := by
  classical
  set col : Fin M.graph.diagram.graph.ribbons → C := fun r => Vc (χ r) with hcol
  have hcore : ∀ w ∈ G.2, ∀ q, ∀ b, w.1 q ∉ F.cut b '' cutCore M b := fun w hw q b h =>
    (hG.cuts b).2 w hw q (image_mono (cutCore_subset_cutWindow b) h)
  set K : Fin M.graph.diagram.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun c => F.region (.inl c) with hK
  have hsurj : ∀ c, ∀ p ∈ column, Function.Surjective (fderiv ℝ (K c) p) := fun c p hp =>
    ((F.region_chart (.inl c)).bijective_fderiv ((F.region_chart (.inl c)).2.1 hp)).2
  have hsplit := eq_outsidePart_sup G hsurj fun c => F.coupon_split hG.inFrame hcore (.inl c)
  have h := mem_closure_regions (M := M) (figureValue (fillingVector map u) M)
    (Submodule.gi k (obj S)).gc.closureOperator K
    (fun c c' h => F.region_disjoint fun e => h (Sum.inl_injective e))
    (fun c => columnPart G (K c))
    (fun c => {Δ | InColumn Δ ∧ ∃ f : M.graph.diagram.graph.baseColour col c false ⟶
        M.graph.diagram.graph.baseColour col c true,
      Δ.map (K c) = ({z ∈ shape M.graph.diagram col | z.1 ∈ K c '' columnSlab},
        {(unitSquare.domRestrict (M.graph.diagram.plaque c), Arrow.mk f)})})
    (fun c => inColumn_columnPart G _) (fun c Δ hΔ => hΔ.1)
    (fun c rest hrest hsh => by
      obtain ⟨hU, hcl, hsm, hinj, hmaps, hdet⟩ := F.region_chart (.inl c)
      obtain ⟨L, hL, e, he⟩ := hv.exists_ballMap (F.isStraightBall_vertex hG.inFrame hG.cuts c)
        hU hcl hsm hinj hmaps hdet hrest.1 hrest.2 hsh
      obtain ⟨f, D', G', hdef, hfig, hD'⟩ := exists_vertexDiagram F c (hlegs c) col e
      obtain ⟨h1, h2⟩ := hL D' (RibbonDiagramB.coupon .unit (legRow M col c) e) ⟨G', hdef, hfig⟩
      exact Submodule.subset_span ⟨diagramColumnFigure D', ⟨⟨fun z hz => hz.2,
        (mem_column_diagramColumnFigure D').2⟩, f, hD'⟩, h1, he.trans h2.symm⟩)
    (fun c => avoids_outsidePart G K c) (hsplit ▸ hG.inFrame.shown)
  rw [← hsplit] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨Δ, hΔ, hsh, rfl⟩
  choose f hf using fun c => (hΔ c).2
  refine mem_iUnion.2 ⟨⟨χ, hfree⟩, f, ?_⟩
  show fillingVector map u (M.recolour ⟨col, f⟩ (eq_of_mem_edgeColourings hfree)) = _
  rw [hv.recolour_eq (χ := ⟨col, f⟩) (h := eq_of_mem_edgeColourings hfree)]
  refine congrArg _ (Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_))
  · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion,
      hf, outsidePart, mem_ofPred_eq, exists_and_left]
    constructor
    · intro hz
      by_cases hc : ∀ c, z.1 ∉ K c '' columnSlab
      · refine Or.inl ⟨?_, hc⟩
        rcases F.cover z.1 (F.mem_V_of_mem_shape hz) with ⟨R | r, hR⟩ | ⟨b, hb⟩
        · exact absurd hR (hc R)
        · exact ((hG.edges r).superset ⟨hz, hR⟩).1
        · exact ((hG.cuts b).mem_iff F (col := col) rfl
            (image_mono (cutCore_subset_cutWindow b) hb)).2 hz
      · exact Or.inr ⟨hz, by simpa using hc⟩
    · rintro (⟨hz, hc⟩ | ⟨hz, -⟩)
      · rcases F.cover z.1 (hG.inFrame.ribbons z hz) with ⟨R | r, hR⟩ | ⟨b, hb⟩
        · exact absurd hR (hc R)
        · exact ((hG.edges r).subset ⟨hz, hR⟩).1
        · exact ((hG.cuts b).mem_iff F (col := col) rfl
            (image_mono (cutCore_subset_cutWindow b) hb)).1 hz
      · exact hz
  · simp only [Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion,
      hf, outsidePart, mem_ofPred_eq, mem_singleton_iff, mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      exact Or.inr ⟨c, rfl⟩
    · rintro (⟨hw, hc⟩ | ⟨c, rfl⟩)
      · obtain ⟨q⟩ : Nonempty unitSquare :=
          ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
        rcases F.cover (w.1 q) (hG.inFrame.coupons w hw q) with ⟨R | r, hR⟩ | ⟨b, hb⟩
        · exact absurd (image_mono columnSlab_subset_column hR) (hc R q)
        · exact absurd (image_mono columnSlab_subset_column hR) (hG.edgeCoupons r w hw q)
        · exact absurd hb (hcore w hw q b)
      · exact ⟨c, rfl⟩

end SkeinStructure.GraphBasis

end
