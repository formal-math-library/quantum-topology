/-
The edges of a spine carry one straight strand.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.BallValue
import Canon.Homfly.GraphBasis.Proofs.Spanning.RegionBall

/-!
# The edges of a frame

The value of a figure that is one straight strand in every cut is a combination of the values of
figures that follow the spine along every edge with one colour.

## Main results

* `SkeinStructure.GraphBasis.IsLocalFunction.edgeStage`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type*} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S} {G : Figure C}
  {N : Type*} [AddCommGroup N] [Module k N]
  {v : DecoratedCobordism DecoratedSurface.empty S → N}
  {ι : Type*} {Vc : ι → C}

/-- A figure that follows the spine, coloured by `col`, in the middles of the cuts and along the
edges, with no coupons there. -/
structure IsOnEdges (F : SpineFrame M) (col : Fin M.graph.diagram.graph.ribbons → C)
    (G : Figure C) : Prop where
  /-- The figure is shown near the spine. -/
  inFrame : IsInFrame F G
  /-- The middles of the cuts. -/
  cuts : ∀ b, IsStraightAt F b (col b.1.1) G
  /-- The edges. -/
  edges : ∀ r, {z ∈ G.1 | z.1 ∈ F.region (.inr r) '' columnSlab} =
    {z ∈ shape M.graph.diagram col | z.1 ∈ F.region (.inr r) '' columnSlab}
  /-- No coupons on the edges. -/
  edgeCoupons : ∀ r, ∀ w ∈ G.2, ∀ q, w.1 q ∉ F.region (.inr r) '' column

/-- **One straight strand along every edge.** -/
theorem IsLocalFunction.edgeStage (hv : IsLocalFunction k θ v)
    (hend : ∀ a, ∀ f : Vc a ⟶ Vc a, ∃ c : k, f = c • 𝟙 (Vc a))
    (hoff : ∀ a b, a ≠ b → ∀ f : Vc a ⟶ Vc b, f = 0) (F : SpineFrame M) (hG : IsInFrame F G)
    {a : SpineCut M → ι} (ha : ∀ b, IsStraightAt F b (Vc (a b)) G) :
    figureValue v M G ∈ Submodule.span k
      {x | ∃ (χ : Fin M.graph.diagram.graph.ribbons → ι) (G' : Figure C),
        IsOnEdges F (fun r => Vc (χ r)) G' ∧ (∀ b, χ b.1.1 = a b) ∧
          x = figureValue v M G'} := by
  have hcore : ∀ w ∈ G.2, ∀ q, ∀ b, w.1 q ∉ F.cut b '' cutCore M b := fun w hw q b h =>
    (ha b).2 w hw q (image_mono (cutCore_subset_cutWindow b) h)
  choose bc hbc hall using F.exists_edgeCuts
  set K : Fin M.graph.diagram.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun r => F.region (.inr r) with hK
  have hsurj : ∀ r, ∀ p ∈ column, Function.Surjective (fderiv ℝ (K r) p) := fun r p hp =>
    ((F.region_chart (.inr r)).bijective_fderiv ((F.region_chart (.inr r)).2.1 hp)).2
  have hsplit := eq_outsidePart_sup G hsurj fun r => F.coupon_split hG hcore (.inr r)
  have h := mem_closure_regions (M := M) (figureValue v M) (Submodule.gi k N).gc.closureOperator K
    (fun r r' h => F.region_disjoint fun e => h (Sum.inr_injective e))
    (fun r => columnPart G (K r))
    (fun r => {Δ | a (bc r false) = a (bc r true) ∧
      Δ = columnFigure (RibbonDiagramB.id (.of (Vc (a (bc r false)), true)))})
    (fun r => inColumn_columnPart G _)
    (fun r Δ hΔ => hΔ.2 ▸ ⟨fun z hz => hz.2, fun w hw => hw.elim⟩)
    (fun r rest hrest hsh => by
      obtain ⟨hU, hcol, hsm, hinj, hmaps, hdet⟩ := F.region_chart (.inr r)
      refine Submodule.span_mono ?_ (hv.strand_step hend hoff
        (F.isStraightBall_edge hG ha r (hbc r)) hU hcol hsm hinj hmaps hdet hrest hsh)
      rintro x ⟨Δ, ⟨e1, e2⟩, h1, h2⟩
      exact ⟨Δ, ⟨e1, e2⟩, h1, h2⟩)
    (fun r => avoids_outsidePart G K r) (hsplit ▸ hG.shown)
  rw [← hsplit] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨Δ, hΔ, hsh, rfl⟩
  set χ : Fin M.graph.diagram.graph.ribbons → ι := fun r => a (bc r false) with hχ
  set G' := outsidePart G K ⊔ ⨆ r, (Δ r).map (K r) with hG'
  set col : Fin M.graph.diagram.graph.ribbons → C := fun r => Vc (χ r) with hcol
  have hχb : ∀ b, χ b.1.1 = a b := fun b => by
    obtain ⟨top, htop⟩ := hall _ b rfl
    conv_rhs => rw [htop]
    cases top
    exacts [rfl, (hΔ _).1]
  have hline : ∀ r, ((Δ r).map (K r)).1 =
      {z ∈ shape M.graph.diagram col | z.1 ∈ K r '' columnSlab} := fun r => by
    rw [(hΔ r).2, columnFigure_id, hK, F.edge_shape col r]
  have hno : ∀ r, ((Δ r).map (K r)).2 = ∅ := fun r => by
    rw [(hΔ r).2, columnFigure_id]
    exact image_empty _
  have hmem : ∀ z, z ∈ G'.1 ↔ (z ∈ G.1 ∧ ∀ r, z.1 ∉ K r '' columnSlab) ∨
      (z ∈ shape M.graph.diagram col ∧ ∃ r, z.1 ∈ K r '' columnSlab) := fun z => by
    simp only [hG', Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union,
      mem_iUnion, hline, outsidePart, mem_ofPred_eq, exists_and_left]
  have hmem' : ∀ w ∈ G'.2, w ∈ G.2 ∧ ∀ r q, w.1 q ∉ K r '' column := fun w hw => by
    simp only [hG', Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union, mem_union,
      hno, iUnion_empty, mem_empty_iff_false, or_false] at hw
    exact hw
  refine ⟨χ, G', ⟨⟨hsh, fun z hz => ?_, fun w hw => hG.coupons w (hmem' w hw).1⟩,
    fun b => ⟨fun z hz => ?_, fun w hw => (ha b).2 w (hmem' w hw).1⟩, fun r => ?_,
    fun r w hw q => (hmem' w hw).2 r q⟩, hχb, rfl⟩
  · rcases (hmem z).1 hz with h | h
    exacts [hG.ribbons z h.1, F.mem_V_of_mem_shape h.1]
  · rw [hχb b]
    refine Iff.trans ?_ ((ha b).1 z hz)
    have hiff := (ha b).mem_iff F (col := col) (congrArg Vc (hχb b)) hz
    rw [hmem, hiff]
    exact ⟨fun h => h.elim (·.1) (·.1), fun h => (em (∃ r, z.1 ∈ K r '' columnSlab)).elim
      (fun h' => Or.inr ⟨h, h'⟩) fun h' => Or.inl ⟨h, not_exists.1 h'⟩⟩
  · refine Set.ext fun z => and_congr_left fun hz => ?_
    rw [hmem]
    exact ⟨fun h => h.elim (fun h' => absurd hz (h'.2 r)) (·.1), fun h => Or.inr ⟨h, r, hz⟩⟩

end SkeinStructure.GraphBasis

end
