/-
The reading of a surgery trade with the core in the Kirby colour.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeCoupon
import Canon.DGGPR.Proofs.ClosedInvariant.TradeReading
import Canon.Homfly.GraphBasis.Proofs.Trade.KirbyTrade
import Canon.Homfly.GraphBasis.Proofs.Trade.SurgeryValue

/-!
# The reading of a surgery trade

The presentation that sees the column reads the graph of the trade with straight strands in the
column and the core as a knot to their left.  With the knot in the Kirby colour it has the value
of the graph with the coupon, so it reads the first cobordism.

## Main results

* `SkeinStructure.GraphBasis.closedValue_reading_of_trade`
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set Function Metric
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open Canon.SlicedTangle Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}
  {G : C} {p : C × Bool}
  {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
    RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))}
  {V W : Closed C}
  {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier}
  {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {graph rest : BordismFigure C V.toBordismB.carrier}
  (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
  (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C))

include hmod hS hD in
/-- **The reading of a trade.** -/
theorem closedValue_reading_of_trade (emb : ∀ s : Canon.SimpleClass C, s.rep ⟶ G)
    (proj : ∀ s : Canon.SimpleClass C, G ⟶ s.rep) (hep : ∀ s, emb s ≫ proj s = 𝟙 s.rep)
    {box : Box C [(G, true), p] [(G, true), p]}
    (hbox : box = ∑ s, qdim k s.rep • strandBox (proj s ≫ emb s) p)
    (harrow : RibbonSkein.OtherBridge.labelArrow
        (⟨[(G, true), p], [(G, true), p], box⟩ : CouponLabel C (CouponColour C)) =
      Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).hom ≫
        f ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).inv))
    (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
      graph rest)
    (hleft : ∀ s ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, s) ∈ Canon.coreCircle (τ 0) ∧
      χ (1 / 2, 3 / 4, s) ∉ Canon.coreCircle (τ 0))
    [ConnectedSpace V.toBordismB.carrier]
    (M : BordismB.ClosedOrientedManifold 3)
    (fV : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hV : V.toBordismB.orientation.Preserves M.orientation fV) :
    ∀ (P : InManifold.Drawing C M.orientation) (RP : P.diagram.Realisation),
      Disjoint (P.chart '' P.diagram.support) (⋃ j, coreCircle (fV ∘ τ j)) →
      RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fV.symm ∘ P.chart) P.diagram.figure = graph →
      ∀ S : Set C, S.Finite → ∃ ρ ∉ S, ∃ (L : SpatialFramedLink)
          (t' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
          (p : SphereThree → M.toOther.carrier)
          (s : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier) (G' : ClosedGraph C),
        Disjoint L.toFramedLink.image G'.1.image ∧
        L.toLink.HasTubeFramings t' L.framingNumber ∧
        L.toLink.IsSurgeryGluing M.toOther.orientation t' p s ∧
        Canon.EmbeddedRibbonGraph.IsCarriedBy (p ∘ toSphereThree) G'.1
          (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
            P.diagram.not_isFree_empty).1 ∧
        (∀ j (u : ℝ), ∃ x ∉ L.toLink.image,
          p (toSphereThree x) = fV (τ j (Link.tubeCover (u, 0)))) ∧
        ∀ (K : SpatialFramedLink) (eK : Fin 1 ≃ Fin K.numComponents)
          (hK : Disjoint K.toFramedLink.image G'.1.image)
          (hL : Disjoint L.toFramedLink.image (redLoops ρ G' K hK).1.image),
          (∀ j u, tangentMap (𝓡 3) (𝓡 3) (p ∘ toSphereThree)
            ⟨K.curve (eK j) u, K.framing (eK j) u⟩ =
              tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((fV ∘ τ j) ∘ Link.tubeCover)
                ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) →
          closedValue k (TensorCat.otherTwist C) D V = (D / gaussSumInv k C) ^ V.weight *
            ((D ^ (L.numComponents + 1))⁻¹ *
              (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
              kirbyValue k ρ (redLoops ρ (redLoops ρ G' K hK) L hL)) := by
  intro P RP _ hPfig S hSfin
  have : ConnectedSpace M.carrier := fV.surjective.connectedSpace fV.continuous
  have := infinite_obj_of_isFusionCategory k (C := C)
  -- a drawing of the graph of the cobordism and a presentation that sees the column
  obtain ⟨T₀, hT₀, -, -⟩ :=
    exists_closedValue_eq hmod hS hD (hasUniqueInvariant hmod) V inferInstance
  obtain ⟨Q, rfl⟩ := T₀.exists_graph_eq
  let Q₀ := Q.mapDiffeomorph fV hV
  have hQ₀ : Q₀.graph = Q.graph.mapDiffeomorph fV hV :=
    InManifold.ext_figure (Q.image_mapDiffeomorph fV hV)
  have hQ₀fig : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fV.symm ∘ Q₀.chart) Q₀.diagram.figure =
      V.graph.figure := by
    rw [show fV.symm ∘ Q₀.chart = Q.chart from funext fun x => fV.symm_apply_apply (Q.chart x),
      ← hT₀, Q.figure_graph]
    rfl
  obtain ⟨RQ₀⟩ := Q₀.diagram.exists_realisation
  obtain ⟨L, t', ψ₀, σ', hτ, hg, hball, hQO, hgraphO, hcoupO⟩ :=
    h.exists_reading M fV hV Q₀ RQ₀ hQ₀fig
  obtain ⟨hO, hl, hinj, hor⟩ := exterior_chart hg
  have hball' : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 4, v ∈ L.toLink.imageᶜ ∧
      (ψ₀ ∘ toSphereThree) v = fV (χ (columnCoords v)) := fun v hv =>
    hball v (ball_subset_closedBall hv)
  -- the graph of the trade in space, straight in the column
  obtain ⟨P', -, hP', hP'fig⟩ := exists_pulledDrawing hO hl hinj hor P
    (chart_image_subset_of_image_eq P fV.symm fV fV.apply_symm_apply hPfig
      (fun ζ hζ => hgraphO ζ (Or.inl hζ)) hcoupO)
  have hfig : RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) ((fV.symm ∘ (ψ₀ ∘ toSphereThree)) ∘ P'.chart)
      P'.diagram.figure = graph :=
    (image_comp_congr P' P
      (fun q hq => (hl _ (hP' (mem_image_of_mem _ hq))).mdifferentiableAt (by simp))
      (fun b => fV.symm.mdifferentiable (by simp) b) hP'fig).trans hPfig
  have hg' := mdifferentiableAt_reading fV hl
  have hginj : InjOn (fV.symm ∘ (ψ₀ ∘ toSphereThree)) L.toLink.imageᶜ := fun x hx y hy e =>
    hinj hx hy (fV.symm.injective e)
  have hgerm := reading_germ fV hball'
  obtain ⟨R, hR⟩ := h.exists_bentDrawing hleft hg' hginj hgerm P' hP' hfig
  set G' := R.embedded P'.diagram.colourLabelling P'.isEmbeddingOn P'.support_subset_nhd
    P'.diagram.not_isFree_empty
  have hc : Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ₀ ∘ toSphereThree) G'.1
      (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1 :=
    isCarriedBy_of_image_eq hO hl hinj hor P' R hP' P RP (hP'fig.trans P.figure_graph)
  have hG'O : G'.1.image ⊆ L.toLink.imageᶜ := (R.image_embedded _ _ _ _).trans_subset hP'
  -- a colour that is on none of the loops
  set XP := (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty).1
  set XQ := (RQ₀.embedded Q₀.diagram.colourLabelling Q₀.isEmbeddingOn Q₀.support_subset_nhd
    Q₀.diagram.not_isFree_empty).1
  obtain ⟨ρ, hρ⟩ := ((hSfin.union (finite_range XP.loopColour)).union
    (finite_range XQ.loopColour)).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists] at hρ
  obtain ⟨⟨hρS, hρP⟩, hρQ⟩ := hρ
  have loops : ∀ {f : EuclideanSpace ℝ (Fin 3) → M.carrier} {T : ClosedGraph C}
      {X : Canon.EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M.carrier},
      Canon.EmbeddedRibbonGraph.IsCarriedBy f T.1 X → (∀ i, X.loopColour i ≠ ρ) →
        ∀ i, T.1.loopColour i ≠ ρ := by
    rintro f T X ⟨eL, eE, eC, hL, -⟩ hX i e
    exact hX (eL i) ((hL i).trans e)
  refine ⟨ρ, hρS, L, t', ψ₀, σ', G', ?_, hτ, hg, hc, fun j u => ?_, ?_⟩
  · rw [HandleCalculus.image_toFramedLink L]
    exact disjoint_left.2 fun x hx hx' => hG'O hx' hx
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨x, hx, e⟩ := hgraphO _ (Or.inr ⟨u, 1, one_pos, 1, one_pos, 0, rfl⟩)
    exact ⟨x, hx, e⟩
  intro K eK hK hL hband
  -- the knot in the column
  have hL' := hL
  rw [redLoops, image_withLoops, disjoint_union_right] at hL'
  have hKO : ∀ a u, K.curve a u ∈ L.toLink.imageᶜ := fun a u hu =>
    disjoint_left.1 hL'.1 ((HandleCalculus.image_toFramedLink L).symm ▸ hu)
      ((HandleCalculus.image_toFramedLink K).symm ▸ mem_iUnion.2 ⟨a, mem_range_self u⟩)
  obtain ⟨ν, hν, hd₁, RX, hhom, hcarried, hRXO, -, hout, hin, hrow, hinX, hrowX⟩ :=
    exists_coupon_graph h hleft fV hO hl hinj hor hball' box harrow P' hP' hfig R hR Q₀ RQ₀ hQO
      hQ₀fig K eK hKO hband hK
  set K₁ : SpatialFramedLink := ⟨K.toLink, ν, hν⟩
  have hKK₁ : K₁.toFramedLink.image = K.toFramedLink.image := by
    rw [HandleCalculus.image_toFramedLink K₁, HandleCalculus.image_toFramedLink K]
  have hdX : Disjoint L.toFramedLink.image RX.1.image := by
    rw [HandleCalculus.image_toFramedLink L]
    exact disjoint_left.2 fun x hx hx' => hRXO hx' hx
  have hdL : Disjoint L.toFramedLink.image (redLoops ρ G' K₁ hd₁).1.image := by
    rw [redLoops, image_withLoops, disjoint_union_right, hKK₁]
    exact hL'
  -- the framing of the knot
  have hL₁ : Disjoint L.toFramedLink.image G'.1.image := hL'.2
  have hK₂ : Disjoint K.toFramedLink.image (redLoops ρ G' L hL₁).1.image := by
    rw [redLoops, image_withLoops, disjoint_union_right]
    exact ⟨hL'.1.symm, hK⟩
  have hK₁₂ : Disjoint K₁.toFramedLink.image (redLoops ρ G' L hL₁).1.image :=
    hKK₁.symm ▸ hK₂
  have hiso : (redLoops ρ (redLoops ρ G' K hK) L hL).IsIsotopic
      (redLoops ρ (redLoops ρ G' K₁ hd₁) L hdL) :=
    .trans _ _ _ (withLoops_comm_isIsotopic G' _ _ _ _ hK hL₁ hL'.1.symm hL hK₂)
      (.trans _ _ _ (withLoops_isIsotopic_of_framings _ K ν hν hhom _ hK₂ hK₁₂)
        (.symm _ _ (withLoops_comm_isIsotopic G' _ _ _ _ hd₁ hL₁
          (hKK₁.symm ▸ hL'.1.symm) hdL hK₁₂)))
  -- the knot traded for the coupon
  have hρX : ∀ i, RX.1.loopColour i ≠ ρ := loops hcarried hρQ
  refine (closedValue_eq_kirbyValue_of_reading hmod hS hD M fV hV hT₀ Q₀ hQ₀ RQ₀ L RX hdX hτ hg
    hcarried hρX).trans ?_
  rw [kirbyValue_eq_of_isIsotopic ρ hiso, kirbyValue_coupon_eq emb proj hep hbox
    (loops hc hρP) hρX K₁ L (by simpa using (Fintype.card_congr eK).symm) hd₁ hdL hdX one_pos hout
    hin hrow hinX hrowX ?_]
  rw [HandleCalculus.image_toFramedLink L]
  exact disjoint_left.2 fun x hx hx' => (hball x (closedBall_subset_closedBall (by norm_num)
    (columnBox_subset_closedBall hx'))).1 hx

end SkeinStructure.GraphBasis

end
