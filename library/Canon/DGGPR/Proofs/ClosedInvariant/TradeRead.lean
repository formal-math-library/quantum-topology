/-
The reading of a surgery trade in a presentation that sees its column.
-/
import Canon.Bridge.Proofs.CGP.Picture.LiftGraph
import Canon.Bridge.Proofs.SpinModular.Pair.Cylinder
import Canon.Bridge.Proofs.SpinModular.Pair.Loops
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PictureDrawing
import Canon.DGGPR.Proofs.ClosedInvariant.TradeCoupon
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Canon.DGGPR.Proofs.ClosedInvariant.TradeReading
import Canon.DGGPR.Proofs.ClosedInvariant.TradeValue
import Canon.Lyubashenko.Proofs.Bichrome.RedToBlueGraph
import Canon.Lyubashenko.Proofs.Bichrome.TradeCoupon

/-!
# The reading of a surgery trade

The presentation that sees the column reads the graph of the trade with straight strands in the
column and the core as a knot to their left.  There the knot in red is traded for the coupon,
which gives a reading of the graph of the first cobordism.

## Main results

* `DGGPR.Spanning.IsInvariantExtension.reading_of_trade`
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric
open Canon TensorCat Lyubashenko.Contraction Lyubashenko.Bichrome

noncomputable section

universe v

namespace DGGPR.Spanning

section Generic

universe u w

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A graph carried onto one without the colour `ρ` and with a strand in the ideal is
admissible. -/
theorem isAdmissibleGraph_of_isCarriedBy {I : ObjectProperty C} {ρ : C} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {f : E3 → Y}
    {T : Canon.Skein.RibbonLevel.ClosedGraph C}
    {X : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) Y}
    (hc : EmbeddedRibbonGraph.IsCarriedBy f T.1 X) (hX : ρ ∉ range X.strandColour)
    (hXc : ∀ c, ∀ a ∈ (X.label c).bottom ++ (X.label c).top, a.1 ≠ ρ)
    (hI : ∃ e, I (T.1.strandColour e)) :
    IsAdmissibleGraph (fun W => W = ρ) I T := by
  obtain ⟨eL, eE, eC, hL, hE, hC, -⟩ := hc
  obtain ⟨e, he⟩ := hI
  refine ⟨fun c a ha => hXc (eC c) a ((hC c).symm ▸ ha), e, fun h => hX ?_, he⟩
  rcases e with j | j
  exacts [⟨.inl (eL j), (hL j).trans h⟩, ⟨.inr (eE j), (hE j).trans h⟩]

end Generic

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  {hF : IsDualCoend (𝟭 C) F i}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  {G : C} {p : C × Bool}
  {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
    RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))}
  {V W : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
  {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
  {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
  {ψ : V.toBordismB.carrier → W.toBordismB.carrier}
  {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {graph rest : BordismFigure C V.toBordismB.carrier}

/-- **The reading of a trade.** -/
theorem IsInvariantExtension.reading_of_trade (hC : IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ)
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) (hp : Projective p.1)
    {hbox : Box C [p] [(G, false), (G, true), p]} {box : Box C [(G, true), p] [(G, true), p]}
    (hh : letI := toOtherRibbonCategory θ hθ
      Same [(⟨[], .coupon hbox, []⟩ : Sl C), legS (toRightCoendLeg i) [] [p] false G]
        [pointS [] [p] Λ])
    (hf : letI := toOtherRibbonCategory θ hθ
      Same [(⟨[], .cup (G, false), [p]⟩ : Sl C), ⟨[(G, false)], .coupon box, []⟩]
        [(⟨[], .coupon hbox, []⟩ : Sl C)])
    (harrow : RibbonSkein.OtherBridge.labelArrow
        (⟨[(G, true), p], [(G, true), p], box⟩ : CouponLabel C (CouponColour C)) =
      Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).hom ≫
        f ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))).inv))
    (h : IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
      graph rest)
    (hleft : ∀ s ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, s) ∈ Canon.coreCircle (τ 0) ∧
      χ (1 / 2, 3 / 4, s) ∉ Canon.coreCircle (τ 0))
    (hVa : V.IsAdmissible) [ConnectedSpace V.toBordismB.carrier]
    (M : BordismB.ClosedOrientedManifold 3)
    (fV : V.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hV : V.toBordismB.orientation.Preserves M.orientation fV) :
    letI := toOtherRibbonCategory θ hθ
    ∀ (P : InManifold.Drawing C M.orientation) (RP : P.diagram.Realisation),
      Disjoint (P.chart '' P.diagram.support) (⋃ j, coreCircle (fV ∘ τ j)) →
      RibbonGraphB.Figure.image (𝓡∂ (2 + 1)) (fV.symm ∘ P.chart) P.diagram.figure = graph →
      ∀ S : Set C, S.Finite → ∃ ρ ∉ S, ∃ (L : SpatialFramedLink)
          (t' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
          (p : SphereThree → M.toOther.carrier)
          (s : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier)
          (G' : Canon.Skein.RibbonLevel.ClosedGraph C),
        Disjoint L.toFramedLink.image G'.1.image ∧
        L.toLink.HasTubeFramings t' L.framingNumber ∧
        L.toLink.IsSurgeryGluing M.toOther.orientation t' p s ∧
        EmbeddedRibbonGraph.IsCarriedBy (p ∘ toSphereThree) G'.1
          (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
            P.diagram.not_isFree_empty).1 ∧
        IsAdmissibleGraph (fun W => W = ρ) (isProjective C) G' ∧
        (∀ j (u : ℝ), ∃ x ∉ L.toLink.image,
          p (toSphereThree x) = fV (τ j (Link.tubeCover (u, 0)))) ∧
        ∀ (K : SpatialFramedLink) (eK : Fin 1 ≃ Fin K.numComponents)
          (hK : Disjoint K.toFramedLink.image G'.1.image)
          (hL : Disjoint L.toFramedLink.image (RibbonValue.redLoops ρ G' K hK).1.image),
          (∀ j u, tangentMap (𝓡 3) (𝓡 3) (p ∘ toSphereThree)
            ⟨K.curve (eK j) u, K.framing (eK j) u⟩ =
              tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((fV ∘ τ j) ∘ Link.tubeCover)
                ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) →
          Z V = (D / dm) ^ V.weight *
            ((D ^ (L.numComponents + 1))⁻¹ * (dm / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
              graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
                (RibbonValue.redLoops ρ (RibbonValue.redLoops ρ G' K hK) L hL)) := by
  let _ := toOtherRibbonCategory θ hθ
  intro P RP _ hPfig S hS
  have : ConnectedSpace M.carrier := fV.surjective.connectedSpace fV.continuous
  -- a drawing of the graph of the cobordism and a presentation that sees the column
  obtain ⟨T₀, hT₀, -, -⟩ := hZ.closed V hVa inferInstance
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
  have hball' : ∀ v ∈ ball (0 : E3) 4, v ∈ L.toLink.imageᶜ ∧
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
  have hc : EmbeddedRibbonGraph.IsCarriedBy (ψ₀ ∘ toSphereThree) G'.1
      (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1 :=
    isCarriedBy_of_image_eq hO hl hinj hor P' R hP' P RP (hP'fig.trans P.figure_graph)
  have hG'O : G'.1.image ⊆ L.toLink.imageᶜ := (R.image_embedded _ _ _ _).trans_subset hP'
  -- a colour off all that are present
  obtain ⟨S₁, hS₁, hval⟩ := hZ.eq_redValue_of_reading hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD
    ht hVa M fV hV hT₀ Q₀ hQ₀ RQ₀
  set XP := (RP.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty).1
  set XQ := (RQ₀.embedded Q₀.diagram.colourLabelling Q₀.isEmbeddingOn Q₀.support_subset_nhd
    Q₀.diagram.not_isFree_empty).1
  let col := fun X : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M.carrier =>
    range X.strandColour ∪ ⋃ c, Prod.fst '' {a | a ∈ (X.label c).bottom ++ (X.label c).top}
  have hcol : ∀ X, (col X).Finite := fun X => (finite_range _).union
    (finite_iUnion fun c => (List.finite_toSet _).image _)
  obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1
    (S := S ∪ S₁ ∪ {G, p.1} ∪ col XP ∪ col XQ)
    ((((hS.union hS₁).union (toFinite _)).union (hcol _)).union (hcol _))
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hρ
  obtain ⟨⟨⟨⟨hρS, hρS₁⟩, hρG, hρp⟩, hρP⟩, hρQ⟩ := hρ
  have hadm : IsAdmissibleGraph (fun W => W = ρ) (isProjective C) G' := by
    refine isAdmissibleGraph_of_isCarriedBy hc (fun hm => hρP (Or.inl hm))
      (fun c a ha e => hρP (Or.inr (mem_iUnion.2 ⟨c, a, ha, e⟩))) ?_
    obtain ⟨q, hq, hqy⟩ := h.place_mem_ribbonSet hleft hg' hginj hgerm P' hP' hfig R 0 (by norm_num)
    have hqy' : q.framed.proj = !₂[strandPlace, 0, 0] := hqy
    obtain ⟨-, -, -, hqc⟩ := hR q hq (by
      rw [hqy']
      exact ⟨by simpa [abs_of_pos strandPlace_pos_lt.1] using strandPlace_pos_lt.2.le, by simp,
        by norm_num⟩)
    obtain ⟨e, u, -, r, -, rfl⟩ := hq
    exact ⟨e, (show G'.1.strandColour e = p.1 from hqc).symm ▸ hp⟩
  refine ⟨ρ, hρS, L, t', ψ₀, σ', G', ?_, hτ, hg, hc, hadm, fun j u => ?_, ?_⟩
  · rw [HandleCalculus.image_toFramedLink L]
    exact disjoint_left.2 fun x hx hx' => hG'O hx' hx
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨x, hx, e⟩ := hgraphO _ (Or.inr ⟨u, 1, one_pos, 1, one_pos, 0, rfl⟩)
    exact ⟨x, hx, e⟩
  intro K eK hK hL hband
  -- the knot in the column
  have hL' := hL
  rw [RibbonValue.image_withLoops, disjoint_union_right] at hL'
  have hKO : ∀ a u, K.curve a u ∈ L.toLink.imageᶜ := fun a u hu =>
    disjoint_left.1 hL'.1 ((HandleCalculus.image_toFramedLink L).symm ▸ hu)
      ((HandleCalculus.image_toFramedLink K).symm ▸ mem_iUnion.2 ⟨a, mem_range_self u⟩)
  obtain ⟨ν, hν, hd₁, RX, hhom, hcarried, hRXO, ⟨e, he⟩, hout, hin, hrow, hinX, hrowX⟩ :=
    exists_coupon_graph h hleft fV hO hl hinj hor hball' box harrow P' hP' hfig R hR Q₀ RQ₀ hQO
      hQ₀fig K eK hKO hband hK
  set K₁ : SpatialFramedLink := ⟨K.toLink, ν, hν⟩
  have hKK₁ : K₁.toFramedLink.image = K.toFramedLink.image := by
    rw [HandleCalculus.image_toFramedLink K₁, HandleCalculus.image_toFramedLink K]
  have hRX : IsAdmissibleGraph (fun W => W = ρ) (isProjective C) RX :=
    isAdmissibleGraph_of_isCarriedBy hcarried (fun hm => hρQ (Or.inl hm))
      (fun c a ha e' => hρQ (Or.inr (mem_iUnion.2 ⟨c, a, ha, e'⟩))) ⟨e, he.symm ▸ hp⟩
  have hdX : Disjoint L.toFramedLink.image RX.1.image := by
    rw [HandleCalculus.image_toFramedLink L]
    exact disjoint_left.2 fun x hx hx' => hRXO hx' hx
  have hdL : Disjoint L.toFramedLink.image (RibbonValue.redLoops ρ G' K₁ hd₁).1.image := by
    rw [RibbonValue.image_withLoops, disjoint_union_right, hKK₁]
    exact hL'
  -- the framing of the knot
  have hL₁ : Disjoint L.toFramedLink.image G'.1.image := hL'.2
  have hK₂ : Disjoint K.toFramedLink.image (RibbonValue.redLoops ρ G' L hL₁).1.image := by
    rw [RibbonValue.image_withLoops, disjoint_union_right]
    exact ⟨hL'.1.symm, hK⟩
  have hK₁₂ : Disjoint K₁.toFramedLink.image (RibbonValue.redLoops ρ G' L hL₁).1.image :=
    hKK₁.symm ▸ hK₂
  have hiso : (RibbonValue.redLoops ρ (RibbonValue.redLoops ρ G' K hK) L hL).IsIsotopic
      (RibbonValue.redLoops ρ (RibbonValue.redLoops ρ G' K₁ hd₁) L hdL) :=
    .trans _ _ _ (withLoops_comm_isIsotopic G' _ _ _ _ hK hL₁ hL'.1.symm hL hK₂)
      (.trans _ _ _ (RibbonValue.withLoops_isIsotopic_of_framings _ K ν hν hhom _ hK₂ hK₁₂)
        (.symm _ _ (withLoops_comm_isIsotopic G' _ _ _ _ hd₁ hL₁
          (hKK₁.symm ▸ hL'.1.symm) hdL hK₁₂)))
  -- the knot traded for the coupon
  refine (hval ρ hρS₁ L t' ψ₀ σ' RX hdX hτ hg hcarried hRX).trans ?_
  have hj := isRightDualCoend_toRightCoendLeg hF
  rw [graphValue_eq_of_isIsotopic hj ht.2.1 ht.2.2.1 ((hadm.withLoops _ _ hK).withLoops _ _ hL)
    hiso, graphValue_redLoops_redToBlue (red := fun W => W = ρ) (ρ := ρ) (G := G) (d := true)
      (p := p) hj ht.2.1 ht.2.2.1
      (isReversalFixed_of_unimodular hC h1 hθ hu hF hm hε hΛi) rfl (Ne.symm hρG)
      (fun _ hS => exists_freshColour hC h1 hS) (Ne.symm hρp) hp hh hf hadm hRX K₁ L
      (by simpa using (Fintype.card_congr eK).symm) hd₁ hdL hdX one_pos hout hin hrow hinX hrowX ?_]
  rw [HandleCalculus.image_toFramedLink L]
  exact disjoint_left.2 fun x hx hx' => (hball x (closedBall_subset_closedBall (by norm_num)
    (columnBox_subset_closedBall hx'))).1 hx

end DGGPR.Spanning

end
