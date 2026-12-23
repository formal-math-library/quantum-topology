/-
The ribbons of a graph in a bordism as disjoint curves.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.SpineHandlebody
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.OffCurves
import Canon.Skein.Module.RibbonCoefficients

/-!
# The ribbons of a graph in a bordism as disjoint curves

## Main definitions

* `DGGPR.CobordismGraph.ribbonPoints G ρ`: the points of the ribbon `ρ` inside the bordism.
* `DGGPR.CobordismGraph.recolour G χ h`: the graph with other colours.

## Main results

* `DGGPR.CobordismGraph.exists_subset_ribbonPoints`: a connected part of the graph between the
  coupons lies on one ribbon.
* `DGGPR.CobordismGraph.ribbonPoints_subset`: a connected part of a ribbon that contains both ends
  is the whole ribbon.
* `DGGPR.CobordismGraph.part_recolour_fst`: a part of a graph with other colours.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold Topology

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (G : CobordismGraph (S := S) (S' := S') W)

/-- The points of a ribbon inside the bordism. -/
def ribbonPoints (ρ : Fin G.diagram.graph.ribbons) : Set W.carrier :=
  {x | ∃ h, ∃ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube ∧
    G.chart h (G.diagram.strand ρ u) = x}

variable {G}

/-- Distinct ribbons are disjoint. -/
theorem eq_of_mem_ribbonPoints {ρ ρ' : Fin G.diagram.graph.ribbons} {x : W.carrier}
    (h : x ∈ G.ribbonPoints ρ) (h' : x ∈ G.ribbonPoints ρ') : ρ = ρ' := by
  obtain ⟨hn, u, hu, hc, rfl⟩ := h
  obtain ⟨hn', u', hu', hc', e⟩ := h'
  exact (G.diagram.strand_injective _ _ _ _ hu' hu (G.injOn_chart hn
    (G.support_subset_nhd ⟨G.diagram.strand_mem_support _ hu', hc'⟩)
    (G.support_subset_nhd ⟨G.diagram.strand_mem_support _ hu, hc⟩) e)).1.symm

/-- The coloured points of a graph lie on its ribbons. -/
theorem exists_mem_ribbonPoints
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ G.figure.1) : ∃ ρ, z.1 ∈ G.ribbonPoints ρ := by
  obtain ⟨h, w, ⟨ρ, s, hs, a, -, b, -, c, rfl⟩, hcube, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
  exact ⟨ρ, h, s, hs, hcube, rfl⟩

/-- Inside a compact part of the graph the ribbons are closed. -/
theorem isClosed_inter_ribbonPoints {Γ : Set W.carrier} (hΓ : IsCompact Γ)
    (h : ∀ x ∈ Γ, ∃ ρ, x ∈ G.ribbonPoints ρ) (ρ : Fin G.diagram.graph.ribbons) :
    IsClosed (Γ ∩ G.ribbonPoints ρ) := by
  by_cases hn : G.nhd.Nonempty
  swap
  · convert isClosed_empty
    exact eq_empty_of_forall_notMem fun x hx => hn hx.2.choose
  have hK := FurtherTheorems.GeneralisedOrbifolds.isCompact_inter_preimage_chart G hn hΓ.isClosed
    (fun p _ hp => by
      obtain ⟨ρ, h, u, hu, hc, e⟩ := h _ hp
      exact G.chart_ne_inEnd h (G.support_subset_nhd ⟨G.diagram.strand_mem_support _ hu, hc⟩) _ e)
    fun p _ hp => by
      obtain ⟨ρ, h, u, hu, hc, e⟩ := h _ hp
      exact G.chart_ne_outEnd h (G.support_subset_nhd ⟨G.diagram.strand_mem_support _ hu, hc⟩) _ e
  have hcl : IsClosed (G.diagram.strand ρ '' Icc 0 1) :=
    (isCompact_Icc.image (G.diagram.strand_contDiff ρ).continuous).isClosed
  have e : Γ ∩ G.ribbonPoints ρ = G.chart hn ''
      (G.diagram.support ∩ openCube ∩ G.chart hn ⁻¹' Γ ∩ G.diagram.strand ρ '' Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨hx, hn', u, hu, hc, rfl⟩
      exact ⟨_, ⟨⟨⟨G.diagram.strand_mem_support _ hu, hc⟩, hx⟩, u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨-, hc⟩, hx⟩, u, hu, rfl⟩, rfl⟩
      exact ⟨hx, hn, u, hu, hc, rfl⟩
  rw [e]
  exact ((hK.inter_right hcl).image_of_continuousOn ((G.contMDiffOn_chart hn).continuousOn.mono
    fun p hp => G.support_subset_nhd hp.1.1)).isClosed

/-- **A connected part of the graph between the coupons lies on one ribbon.** -/
theorem exists_subset_ribbonPoints {Γ : Set W.carrier} (hΓ : IsCompact Γ)
    (hc : _root_.IsPreconnected Γ) (hne : Γ.Nonempty) (h : ∀ x ∈ Γ, ∃ ρ, x ∈ G.ribbonPoints ρ) :
    ∃ ρ, Γ ⊆ G.ribbonPoints ρ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ρ, hρ⟩ := h x hx
  refine ⟨ρ, fun y hy => ?_⟩
  by_contra hyρ
  have hd := isPreconnected_iff_subset_of_disjoint_closed.1 hc (Γ ∩ G.ribbonPoints ρ)
    (⋃ ρ' ∈ {ρ' | ρ' ≠ ρ}, Γ ∩ G.ribbonPoints ρ') (isClosed_inter_ribbonPoints hΓ h ρ)
    (Set.Finite.isClosed_biUnion (toFinite _) fun ρ' _ => isClosed_inter_ribbonPoints hΓ h ρ')
    (fun z hz => ?_) ?_
  · rcases hd with hd | hd
    · exact hyρ (hd hy).2
    · obtain ⟨ρ', hne, -, hx'⟩ := mem_iUnion₂.1 (hd hx)
      exact hne (eq_of_mem_ribbonPoints hx' hρ)
  · obtain ⟨ρ', hz'⟩ := h z hz
    by_cases e : ρ' = ρ
    · exact Or.inl ⟨hz, e ▸ hz'⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨ρ', e, hz, hz'⟩)
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨ρ', hne, -, hz'⟩ := mem_iUnion₂.1 hz.2.2
    exact hne (eq_of_mem_ribbonPoints hz' hz.2.1.2)

/-- **A connected part of a ribbon that contains both ends is the whole ribbon**, if no end is
free. -/
theorem ribbonPoints_subset {ρ : Fin G.diagram.graph.ribbons}
    (hfree : ∀ e, ¬G.diagram.graph.IsFree (ρ, e)) {Γ : Set W.carrier}
    (hc : _root_.IsPreconnected Γ) (hsub : Γ ⊆ G.ribbonPoints ρ) {h : G.nhd.Nonempty}
    (hann : G.diagram.graph.annular ρ = false)
    (he : ∀ e, G.chart h (G.diagram.strand ρ (level e)) ∈ Γ) : G.ribbonPoints ρ ⊆ Γ := by
  have hcube : ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube := fun u hu =>
    G.diagram.strand_mem_openCube ρ u hu fun e he' => (hfree e he').elim
  have hnhd : ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ G.nhd := fun u hu =>
    G.support_subset_nhd ⟨G.diagram.strand_mem_support _ hu, hcube u hu⟩
  have hcont : ContinuousOn (fun u => G.chart h (G.diagram.strand ρ u)) (Icc 0 1) :=
    (G.contMDiffOn_chart h).continuousOn.comp (G.diagram.strand_contDiff ρ).continuous.continuousOn
      hnhd
  have hinj : InjOn (fun u => G.chart h (G.diagram.strand ρ u)) (Icc 0 1) := fun u hu u' hu' e =>
    (G.diagram.strand_injective _ _ _ _ hu hu' (G.injOn_chart h (hnhd u hu)
      (hnhd u' hu') e)).2.resolve_right fun h => by simp [hann] at h
  rintro _ ⟨h', u, hu, -, rfl⟩
  by_contra hu'
  have hcl : ∀ a b, Icc a b ⊆ Icc (0 : ℝ) 1 →
      IsClosed ((fun u => G.chart h (G.diagram.strand ρ u)) '' Icc a b) := fun a b hab =>
    (isCompact_Icc.image_of_continuousOn (hcont.mono hab)).isClosed
  have hl : Icc 0 u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hu.2
  have hr : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hu.1
  have hcov : Γ ⊆ (fun u => G.chart h (G.diagram.strand ρ u)) '' Icc 0 u ∪
      (fun u => G.chart h (G.diagram.strand ρ u)) '' Icc u 1 := fun x hx => by
    obtain ⟨-, v, hv, -, rfl⟩ := hsub hx
    rcases le_total v u with hvu | hvu
    · exact Or.inl ⟨v, ⟨hv.1, hvu⟩, rfl⟩
    · exact Or.inr ⟨v, ⟨hvu, hv.2⟩, rfl⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc _ _ (hcl 0 u hl) (hcl u 1 hr) hcov
    (eq_empty_of_forall_notMem fun x ⟨hxΓ, ⟨v, hv, e⟩, v', hv', e'⟩ => by
      have hvv : v' = v := hinj (hr hv') (hl hv) (e'.trans e.symm)
      have hvu : v = u := le_antisymm hv.2 (hvv ▸ hv'.1)
      exact hu' ((hvu ▸ e : G.chart h (G.diagram.strand ρ u) = x) ▸ hxΓ)) with hd | hd
  · obtain ⟨v, hv, e⟩ := hd (he true)
    have hv1 : v = 1 := hinj (hl hv) (right_mem_Icc.2 zero_le_one) e
    have hu1 : u = 1 := le_antisymm hu.2 (hv1 ▸ hv.2)
    exact hu' (hu1 ▸ he true)
  · obtain ⟨v, hv, e⟩ := hd (he false)
    have hv0 : v = 0 := hinj (hr hv) (left_mem_Icc.2 zero_le_one) e
    have hu0 : u = 0 := le_antisymm (hv0 ▸ hv.1) hu.1
    exact hu' (hu0 ▸ he false)

/-- A graph with the colours `χ`, which are the old ones at the free ends. -/
def recolour (G : CobordismGraph (S := S) (S' := S') W) (χ : G.diagram.graph.Colouring C)
    (h : ∀ b, G.diagram.graph.IsFree b → χ.ribbon b.1 = G.diagram.colouring.ribbon b.1) :
    CobordismGraph (S := S) (S' := S') W :=
  (DecoratedCobordism.recolour ⟨W, G, 0⟩ χ h).graph

/-- **The coloured points of a graph with other colours.** -/
theorem mem_figure_recolour_iff {χ : G.diagram.graph.Colouring C}
    {h : ∀ b, G.diagram.graph.IsFree b → χ.ribbon b.1 = G.diagram.colouring.ribbon b.1}
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    z ∈ (G.recolour χ h).figure.1 ↔ ∃ ρ, z.1 ∈ G.ribbonPoints ρ ∧ z.2.2.2 = χ.ribbon ρ ∧
      ⟨z.1, z.2.1, z.2.2.1, G.diagram.colouring.ribbon ρ⟩ ∈ G.figure.1 := by
  rw [mem_figure_fst_iff]
  constructor
  · rintro ⟨hn, _, ⟨ρ, u, hu, a, ha, b, hb, c, rfl⟩, hcube, rfl⟩
    exact ⟨ρ, ⟨hn, u, hu, hcube, rfl⟩, rfl, (G.mem_figure_fst_iff _).2
      ⟨hn, _, ⟨ρ, u, hu, a, ha, b, hb, c, rfl⟩, hcube, rfl⟩⟩
  · rintro ⟨ρ, hρ, hz, hm⟩
    obtain ⟨hn, _, ⟨ρ', u, hu, a, ha, b, hb, c, rfl⟩, hcube, e⟩ := (G.mem_figure_fst_iff _).1 hm
    obtain rfl := eq_of_mem_ribbonPoints ⟨hn, u, hu, hcube, congrArg Sigma.fst e⟩ hρ
    obtain ⟨x, v, w, V⟩ := z
    obtain rfl : V = χ.ribbon ρ' := hz
    exact ⟨hn, _, ⟨ρ', u, hu, a, ha, b, hb, c, rfl⟩, hcube,
      congrArg (fun z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × C => (⟨z.1, z.2.1, z.2.2.1, χ.ribbon ρ'⟩ :
          Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) e⟩

/-- A part of a graph that is drawn along some ribbons, with other colours. -/
theorem part_recolour_fst {χ : G.diagram.graph.Colouring C}
    {h : ∀ b, G.diagram.graph.IsFree b → χ.ribbon b.1 = G.diagram.colouring.ribbon b.1}
    {K : Set W.carrier} {φ : ℝ × ℝ × ℝ → W.carrier} {ι : Type*}
    {A : ι → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {r : ι → Fin G.diagram.graph.ribbons}
    {D D' : Figure C} (hD : ∀ z, z ∈ D.1 ↔
      ∃ i, (z.1, z.2.1, z.2.2.1) ∈ A i ∧ z.2.2.2 = G.diagram.colouring.ribbon (r i))
    (hD' : ∀ z, z ∈ D'.1 ↔ ∃ i, (z.1, z.2.1, z.2.2.1) ∈ A i ∧ z.2.2.2 = χ.ribbon (r i))
    (hA : ∀ i, φ '' (Prod.fst '' A i) ⊆ G.ribbonPoints (r i))
    (hK : ManifoldFigure.part G.figure K = Figure.image (𝓡∂ (2 + 1)) φ D) :
    (ManifoldFigure.part (G.recolour χ h).figure K).1 = (Figure.image (𝓡∂ (2 + 1)) φ D').1 := by
  have hA' {i w} (hw : w ∈ A i) : φ w.1 ∈ G.ribbonPoints (r i) :=
    hA i (mem_image_of_mem _ (mem_image_of_mem _ hw))
  have hK' := congrArg Prod.fst hK
  ext z
  constructor
  · rintro ⟨hz, hzK⟩
    obtain ⟨ρ, hρ, hV, hm⟩ := (mem_figure_recolour_iff z).1 hz
    obtain ⟨w, hw, e⟩ := hK'.subset ⟨hm, hzK⟩
    obtain ⟨i, hi, -⟩ := (hD w).1 hw
    obtain rfl := eq_of_mem_ribbonPoints hρ (mem_of_eq_of_mem (congrArg Sigma.fst e).symm (hA' hi))
    obtain ⟨x, v, n, V⟩ := z
    obtain rfl : V = χ.ribbon (r i) := hV
    exact ⟨(w.1, w.2.1, w.2.2.1, χ.ribbon (r i)), (hD' _).2 ⟨i, hi, rfl⟩,
      congrArg (fun z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × C => (⟨z.1, z.2.1, z.2.2.1, χ.ribbon (r i)⟩ :
          Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) e⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi, hV⟩ := (hD' w).1 hw
    obtain ⟨h₁, h₂⟩ := hK'.superset (mem_image_of_mem _
      ((hD (w.1, w.2.1, w.2.2.1, G.diagram.colouring.ribbon (r i))).2 ⟨i, hi, rfl⟩))
    exact ⟨(mem_figure_recolour_iff _).2 ⟨r i, hA' hi, hV, h₁⟩, h₂⟩

/-- A part of a graph whose ribbons keep their colours. -/
theorem part_recolour_fst_of_eq {χ : G.diagram.graph.Colouring C}
    {h : ∀ b, G.diagram.graph.IsFree b → χ.ribbon b.1 = G.diagram.colouring.ribbon b.1}
    {K : Set W.carrier} (hK : ∀ ρ, (G.ribbonPoints ρ ∩ K).Nonempty →
      χ.ribbon ρ = G.diagram.colouring.ribbon ρ) :
    (ManifoldFigure.part (G.recolour χ h).figure K).1 = (ManifoldFigure.part G.figure K).1 := by
  ext z
  refine and_congr_left fun hz => (mem_figure_recolour_iff z).trans ⟨?_, fun hm => ?_⟩
  · rintro ⟨ρ, hρ, hV, hm⟩
    rwa [← hK ρ ⟨_, hρ, hz⟩, ← hV] at hm
  · obtain ⟨hn, _, ⟨ρ, u, hu, a, ha, b, hb, c, rfl⟩, hcube, rfl⟩ := (G.mem_figure_fst_iff _).1 hm
    exact ⟨ρ, ⟨hn, u, hu, hcube, rfl⟩, (hK ρ ⟨_, ⟨hn, u, hu, hcube, rfl⟩, hz⟩).symm, hm⟩

end DGGPR.CobordismGraph

end
