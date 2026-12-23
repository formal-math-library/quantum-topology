/-
An end of a crossing on the rim is cut off by maps inside the disc.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Assembly
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Class
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Drawn
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Map

/-!
# Rim steps

A crossing in the disc with an end on the rim is cut on the leg of its ladder there, and the point
of the cut then slides onto the segment.  The map of the cut and that of the slide are inside the
disc, and their composite has the class of the comparison with the drawing that has the same
chart.  So comparisons of adapted drawings of one slice are tangle maps.

## Main results

* `FloerLinks.LocalMaps.hasRimSteps`: one end on the rim is cut off.
* `FloerLinks.LocalMaps.hasLocalComparisons`: **adapted drawings of one slice are compared by
  tangle maps.**
-/

noncomputable section

open Set GlFoam FoamCat FloerLinks.TraceMatching

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {L : Canon.Link}

/-- Drawings with one chart have the same free points. -/
theorem freeSupport_eq_of_chart {A B : Drawn L} (h : B.chart = A.chart) :
    freeSupport B.diagram = freeSupport A.diagram := by
  have e := image_freeSupport_eq B.draws A.draws
  rwa [h, image_eq_image A.chart.injective] at e

/-- **Rim steps.**  An end on the rim of a crossing in the disc is cut off, with maps there and
back that are the comparisons. -/
theorem hasRimSteps (N : ℕ) : HasRimSteps N := by
  intro L hL A U m hA hrim hne
  obtain ⟨⟨c, k⟩, hc, hk, ha⟩ := hne
  obtain ⟨η, hη, hmap⟩ := InnerMoves.exists_legCut_map hA hc k N
  obtain ⟨A', v, B, s, s', hcut, hv, hA', hrim', hap', hchart, hB, hrimB, hcard, hch, hs, hs',
    hch', hss⟩ := InnerMoves.exists_legCut_drawn hA hrim hc hk ha hη
  obtain ⟨ψ, χ, f, g, hψ, hχ, hf, hfm, hg, hgm⟩ := hmap A' v hcut hv hA'
  refine ⟨B, hchart, hB, hrimB, hcard, ?_⟩
  have hfree := freeSupport_eq_of_chart hchart
  have hid : ∀ x, B.chart.symm (A.chart x) = x ∧ A.chart.symm (B.chart x) = x := fun x => by
    simp [hchart]
  -- the traces of the two chains
  obtain ⟨-, -, ⟨hsc, hsm⟩, ω₁, ⟨f₁, H₁, σ₁, hf₁, hH₁, e₁, -⟩, hω₁⟩ :=
    hch.exists_isTraced (hA'.symm.trans hA') hrim' N
  obtain ⟨-, -, ⟨hs'c, hs'm⟩, ω₂, ⟨g₂, H₂, σ₂, hg₂, hH₂, e₂, -⟩, hω₂⟩ :=
    hch'.exists_isTraced (hB.symm.trans hB) hrimB N
  -- those of the comparisons
  obtain ⟨φ, hφ⟩ := (hasComparisons N).exists_comparison hL A B
  obtain ⟨ω₀, σ₀, G₀, hG₀, hω₀, -⟩ := exists_follower hφ
  obtain ⟨φ', hφ'⟩ := (hasComparisons N).exists_comparison hL B A
  obtain ⟨ω₀', σ₀', G₀', hG₀', hω₀', -⟩ := exists_follower hφ'
  have hfol : ∀ {P Q : Drawn L} {ω : PlaneIsotopy}, Follows P Q ω → P.chart = Q.chart →
      ∀ x ∈ plainSupport P.diagram, JoinedIn (freeSupport P.diagram) x (ω.toFun 1 x) := by
    intro P Q ω h he x hx
    obtain ⟨p, hp⟩ := h x hx
    refine ⟨(p.map P.chart.symm.continuous).cast (P.chart.symm_apply_apply x).symm
      (by rw [← he, P.chart.symm_apply_apply]), fun t => ?_⟩
    obtain ⟨z, hz, hzt⟩ := hp t
    show P.chart.symm (p t) ∈ freeSupport P.diagram
    rwa [← hzt, Homeomorph.symm_apply_apply]
  have hplain : plainSupport A.diagram ⊆ plainSupport A' := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    obtain ⟨e', he', heq⟩ := hcut.plain.superset (mem_insert_of_mem _ ⟨e, he, rfl⟩)
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    exact mem_iUnion₂.2 ⟨e', he', h₁ ▸ h₂ ▸ hxe⟩
  have hmapsTo : ∀ {D E : DrawnDiagram} {ω : PlaneIsotopy}
      {σ : Fin D.numCrossings ≃ Fin E.numCrossings} {F : GradedChainMap N D E 0},
      IsTraceMap ω σ F → MapsTo (ω.toFun 1) (plainSupport D) (plainSupport E) :=
    fun hF x hx => hF.plain ▸ mem_image_of_mem _ hx
  -- the maps of the leg cut are those of traces
  obtain ⟨ωG, hωG, G, hG, -⟩ := hG₀.trans hH₂
  obtain ⟨ωG', hωG', G', hG', -⟩ := hH₁.trans hG₀'
  have hGfol : ∀ x ∈ plainSupport A.diagram, JoinedIn (freeSupport A') (ωG.toFun 1 x) x := by
    intro x hx
    rw [hωG]
    have h₀ := hfol hω₀ hchart.symm x hx
    refine ((hω₂ _ (hmapsTo hG₀ hx)).trans ?_).trans (hs' x hx)
    exact (h₀.symm.map_continuousOn (hs'c.mono fun y hy => hfree ▸ hy)).mono
      (image_subset_iff.2 fun y hy => hs'm (hfree ▸ hy))
  have hG'fol : ∀ x ∈ plainSupport A.diagram,
      JoinedIn (freeSupport A.diagram) (ωG'.toFun 1 x) x := by
    intro x hx
    rw [hωG']
    have h₁ : JoinedIn (freeSupport B.diagram) (ω₁.toFun 1 x) x :=
      (hω₁ x (hplain hx)).trans (hs x hx)
    exact hfree ▸ ((hfol hω₀' hchart _ (hmapsTo hH₁ (hplain hx))).symm.trans h₁)
  have ef : FoamKom.homMk (X := A.kom N) (Y := (⟨A'⟩ : FoamKom N)) f =
      FoamKom.homMk (X := A.kom N) (Y := (⟨A'⟩ : FoamKom N)) G :=
    FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq rfl fun i =>
      (InnerMoves.toFun_eq_of_legCut A.apart hap' hcut hψ hχ hfm hgm hG hGfol hG' hG'fol i).1)
  have eg : FoamKom.homMk (X := (⟨A'⟩ : FoamKom N)) (Y := A.kom N) g =
      FoamKom.homMk (X := (⟨A'⟩ : FoamKom N)) (Y := A.kom N) G' :=
    FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq rfl fun i =>
      (InnerMoves.toFun_eq_of_legCut A.apart hap' hcut hψ hχ hfm hgm hG hGfol hG' hG'fol i).2)
  refine ⟨⟨FoamKom.compose f f₁, hf.compose hf₁ hrim', ?_⟩,
    FoamKom.compose g₂ g, hg₂.compose hg hrim', ?_⟩
  · obtain ⟨ω, hω, H, hH, e⟩ := hG.trans hH₁
    have key : FoamKom.homMk (X := A.kom N) (Y := B.kom N) (FoamKom.compose f f₁) =
        FoamKom.homMk (X := A.kom N) (Y := B.kom N) H := by
      rw [e, ← ef, ← e₁]
      exact FoamKom.homMk_compose (X := A.kom N) (Y := (⟨A'⟩ : FoamKom N)) (Z := B.kom N) f f₁
    rw [key]
    refine isComparison_of_follows hL hH (follows_of_joinedIn fun x hx => ?_)
    rw [hω, (hid x).1]
    refine ((hω₁ _ (hmapsTo hG hx)).trans ?_).trans (hs x hx)
    exact ((hGfol x hx).map_continuousOn hsc).mono (image_subset_iff.2 hsm)
  · obtain ⟨ω, hω, H, hH, e⟩ := hH₂.trans hG'
    have key : FoamKom.homMk (X := B.kom N) (Y := A.kom N) (FoamKom.compose g₂ g) =
        FoamKom.homMk (X := B.kom N) (Y := A.kom N) H := by
      rw [e, ← eg, ← e₂]
      exact FoamKom.homMk_compose (X := B.kom N) (Y := (⟨A'⟩ : FoamKom N)) (Z := A.kom N) g₂ g
    rw [key]
    refine isComparison_of_follows hL hH (follows_of_joinedIn fun x hx => ?_)
    rw [hω, hωG', (hid x).2]
    have hx' := hmapsTo hH₂ hx
    have h₁ : JoinedIn (freeSupport B.diagram) (ω₁.toFun 1 (ω₂.toFun 1 x)) x :=
      ((hω₁ _ hx').trans (((hω₂ x hx).map_continuousOn hsc).mono (image_subset_iff.2 hsm))).trans
        (hss x (plainSupport_subset_freeSupport hx))
    exact hfree ▸ ((hfol hω₀' hchart _ (hmapsTo hH₁ hx')).symm.trans h₁)

/-- **Adapted drawings of one slice are compared by tangle maps.** -/
theorem hasLocalComparisons (hN : 2 ≤ N) : HasLocalComparisons N :=
  hasLocalComparisons_of_rimSteps hN (hasRimSteps N)

end FloerLinks.LocalMaps

end
