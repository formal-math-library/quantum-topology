/-
Joining the components of the surface of a link by handles.
-/
import Canon.Bridge.Proofs.Virtual.StableClasses
import Canon.Lemmas.Links3.Proofs.Virtual.SurfaceLinks
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Handle
import Canon.Lemmas.Skein.FillPunctures.Push
import Canon.Lemmas.Virtual.StablePairs

/-!
# A link on a disconnected surface

A handle between two components of the surface of a link, off the projection, is undone by a
destabilisation.  It lowers the Euler characteristic by two and joins the two components, so the
total genus, half of twice the number of components less the Euler characteristic, is kept.  Hence
every link in a thickened surface is stably equivalent to one on a connected surface of no larger
total genus.

## Main results

* `Checks.VirtualGenus.exists_connectedSpace_le`.
-/

noncomputable section

open Set Function Canon Virtual.SurfaceLink
open Published3.Links.SurfaceLink (official isModelledBy_official)
open scoped Manifold ContDiff

namespace Checks.VirtualGenus

/-- If a compact space less a connected set lies as an open subset in a space of which it misses
points of two components, then the latter has more components. -/
theorem card_connectedComponents_lt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [LocallyConnectedSpace X] [T2Space Y]
    [Finite (ConnectedComponents Y)] (g : OpenPartialHomeomorph X Y) (hs : IsConnected g.sourceᶜ)
    {x y : Y} (hx : x ∉ g.target) (hy : y ∉ g.target) (hxy : x ∉ connectedComponent y) :
    Nat.card (ConnectedComponents X) < Nat.card (ConnectedComponents Y) := by
  classical
  obtain ⟨c, hc⟩ := hs.nonempty
  -- a component that misses the connected set is a component of the other space
  have hsource : ∀ z : X, (z : ConnectedComponents X) ≠ c → connectedComponent z ⊆ g.source :=
    fun z hz w hw => by
      by_contra hw'
      exact hz ((ConnectedComponents.coe_eq_coe'.2 hw).symm.trans (ConnectedComponents.coe_eq_coe'.2
        (hs.isPreconnected.subset_connectedComponent hc hw')))
  have himage : ∀ z : X, (z : ConnectedComponents X) ≠ c →
      connectedComponent (g z) ⊆ g '' connectedComponent z := fun z hz =>
    IsClopen.connectedComponent_subset
      ⟨(isClosed_connectedComponent.isCompact.image_of_continuousOn
        (g.continuousOn.mono (hsource z hz))).isClosed,
        g.isOpen_image_of_subset_source isOpen_connectedComponent (hsource z hz)⟩
      (mem_image_of_mem _ mem_connectedComponent)
  have hout : ∀ C : ConnectedComponents X, ((C.out : X) : ConnectedComponents X) = C :=
    Quotient.out_eq
  have hoff : ∀ C : ConnectedComponents X, C ≠ c → ∀ w ∉ g.target,
      (w : ConnectedComponents Y) ≠ g C.out := fun C hC w hw h => by
    obtain ⟨z, hz, rfl⟩ := himage C.out (by rwa [hout]) (ConnectedComponents.coe_eq_coe'.1 h)
    exact hw (g.map_source (hsource C.out (by rwa [hout]) hz))
  let F : Option (ConnectedComponents X) → ConnectedComponents Y := fun o =>
    o.elim x fun C => if C = c then y else g C.out
  have hF : Injective F := by
    have h1 : F (some c) = y := if_pos rfl
    have h2 : ∀ C : ConnectedComponents X, C ≠ c → F (some C) = g C.out := fun C hC => if_neg hC
    have h3 : (x : ConnectedComponents Y) ≠ y := fun h => hxy (ConnectedComponents.coe_eq_coe'.1 h)
    have h4 : ∀ C : ConnectedComponents X, F none ≠ F (some C) := fun C h => by
      by_cases hC : C = c
      · exact h3 (h.trans (hC ▸ h1))
      · exact hoff C hC x hx (h.trans (h2 C hC))
    rintro (_ | C) (_ | D) h
    · rfl
    · exact absurd h (h4 D)
    · exact absurd h.symm (h4 C)
    · by_cases hC : C = c <;> by_cases hD : D = c
      · rw [hC, hD]
      · rw [hC, h1, h2 D hD] at h
        exact absurd h (hoff D hD y hy)
      · rw [hD, h1, h2 C hC] at h
        exact absurd h.symm (hoff C hC y hy)
      · rw [h2 C hC, h2 D hD] at h
        obtain ⟨z, hz, hz'⟩ := himage D.out (by rwa [hout]) (ConnectedComponents.coe_eq_coe'.1 h)
        rw [g.injOn (hsource D.out (by rwa [hout]) hz)
          (hsource C.out (by rwa [hout]) mem_connectedComponent) hz'] at hz
        rw [← hout C, ← hout D, ConnectedComponents.coe_eq_coe'.2 hz]
  have : Finite (ConnectedComponents X) := inferInstance
  exact Nat.lt_of_succ_le (Finite.card_option.symm.trans_le (Nat.card_le_card_of_injective F hF))

/-- Every component of the surface of a link has a point off the projection. -/
theorem exists_mem_connectedComponent_notMem (L : LinkInThickenedSurface) (x : L.surface.carrier) :
    ∃ y ∈ connectedComponent x, y ∉ L.link.shadowImage := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.surface.carrier
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (L.link.shadow i) := fun i =>
    contMDiff_fst.comp (L.link.isFamily.smooth i)
  have hp : ∀ i, Periodic (L.link.shadow i) 1 := fun i => (L.link.isFamily.periodic i).comp Prod.fst
  have hd : Dense (⋂ i, (range (L.link.shadow i))ᶜ) := dense_iInter_of_isOpen
    (fun i => ((hp i).compact_of_continuous one_ne_zero (hs i).continuous).isClosed.isOpen_compl)
    fun i => interior_eq_empty_iff_dense_compl.1
      (Manifold.interior_range_eq_empty_of_contMDiff (by simp) (hs i))
  obtain ⟨y, hy, hy'⟩ := hd.inter_open_nonempty _ isOpen_connectedComponent
    ⟨x, mem_connectedComponent⟩
  exact ⟨y, hy, by simpa [SurfaceLink.shadowImage] using hy'⟩

/-- A link has the Gauss diagrams of its destabilisations. -/
theorem isGaussDiagramOf_of_isVerticalDestabilisation {P Q : Virtual.SurfaceLink}
    {L M : LinkInThickenedSurface} (h : P.IsVerticalDestabilisation Q) (hP : P.IsModelledBy L)
    (hQ : Q.IsModelledBy M) {G : Canon.GaussDiagram} (hG : G.IsGaussDiagramOf M.link) :
    G.IsGaussDiagramOf L.link := by
  obtain ⟨C, -, -, k, hn, hC, -, hs, -, ho, hM⟩ := h.exists_partialDiffeomorph hP hQ
  have hmem : ∀ i t, L.link.shadow i t ∈ k.source := fun i t => hs ▸ fun hi =>
    disjoint_left.1 hC hi (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hL : ∀ i t, L.link.curve (Fin.cast hn.symm i) t =
      (k.symm (M.link.curve i t).1, (M.link.curve i t).2) := fun i t => by
    have e := hM (Fin.cast hn.symm i) t
    rw [Fin.cast_cast, Fin.cast_eq_self] at e
    rw [e]
    exact Prod.ext (k.left_inv (hmem _ _)).symm rfl
  refine hG.map k.open_target (iUnion_subset fun i => ?_) k.contMDiffOn_invFun k.symm.injOn
    (fun _ hy => preservesOrientationAt_symm k (hs ▸ ho) hy) (finCongr hn.symm)
    (fun _ => CircleReparam.id) hL
  rintro _ ⟨t, rfl⟩
  have e := congrArg Prod.fst (hM (Fin.cast hn.symm i) t)
  rw [Fin.cast_cast, Fin.cast_eq_self] at e
  exact (show M.link.shadow i t = _ from e) ▸ k.map_source (hmem _ _)

/-- A link on a disconnected surface is a destabilisation of one on a surface with fewer components,
which has its Gauss diagrams. -/
theorem exists_isDestabilisation_lt (L : LinkInThickenedSurface) {x y : L.surface.carrier}
    (hxy : x ∉ connectedComponent y) : ∃ M : LinkInThickenedSurface, M.IsDestabilisation L ∧
      (∀ G : Canon.GaussDiagram, G.IsGaussDiagramOf L.link → G.IsGaussDiagramOf M.link) ∧
      Nat.card (ConnectedComponents M.surface.carrier) <
        Nat.card (ConnectedComponents L.surface.carrier) := by
  obtain ⟨x', hx', hxL⟩ := exists_mem_connectedComponent_notMem L x
  obtain ⟨y', hy', hyL⟩ := exists_mem_connectedComponent_notMem L y
  have hxy' : x' ∉ connectedComponent y' := fun h => hxy <| by
    rw [connectedComponent_eq hy', connectedComponent_eq h, ← connectedComponent_eq hx']
    exact mem_connectedComponent
  have hm := isModelledBy_official L.meets_component
  obtain ⟨P, c, g, hn, hcut, hc, hl, -, hxg, hyg⟩ := FurtherNotions.StableSurfaceLink.exists_handle
    (official L.link L.meets_component) L.link.isCompact_shadowImage.isClosed
    (fun i t => mem_iUnion.2 ⟨i, (2 * Real.pi)⁻¹ * t, rfl⟩) hxL hyL
    (fun h => hxy' (h ▸ mem_connectedComponent))
  obtain ⟨M, hM⟩ := P.exists_isModelledBy
  have hPL : P.IsVerticalDestabilisation (official L.link L.meets_component) :=
    ⟨c, g, hn, hcut, hc, hl⟩
  refine ⟨M, hPL.isDestabilisation_models hM hm, fun G hG =>
    isGaussDiagramOf_of_isVerticalDestabilisation hPL hM hm hG, ?_⟩
  obtain ⟨e, -⟩ := hM
  have : CompactSpace M.surface.carrier := M.surface.compactSpace
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.surface.carrier
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.surface.carrier
  let k : OpenPartialHomeomorph M.surface.carrier L.surface.carrier :=
    e.symm.toHomeomorph.transOpenPartialHomeomorph g.toOpenPartialHomeomorph
  refine card_connectedComponents_lt k ?_ hxg hyg hxy'
  have hs : (e.symm.toHomeomorph ⁻¹' g.source)ᶜ = e.symm.toHomeomorph ⁻¹' c.carrier := by
    rw [← preimage_compl, hcut.1, compl_compl]
  refine hs ▸ (e.symm.toHomeomorph.isConnected_preimage).2 ⟨⟨c 0 0, ?_⟩, ?_⟩
  · exact mem_iUnion_of_mem 0 (mem_range_self 0)
  · exact Virtual.isPreconnected_carrier_of_one c

/-- Every link in a thickened surface is stably equivalent to one with the same Gauss diagrams on a
connected surface of no larger total genus. -/
theorem exists_connectedSpace_le (L : LinkInThickenedSurface) [Nonempty L.surface.carrier] :
    ∃ L₁ : LinkInThickenedSurface, ConnectedSpace L₁.surface.carrier ∧ L.IsStablyEquivalent L₁ ∧
      (∀ G : Canon.GaussDiagram, G.IsGaussDiagramOf L.link → G.IsGaussDiagramOf L₁.link) ∧
      2 - L₁.eulerChar ≤
        2 * (Nat.card (ConnectedComponents L.surface.carrier) : ℤ) - L.eulerChar := by
  induction hn : Nat.card (ConnectedComponents L.surface.carrier) using Nat.strong_induction_on
    generalizing L with | _ n ih =>
  by_cases hc : ∃ x y : L.surface.carrier, x ∉ connectedComponent y
  · obtain ⟨x, y, hxy⟩ := hc
    obtain ⟨M, hM, hG, hlt⟩ := exists_isDestabilisation_lt L hxy
    have hχ := L.hasEulerChar_eulerChar.unique (hM.hasEulerChar_add_two M.hasEulerChar_eulerChar)
    have : Nonempty M.surface.carrier := ⟨hM.choose 0⟩
    obtain ⟨L₁, hc₁, hs₁, hG₁, hle⟩ := ih _ (hn ▸ hlt) M rfl
    refine ⟨L₁, hc₁, .trans _ _ _ (.symm _ _ (.rel _ _ (.inr (.inr hM)))) hs₁,
      fun G h => hG₁ G (hG G h), ?_⟩
    omega
  · push Not at hc
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.surface.carrier
    have : Finite (ConnectedComponents L.surface.carrier) := inferInstance
    have : 0 < Nat.card (ConnectedComponents L.surface.carrier) := Nat.card_pos
    have : PreconnectedSpace L.surface.carrier := preconnectedSpace_iff_connectedComponent.2
      fun y => eq_univ_of_forall fun x => hc x y
    refine ⟨L, ⟨inferInstance⟩, .refl _, fun _ h => h, ?_⟩
    omega

end Checks.VirtualGenus

end
