/-
Round flat events are shaped sequences.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.MorsePosition
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Redrawing
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Stages
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Still
import Canon.Lemmas.FloerLinks.TangleMaps.Middle

/-!
# Round flat events split

A round flat event is isotopic, fixing what lies off a compact set inside the disc, to a stack of
stages.  Each stage is a shaped sequence over the disc from any drawing adapted to it to some
drawing of the next link, so their stack is one, and after a last redrawing it has the shape of
the event, hence the same map.

## Main results

* `FloerLinks.EventValues.IsStaged.exists_shapedMovie`: staged cobordisms are shaped.
* `FloerLinks.EventValues.IsRoundFlat.isMorseMovie_of_staged`: round flat events with stages.
* `FloerLinks.EventValues.IsRoundFlat.isMorseMovie`: **round flat events split**.
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {o c : ℝ × ℝ} {ρ r : ℝ} {V : Set (ℝ × ℝ)} {z₀ : ℝ}
  {n m : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **A stage with one critical point is shaped** from any drawing adapted to the disc to some
drawing of the next link. -/
theorem exists_criticalMovie (hN : 2 ≤ N) {d : ℤ} {c' : ℝ × ℝ} {r' : ℝ}
    {S : Knot.LinkCobordism K L} (hρ : 0 < ρ) (hV : IsCompact V) (hVc : V ⊆ Canon.openRoundDisc c r)
    (hr : r ≠ 0) (hS : IsFlatOver S V z₀) (hone : IsOneCritical V d c' r' S)
    (hslab : d = -1 → ∃ (t ε : ℝ) (w θ : ℝ → ℝ), MorseFlat.IsSaddleSlab
      (MorseFlat.translated S (MorseFlat.centring c' z₀)).toSlab t ε r' w θ)
    (D : DrawnDiagram) (hu : D.IsUncoloured) (ha : CrossingsApart D)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws D K h)
    (hA : AgreeOutside D D (Canon.roundDisc o ρ) D.numCrossings)
    (hrim : TouchesRimAtEnds D (Canon.roundDisc o ρ))
    (himg : h '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hclean : K.toPeriodOne.HasCleanRim c r)
    (hP : ∃ P : Diagram.PlaneDiagram m, P.IsProjectionOf L) :
    ∃ (D' : DrawnDiagram) (hu' : D'.IsUncoloured) (ha' : CrossingsApart D')
      (h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd' : Draws D' L h'),
      AgreeOutside D D' (Canon.roundDisc o ρ) D.numCrossings ∧
      D'.numCrossings = D.numCrossings ∧ TouchesRimAtEnds D' (Canon.roundDisc o ρ) ∧
      EqOn h' h (interior (Canon.roundDisc o ρ))ᶜ ∧
      IsShapedMovie N k (Canon.roundDisc o ρ) (Canon.roundDisc c r) ⟨D, hu, ha, n, K, h, hd⟩
        ⟨D', hu', ha', m, L, h', hd'⟩ S := by
  obtain ⟨D₁, hu₁, ha₁, h₁, hd₁, D₂, hu₂, ha₂, h₂, hd₂, hA₁, hm₁, hrim₁, heq₁, hA₂, hm₂, hrim₂,
    heq₂, hmov₂⟩ := exists_criticalShaped (N := N) (k := k) hN hρ hV hVc hr hS hone hslab D hu ha h
      hd hA hrim himg hclean hP
  let X : DrawnLink := ⟨D, hu, ha, n, K, h, hd⟩
  have hmov₁ := isShapedMovie_redrawing (N := N) (k := k) (X := X) hρ D₁ hu₁ ha₁ h₁ hd₁ hA₁ hm₁
    hrim hrim₁ himg heq₁.symm hclean
  refine ⟨D₂, hu₂, ha₂, h₂, hd₂, hA₂, hm₂, hrim₂, heq₂, ?_⟩
  obtain ⟨a, b, hab⟩ := exists_relHomeomorph_cylinder_stack (X := X)
    (Y := ⟨D₂, hu₂, ha₂, m, L, h₂, hd₂⟩) hS hV.isClosed hVc hr
    (Z := h '' rimPoints D (Canon.roundDisc o ρ)) (disjoint_left.2 fun y hy hy' => by
      obtain ⟨q, hq, rfl⟩ := hy
      rw [← himg, ← h.image_interior] at hy'
      exact rimPoints_subset hq (h.injective.mem_set_image.1 hy'))
  exact (hmov₁.comp hmov₂ (TangleMaps.sharesRim_of_touchesRimAtEnds hA₁ hrim₁)).congr
    (Knot.LinkCobordism.isotopic_cylinder_stack S) hab

/-- **Staged cobordisms are shaped sequences** over the disc, from any drawing adapted to it to
some drawing of the last link. -/
theorem IsStaged.exists_shapedMovie (hN : 2 ≤ N) {S : Knot.LinkCobordism K L}
    (hS : IsStaged V z₀ S) (hρ : 0 < ρ) (hV : IsCompact V) (hVc : V ⊆ Canon.openRoundDisc c r)
    (hr : r ≠ 0)
    (D : DrawnDiagram) (hu : D.IsUncoloured) (ha : CrossingsApart D)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws D K h)
    (hA : AgreeOutside D D (Canon.roundDisc o ρ) D.numCrossings)
    (hrim : TouchesRimAtEnds D (Canon.roundDisc o ρ))
    (himg : h '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hclean : K.toPeriodOne.HasCleanRim c r)
    (hP : ∃ P : Diagram.PlaneDiagram m, P.IsProjectionOf L) :
    ∃ (D' : DrawnDiagram) (hu' : D'.IsUncoloured) (ha' : CrossingsApart D')
      (h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd' : Draws D' L h'),
      AgreeOutside D D' (Canon.roundDisc o ρ) D.numCrossings ∧
      D'.numCrossings = D.numCrossings ∧ TouchesRimAtEnds D' (Canon.roundDisc o ρ) ∧
      EqOn h' h (interior (Canon.roundDisc o ρ))ᶜ ∧
      IsShapedMovie N k (Canon.roundDisc o ρ) (Canon.roundDisc c r) ⟨D, hu, ha, n, K, h, hd⟩
        ⟨D', hu', ha', m, L, h', hd'⟩ S := by
  induction hS generalizing D h with
  | @still n m K L S hflat hstill =>
    obtain ⟨h₁, hd₁, heq, hmov⟩ := exists_stillStep (N := N) (k := k)
      (X := ⟨D, hu, ha, n, K, h, hd⟩) hA himg hclean hV hVc hflat hstill
    exact ⟨D, hu, ha, h₁, hd₁, hA, rfl, hrim, heq, hmov⟩
  | critical hflat hone hslab =>
    exact exists_criticalMovie hN hρ hV hVc hr hflat hone hslab D hu ha h hd hA hrim himg hclean hP
  | @stack n l m K J L S₁ S₂ hJ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨D₁, hu₁, ha₁, g₁, hd₁, hA₁, hm₁, hrim₁, heq₁, hmov₁⟩ :=
      ih₁ D hu ha h hd hA hrim himg hclean hJ
    obtain ⟨D₂, hu₂, ha₂, g₂, hd₂, hA₂, hm₂, hrim₂, heq₂, hmov₂⟩ :=
      ih₂ D₁ hu₁ ha₁ g₁ hd₁ (hm₁.symm ▸ hA₁.symm.trans hA₁) hrim₁
        ((LocalMaps.image_eq_of_eqOn_compl heq₁).trans himg)
        (hasCleanRim_congr hV.isClosed hVc (fun x hx => h₁.isFlatOver.mem_last_iff hx) hclean) hP
    exact ⟨D₂, hu₂, ha₂, g₂, hd₂, hA₁.trans (hm₁ ▸ hA₂), hm₂.trans hm₁, hrim₂, heq₂.trans heq₁,
      hmov₁.comp hmov₂ (TangleMaps.sharesRim_of_touchesRimAtEnds hA₁ hrim₁)⟩

/-- **A round flat event with stages splits** into planar events and Morse events with the same
map. -/
theorem IsRoundFlat.isMorseMovie_of_staged (hN : 2 ≤ N) {X Y : DrawnLink}
    {E S : Knot.LinkCobordism X.link Y.link} {T : LocalTerm N} {d : ℤ}
    {F : GradedChainMap N X.diagram Y.diagram d} (h : IsRoundFlat X Y E o ρ c r V z₀ T F)
    (hS : E.IsotopicB S) (hst : IsStaged V z₀ S) {f g : Trace.Space → Trace.Space}
    (hf : IsRelHomeomorph (pieceRim (closure (planeProj '' X.link.carrier \ V)))
      (flatShadow S V) (flatShadow E V) f g) :
    IsMorseMovie N k X Y E (F.homologyMap k) := by
  set U := Canon.roundDisc o ρ
  set W := Canon.roundDisc c r with hWdef
  obtain ⟨i, hAXY, hiX, hiY, -⟩ := id h.flat
  subst hiX
  have hr : r ≠ 0 := by
    rintro rfl
    obtain ⟨q, hq⟩ : (X.chart '' interior U).Nonempty :=
      (show (interior U).Nonempty from ⟨o, lt_mem_interior (by simpa using pow_pos h.radius_pos 2)⟩
        ).image _
    rw [X.chart.image_interior, h.chart_disc] at hq
    have hW : Canon.roundDisc c 0 ⊆ {c} := fun x hx => Set.mem_singleton_iff.2 <| by
      have hx' : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ 0 ^ 2 := hx
      exact Prod.ext (by nlinarith) (by nlinarith)
    replace hq := interior_mono hW hq
    rw [interior_singleton] at hq
    exact hq
  have hVW : V ⊆ W := fun x hx => le_of_lt (α := ℝ) (h.subset hx)
  have hflat := hst.isFlatOver
  obtain ⟨D, hu, ha, e, hd, hA, hm, hrim, heq, hmov⟩ := hst.exists_shapedMovie (N := N) (k := k) hN
    h.radius_pos h.compact h.subset hr X.diagram X.uncoloured X.apart X.chart X.draws
    (hAXY.trans hAXY.symm) h.rim h.chart_disc h.clean Y.draws.2.1
  -- the last redrawing
  have hlast : IsShapedMovie N k U W ⟨D, hu, ha, _, Y.link, e, hd⟩ Y
      (Knot.LinkCobordism.cylinder Y.link) :=
    isShapedMovie_redrawing (X := ⟨D, hu, ha, _, Y.link, e, hd⟩) h.radius_pos Y.diagram
      Y.uncoloured Y.apart Y.chart Y.draws (hm.symm ▸ hA.symm.trans hAXY) (hiY.trans hm.symm)
      hrim h.rim' ((LocalMaps.image_eq_of_eqOn_compl heq).trans h.chart_disc) (heq.trans h.chart_eq)
      (hasCleanRim_congr h.compact.isClosed h.subset
        (fun x hx => h.flatOver.mem_last_iff hx) h.clean)
  have hall := hmov.comp hlast (TangleMaps.sharesRim_of_touchesRimAtEnds hA hrim)
  have hZ : Disjoint (X.chart '' rimPoints X.diagram U) (interior W) :=
    disjoint_left.2 fun y hy hy' => by
      obtain ⟨q, hq, rfl⟩ := hy
      rw [hWdef, ← h.chart_disc, ← X.chart.image_interior] at hy'
      exact rimPoints_subset hq (X.chart.injective.mem_set_image.1 hy')
  obtain ⟨a, b, hab⟩ := exists_relHomeomorph_stack_cylinder hflat h.compact.isClosed h.subset hr hZ
  obtain ⟨a', b', hab'⟩ := exists_relHomeomorph_extend (W := W) h.compact.isClosed
    (isCompact_roundDisc c r).isClosed hVW hflat h.flatOver
    (hZ.mono_right (h.subset.trans (LocalMaps.interior_roundDisc_eq hr).superset))
    hf
  obtain ⟨-, T', d', G, hG, hR, hg⟩ :=
    (hall.congr (Knot.LinkCobordism.isotopic_stack_cylinder S) hab).congr hS hab'
  rwa [homologyMap_eq_of_toFun_eq (IsShaped.toFun_eq h.flat hG h.shape hR h.chart_eq)]

/-- **Round flat events split** into planar events and Morse events with the same map. -/
theorem IsRoundFlat.isMorseMovie (hN : 2 ≤ N) {X Y : DrawnLink}
    {E : Knot.LinkCobordism X.link Y.link} {T : LocalTerm N} {d : ℤ}
    {F : GradedChainMap N X.diagram Y.diagram d} (h : IsRoundFlat X Y E o ρ c r V z₀ T F) :
    IsMorseMovie N k X Y E (F.homologyMap k) := by
  have hC : Disjoint (closure (planeProj '' X.link.carrier \ V)) (interior V) :=
    (disjoint_sdiff_left.mono_right interior_subset).closure_left isOpen_interior
  obtain ⟨S₁, hS₁, hM₁, hrel₁⟩ := h.flatOver.exists_isFlatMorse
  obtain ⟨S₂, hS₂, hst, -, hrel₂⟩ := hM₁.exists_staged h.compact
  obtain ⟨f₁, g₁, hf₁⟩ := hrel₁ _ hC
  obtain ⟨f₂, g₂, hf₂⟩ := hrel₂ _ hC inter_subset_left
  exact h.isMorseMovie_of_staged hN (hS₁.comp hS₂) hst (hf₂.trans hf₁)

end FloerLinks.EventValues

end
