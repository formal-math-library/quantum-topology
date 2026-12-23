/-
A flat event inside a round disc with clean rim as a sequence of planar events and Morse events.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Assembly
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Bridge.Fade
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Bridge.Redrawn
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Bridge.Shadow
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Drawings
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StraightenedPair
import Canon.FoamCategories.Ball.Proofs.RigidCyclic

/-!
# Flat events inside round discs

A flat event over a disc inside a round disc whose rim both links cross cleanly is, read in
drawings straightened over the round disc, a round flat event: its piece is the flat piece between
two products with upright lines beside it.  So it is a comparison, the stages of that event and a
comparison, with the same map, also after a change of time.

## Main results

* `FloerLinks.EventValues.isMorseMovie_of_rounded`: **flat events inside round discs split.**
-/

noncomputable section

open CategoryTheory FoamCat Set GlFoam
open scoped Manifold
open FloerLinks.LocalMaps

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X Y : DrawnLink} {U : Set (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ} {T : LocalTerm N}

/-- The drawing of a piece between two products is realised by the sandwich of its foam. -/
theorem isRealizedBy_sandwichTerm {D D' : DrawnDiagram} {T : LocalTerm N} {m : ℕ}
    (hA : AgreeOutside D D' U m) (hd : T.dots = []) {r₀ : D.State} {r₀' : D'.State}
    (hs : SameOuter D D' m r₀ r₀') {W : FoamBetween (D.resolution r₀) (D'.resolution r₀')}
    (hW : T.IsRealizedBy U W) :
    (TangleMaps.sandwichTerm U (D.resolution r₀) (D'.resolution r₀') T).IsRealizedBy U
      (TangleMaps.sandwichFoam W) := by
  obtain ⟨hU, -, hint, -, -, hfit, hfit', -, -⟩ := id hA
  have hclear : ∀ {E : DrawnDiagram} {n : ℕ}, FitsDisc E U n → ∀ s,
      IsClearOutside U (E.resolution s) := fun hE s =>
    isClearOutside_resolution hU.convex hint hE (hasClearSegments_of_strictConvex hU hE) s
  exact TangleMaps.isRealizedBy_sandwich hU.convex (hclear hfit r₀) (hclear hfit' r₀')
    (outerSegments_resolution_congr hA r₀ r₀' hs) hW fun a ha => by rw [hd] at ha; simp at ha

/-- Where two placed diagrams have one image and one placement in a disc, their rim points in the
disc are the same. -/
theorem mem_rimPoints_of_eqOn {D D' : DrawnDiagram} {a g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (himg : a '' diagramSupport D = g '' diagramSupport D') (heq : EqOn a g U) {q : ℝ × ℝ}
    (hq : q ∈ U) (hqr : q ∈ FlatMap.rimPoints D' U) : q ∈ FlatMap.rimPoints D U := by
  have h : a q ∈ a '' FlatMap.rimPoints D U := by
    rw [FlatMap.rimPoints, a.image_closure, image_sdiff a.injective, himg, heq.image_eq,
      ← image_sdiff g.injective, ← g.image_closure, heq hq]
    exact mem_image_of_mem _ hqr
  exact a.injective.mem_set_image.1 h

/-- A piece with upright lines beside it has the shape of its levels moved by a family of
placements that is that of the first end where the lines are, read in placements that agree with
those of the ends on the disc. -/
theorem isShaped_beside {D D' : DrawnDiagram} {m : ℕ} (hA : AgreeOutside D D' U m)
    (hm : D.numCrossings = m) (hm' : D'.numCrossings = m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') {g g' a b : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hag : EqOn a g U)
    (hbg : EqOn b g' U) (hab : EqOn a b (interior U)ᶜ) {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) a (interior U)ᶜ)
    (hH0 : ∀ q ∈ U, q ∈ diagramSupport D → H 0 q = g q)
    (hH1 : ∀ q ∈ U, q ∈ diagramSupport D' → H 1 q = g' q)
    {r₀ : D.State} {r₀' : D'.State} {W : FoamBetween (D.resolution r₀) (D'.resolution r₀')}
    (hW : T.IsRealizedBy U W) (hTU : T.support ⊆ U ×ˢ Icc (0 : ℝ) 1) {R Z : Set (ℝ × ℝ)}
    (hR : R ⊆ (interior U)ᶜ) (hZ : Z ⊆ (interior U)ᶜ) {T' : LocalTerm N}
    {f f' : Trace.Space → Trace.Space}
    (hf : IsRelHomeomorph (pieceRim Z) T'.support (T.support ∪ R ×ˢ Icc (0 : ℝ) 1) f f') :
    IsShaped a b Z T' (movedPoint H '' (T.support ∪ R ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨hU, -, hint, -, -, hfit, hfit', -, -⟩ := id hA
  subst hm
  obtain ⟨δ, hδ, hband⟩ := exists_productBands W
  have hsupp : ∀ x ∈ T.support, x ∈ foamSupport W := fun x hx =>
    (RootValue.foamSupport_of_isRealizedBy hU hW).superset (Or.inl hx)
  refine isShaped_moved hf hH (fun t ht q hq => hout t ht (hZ hq))
    (fun x hx => hx.elim (fun h => (hTU h).2) fun h => h.2) (fun x hx h0 => ?_) fun x hx h1 => ?_
  · rcases hx with hx | hx
    · have hxU : x.1 ∈ U := (hTU hx).1
      have hxw : x.1 ∈ webSupport (D.resolution r₀) :=
        ((hband x.1 0).1 ⟨le_rfl, hδ.1.le⟩).1 (h0 ▸ hsupp x hx)
      rw [hH0 _ hxU ((inter_diagramSupport hU.convex hint hap hfit).superset
        ((inter_webSupport_resolution hU.convex hint hap hfit r₀).subset ⟨hxU, hxw⟩)).2, hag hxU]
    · exact hout 0 (left_mem_Icc.2 zero_le_one) (hR hx.1)
  · rcases hx with hx | hx
    · have hxU : x.1 ∈ U := (hTU hx).1
      have hxw : x.1 ∈ webSupport (D'.resolution r₀') :=
        ((hband x.1 1).2 ⟨by linarith [hδ.1], le_rfl⟩).1 (h1 ▸ hsupp x hx)
      rw [← hm'] at hfit'
      rw [hH1 _ hxU ((inter_diagramSupport hU.convex hint hap' hfit').superset
        ((inter_webSupport_resolution hU.convex hint hap' hfit' r₀').subset ⟨hxU, hxw⟩)).2,
        hbg hxU]
    · exact (hout 1 (right_mem_Icc.2 zero_le_one) (hR hx.1)).trans (hab (hR hx.1))

/-- A piece of the shape of moved levels with lines beside them is that of the event with these
levels inside a round disc, also after a change of time. -/
theorem isRoundFlat_of_shape {A B : DrawnLink} {E S : Knot.LinkCobordism A.link B.link}
    {o : ℝ × ℝ} {ρ : ℝ} {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {z₀ : ℝ} {T' : LocalTerm N} {d : ℤ}
    {G : GradedChainMap N A.diagram B.diagram d} (hρ : 0 < ρ) (hUc : IsCompact U)
    (hUo : U ⊆ interior (Canon.roundDisc o ρ)) (hG : IsFlatMap (Canon.roundDisc o ρ) T' G)
    (hrim : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
    (hrim' : TouchesRimAtEnds B.diagram (Canon.roundDisc o ρ))
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (heq : EqOn A.chart B.chart (interior U)ᶜ) (hclean : A.link.toPeriodOne.HasCleanRim c r)
    (hr : 0 < r) (hsub : A.chart '' U ⊆ Canon.openRoundDisc c r)
    (hTU : T.support ⊆ U ×ˢ Icc (0 : ℝ) 1)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) A.chart (interior U)ᶜ)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ A.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ A.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ A.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support))
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc 0 1)) (hmono : StrictMonoOn σ (Icc 0 1))
    (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ (x, σ t) ∈ E.carrier)
    (hshape : IsShaped A.chart B.chart (FlatMap.rimPoints A.diagram (Canon.roundDisc o ρ)) T'
      (movedPoint H '' (T.support ∪ (discSupport A.diagram (Canon.roundDisc o ρ) ∩
        FlatMap.rimPoints A.diagram U) ×ˢ Icc (0 : ℝ) 1))) :
    IsRoundFlat A B S o ρ c r (A.chart '' U) z₀ T' G := by
  set D := Canon.roundDisc o ρ
  obtain ⟨n, hA, -⟩ := id hG
  obtain ⟨hDs, hDc, -, -, -, hfit, -⟩ := id hA
  have hflat : IsFlatOver E (A.chart '' U) z₀ :=
    ⟨hrest, fun t ht x hx hxE => ((hin t ht x hx).1 hxE).1⟩
  have hmapσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hσ0 ▸ hmono.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      hσ1 ▸ hmono.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  have hflat' : IsFlatOver S (A.chart '' U) z₀ :=
    ⟨fun t ht x hx => (hmem t ht x).trans (hrest _ (hmapσ t ht) x hx),
      fun t ht x hx hxS => hflat.height _ (hmapσ t ht) x hx ((hmem t ht x).1 hxS)⟩
  have hshadow := flatShadow_eq_image_union (X := A) (Y := B) hTU hDs.convex hDc.isClosed hUo
    (inter_subset_discSupport A.draws hfit hr.ne' himg hclean) hout hrest hin
  rw [himg] at hshadow
  rw [← hshadow] at hshape
  have hdisc : Canon.openRoundDisc c r ⊆ interior (Canon.roundDisc c r) :=
    (interior_roundDisc_eq hr.ne').superset
  obtain ⟨f, f', hf⟩ := exists_relHomeomorph_retime (X := A) (Y := B)
    (W := Canon.roundDisc c r) (Z := A.chart '' FlatMap.rimPoints A.diagram D)
    (hUc.image A.chart.continuous).isClosed (isCompact_roundDisc c r) (hsub.trans hdisc) hflat
    hflat' (disjoint_left.2 fun y hy hy' => by
      obtain ⟨q, hq, rfl⟩ := hy
      rw [← himg, ← A.chart.image_interior] at hy'
      exact rimPoints_subset hq (A.chart.injective.mem_set_image.1 hy')) hσ hmono hσ0 hσ1 hmem
  have heqD : EqOn A.chart B.chart (interior D)ᶜ := heq.mono fun q hq hi =>
    hq (interior_mono (hUo.trans interior_subset) hi)
  exact ⟨hρ, hG, hrim, hrim', himg, heqD, hclean, hUc.image A.chart.continuous, hsub, hflat',
    hshape.congr (heqD.mono rimPoints_subset) hf.symm⟩

/-- Where a morphism commutes with another along comparisons, one of them invertible from the
left, its map on homology is theirs composed. -/
theorem homologyMap_eq_of_comm {k : Type} [CommRing k] {X₀ X₁ Y₀ Y₁ : FoamKom N} {φ : X₀ ⟶ Y₀}
    {φ₁ : X₁ ⟶ Y₁} {α : X₁ ⟶ X₀} {α' : X₀ ⟶ X₁} {β : Y₁ ⟶ Y₀} (h : φ₁ ≫ β = α ≫ φ)
    (hα : α' ≫ α = 𝟙 X₀) :
    FoamKom.homologyMap k φ = (FoamKom.homologyMap k β).comp
      ((FoamKom.homologyMap k φ₁).comp (FoamKom.homologyMap k α')) := by
  rw [← FoamKom.homologyMap_comp, ← FoamKom.homologyMap_comp, Category.assoc, h, ← Category.assoc,
    hα, Category.id_comp]

section Redrawn

variable {k : Type} [CommRing k] {n m : ℕ}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {A₀ A : Drawn K.toPeriodOne}
  {B₀ B : Drawn L.toPeriodOne} {S : Knot.LinkCobordism K L}

/-- Movies along which the links rest may be put before and after a movie. -/
theorem isMorseMovie_between
    {a : KhR N k (Sweep.onLink A₀).diagram →ₗ[k] KhR N k (Sweep.onLink A).diagram}
    {f : KhR N k (Sweep.onLink A).diagram →ₗ[k] KhR N k (Sweep.onLink B).diagram}
    {b : KhR N k (Sweep.onLink B).diagram →ₗ[k] KhR N k (Sweep.onLink B₀).diagram}
    (ha : IsMorseMovie N k (Sweep.onLink A₀) (Sweep.onLink A) (Knot.LinkCobordism.cylinder K) a)
    (hb : IsMorseMovie N k (Sweep.onLink B) (Sweep.onLink B₀) (Knot.LinkCobordism.cylinder L) b)
    (hmov : IsMorseMovie N k (Sweep.onLink A) (Sweep.onLink B) S f) :
    IsMorseMovie N k (Sweep.onLink A₀) (Sweep.onLink B₀) S (b.comp (f.comp a)) :=
  .comp (X := Sweep.onLink A₀) (Y := Sweep.onLink B) (Z := Sweep.onLink B₀) (.comp
    (X := Sweep.onLink A₀) (Y := Sweep.onLink A) (Z := Sweep.onLink B) ha hmov
    (Knot.LinkCobordism.isotopic_cylinder_stack S)) hb
    (Knot.LinkCobordism.isotopic_stack_cylinder S)

set_option maxHeartbeats 1000000 in
-- the diagrams of `onLink` and `Drawn.kom` are compared through the instances of the homology
/-- A movie between other drawings, with comparisons before and after it, is one with the map that
commutes with them. -/
theorem isMorseMovie_of_redrawn {φ₁ : A.kom N ⟶ B.kom N} {φ : A₀.kom N ⟶ B₀.kom N}
    {α : A.kom N ⟶ A₀.kom N} {α' : A₀.kom N ⟶ A.kom N} (hα' : IsComparison A₀ A α')
    {β : B.kom N ⟶ B₀.kom N} (hβ : IsComparison B B₀ β) (h : φ₁ ≫ β = α ≫ φ)
    (hα : α' ≫ α = 𝟙 _)
    (hmov : IsMorseMovie N k (Sweep.onLink A) (Sweep.onLink B) S (FoamKom.homologyMap k φ₁)) :
    IsMorseMovie N k (Sweep.onLink A₀) (Sweep.onLink B₀) S (FoamKom.homologyMap k φ) := by
  rw [homologyMap_eq_of_comm h hα]
  exact isMorseMovie_between (isMorseMovie_of_isComparison hα')
    (isMorseMovie_of_isComparison hβ) hmov

end Redrawn

set_option maxHeartbeats 1000000 in
-- the homology of the diagrams of `onLink` is compared with that of the given ones
/-- **A flat event inside a round disc with clean rim, also after a change of time, is a sequence
of planar events and Morse events with its map.** -/
theorem isMorseMovie_of_rounded {k : Type} [CommRing k] (hN : 2 ≤ N) {d : ℤ}
    {F : GradedChainMap N X.diagram Y.diagram d} (hF : IsFlatMap U T F)
    (heq : EqOn X.chart Y.chart (interior U)ᶜ) {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hHout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U)ᶜ)
    (hH0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (hH1 : EqOn (H 1) Y.chart (diagramSupport Y.diagram))
    {E S : Knot.LinkCobordism X.link Y.link} {z₀ : ℝ}
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support))
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc 0 1)) (hmono : StrictMonoOn σ (Icc 0 1))
    (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ (x, σ t) ∈ E.carrier)
    (hr : 0 < r) (hsub : X.chart '' U ⊆ Canon.openRoundDisc c r)
    (havoid : RoundMoves.Avoids X.diagram U (X.chart ⁻¹' FoamCat.roundDisc c r))
    (hstub : ∀ e, (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩
        X.chart ⁻¹' FoamCat.roundDisc c r).Nonempty →
      (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ U).Nonempty)
    (hconn : ∀ e, IsPreconnected (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩
      X.chart ⁻¹' FoamCat.roundDisc c r))
    (hclean : X.link.toPeriodOne.HasCleanRim c r) (hclean' : Y.link.toPeriodOne.HasCleanRim c r) :
    IsMorseMovie N k X Y S (F.homologyMap k) := by
  obtain ⟨-, hTU⟩ := isCompact_support_of_isFlatMap hF
  obtain ⟨m, hag, hm, hm', -, hd, -⟩ := id hF
  subst hm
  obtain ⟨hU, hUc, hint, -, -, hfit, -, -, -⟩ := id hag
  have hflat : IsFlatOver E (X.chart '' U) z₀ :=
    ⟨hrest, fun t ht x hx hxE => ((hin t ht x hx).1 hxE).1⟩
  -- the straightened drawings
  have gX := (MovieUnique.placed X).drawing.generic
  have gY := (MovieUnique.placed Y).drawing.generic
  obtain ⟨A, B, o, ρ, m₁, hρ, hUo, hAB, hrimA, hrimB, himgA, -, hagU, hsameA, hsameB, hAX,
      hBY, heqAB⟩ := RoundMoves.exists_straightenedPair hag heq (fun x hx => by
      rw [← X.chart.preimage_interior]
      exact (interior_roundDisc_eq hr.ne').superset (hsub (mem_image_of_mem _ hx)))
    havoid hstub hconn gX gY
    (crossesRim_of_hasCleanRim hr hclean) (crossesRim_of_hasCleanRim hr hclean')
    (hflat.agreesOn_toPeriodOne hr (hUc.image X.chart.continuous)
      ((hint.mono interior_subset).image _) hsub)
  obtain ⟨hDs, hDc, -, -, -, hfitD, -⟩ := id hAB
  have hUD : U ⊆ FoamCat.roundDisc o ρ := hUo.trans interior_subset
  obtain rfl : A.diagram.numCrossings = m₁ := by
    have := hsameA.2.1; have := hfitD.1; omega
  -- the flat map of the piece between two products in the new drawings
  obtain ⟨r₀, r₀', W, F₁, hr₀, hW, hF₁, hcomm⟩ := exists_isFlatMap_redrawn (A := A)
    (A₁ := ofDrawnLink X) (A' := B) (A₁' := ofDrawnLink Y) gY
    (OuterPassing.IsPassing.isAlike ⟨hagU, hag, sameInside_symm hsameA, sameInside_symm hsameB,
      hAX.symm, hBY.symm, heqAB, heq⟩) hAX.symm hF
  obtain ⟨T', F₂, hF₂, hF₂₁, f₁, g₁, hf₁⟩ := exists_isFlatMap_enlarged hF₁ hUo hAB
  have htouch : diagramSupport A.diagram ∩ FoamCat.roundDisc o ρ ⊆
      discSupport A.diagram (FoamCat.roundDisc o ρ) :=
    inter_subset_discSupport (Sweep.draws_ofPeriodOne_iff.1 A.draws) hfitD hr.ne' himgA hclean
  set R := discSupport A.diagram (FoamCat.roundDisc o ρ) ∩ FlatMap.rimPoints A.diagram U
  have hclosed : ∀ E : DrawnDiagram, IsClosed (diagramSupport E) := fun E =>
    isClosed_iUnion_of_finite fun e => by
      rw [← convexHull_pair]
      exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
  have hR : IsCompact R := by
    refine hDc.of_isClosed_subset (IsClosed.inter ?_ isClosed_closure) fun q hq => ?_
    · refine discSegments_finite.isClosed_biUnion fun x _ => ?_
      rw [← convexHull_pair]
      exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
    · obtain ⟨x, ⟨e, he, rfl⟩, hqx⟩ := mem_iUnion₂.1 hq.1
      exact hDs.convex.segment_subset he.1 he.2 hqx
  have hQ : U ∩ closure (webSupport (X.diagram.resolution r₀) \ U) ⊆ R := by
    rintro q ⟨hqU, hq⟩
    have hqA : q ∈ FlatMap.rimPoints A.diagram U := mem_rimPoints_of_eqOn
      ((Placement.image_support A.draws).trans (Placement.image_support (ofDrawnLink X).draws).symm)
      hAX.symm hqU (mem_rimPoints_of_resolution hU hint hfit rfl r₀ hqU hq)
    exact ⟨htouch ⟨(hclosed _).closure_subset (closure_mono sdiff_subset hqA), hUD hqU⟩, hqA⟩
  obtain ⟨f₂, g₂, hf₂⟩ := exists_relHomeomorph_sandwich
    (Z := FlatMap.rimPoints A.diagram (FoamCat.roundDisc o ρ)) hU hUc hUo hR hQ
    (disjoint_left.2 fun _ hz => rimPoints_subset hz) hW
    (isRealizedBy_sandwichTerm hag hd hr₀ hW)
  -- its levels
  let H' : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t => ((H t).trans X.chart.symm).trans A.chart
  have hH'out : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H' t) A.chart (interior U)ᶜ := fun t ht q hq => by
    simp only [H', Homeomorph.trans_apply, hHout t ht hq, Homeomorph.symm_apply_apply]
  have hH'in : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, H' t q = H t q := fun t ht q hq => by
    obtain ⟨q', hq', e⟩ := apply_mem_image (hHout t ht) hq
    simp only [H', Homeomorph.trans_apply, ← e, Homeomorph.symm_apply_apply]
    exact (hAX hq').symm
  have hshape := isShaped_beside hag rfl hm' X.apart Y.apart (g := X.chart) (g' := Y.chart)
    hAX.symm hBY.symm heqAB
    (A.chart.continuous.comp (X.chart.symm.continuous.comp hH)) hH'out
    (fun q hq hqd => (hH'in 0 (left_mem_Icc.2 zero_le_one) q hq).trans (hH0 hqd))
    (fun q hq hqd => (hH'in 1 (right_mem_Icc.2 zero_le_one) q hq).trans (hH1 hqd))
    hW hTU (inter_subset_right.trans rimPoints_subset)
    (fun q hq hi => rimPoints_subset hq (interior_mono hUD hi)) (hf₁.trans hf₂)
  have hVA : A.chart '' U = X.chart '' U := hAX.symm.image_eq
  have hC := TraceMatching.hasComparisons N
  obtain ⟨α, hα⟩ := hC.exists_comparison gX A (ofDrawnLink X)
  obtain ⟨α', hα'⟩ := hC.exists_comparison gX (ofDrawnLink X) A
  obtain ⟨β, hβ⟩ := hC.exists_comparison gY B (ofDrawnLink Y)
  refine isMorseMovie_of_redrawn (K := X.link) (L := Y.link) (A₀ := ofDrawnLink X)
    (B₀ := ofDrawnLink Y) hα' hβ (hcomm hα hβ) (hC.unique gX (hα'.trans hα) (.refl _)) ?_
  rw [FoamKom.homologyMap_homMk, ← homologyMap_eq_of_toFun_eq hF₂₁]
  exact (isRoundFlat_of_shape (A := Sweep.onLink (L := X.link) A)
    (B := Sweep.onLink (L := Y.link) B) hρ hUc hUo hF₂ hrimA hrimB himgA heqAB hclean hr
    (hVA ▸ hsub) hTU hH'out (fun t ht x hx => hrest t ht x (hVA ▸ hx))
    (fun t ht x hx => (hin t ht x (hVA ▸ hx)).trans (and_congr_right fun _ => exists_congr fun q =>
      and_congr_right fun hq => by rw [hH'in t ht q hq]))
    hσ hmono hσ0 hσ1 hmem hshape).isMorseMovie hN

end FloerLinks.EventValues

end
