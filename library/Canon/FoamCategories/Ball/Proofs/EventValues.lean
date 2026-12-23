/-
Events have their maps as stable values, given what local maps are at round events.
-/
import Canon.FoamCategories.Ball.Proofs.EventlessValues
import Canon.FoamCategories.Ball.Proofs.LocalMapsCarriers
import Canon.FoamCategories.Ball.Proofs.LocalMapsLaws
import Canon.FoamCategories.Ball.Proofs.MoveEventValues
import Canon.Lemmas.FloerLinks.EventValues.Proofs.DrawnDirection
import Canon.Lemmas.FloerLinks.EventValues.Proofs.RimArcs

/-!
# Values of events

In the column theory of tangle maps a planar event has the map of its isotopy as stable value, for
the carriers of a column transport it to that map.  A move over a round disc has it, if its map is
the local morphism of the columns about that disc.  Moves
over discs of any shape reduce to these by planar events before and after, as the round discs of
columns need it; flat pieces are asked for as they are.

## Main definitions

* `FloerLinks.EventValues.pullMap`: a chain map between the objects at two drawn links.
* `FloerLinks.EventValues.HasMoveLocal`: the maps of round moves are the local morphisms.
* `FloerLinks.EventValues.IsRoundMove`, `FloerLinks.EventValues.HasRounding`: moves over
  round discs, and the reduction to them.

## Main results

* `FloerLinks.EventValues.loc_pullMap`: the maps of isotopies are local morphisms.
* `FloerLinks.EventValues.hasStableMap_planar`,
  `FloerLinks.EventValues.hasStableMap_roundMove`.
* `FloerLinks.EventValues.hasEventValues`: all events.
-/

noncomputable section

open CategoryTheory Set FoamCat
open FurtherNotions.CobordismSign (sign sign_of_traced)
open scoped Manifold

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] (h : LocalMaps.HasComparisons N)

/-- The column theory of tangle maps. -/
abbrev mapTheory (N : ℕ) : Canon.LinkCobordism.ColumnTheory (FoamKom N) :=
  ColumnRule.theory (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N)

/-- A chain map, between the objects at two drawn links. -/
def pullMap {X Y : DrawnLink} {d : ℤ} (F : GradedChainMap N X.diagram Y.diagram d) :
    LocalMaps.obj N (MovieUnique.placed X) ⟶ LocalMaps.obj N (MovieUnique.placed Y) :=
  (LocalMaps.read h X).hom ≫ FoamKom.homMk (X := ⟨X.diagram⟩) (Y := ⟨Y.diagram⟩) F ≫
    (LocalMaps.read h Y).inv

/-- Its map on homology is that of the chain map. -/
theorem readMap_pullMap {X Y : DrawnLink} {d : ℤ} (F : GradedChainMap N X.diagram Y.diagram d) :
    MovieUnique.readMap k (mapTheory N) (LocalMaps.read h) (pullMap h F) = F.homologyMap k := by
  rw [MovieUnique.readMap, pullMap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact FoamKom.homologyMap_homMk (k := k) _

/-- A move over a disc that the placement takes into the round disc at `c` of radius `r₀`; up to
the radius `r₁` the round disc holds of the rest of the diagram only pieces of segments that meet
the disc of the move, neither crossing nor vertex, and every component leaves it; each segment
is over each round disc between the two in one piece. -/
structure IsRoundMove (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link)
    (U : Set (ℝ × ℝ)) (F : GradedChainMap N X.diagram Y.diagram 0) (c : ℝ × ℝ) (r₀ r₁ : ℝ) :
    Prop where
  isMap : IsReidemeisterMap U F
  traced : ∃ (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      X.numComponents) (t₀ : ℝ), IsTracedBy X Y E Φ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → ∃ P : Diagram.PlaneDiagram X.numComponents,
        P.IsProjectionOf (Φ t)
  chart_eq : EqOn X.chart Y.chart (interior U)ᶜ
  rest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
    ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)
  radius_nonneg : 0 ≤ r₀
  radius_lt : r₀ < r₁
  subset : X.chart '' U ⊆ Canon.roundDisc c r₀
  crossing : ∀ i p, Placement.IsCrossPoint X.diagram i p → p ∉ U →
    X.chart p ∉ Canon.roundDisc c r₁
  vertex : ∀ e, X.diagram.tail e ∉ U → X.chart (X.diagram.tail e) ∉ Canon.roundDisc c r₁
  stub : ∀ e, ∀ q ∈ segment ℝ (X.diagram.tail e) (X.diagram.head e),
    X.chart q ∈ Canon.roundDisc c r₁ →
      (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ U).Nonempty
  leaves : ∀ i, ∃ θ, planeProj (X.link i θ) ∉ Canon.roundDisc c r₁
  stub_connected : ∀ r ∈ Ioo r₀ r₁, ∀ e, IsPreconnected
    (segment ℝ (X.diagram.tail e) (X.diagram.head e) ∩ {q | X.chart q ∈ Canon.roundDisc c r})
  rims : ∀ r ∈ Ioo r₀ r₁,
    X.link.toPeriodOne.HasCleanRim c r ∧ Y.link.toPeriodOne.HasCleanRim c r

open Canon Canon.LinkCobordism in
/-- The map of a round move is the only local morphism of degree zero of the columns about its
disc over which nothing further happens. -/
def HasMoveLocal : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N X.diagram Y.diagram 0) (c : ℝ × ℝ) (r₀ r₁ : ℝ),
    IsRoundMove X Y E U F c r₀ r₁ →
    ∀ {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {r a b : ℝ}
      (K : G.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing),
      r ∈ Ioo r₀ r₁ → G.IsColumn c r a b → E.toSlab.IsPart G a b →
      (mapTheory N).IsColumnMap K 0 (pullMap h F)

/-- Every move is, up to isotopy, a planar event, a round move and a planar event, with the same
map. -/
def HasRounding (N : ℕ) (k : Type) [CommRing k] : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram), IsMoveEvent N k X Y E f →
    ∃ (X' Y' : DrawnLink) (E₁ : Knot.LinkCobordism X.link X'.link)
      (E₂ : Knot.LinkCobordism X'.link Y'.link) (E₃ : Knot.LinkCobordism Y'.link Y.link)
      (f₁ : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram)
      (f₃ : KhR N k Y'.diagram →ₗ[k] KhR N k Y.diagram) (U : Set (ℝ × ℝ))
      (F : GradedChainMap N X'.diagram Y'.diagram 0) (c : ℝ × ℝ) (r₀ r₁ : ℝ),
      IsPlanarEvent N k X X' E₁ f₁ ∧ IsRoundMove X' Y' E₂ U F c r₀ r₁ ∧
      IsPlanarEvent N k Y' Y E₃ f₃ ∧ E.IsotopicB ((E₁.stack E₂).stack E₃) ∧
      f = f₃.comp ((F.homologyMap k).comp f₁)

variable {h}

open Canon Canon.LinkCobordism in
/-- The map of an isotopy is a local morphism of every pair of cuts while it runs: it is the
transport along a path of carriers. -/
theorem loc_pullMap (hL : LocalMaps.HasLocalComparisons N) {X Y : DrawnLink}
    {E : Knot.LinkCobordism X.link Y.link} {ψ : FoamCat.PlaneIsotopy}
    {σ : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings}
    {F : GradedChainMap N X.diagram Y.diagram 0}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hF : IsTracingMap ψ σ F) (htr : IsTracedBy X Y E Φ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t))
    (hH0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (hH1 : EqOn (H 1) (fun x => Y.chart (ψ.toFun 1 x)) (markedSupport X.diagram))
    {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} (hab : a < b)
    (hT : E.toSlab.IsPart T a b) (hcol : T.IsColumn c r a b)
    (K : T.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing) :
    LocalMaps.loc N K 0 (pullMap h F) := by
  obtain ⟨hX, hY⟩ := isSliceAt_ends hab hT
  obtain ⟨G, hG, hdisc, hend, hcirc⟩ := LocalMaps.hasCarriers hcol hX (K.start hcol hX)
    (K.finish hcol hY) hab.le fun τ hτ => isGenericOver_of_draws htr hdraw hab hT hτ
  have hcar := hG.carries b (right_mem_Icc.2 hab.le) _ hY (MovieUnique.placed Y).drawing.generic
  refine (LocalMaps.locS_ends hcol hX hY).1
    (LocalMaps.locS_transport h hL _ _ hcar hdisc hend hcirc ?_)
  -- the comparisons of the two chosen drawings, and between them the isotopy taken to the top
  have hX' := (h.exists_comparison (MovieUnique.placed X).drawing.generic
    (LocalMaps.drawn (MovieUnique.placed X)) (LocalMaps.ofDrawnLink X)).choose_spec
  have hY' := (h.exists_comparison (MovieUnique.placed Y).drawing.generic
    (LocalMaps.ofDrawnLink Y) (LocalMaps.drawn (MovieUnique.placed Y))).choose_spec
  refine (hX'.carry hcar).trans (.trans ?_ hY')
  let τ : ℝ → ℝ := fun u => a + u * (b - a)
  have hτm : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc a b := fun u hu => by
    simp only [τ]
    constructor <;> nlinarith [hu.1, hu.2]
  refine LocalMaps.IsComparison.step (A := (LocalMaps.ofDrawnLink X).carry hcar)
    (fun u => ((H u).trans (G (τ u)).symm).trans (G b)) hF ?_ (fun u hu => ?_) (fun x hx => ?_)
    fun x hx => ?_
  · show Continuous fun p : ℝ × (ℝ × ℝ) => G b ((G (τ p.1)).symm (H p.1 p.2))
    exact (G b).continuous.comp ((LocalMaps.continuous_symm_family hG.continuous).comp
      ((continuous_const.add (continuous_fst.mul continuous_const)).prodMk hH))
  · have hg : (Φ u).toPeriodOne.IsGeneric := (hdraw u hu).2.1.choose_spec.isGeneric_toPeriodOne
    have hs : T.IsSliceAt (τ u) (Φ u).toPeriodOne := (hT.isSliceAt_iff hab hu).1
      (isSliceAt_of_draws htr (hdraw 0 (left_mem_Icc.2 zero_le_one)) hH0 hu)
    refine (hcar _ _).1 ((hG.carries _ (hτm u hu) _ hs hg _ _).2 ?_)
    rw [Knot.Link.ofPeriodOne_toPeriodOne]
    have e : ((H u).trans (G (τ u)).symm).trans (G (τ u)) = H u :=
      Homeomorph.ext fun x => (G (τ u)).apply_symm_apply _
    exact e.symm ▸ hdraw u hu
  · have e : (G a).symm (X.chart x) = X.chart x :=
      (G a).symm_apply_eq.2 (hG.apply_start _).symm
    show G b ((G (a + 0 * (b - a))).symm (H 0 x)) = G b (X.chart x)
    rw [zero_mul, add_zero, hH0 hx, e]
  · show G b ((G (a + 1 * (b - a))).symm (H 1 x)) = Y.chart (ψ.toFun 1 x)
    rw [one_mul, add_sub_cancel, Homeomorph.apply_symm_apply]
    exact hH1 hx

/-- **Planar events have their maps as stable values.** -/
theorem hasStableMap_planar
    (hd : ColumnRule.IsLawfulData (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N))
    (hL : LocalMaps.HasLocalComparisons N) {X Y : DrawnLink}
    {E : Knot.LinkCobordism X.link Y.link} {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram}
    (he : IsPlanarEvent N k X Y E f) :
    MovieUnique.HasStableMap k (mapTheory N) (LocalMaps.read h) E f := by
  obtain ⟨ψ, σ, F, Φ, H, hF, rfl, htr, hH, hdraw, hH0, hH1⟩ := isPlanarEvent_iff.1 he
  refine ⟨E, pullMap h F, (Knot.LinkCobordism.SameFrames.refl E).isotopicB, readMap_pullMap h F,
    fun T a b hab hsub hT => ?_⟩
  obtain ⟨hX, hY⟩ := isSliceAt_ends hab hT
  exact ColumnRule.isStableValue_of_eventless hd hab hsub
    (fun τ hτ => isGenericOver_of_draws htr hdraw hab hT hτ) hX hY
    fun c r hcol _ K => loc_pullMap hL hF htr hH hdraw hH0 hH1 hab hT hcol K

/-- **Round moves have their maps as stable values.** -/
theorem hasStableMap_roundMove
    (hd : ColumnRule.IsLawfulData (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N))
    (he : ColumnRule.HasEventMaps (LocalMaps.obj N) (LocalMaps.loc N))
    (hc : ColumnRule.IsLocalClosed (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.locS N)
      (LocalMaps.rel N))
    (hm : HasMoveLocal h) {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link}
    {U : Set (ℝ × ℝ)} {F : GradedChainMap N X.diagram Y.diagram 0} {c : ℝ × ℝ} {r₀ r₁ : ℝ}
    (hmove : IsRoundMove X Y E U F c r₀ r₁) :
    MovieUnique.HasStableMap k (mapTheory N) (LocalMaps.read h) E (F.homologyMap k) := by
  obtain ⟨Φ, t₀, htr, -⟩ := hmove.traced
  exact ⟨E, pullMap h F, (Knot.LinkCobordism.SameFrames.refl E).isotopicB, readMap_pullMap h F,
    fun T a b hab hsub hT => isStableValue_of_restingTrace hd he hc htr hmove.radius_nonneg
      hmove.radius_lt (fun t ht x hx => hmove.rest t ht x fun hin => hx (hmove.subset hin)) hab
      hsub hT fun r hr hcol K => hm X Y E U F c r₀ r₁ hmove T K hr hcol hT⟩

/-- **Every event has its map, with its sign, as stable value, up to isotopy**, given also the flat
pieces. -/
theorem hasEventValues
    (hd : ColumnRule.IsLawfulData (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N))
    (he : ColumnRule.HasEventMaps (LocalMaps.obj N) (LocalMaps.loc N))
    (hc : ColumnRule.IsLocalClosed (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.locS N)
      (LocalMaps.rel N))
    (hL : LocalMaps.HasLocalComparisons N) (hm : HasMoveLocal h) (hround : HasRounding N k)
    (hflat : ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link)
      (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram), IsFlatEvent N k X Y E f →
      MovieUnique.HasStableMap k (mapTheory N) (LocalMaps.read h) E (sign E • f)) :
    MovieUnique.HasEventValues k (mapTheory N) (LocalMaps.read h) := by
  intro X Y E f hev
  rcases hev with hev | hev | hev
  · have ⟨_, _, _, Φ, _, _, _, htr, _⟩ := hev
    rw [sign_of_traced E Φ htr.1 htr.2, one_smul]
    exact hasStableMap_planar hd hL hev
  · have ⟨_, _, Φ, _, _, _, htr, _⟩ := hev
    rw [sign_of_traced E Φ htr.1 htr.2, one_smul]
    obtain ⟨X', Y', E₁, E₂, E₃, f₁, f₃, U, F, c, r₀, r₁, h₁, h₂, h₃, hiso, rfl⟩ :=
      hround X Y E f hev
    exact ((hasStableMap_planar hd hL h₁).comp (hasStableMap_roundMove hd he hc hm h₂)
      (Knot.LinkCobordism.SameFrames.refl (E₁.stack E₂)).isotopicB).comp
      (hasStableMap_planar hd hL h₃) hiso
  · exact hflat X Y E f hev

end FloerLinks.EventValues

end
