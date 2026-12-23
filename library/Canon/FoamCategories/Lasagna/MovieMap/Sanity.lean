/-
Tests for the maps of movies.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.FoamCategories.Lasagna.LinkHomology.Sanity
import Canon.Lemmas.Checks.MarkedSurface.AmbientIsotopy
import Canon.Lemmas.FloerLinks.MorseFlat.OvalSaddle
import Canon.Lemmas.FloerLinks.OnePigment.FlatPaths
import Canon.Lemmas.FloerLinks.TraceMatching.Followers
import Canon.Lemmas.FoamCategories.Lasagna.BirthMap
import Canon.Lemmas.FoamCategories.Lasagna.CupMap
import Canon.Lemmas.FoamCategories.Lasagna.DrawnExamples
import Canon.Lemmas.FoamCategories.Lasagna.EmptyMovie
import Canon.Lemmas.FoamCategories.Lasagna.FirstMoveKnots
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Lasagna.PictureEvents
import Canon.Lemmas.FoamCategories.Lasagna.RoundCircle
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.FoamCategories.Lasagna.SphereEvent
import Canon.Lemmas.FoamCategories.Lasagna.TurnEvent
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.EmptyClass
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.FurtherNotions.RoundMaps
import Canon.Lemmas.FurtherNotions.RoundPieces
import Canon.Lemmas.FurtherNotions.SphereMap
import Canon.Models.FurtherNotions.ShiftedCircle

/-!
# Tests for the maps of movies

* The identity is a movie map of the product over the empty link and over the circle, and of the
  product stacked on itself.
* A single event between empty links with empty surface has the identity as its map, so never
  minus the identity, nor zero over a nontrivial ring; and the identity is the one movie map of
  the product over the empty link.
* The product over the round circle is a flat event at height zero, and so is the cap, the birth
  of the round circle from the empty link.
* A full turn of the curl about the vertical axis, no product as a surface, has the identity as
  a movie map.
* Between diagrams without crossings, as two round circles, no event is a move.
* Reidemeister moves induce isomorphisms, which keep both degrees, and leave some point of the link
  in its place.  Making a kink in a smooth knot is such a move; making it, undoing it and making it
  again is none.
* Moves and flat pieces change the picture in a disc only.
* A saddle merges two ovals by a flat event.  Its map is that of the piece of foam, with the sign
  `1`, as is that of a birth.
* Stacking two cobordisms composes their movie maps.
* A movie map keeps the homological degree and moves the quantum degree by `1 - N` times the Euler
  characteristic.  That of the cap is injective.
* Movie maps depend on the cobordism through its isotopy class: for `N ≥ 2` zero is the one movie
  map of the round sphere, and none of the product over the empty link.
* A sphere with `N - 1` dots is `1`: the death after a disc with these dots is the identity.
* For `N = 1`, where a sphere needs no dots, the signs of births, deaths, saddles and closed
  surfaces fit together: flat pieces one after the other have the map of any flat piece between the
  same links, a flat piece and any flat piece back are the identity, and so is the round sphere.
* A cobordism has at most one map as an isotopy of the plane, whichever isotopies are taken.  For
  the product over any drawn link it is the identity, and the product over the round circle has one
  from the diamond to the diamond moved by a vector.
* The product over a link without crossings has no map but the identity as a flat piece.
-/

namespace FoamCat.MovieMapSanity

open GlFoam GlFoam.Witness Knot FurtherNotions FloerLinks FloerLinks.OnePigment
open FloerLinks.TraceMatching
open scoped Manifold ContDiff DirectSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- The product over the empty link is a planar event with the identity as map. -/
theorem planarEvent_cylinder_empty : ∀ (N : ℕ) (k : Type) [CommRing k],
    IsPlanarEvent N k DrawnExamples.empty DrawnExamples.empty
      (LinkCobordism.cylinder DrawnExamples.empty.link) LinearMap.id := by
  intro N k _
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) DrawnExamples.empty.uncoloured
  exact ⟨PlaneIsotopy.refl, Equiv.refl _, F, fun _ => DrawnExamples.empty.link,
    fun _ => DrawnExamples.empty.chart, hF.isIsotopyMap, (homologyMap_eq_id k F hid).symm,
    ⟨fun i => i.elim0, fun _ _ _ => Iff.rfl⟩,
    DrawnExamples.empty.chart.continuous.comp continuous_snd,
    fun _ _ => DrawnExamples.empty.draws, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The identity is a movie map of the product over the circle, and of that product stacked on
itself. -/
theorem isMovieMap_circle : ∀ (N : ℕ) (k : Type) [CommRing k],
    IsMovieMap N k DrawnExamples.circle DrawnExamples.circle
        (LinkCobordism.cylinder DrawnExamples.circle.link) LinearMap.id ∧
      IsMovieMap N k DrawnExamples.circle DrawnExamples.circle
        ((LinkCobordism.cylinder DrawnExamples.circle.link).stack
          (LinkCobordism.cylinder DrawnExamples.circle.link)) LinearMap.id := by
  intro N k _
  refine ⟨isMovieMap_cylinder k _, ?_⟩
  have := IsMovieMap.comp (S := (LinkCobordism.cylinder DrawnExamples.circle.link).stack
      (LinkCobordism.cylinder DrawnExamples.circle.link))
    (isMovieMap_cylinder (N := N) k DrawnExamples.circle)
    (isMovieMap_cylinder (N := N) k DrawnExamples.circle)
    ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, Set.image_id _,
      fun V φ hφ => hφ⟩
  rwa [LinearMap.id_comp] at this

/-- Movie maps depend on the cobordism only through its isotopy class relative to the ends. -/
theorem isMovieMap_of_isotopic {X Y : DrawnLink} {S : LinkCobordism X.link Y.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (h : IsMovieMap N k X Y S f)
    (S' : LinkCobordism X.link Y.link) (hS : S'.IsotopicB S) : IsMovieMap N k X Y S' f := by
  cases h with
  | event h hE => exact .event h (isotopicB_trans hS hE)
  | comp h₁ h₂ hE => exact .comp h₁ h₂ (isotopicB_trans hS hE)

/-- Movie maps compose: stacking two cobordisms composes their maps. -/
theorem isMovieMap_stack : ∀ (N : ℕ) (k : Type) [CommRing k] (X Y Z : DrawnLink)
    (S : LinkCobordism X.link Y.link) (T : LinkCobordism Y.link Z.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram)
    (g : KhR N k Y.diagram →ₗ[k] KhR N k Z.diagram), IsMovieMap N k X Y S f →
      IsMovieMap N k Y Z T g → IsMovieMap N k X Z (S.stack T) (g.comp f) :=
  fun _ _ _ _ _ _ _ _ _ _ h h' => .comp h h' (EmptyMovie.isotopicB_refl _)

/-- Every movie map keeps the homological degree and moves the quantum degree by `1 - N` times the
Euler characteristic of the cobordism. -/
theorem map_mem_part {X Y : DrawnLink} {S : LinkCobordism X.link Y.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (h : IsMovieMap N k X Y S f) {p : ℤ × ℤ}
    {x : KhR N k X.diagram} (hx : x ∈ KhR.part N k X.diagram p) :
    f x ∈ KhR.part N k Y.diagram
      (p + (0, (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface)) :=
  FloerLinks.Ball.hasMovieDegree N k X Y S f h p x hx

/-- A move changes the crossings: between two round circles, as between any drawn links without
crossings, no event is a move. -/
theorem not_isMoveEvent_crossingless : ∀ (N : ℕ) (k : Type) [CommRing k] (X Y : DrawnLink),
    X.diagram.numCrossings = 0 → Y.diagram.numCrossings = 0 →
      ∀ (E : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram),
        ¬ IsMoveEvent N k X Y E f := by
  intro N k _ X Y hX hY E f
  rintro ⟨U, F, Φ, t₀, hF, -⟩
  obtain ⟨m, a, p, q, -, -, -, -, hk, ⟨hp, -⟩, ⟨hq, -⟩, -⟩ := hF.exists_pieces
  rcases hk with h | h | h | h | h <;> omega

/-- The family that makes a kink in a knot over the standard disc is a move, with the map of
the standard curl. -/
theorem exists_moveEvent : ∀ (N : ℕ) (k : Type) [CommRing k], 2 ≤ N →
    ∃ f, IsMoveEvent N k FirstMove.source FirstMove.target FirstMove.kinkMovie f := by
  intro N k _ hN
  obtain ⟨F, hF⟩ := StandardCurl.exists_isReidemeisterMap_curl hN true
  obtain ⟨τ₀, -, hτ₀⟩ := FirstMove.exists_cusp
  exact ⟨_, StandardCurl.disc, F, fun τ => KinkFamily.knot (FirstMove.stage τ), τ₀, hF, rfl,
    ⟨FirstMove.contDiff_family, fun _ _ _ => Iff.rfl⟩, FirstMove.placements_eqOn,
    fun τ _ x hx => FirstMove.kinkMovie_static τ x hx,
    fun τ _ hne => ⟨_, KinkFamily.plane_isProjectionOf (FirstMove.stage_mem τ)
      fun h => hne (FirstMove.stage_unique h hτ₀)⟩⟩

/-- Reidemeister moves induce isomorphisms: the map of a move of any of the three kinds is a movie
map of its cobordism, it is bijective, and it carries the part of each bidegree onto that part. -/
theorem isMovieMap_move : ∀ (N : ℕ) (k : Type) [CommRing k] (X Y : DrawnLink)
    (E : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram),
    IsMoveEvent N k X Y E f → IsMovieMap N k X Y E f ∧ Function.Bijective f ∧
      ∀ p, (KhR.part N k X.diagram p).map f = KhR.part N k Y.diagram p := by
  intro N k _ X Y E f h
  obtain ⟨U, F, Φ, t₀, hF, rfl, -⟩ := id h
  obtain ⟨g, -, hg⟩ := hF.exists_inverse
  refine ⟨.event (.inr (.inl h)) (EmptyMovie.isotopicB_refl _),
    LinkHomologyTest.homologyMap_bijective F g hg, fun p => le_antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using LinkHomologyTest.homologyMap_mem_part F p hx
  · exact ⟨g.homologyMap k y, by simpa using LinkHomologyTest.homologyMap_mem_part g p hy,
      LinearMap.congr_fun (LinkHomologyTest.homologyMap_homotopyInverse N k _ _ F g hg).2 y⟩

/-- A Reidemeister move happens over a disc: some point of the link, outside the cylinder over it,
stays where it is during the whole move. -/
theorem exists_fixed_of_isMoveEvent : ∀ (N : ℕ) (k : Type) [CommRing k] (X Y : DrawnLink)
    (E : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram),
    IsMoveEvent N k X Y E f →
      ∃ x ∈ X.link.carrier, ∀ t ∈ Set.Icc (0 : ℝ) 1, (x, t) ∈ E.carrier := by
  rintro N k _ X Y E f ⟨U, F, Φ, t₀, hF, -, -, -, hstatic, -⟩
  obtain ⟨m, a, p, q, -, -, -, -, hk, ⟨-, ha, -⟩, -⟩ := hF.exists_pieces
  obtain ⟨e, he, hprev⟩ := Set.nonempty_of_ncard_ne_zero (ha.trans_ne fun h => by
    rcases hk with h' | h' | h' | h' | h' <;> omega)
  obtain ⟨e', he', -⟩ := X.diagram.existsUnique_prev e
  have hout : X.diagram.tail e' ∉ U := fun h => hprev e' he' ⟨h, he' ▸ he.1⟩
  obtain ⟨x, hx, hxe⟩ := (Placement.image_support X.draws).subset
    ⟨_, Set.mem_iUnion.2 ⟨e', left_mem_segment ℝ _ _⟩, rfl⟩
  exact ⟨x, hx, fun t ht => (hstatic t ht x (by rwa [hxe, X.chart.injective.mem_set_image])).2 hx⟩

/-- A Reidemeister move or a flat piece changes the picture in a disc only: far out the diagrams
before and after it are placed alike. -/
theorem exists_chart_eq_of_event : ∀ (N : ℕ) (k : Type) [CommRing k] (X Y : DrawnLink)
    (E : LinkCobordism X.link Y.link) (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram),
    IsMoveEvent N k X Y E f ∨ IsFlatEvent N k X Y E f →
      ∃ R : ℝ, ∀ x, R < ‖x‖ → X.chart x = Y.chart x := by
  intro N k _ X Y E f h
  obtain ⟨U, hU, hchart⟩ : ∃ U, IsCompact U ∧ Set.EqOn X.chart Y.chart (interior U)ᶜ := by
    rcases h with ⟨U, F, Φ, t₀, ⟨m, tf, tg, hag, -⟩, -, -, hchart, -⟩ |
      ⟨U, T, d, F, z₀, H, ⟨m, hag, -⟩, -, hchart, -⟩ <;> exact ⟨U, hag.2.1, hchart⟩
  obtain ⟨R, hR⟩ := hU.isBounded.exists_norm_le
  exact ⟨R, fun x hx => hchart fun h => (hR x (interior_subset h)).not_gt hx⟩

/-- So a movie presents the kink, and its map is an isomorphism. -/
theorem exists_movie_firstMove : ∀ (N : ℕ) (k : Type) [CommRing k], 2 ≤ N →
    ∃ f, IsMovieMap N k FirstMove.source FirstMove.target FirstMove.kinkMovie f ∧
      Function.Bijective f := by
  intro N k _ hN
  obtain ⟨f, hf⟩ := exists_moveEvent N k hN
  have h := isMovieMap_move N k _ _ _ f hf
  exact ⟨f, h.1, h.2.1⟩

/-- A single event between empty drawn links whose surface is empty has the identity as its
map. -/
theorem event_empty_eq_id (E : LinkCobordism DrawnExamples.empty.link DrawnExamples.empty.link)
    (hE : E.carrier = ∅)
    (f : KhR N k DrawnExamples.empty.diagram →ₗ[k] KhR N k DrawnExamples.empty.diagram)
    (h : IsPlanarEvent N k DrawnExamples.empty DrawnExamples.empty E f ∨
      IsMoveEvent N k DrawnExamples.empty DrawnExamples.empty E f ∨
      IsFlatEvent N k DrawnExamples.empty DrawnExamples.empty E f) : f = LinearMap.id :=
  LinearMap.ext fun x => eq_of_heq (EmptyMovie.event_eq_id E hE rfl rfl f h x)

/-- However many events and whatever links in between, a movie of an empty surface between empty
links has the identity as its map, so the zero map is none over a nontrivial ring. -/
theorem isMovieMap_empty_iff : ∀ (N : ℕ) (k : Type) [CommRing k]
    (f : KhR N k DrawnExamples.empty.diagram →ₗ[k] KhR N k DrawnExamples.empty.diagram),
    IsMovieMap N k DrawnExamples.empty DrawnExamples.empty
      (LinkCobordism.cylinder DrawnExamples.empty.link) f ↔ f = LinearMap.id := by
  intro N k _ f
  refine ⟨fun h => LinearMap.ext fun x => ?_, fun h => h ▸ isMovieMap_cylinder k _⟩
  have hno : ∀ p, p ∉ DrawnExamples.empty.link.carrier := fun p hp => by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
    exact i.elim0
  refine eq_of_heq (EmptyMovie.eq_id h (Set.eq_empty_iff_forall_notMem.2 hno)
    (Set.eq_empty_iff_forall_notMem.2 hno) (Set.eq_empty_iff_forall_notMem.2 fun _ hp => ?_) x)
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
  exact i.elim0

/-- Over a nontrivial ring no such event has the zero map. -/
theorem event_empty_ne_zero [Nontrivial k]
    (E : LinkCobordism DrawnExamples.empty.link DrawnExamples.empty.link) (hE : E.carrier = ∅) :
    ¬ (IsPlanarEvent N k DrawnExamples.empty DrawnExamples.empty E 0 ∨
      IsMoveEvent N k DrawnExamples.empty DrawnExamples.empty E 0 ∨
      IsFlatEvent N k DrawnExamples.empty DrawnExamples.empty E 0) := fun h => by
  obtain ⟨a, b, hab⟩ := (LinkHomologyTest.empty_part_nontrivial N k).exists_pair_ne
  have hz : ∀ z : KhR N k emptyDiagram, z = 0 := fun z =>
    (LinearMap.congr_fun (event_empty_eq_id E hE 0 h) z).symm
  exact hab (Subtype.ext ((hz _).trans (hz _).symm))

/-- The product over the empty link has empty surface, so these tests apply to it. -/
theorem cylinder_empty_carrier :
    (LinkCobordism.cylinder DrawnExamples.empty.link).carrier = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hp => by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
    exact i.elim0

theorem crossingless_resolution (D : DrawnDiagram) [IsEmpty (Fin D.numCrossings)]
    (hD : D.IsUncoloured) (r : D.State) :
    (∀ j, (D.resolution r).thickness j = 1) ∧
      webSupport (D.resolution r) = diagramSupport D := by
  classical
  have hth : ∀ x, D.pieceThickness r x = 1 := by
    rintro (e | ⟨c, -⟩)
    · simp [DrawnDiagram.pieceThickness, DrawnDiagram.IsPlain, hD e]
    · exact isEmptyElim c
  refine ⟨fun j => hth (D.pieceAt r j), ?_⟩
  ext x
  simp only [webSupport, diagramSupport, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    change x ∈ segment ℝ (D.pieceTail (D.pieceAt r j)) (D.pieceHead (D.pieceAt r j)) at hj
    rcases hp : D.pieceAt r j with e | ⟨c, -⟩
    · rw [hp] at hj
      exact ⟨e, hj⟩
    · exact isEmptyElim c
  · rintro ⟨e, he⟩
    obtain ⟨j, hj⟩ : ∃ j, D.pieceAt r j = .inl e := by
      by_contra hn
      have h := D.sum_pieceAt r fun x => if x = .inl e then 1 else 0
      rw [Finset.sum_eq_zero fun j _ => if_neg fun h => hn ⟨j, h⟩] at h
      simp [hth] at h
    refine ⟨j, ?_⟩
    change x ∈ segment ℝ (D.pieceTail (D.pieceAt r j)) (D.pieceHead (D.pieceAt r j))
    rw [hj]
    exact he

theorem diamond_in_disc {x : ℝ × ℝ}
    (hx : x ∈ diagramSupport (DrawnCurves.diamond true 1 one_pos)) :
    x ∈ interior (roundDisc 0 2) := by
  obtain ⟨e, a, b, ha, hb, hab, rfl⟩ := Set.mem_iUnion.1 hx
  obtain rfl : a = 1 - b := by linarith
  refine lt_mem_interior ?_
  fin_cases e <;> simp [DrawnCurves.corner] <;> nlinarith

/-- Over the circle the projection of a point of height zero lies on the placed diamond exactly if
the point is on the unknot. -/
theorem mem_circle_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ DrawnExamples.circle.link.carrier ↔
      x 2 = 0 ∧ ∃ q ∈ diagramSupport DrawnExamples.circle.diagram,
        DrawnExamples.circle.chart q = planeProj x := by
  obtain ⟨-, -, comp, u, hu, -, hall, -⟩ := DrawnExamples.circle.draws
  constructor
  · intro hx
    obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨e, s, hs, hL⟩ := hall i θ
    refine ⟨Knot.unknot_apply_two i θ, AffineMap.lineMap (DrawnExamples.circle.diagram.tail e)
      (DrawnExamples.circle.diagram.head e) s, Set.mem_iUnion.2 ⟨e, ?_⟩, ?_⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨s, hs, rfl⟩
    · rw [hL]
      exact ((hu e).2.2 s hs).symm
  · rintro ⟨hz, q, hq, hp⟩
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 hq
    rw [segment_eq_image_lineMap] at he
    obtain ⟨s, hs, rfl⟩ := he
    rw [← (hu e).2.2 s hs] at hp
    refine Set.mem_iUnion.2 ⟨comp e, u e s, ?_⟩
    simp only [planeProj, Prod.mk.injEq] at hp
    ext j
    fin_cases j
    · exact hp.1
    · exact hp.2
    · exact (Knot.unknot_apply_two _ _).trans hz.symm

theorem foamMap_downFoam_mem_part (Γ : PlaneWeb) (y : StateSpace N ℤ Γ) (j : ℤ)
    (hy : y ∈ StateSpace.part N ℤ Γ j) :
    StateSpace.foamMap N ℤ (IsSubdivision.refl Γ).downFoam y ∈ StateSpace.part N ℤ Γ j := by
  rw [← (IsSubdivision.refl Γ).stateSpaceEquiv_toLinearMap, LinearEquiv.coe_coe]
  exact ((IsSubdivision.refl Γ).stateSpaceEquiv_mem_part_iff y j).2 hy

/-- The product foam over a crossingless diagram in a disc is a flat piece: it has the diagram
times the interval as its points and gives a chain map of degree zero. -/
theorem exists_flatMap_product (D : DrawnDiagram) [IsEmpty (Fin D.numCrossings)]
    (hD : D.IsUncoloured) (U : Set (ℝ × ℝ)) (hU : StrictConvex ℝ U) (hUc : IsCompact U)
    (hne : (interior U).Nonempty) (hin : diagramSupport D ⊆ interior U) :
    ∃ (T : LocalTerm N) (F : GradedChainMap N D D 0),
      IsFlatMap U T F ∧ T.support = diagramSupport D ×ˢ Set.Icc (0 : ℝ) 1 := by
  classical
  let r₀ : D.State := fun c => isEmptyElim c
  have hone : ∀ r : D.State, r = r₀ := fun r => funext fun c => isEmptyElim c
  obtain ⟨hth, hweb⟩ := crossingless_resolution D hD r₀
  let R := IsSubdivision.refl (D.resolution r₀)
  let W := R.downFoam
  have hsupp : foamSupport W = diagramSupport D ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [foamSupport_downFoam_refl, hweb]
  have hmem : ∀ t i, (W.vertex t i).1 ∈ U := fun t i => by
    have h : W.vertex t i ∈ foamSupport W :=
      Set.mem_iUnion.2 ⟨t, subset_convexHull ℝ _ ⟨i, rfl⟩⟩
    rw [hsupp] at h
    exact interior_subset (hin h.1)
  let G : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D.Chain N ℤ i := fun i =>
    LinearMap.pi fun s => (StateSpace.foamMap N ℤ
      (IsSubdivision.refl (D.resolution s.1)).downFoam).comp (LinearMap.proj s)
  have hcross : D.numCrossings = 0 :=
    Nat.eq_zero_of_not_pos fun h => isEmptyElim (⟨0, h⟩ : Fin D.numCrossings)
  let F : GradedChainMap N D D 0 :=
    { toFun := G
      comm := fun i i' => by
        rw [HomologyTest.differential_of_crossingless N ℤ D hcross, LinearMap.zero_comp,
          LinearMap.comp_zero]
      shifts := fun i j x hx s hs => by
        rw [add_zero]
        rw [DrawnDiagram.chainPart, Submodule.mem_pi] at hx
        exact foamMap_downFoam_mem_part (D.resolution s.1) (x s) _ (hx s hs) }
  have hF : F.component r₀ r₀ = StateSpace.foamMap N ℤ W := by
    refine LinearMap.ext fun y => ?_
    rw [GradedChainMap.component, dif_pos rfl]
    simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval]
    exact congrArg (StateSpace.foamMap N ℤ W) (Pi.single_eq_same _ _)
  let P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) := {p | ∃ t r, (∀ i, (W.vertex t i).1 ∈ U) ∧
    p.1 = (fun i => W.vertex t (i + r)) ∧ p.2 = W.thickness (W.toFoam.facet t)}
  have hfits : FitsDisc D U 0 :=
    ⟨Nat.zero_le _, fun e => .inl ⟨interior_subset (hin (Set.mem_iUnion.2
      ⟨e, left_mem_segment ℝ _ _⟩)), interior_subset (hin (Set.mem_iUnion.2
      ⟨e, right_mem_segment ℝ _ _⟩))⟩, fun c => isEmptyElim c, fun c => isEmptyElim c⟩
  refine ⟨(1, P, []), F, ⟨0, ⟨hU, hUc, hne, hD, hD, hfits, hfits, rfl, fun c => isEmptyElim c⟩,
    hcross, hcross, rfl, rfl, ?_, fun r r' => ?_⟩, ?_⟩
  · rintro p ⟨t, r, -, -, hp⟩
    rw [hp]
    show subdivisionLabel (D.resolution r₀) (D.resolution r₀) t = 1
    unfold subdivisionLabel
    split <;> exact hth _
  · obtain rfl := hone r
    obtain rfl := hone r'
    refine ⟨fun h => absurd (fun c => isEmptyElim c) h, fun _ => ⟨W,
      ⟨rfl, fun t ⟨i, hi⟩ => absurd (hmem t i) hi, ?_, by simp [LocalTerm.dots], ?_⟩, hF⟩⟩
    · rintro ⟨y, z⟩ ⟨⟨hy, hyU⟩, -⟩
      rw [hweb] at hy
      exact absurd (interior_subset (hin hy)) hyU
    · exact ⟨fun j => j.elim0, fun j => j.elim0, fun f => by
        rw [Finset.prod_eq_one fun j _ => j.elim0]; rfl⟩
  · rw [← hsupp]
    ext x
    simp only [LocalTerm.support, LocalTerm.pieces, P, foamSupport, Set.mem_iUnion]
    constructor
    · rintro ⟨p, ⟨t, r, -, h1, -⟩, hx⟩
      refine ⟨t, convexHull_mono ?_ (h1 ▸ hx)⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨i + r, rfl⟩
    · rintro ⟨t, hx⟩
      exact ⟨(fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t)),
        ⟨t, 0, hmem t, rfl, rfl⟩, by simpa using hx⟩

/-- The product over the round circle is a flat event: the product foam over the diamond, in a
disc round it, at height zero. -/
theorem exists_flatEvent_circle : ∀ (N : ℕ) (k : Type) [CommRing k],
    ∃ f, IsFlatEvent N k DrawnExamples.circle DrawnExamples.circle
      (LinkCobordism.cylinder DrawnExamples.circle.link) f := by
  intro N k _
  have : IsEmpty (Fin DrawnExamples.circle.diagram.numCrossings) := ⟨fun c => c.elim0⟩
  obtain ⟨T, F, hF, hT⟩ := exists_flatMap_product (N := N) DrawnExamples.circle.diagram
    DrawnExamples.circle.uncoloured (roundDisc 0 2) (strictConvex_roundDisc 0 2)
    (isCompact_roundDisc 0 2) ⟨0, lt_mem_interior (by norm_num)⟩ fun x hx => diamond_in_disc hx
  refine ⟨_, roundDisc 0 2, T, 0, F, 0, fun _ => DrawnExamples.circle.chart, hF,
    rfl, fun _ _ => rfl, DrawnExamples.circle.chart.continuous.comp continuous_snd,
    fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl,
    fun t ht x _ => ?_⟩
  refine (mem_circle_iff x).trans ⟨fun ⟨hz, q, hq, hp⟩ => ⟨hz, q,
    interior_subset (diamond_in_disc hq), hp, ?_⟩, fun ⟨hz, q, _, hp, hs⟩ => ⟨hz, q, ?_, hp⟩⟩
  · rw [hT]
    exact ⟨hq, ht⟩
  · rw [hT] at hs
    exact hs.1

/-- The cap is a flat event: the circle is born from the empty link at one height, and its levels
are those of the birth foam moved by homeomorphisms of the plane.  Its map has the sign `1`. -/
theorem isFlatEvent_birth (T : LocalTerm N)
    (F : GradedChainMap N RoundCircle.source.diagram RoundCircle.target.diagram (1 - (N : ℤ)))
    (hF : IsFlatMap (roundDisc 0 7) T F)
    (hT : T.support = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
      RoundCircle.taxi p.1 = RoundCircle.coneLevel p.2}) :
    IsFlatEvent N k RoundCircle.source RoundCircle.target RoundCircle.cap (F.homologyMap k) := by
  refine ⟨roundDisc 0 7, T, _, F, 0, RoundCircle.level, hF, ?_, RoundPieces.birth hT⟩
  rw [RoundPieces.eulerCharacteristic_cap]
  exact (one_smul ℤˣ (F.homologyMap k)).symm

/-- The cap backwards is a flat event, the death of the circle.  Its map has the sign `-1`. -/
theorem isFlatEvent_death (T : LocalTerm N)
    (F : GradedChainMap N RoundCircle.target.diagram RoundCircle.source.diagram (1 - (N : ℤ)))
    (hF : IsFlatMap (roundDisc 0 7) T F)
    (hT : T.support = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧
      RoundCircle.taxi p.1 = RoundCircle.coneLevel (1 - p.2)}) :
    IsFlatEvent N k RoundCircle.target RoundCircle.source RoundCircle.cap.reverse
      (-F.homologyMap k) := by
  refine ⟨roundDisc 0 7, T, _, F, 0, fun t => RoundCircle.level (1 - t), hF, ?_,
    RoundPieces.death hT⟩
  rw [RoundPieces.eulerCharacteristic_reverse_cap]
  exact (neg_one_smul ℤ (F.homologyMap k)).symm

/-- The map of the cap keeps the homological degree and moves the quantum degree by `1 - N`, as
the Euler characteristic of a disc is one. -/
theorem exists_birth_degree : ∀ (N : ℕ) (k : Type) [CommRing k],
    ∃ f, IsFlatEvent N k RoundCircle.source RoundCircle.target RoundCircle.cap f ∧
      ∀ p x, x ∈ KhR.part N k RoundCircle.source.diagram p →
        f x ∈ KhR.part N k RoundCircle.target.diagram (p.1, p.2 + (1 - (N : ℤ))) := by
  intro N k _
  obtain ⟨T, F, hF, hT⟩ := exists_flatMap_birth N (show (2 : ℝ) ≤ 7 by norm_num)
  exact ⟨_, isFlatEvent_birth T F hF hT,
    fun p x hx => LinkHomologyTest.homologyMap_mem_part F p hx⟩

/-- The map of the birth, between the diagrams of the two drawn links. -/
theorem exists_birthMap_injective (hN : 0 < N) : ∃ (T : LocalTerm N)
    (F : GradedChainMap N RoundCircle.source.diagram RoundCircle.target.diagram (1 - (N : ℤ))),
    IsFlatMap (roundDisc 0 7) T F ∧ T.support = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
      RoundCircle.taxi p.1 = RoundCircle.coneLevel p.2} ∧
    ∀ (k : Type) [CommRing k], Function.Injective (F.homologyMap k) :=
  exists_flatMap_birth_injective hN (by norm_num)

/-- A movie of the cap has an injective map: the birth of a circle carries the class of the empty
diagram to a nonzero class in bidegree `(0, 1 - N)`. -/
theorem exists_movie_birth_injective : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k], 0 < N →
    ∃ f, IsMovieMap N k RoundCircle.source RoundCircle.target RoundCircle.cap f ∧
      Function.Injective f ∧
      ∃ x ∈ KhR.part N k RoundCircle.source.diagram (0, 0), f x ≠ 0 ∧
        f x ∈ KhR.part N k RoundCircle.target.diagram (0, 1 - (N : ℤ)) := by
  intro N k _ _ hN
  obtain ⟨T, F, hF, hT, hinj⟩ := exists_birthMap_injective hN
  have hne : Nontrivial (KhR.part N k RoundCircle.source.diagram (0, 0)) :=
    LinkHomologyTest.empty_part_nontrivial N k
  obtain ⟨a, b, hab⟩ := hne.exists_pair_ne
  refine ⟨_, .event (.inr (.inr (isFlatEvent_birth T F hF hT))) (EmptyMovie.isotopicB_refl _),
    hinj k, (a - b).1, (a - b).2, fun e => hab ?_, ?_⟩
  · exact sub_eq_zero.1 (Subtype.ext (hinj k (e.trans (map_zero _).symm)))
  · have := LinkHomologyTest.homologyMap_mem_part F (0, 0) (a - b).2
    rwa [zero_add] at this

/-- The cap is a flat event. -/
theorem exists_birth : ∀ (N : ℕ) (k : Type) [CommRing k],
    ∃ f, IsFlatEvent N k RoundCircle.source RoundCircle.target RoundCircle.cap f :=
  fun N k _ => (exists_birth_degree N k).imp fun _ h => h.1

/-- So a movie presents the cap. -/
theorem exists_movie_birth : ∀ (N : ℕ) (k : Type) [CommRing k],
    ∃ f, IsMovieMap N k RoundCircle.source RoundCircle.target RoundCircle.cap f :=
  fun N k _ => (exists_birth N k).imp fun _ h =>
    .event (.inr (.inr h)) (EmptyMovie.isotopicB_refl _)

/-- A movie of the cap has a map that keeps the homological degree and moves the quantum degree by
`1 - N`, as a disc has Euler characteristic one. -/
theorem exists_movie_birth_degree : ∀ (N : ℕ) (k : Type) [CommRing k],
    ∃ f, IsMovieMap N k RoundCircle.source RoundCircle.target RoundCircle.cap f ∧
      ∀ p x, x ∈ KhR.part N k RoundCircle.source.diagram p →
        f x ∈ KhR.part N k RoundCircle.target.diagram (p.1, p.2 + (1 - (N : ℤ))) :=
  fun N k _ => (exists_birth_degree N k).imp fun _ h =>
    ⟨.event (.inr (.inr h.1)) (EmptyMovie.isotopicB_refl _), h.2⟩

/-- The class of the cobordism matters: for `N ≥ 2` a round sphere over the empty link has zero as
a movie map, and over a nontrivial ring the product over that link has not. -/
theorem isMovieMap_sphere_zero : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k], 2 ≤ N →
    RoundSphere.sphere.carrier.Nonempty ∧
      IsMovieMap N k RoundCircle.source RoundCircle.source RoundSphere.sphere 0 ∧
      ¬ IsMovieMap N k RoundCircle.source RoundCircle.source
        (LinkCobordism.cylinder RoundCircle.source.link) 0 := by
  intro N k _ _ hN
  refine ⟨RoundSphere.sphere_nonempty, .event (.inr (.inr (exists_flatPiece_sphere hN k)))
    (EmptyMovie.isotopicB_refl _), fun h => ?_⟩
  have hno : ∀ p, p ∉ RoundCircle.source.link.carrier := fun p hp => by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
    exact i.elim0
  have hid : ∀ x : KhR N k emptyDiagram, x = 0 := fun x =>
    (eq_of_heq (EmptyMovie.eq_id h (Set.eq_empty_iff_forall_notMem.2 hno)
      (Set.eq_empty_iff_forall_notMem.2 hno) (Set.eq_empty_iff_forall_notMem.2 fun _ hp => by
        obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
        exact i.elim0) x)).symm
  obtain ⟨a, b, hab⟩ := (LinkHomologyTest.empty_part_nontrivial N k).exists_pair_ne
  exact hab (Subtype.ext ((hid a.1).trans (hid b.1).symm))

theorem eq_zero_of_mem_part {D : DrawnDiagram} {p q : ℤ × ℤ} (hpq : p ≠ q) {x : KhR N k D}
    (hp : x ∈ KhR.part N k D p) (hq : x ∈ KhR.part N k D q) : x = 0 := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have h := congrArg (KhR.proj N k D p.1 p.2) hb
  rw [KhR.proj_of_self, KhR.proj_of_ne hpq.symm] at h
  rw [← h, map_zero]

theorem eulerCharacteristic_sphere :
    AlgebraicTopology.eulerCharacteristic RoundSphere.sphere.surface = 2 := by
  rw [RoundSphere.sphere, LinkCobordism.eulerCharacteristic_surface_stack,
    RoundPieces.eulerCharacteristic_cap, RoundPieces.eulerCharacteristic_reverse_cap]
  rfl

/-- For `N ≥ 2` zero is the one movie map of the round sphere. -/
theorem isMovieMap_sphere_iff : ∀ (N : ℕ) (k : Type) [CommRing k]
    (f : KhR N k RoundCircle.source.diagram →ₗ[k] KhR N k RoundCircle.source.diagram), 2 ≤ N →
    (IsMovieMap N k RoundCircle.source RoundCircle.source RoundSphere.sphere f ↔ f = 0) := by
  intro N k _ f hN
  refine ⟨fun h => ?_, fun h => h ▸ .event (.inr (.inr (exists_flatPiece_sphere hN k)))
    (EmptyMovie.isotopicB_refl _)⟩
  have hp : ((0, 0) : ℤ × ℤ) +
      (0, (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic RoundSphere.sphere.surface) ≠
        (0, 0) := fun e => by
    have e2 := congrArg Prod.snd e
    rw [eulerCharacteristic_sphere] at e2
    simp at e2
    omega
  have hu := KhovanovStudies.LasagnaAlgebra.emptyUnit_mem_part N k
  obtain ⟨a, ha⟩ := KhovanovStudies.LasagnaAlgebra.exists_eq_smul_emptyUnit N k
    (f (KhovanovStudies.LasagnaAlgebra.emptyUnit N k))
  have h0 : f (KhovanovStudies.LasagnaAlgebra.emptyUnit N k) = 0 :=
    eq_zero_of_mem_part hp (map_mem_part h hu) (ha ▸ Submodule.smul_mem _ a hu)
  refine LinearMap.ext fun x => ?_
  obtain ⟨d, rfl⟩ := KhovanovStudies.LasagnaAlgebra.exists_eq_smul_emptyUnit N k x
  exact (map_smul f d _).trans ((congrArg (d • ·) h0).trans (smul_zero d))

/-- A saddle.  Over a connected surface with Euler characteristic `-1` two ovals merge into an
ellipse, by a movie of one flat piece.  Its map is that of the piece of foam, with the sign `1`, and
has quantum degree `N - 1`.  For `N = 1` no flat piece between these links has another map. -/
theorem exists_merging : ∀ (N : ℕ) (k : Type) [CommRing k],
    ∃ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link) (U : Set (ℝ × ℝ)) (T : LocalTerm N)
      (F : GradedChainMap N X.diagram Y.diagram ((N : ℤ) - 1)),
      X.numComponents = 2 ∧ Y.numComponents = 1 ∧ S.carrier = saddleCobordism.reverse.carrier ∧
        IsConnected S.surface ∧ AlgebraicTopology.eulerCharacteristic S.surface = -1 ∧
          IsFlatMap U T F ∧ IsMovieMap N k X Y S (F.homologyMap k) ∧
            (N = 1 → ∀ E f, IsFlatEvent N k X Y E f → f = F.homologyMap k) := by
  intro N k _
  obtain ⟨X, Y, S, E, U, T, F, hX, hY, hS, hc, hχ, hE, hF, h⟩ :=
    FloerLinks.MorseFlat.OvalSaddle.exists_flatEvent N
  refine ⟨X, Y, S, U, T, F, hX, hY, hS, hc, hχ, hF, .event (.inr (.inr (h k))) hE, ?_⟩
  rintro rfl E' f hf
  exact flatEvent_unique k hf (h k)

/-- A sphere with `N - 1` dots is `1`: the death of a circle takes the chain map of a disc with
`N - 1` dots to the identity. -/
theorem exists_death_dots : ∀ (N : ℕ) (k : Type) [CommRing k], 0 < N →
    ∃ (f : KhR N k RoundCircle.target.diagram →ₗ[k] KhR N k RoundCircle.source.diagram)
      (G : GradedChainMap N RoundCircle.source.diagram RoundCircle.target.diagram ((N : ℤ) - 1)),
      IsMovieMap N k RoundCircle.target RoundCircle.source RoundCircle.cap.reverse f ∧
      (∀ r s (hE : IsEmpty (Fin (RoundCircle.source.diagram.resolution r).numEdges))
        (hΓ : IsDiamondWeb (RoundCircle.target.diagram.resolution s)),
        G.component r s = StateSpace.foamMap N ℤ
          (FoamBetween.polygonStep (hΓ.isPolygonStep hE) (dotPower (N - 1)))) ∧
      f.comp (G.homologyMap k) = LinearMap.id := by
  intro N k _ hN
  obtain ⟨T, F, G, hF, hT, hG, hFG⟩ := RoundMaps.exists_death_dots hN
    (D := RoundCircle.source.diagram) (D' := RoundCircle.target.diagram) rfl rfl
  refine ⟨-F.homologyMap k, G,
    .event (.inr (.inr (isFlatEvent_death T F hF hT))) (EmptyMovie.isotopicB_refl _), hG, ?_⟩
  rw [LinearMap.neg_comp, hFG, neg_neg]

/-- For `N = 1`, where a sphere needs no dots, a flat piece and any flat piece back compose to the
identity, as a splitting saddle and a death, or a birth and a merging saddle. -/
theorem flatEvent_comp_one : ∀ (k : Type) [CommRing k] (X Y : DrawnLink)
    (E : LinkCobordism X.link Y.link) (E' : LinkCobordism Y.link X.link)
    (f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram) (g : KhR 1 k Y.diagram →ₗ[k] KhR 1 k X.diagram),
    IsFlatEvent 1 k X Y E f → IsFlatEvent 1 k Y X E' g → g.comp f = LinearMap.id := by
  intro k _ X Y E E' f g hf hg
  obtain ⟨p, d, F, hF, hp, hn⟩ := exists_isRootNormal_of_isFlatEvent hf
  obtain ⟨q, e, G, hG, hq, hm⟩ := exists_isRootNormal_of_isFlatEvent hg
  obtain ⟨a, ha⟩ := CobordismSign.even_eulerCharacteristic_add E
  obtain ⟨b, hb⟩ := CobordismSign.even_eulerCharacteristic_add E'
  have h := homologyMap_eq_smul_id k X.uncoloured
    ((isRootBalanced_of_isRootNormal hn).compose_isRootNormal Y.uncoloured X.uncoloured hm)
  have hs : CobordismSign.sign E' * CobordismSign.sign E = (p + q).negOnePow := by
    rw [CobordismSign.sign, CobordismSign.sign, ← Int.negOnePow_add]
    congr 1
    omega
  rw [FloerLinks.FoamKom.homologyMap_compose, ← hF, ← hG, CobordismSign.smul_comp_smul, hs] at h
  exact smul_left_cancel _ h

/-- A birth has the sign `1`: for `N = 1` the map of its piece of foam is the one map of a flat
piece over the cap. -/
theorem flatEvent_birth_one : ∀ (k : Type) [CommRing k] (T : LocalTerm 1)
    (F : GradedChainMap 1 RoundCircle.source.diagram RoundCircle.target.diagram
      (1 - ((1 : ℕ) : ℤ))), IsFlatMap (roundDisc 0 7) T F → T.support = {p | 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
      RoundCircle.taxi p.1 = RoundCircle.coneLevel p.2} →
    ∀ f, IsFlatEvent 1 k RoundCircle.source RoundCircle.target RoundCircle.cap f ↔
      f = F.homologyMap k :=
  fun k _ T F hF hT _ => ⟨fun hf => flatEvent_unique k hf (isFlatEvent_birth T F hF hT),
    fun hf => hf ▸ isFlatEvent_birth T F hF hT⟩

/-- For `N = 1` flat pieces from `X` to `Y` and from `Y` to `Z` compose to the map of every flat
piece from `X` to `Z`.  So a birth and a merging saddle that undoes it have the map of the
product. -/
theorem flatEvent_comp_eq_one : ∀ (k : Type) [CommRing k] (X Y Z : DrawnLink)
    (E : LinkCobordism X.link Y.link) (E' : LinkCobordism Y.link Z.link)
    (E'' : LinkCobordism X.link Z.link) (f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram)
    (g : KhR 1 k Y.diagram →ₗ[k] KhR 1 k Z.diagram) (h : KhR 1 k X.diagram →ₗ[k] KhR 1 k Z.diagram),
    IsFlatEvent 1 k X Y E f → IsFlatEvent 1 k Y Z E' g → IsFlatEvent 1 k X Z E'' h →
      g.comp f = h :=
  fun k _ _ _ _ _ _ _ _ _ _ => flatEvent_comp_eq k

/-- So the death of the round circle after its birth is the identity. -/
theorem death_comp_birth_one : ∀ (k : Type) [CommRing k]
    (f : KhR 1 k RoundCircle.source.diagram →ₗ[k] KhR 1 k RoundCircle.target.diagram)
    (g : KhR 1 k RoundCircle.target.diagram →ₗ[k] KhR 1 k RoundCircle.source.diagram),
    IsFlatEvent 1 k RoundCircle.source RoundCircle.target RoundCircle.cap f →
      IsFlatEvent 1 k RoundCircle.target RoundCircle.source RoundCircle.cap.reverse g →
        g.comp f = LinearMap.id :=
  fun k _ f g => flatEvent_comp_one k _ _ _ _ f g

/-- For `N = 1` the round sphere is a flat piece, and its map is the identity, whichever piece is
taken. -/
theorem isFlatEvent_sphere_one : ∀ (k : Type) [CommRing k]
    (f : KhR 1 k RoundCircle.source.diagram →ₗ[k] KhR 1 k RoundCircle.source.diagram),
    IsFlatEvent 1 k RoundCircle.source RoundCircle.source RoundSphere.sphere f ↔
      f = LinearMap.id := by
  intro k _ f
  have hid : IsFlatEvent 1 k RoundCircle.source RoundCircle.source RoundSphere.sphere
      LinearMap.id := by
    obtain ⟨T, F, hF, hT, hc⟩ := SphereMap.exists_flatMap (D := RoundCircle.source.diagram) rfl
    refine ⟨_, T, _, F, 0, fun t => RoundCircle.level (RoundSphere.capTime t), hF, ?_,
      SphereMap.levels hT⟩
    rw [eulerCharacteristic_sphere, hc]
    exact (neg_neg _).symm.trans (neg_one_smul ℤ _).symm
  refine ⟨fun h => ?_, fun h => h ▸ hid⟩
  exact (LinearMap.id_comp f).symm.trans (flatEvent_comp_one k _ _ _ _ f _ h hid)

/-- Over the product of the empty link twice the identity is no movie map over `ℤ`. -/
theorem not_isMovieMap_two : ∀ N : ℕ,
    ¬ IsMovieMap N ℤ DrawnExamples.empty DrawnExamples.empty
      (LinkCobordism.cylinder DrawnExamples.empty.link) ((2 : ℤ) • LinearMap.id) := by
  intro N h
  have e := (isMovieMap_empty_iff N ℤ _).1 h
  obtain ⟨a, b, hab⟩ := (LinkHomologyTest.empty_part_nontrivial N ℤ).exists_pair_ne
  have hz : ∀ z : KhR N ℤ DrawnExamples.empty.diagram, z = 0 := fun z => by
    have h' : z + z = z := (two_smul ℤ z).symm.trans (LinearMap.congr_fun e z)
    exact add_left_cancel (h'.trans (add_zero z).symm)
  exact hab (Subtype.ext ((hz a.1).trans (hz b.1).symm))

theorem turnLink_eq_self {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {a : ℝ} {m : ℤ}
    (h : a = 2 * Real.pi * m) : turnLink a L = L := by
  refine Link.ext fun i t => ?_
  have hp := planeProj_verticalTurn a (L i t)
  rw [h, planeTurn_two_pi_mul_int] at hp
  rw [turnLink_apply, h]
  ext j
  fin_cases j
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp
  · exact verticalTurn_apply_two _ _

/-- A planar event that moves: a cobordism that turns the curl once about the vertical axis has
levels other than the curl, and the identity is a movie map of it. -/
theorem exists_fullTurn : ∀ (N : ℕ) (k : Type) [CommRing k],
    ∃ E : LinkCobordism DrawnExamples.curl.link DrawnExamples.curl.link,
      (∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ x, (x, t) ∈ E.carrier ∧ x ∉ DrawnExamples.curl.link.carrier) ∧
        IsMovieMap N k DrawnExamples.curl DrawnExamples.curl E LinearMap.id := by
  intro N k _
  let L := DrawnExamples.curl.link
  let a : ℝ → ℝ := fun t => 2 * Real.pi * smoothStep (1 / 3) (2 / 3) t
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul (contDiff_smoothStep _ _)
  have hlo : ∀ t ≤ 1 / 3, a t = 2 * Real.pi * ((0 : ℤ) : ℝ) := fun t ht => by
    show 2 * Real.pi * smoothStep (1 / 3) (2 / 3) t = _
    rw [smoothStep_of_le (by norm_num : (1 : ℝ) / 3 < 2 / 3) ht, Int.cast_zero]
  have hhi : ∀ t ≥ 2 / 3, a t = 2 * Real.pi * ((1 : ℤ) : ℝ) := fun t ht => by
    show 2 * Real.pi * smoothStep (1 / 3) (2 / 3) t = _
    rw [smoothStep_of_ge (by norm_num : (1 : ℝ) / 3 < 2 / 3) ht, Int.cast_one]
  have hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => turnLink (a p.1) L i p.2 := fun i => by
    simp only [turnLink_apply, verticalTurn]
    exact (contDiff_planarMap
      ((((Complex.ofRealCLM.contDiff.comp (ha.comp contDiff_fst)).mul contDiff_const)).cexp)
      (((((Complex.ofRealCLM.contDiff.comp (ha.comp contDiff_fst)).mul contDiff_const)).cexp).mul
        contDiff_const)).clm_apply ((L.contDiff i).comp contDiff_snd)
  let S := LinkCobordism.ofFamily (fun t => turnLink (a t) L) hΦ (ε := 1 / 3) (by norm_num)
    (fun t ht => by rw [hlo t ht.le, hlo 0 (by norm_num)])
    (fun t ht => by rw [hhi t (by linarith), hhi 1 (by norm_num)])
  obtain ⟨E, hE⟩ : ∃ E : LinkCobordism L L, E.carrier = S.carrier :=
    (fun L₀ L₁ (S : LinkCobordism L₀ L₁) (h₀ : L₀ = L) (h₁ : L₁ = L) => by
      subst h₀ h₁
      exact ⟨S, rfl⟩ : ∀ (L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) _)
        (S : LinkCobordism L₀ L₁), L₀ = L → L₁ = L →
          ∃ E : LinkCobordism L L, E.carrier = S.carrier)
      _ _ S (turnLink_eq_self L (hlo 0 (by norm_num))) (turnLink_eq_self L (hhi 1 (by norm_num)))
  refine ⟨E, ?_, isMovieMap_fullTurn N k _ E ha (m := 1) (by rw [hlo 0 (by norm_num)]; simp)
    (hhi 1 (by norm_num)) fun t _ x => ?_⟩
  · obtain ⟨t, ht, hat⟩ : Real.pi / 2 ∈ a '' Set.Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one ha.continuous.continuousOn ?_
      rw [hlo 0 (by norm_num), hhi 1 (by norm_num)]
      constructor <;> norm_num <;> linarith [Real.pi_pos]
    refine ⟨t, ht, verticalTurn (Real.pi / 2) (L (0 : Fin 1) (Real.pi / 2)), ?_, fun hx => ?_⟩
    · rw [hE]
      refine Set.mem_iUnion.2 ⟨(0 : Fin 1), Real.pi / 2, ?_⟩
      show turnLink (a t) L (0 : Fin 1) (Real.pi / 2) = _
      rw [hat]
      rfl
    · obtain ⟨i, θ, hθ⟩ := Set.mem_iUnion.1 hx
      have h0 := congrArg planeProj hθ
      rw [planeProj_verticalTurn, planeTurn_apply] at h0
      simp [L, DrawnExamples.curl, planeProj, Knot.kinkKnot_apply, Knot.kinkKnotCurve] at h0
      replace h0 : kinkKnotCurve 0 θ 1 = 1 := h0.2
      simp [kinkKnotCurve] at h0
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ - Real.cos θ)]
  · rw [hE]
    show x ∈ (turnLink (a t) L).carrier ↔ _
    rw [Link.carrier, Link.carrier, Set.image_iUnion]
    simp only [← Set.range_comp]
    rfl

/-! ### Isotopies of the plane -/

/-- Diagrams drawn on links with the same points have their free points at the same places. -/
theorem image_freeSupport_subset {m n : ℕ} {D D' : DrawnDiagram}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D K h) (hD' : Draws D' K' h')
    (hK : K.carrier = K'.carrier) : h '' freeSupport D ⊆ h' '' freeSupport D' := by
  rintro _ ⟨x, ⟨hx, hfree⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := ((Placement.image_support hD').trans
    ((congrArg _ hK.symm).trans (Placement.image_support hD).symm)).superset ⟨x, hx, rfl⟩
  refine ⟨y, ⟨hy, fun c hc => ?_⟩, hyx⟩
  obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := Placement.isDouble_crossPoint hD' hc
  obtain ⟨c', hc'⟩ := Placement.exists_crossPoint_of_double hD (hK ▸ hu) (hK ▸ hv) huv
    (eu.trans ev.symm)
  rw [eu, hyx, Homeomorph.symm_apply_apply] at hc'
  exact hfree c' hc'

/-- Plain points are free. -/
theorem plainSupport_subset_freeSupport (D : DrawnDiagram) : plainSupport D ⊆ freeSupport D := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hx
  refine ⟨Set.mem_iUnion.2 ⟨e, hxe⟩, fun c hc => ?_⟩
  obtain ⟨p, hp, h₁, h₂, -, -⟩ := Placement.exists_crossPoint c
  obtain rfl := Placement.crossPoint_unique hc hp
  exact (mem_ends_of_isPlain he (not_isPlain (.inl rfl)) hxe hp.1).elim h₁ h₂

/-- A cobordism has at most one map as a planar event, whichever isotopies are taken. -/
theorem isPlanarEvent_unique (X Y : DrawnLink) (E : LinkCobordism X.link Y.link)
    (f f' : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) (h : IsPlanarEvent N k X Y E f)
    (h' : IsPlanarEvent N k X Y E f') : f = f' := by
  obtain ⟨ψ, σ, F, Φ, H, hF, rfl, hΦ, hH, hd, h₀, h₁⟩ := isPlanarEvent_iff.1 h
  obtain ⟨ψ', σ', F', Φ', H', hF', rfl, hΦ', hH', hd', h₀', h₁'⟩ := isPlanarEvent_iff.1 h'
  refine FoamKom.homologyMap_eq_of_isHomotopic (FoamKom.isHomotopic_of_eq rfl
    (toFun_eq X.apart (isTraceMap_of_isTracingMap hF) (isTraceMap_of_isTracingMap hF')
      fun x hx y hy e => ?_))
  have hc := Checks.MarkedSurface.continuous_symm_of_locallyConnected hH'
  have hx' := (plainSupport_subset_freeSupport _ hx).1
  refine JoinedIn.ofLine (f := fun t => (H' t).symm (H t x))
    (hc.comp (continuous_id.prodMk (hH.comp (continuous_id.prodMk continuous_const)))).continuousOn
    ((H' 0).symm_apply_eq.2 ((h₀ hx').trans (h₀' hx').symm))
    ((H' 1).symm_apply_eq.2 ((h₁ (.inr hx)).trans ((congrArg Y.chart e).trans
      (h₁' (.inr hy)).symm))) ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨z, hz, hzx⟩ := image_freeSupport_subset (hd t ht) (hd' t ht)
    (Set.ext fun z => (hΦ.2 t ht z).symm.trans (hΦ'.2 t ht z))
      ⟨x, plainSupport_subset_freeSupport _ hx, rfl⟩
  change (H' t).symm (H t x) ∈ _
  rwa [← hzx, Homeomorph.symm_apply_apply]

/-- The identity is a movie map of the product over any drawn link, and the one map that the
product has as an isotopy of the plane: strands that stay are not exchanged. -/
theorem isMovieMap_product : ∀ (N : ℕ) (k : Type) [CommRing k] (X : DrawnLink),
    IsMovieMap N k X X (LinkCobordism.cylinder X.link) LinearMap.id ∧
      ∀ f, IsPlanarEvent N k X X (LinkCobordism.cylinder X.link) f ↔ f = LinearMap.id := by
  intro N k _ X
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  have key : IsPlanarEvent N k X X (LinkCobordism.cylinder X.link) LinearMap.id :=
    ⟨PlaneIsotopy.refl, Equiv.refl _, F, fun _ => X.link, fun _ => X.chart,
      hF.isIsotopyMap, (homologyMap_eq_id k F hid).symm,
      ⟨fun i => (X.link.contDiff i).comp contDiff_snd, fun _ _ _ => Iff.rfl⟩,
      X.chart.continuous.comp continuous_snd, fun _ _ => X.draws,
      fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨isMovieMap_cylinder k X, fun f => ⟨fun h => isPlanarEvent_unique X X _ _ _ h key,
    fun h => h ▸ key⟩⟩

/-- The product over the round circle has a map as an isotopy of the plane from one picture of the
circle to another, whose diagram is moved by a vector. -/
theorem exists_shiftedCircle : ∀ (N : ℕ) (k : Type) [CommRing k], ∃ v : ℝ × ℝ, v ≠ 0 ∧
    ∃ (Y : DrawnLink) (E : LinkCobordism DrawnExamples.circle.link Y.link)
      (f : KhR N k DrawnExamples.circle.diagram →ₗ[k] KhR N k Y.diagram),
      (∀ x, Y.chart (v + x) = DrawnExamples.circle.chart x) ∧
        E.carrier = (LinkCobordism.cylinder DrawnExamples.circle.link).carrier ∧
          IsMovieMap N k DrawnExamples.circle Y E f ∧
            IsPlanarEvent N k DrawnExamples.circle Y E f := by
  intro N k _
  obtain ⟨v, hv, ψ, F, hF, hψ⟩ := ShiftedCircle.exists_isotopyMap N
  have hc : ∀ x, (ShiftedCircle.circle v).chart (v + x) = DrawnExamples.circle.chart x := fun x =>
    congrArg DrawnExamples.circle.chart (neg_add_cancel_left v x)
  have key : IsPlanarEvent N k DrawnExamples.circle (ShiftedCircle.circle v)
      (LinkCobordism.cylinder Knot.unknot) (F.homologyMap k) :=
    ⟨ψ, Equiv.refl _, F, fun _ => Knot.unknot, fun _ => DrawnExamples.circle.chart,
      hF.isIsotopyMap, rfl,
      ⟨fun i => (Knot.unknot.contDiff i).comp contDiff_snd, fun _ _ _ => Iff.rfl⟩,
      DrawnExamples.circle.chart.continuous.comp continuous_snd,
      fun _ _ => DrawnExamples.circle.draws, fun _ _ => rfl, fun x hx => ?_⟩
  · exact ⟨v, hv, _, _, _, hc, rfl, .event (.inl key) (EmptyMovie.isotopicB_refl _), key⟩
  · have hx' : x ∈ diagramSupport DrawnExamples.circle.diagram := by
      obtain ⟨e, rfl⟩ | hx := hx
      · exact Set.mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩
      · exact (plainSupport_subset_freeSupport _ hx).1
    exact (hc x).symm.trans (congrArg _ (hψ x hx').symm)

/-- A move is a single one.  Making a kink over the disc, undoing it and making it again is traced by
smooth knots that stay outside the disc, and is no move, as it has several singular times. -/
theorem exists_kink_again : ∃ (E : LinkCobordism FirstMove.source.link FirstMove.target.link)
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
    IsTracedBy FirstMove.source FirstMove.target E Φ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ FirstMove.source.chart '' StandardCurl.disc →
      ((x, t) ∈ E.carrier ↔ x ∈ FirstMove.source.link.carrier)) ∧
    ∀ (N : ℕ) (k : Type) [CommRing k] f,
      ¬ IsMoveEvent N k FirstMove.source FirstMove.target E f := by
  let s := Real.smoothTransition
  -- the stage goes down from one to zero, up again and down again
  let v : ℝ → ℝ := fun τ => 1 - s (8 * τ - 1) * (1 - s (8 * τ - 3) * (1 - s (8 * τ - 5)))
  have h01 : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hlo : ∀ x ≤ 0, s x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos hx
  have hhi : ∀ x, 1 ≤ x → s x = 1 := fun x hx => Real.smoothTransition.one_of_one_le hx
  have hv : ∀ τ, v τ ∈ Set.Icc (0 : ℝ) 1 := fun τ => by
    obtain ⟨a, a'⟩ := h01 (8 * τ - 1)
    obtain ⟨b, b'⟩ := h01 (8 * τ - 3)
    obtain ⟨c, c'⟩ := h01 (8 * τ - 5)
    have h1 := mul_nonneg b (sub_nonneg.2 c')
    have h2 : s (8 * τ - 3) * (1 - s (8 * τ - 5)) ≤ 1 := mul_le_one₀ b' (by linarith) (by linarith)
    have h3 := mul_nonneg a (sub_nonneg.2 h2)
    have h4 : s (8 * τ - 1) * (1 - s (8 * τ - 3) * (1 - s (8 * τ - 5))) ≤ 1 :=
      mul_le_one₀ a' (by linarith) (by linarith)
    exact ⟨sub_nonneg.2 h4, sub_le_self _ h3⟩
  have hvlo : ∀ τ ≤ 1 / 8, v τ = 1 := fun τ h => by
    show 1 - s (8 * τ - 1) * _ = 1
    rw [hlo _ (by linarith), zero_mul, sub_zero]
  have hvhi : ∀ τ, 3 / 4 ≤ τ → v τ = 0 := fun τ h => by
    show 1 - s (8 * τ - 1) * (1 - s (8 * τ - 3) * (1 - s (8 * τ - 5))) = 0
    rw [hhi _ (by linarith), hhi (8 * τ - 5) (by linarith)]
    norm_num
  have hsmooth : ContDiff ℝ ∞ v := by
    have h : ∀ c : ℝ, ContDiff ℝ ∞ fun τ : ℝ => s (8 * τ - c) := fun c =>
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact contDiff_const.sub ((h 1).mul (contDiff_const.sub ((h 3).mul (contDiff_const.sub (h 5)))))
  have hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => KinkFamily.knot (v p.1) i p.2 := fun i =>
    KinkFamily.contDiff_curve.comp ((hsmooth.comp contDiff_fst).prodMk contDiff_snd)
  let S := LinkCobordism.ofFamily (fun τ => KinkFamily.knot (v τ)) hΦ (ε := 1 / 8) (by norm_num)
    (fun τ hτ => by rw [hvlo τ hτ.le, hvlo 0 (by norm_num)])
    fun τ hτ => by rw [hvhi τ (by linarith), hvhi 1 (by norm_num)]
  obtain ⟨E, hE⟩ : ∃ E : LinkCobordism FirstMove.source.link FirstMove.target.link,
      E.carrier = S.carrier :=
    (fun L₀ L₁ L₀' L₁' (S : LinkCobordism L₀ L₁) (h₀ : L₀ = L₀') (h₁ : L₁ = L₁') => by
      subst h₀ h₁
      exact ⟨S, rfl⟩ : ∀ (L₀ L₁ L₀' L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) 1) (S : LinkCobordism L₀ L₁), L₀ = L₀' → L₁ = L₁' →
          ∃ E : LinkCobordism L₀' L₁', E.carrier = S.carrier) _ _ _ _ S
      (congrArg KinkFamily.knot ((hvlo 0 (by norm_num)).trans
        (FirstMove.stage_of_le (by norm_num)).symm))
      (congrArg KinkFamily.knot ((hvhi 1 (by norm_num)).trans
        (FirstMove.stage_of_ge (by norm_num)).symm))
  have hmem : ∀ t x, (x, t) ∈ E.carrier ↔ x ∈ (KinkFamily.knot (v t)).carrier := fun t x => by
    rw [hE]
    exact Iff.rfl
  have hvc : ∀ a b, ContinuousOn v (Set.Icc a b) := fun _ _ => hsmooth.continuous.continuousOn
  refine ⟨E, fun τ => KinkFamily.knot (v τ), ⟨hΦ, fun t _ x => hmem t x⟩, fun t _ x hx => ?_, ?_⟩
  · have key : ∀ a b, a ∈ Set.Icc (0 : ℝ) 1 → x ∈ (KinkFamily.knot a).carrier →
        x ∈ (KinkFamily.knot b).carrier := by
      intro a b ha h
      obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 h
      have hθ : 1 / 2 ≤ Real.sin θ := le_of_not_ge fun h' => hx (FirstMove.moving_mem_disc ha h')
      exact Set.mem_iUnion.2 ⟨i, θ, by
        rw [KinkFamily.knot_apply, KinkFamily.knot_apply, KinkFamily.curve_of_ge b hθ,
          KinkFamily.curve_of_ge a hθ]⟩
    exact (hmem t x).trans ⟨key _ _ (hv t), key _ _ (FirstMove.stage_mem 0)⟩
  · rintro N k _ f ⟨U, F, Φ, t₀, -, -, ⟨-, hΦE⟩, -, -, hreg⟩
    have hcusp : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = 8 / 9 → t = t₀ := fun t ht hvt => by
      by_contra hne
      obtain ⟨P, hP⟩ := hreg t ht hne
      refine FirstMove.cusp_not_regular (Φ t) (Set.ext fun x => ?_) P hP
      rw [← hvt]
      exact (hΦE t ht x).symm.trans (hmem t x)
    have hmid : ∀ τ, 1 / 4 ≤ τ → τ ≤ 3 / 8 → v τ = 0 := fun τ h h' => by
      show 1 - s (8 * τ - 1) * (1 - s (8 * τ - 3) * (1 - s (8 * τ - 5))) = 0
      rw [hhi _ (by linarith), hlo (8 * τ - 3) (by linarith)]
      norm_num
    have hup : v (1 / 2) = 1 := by
      show 1 - s (8 * (1 / 2) - 1) * (1 - s (8 * (1 / 2) - 3) * (1 - s (8 * (1 / 2) - 5))) = 1
      rw [hhi (8 * (1 / 2) - 3) (by norm_num), hlo (8 * (1 / 2) - 5) (by norm_num)]
      norm_num
    obtain ⟨a, ha, hva⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 / 4 by norm_num) (hvc _ _)
      (show (8 / 9 : ℝ) ∈ Set.Icc (v (1 / 4)) (v 0) by
        rw [hmid _ le_rfl (by norm_num), hvlo 0 (by norm_num)]
        constructor <;> norm_num)
    obtain ⟨b, hb, hvb⟩ := intermediate_value_Icc (show (3 / 8 : ℝ) ≤ 1 / 2 by norm_num) (hvc _ _)
      (show (8 / 9 : ℝ) ∈ Set.Icc (v (3 / 8)) (v (1 / 2)) by
        rw [hmid _ (by norm_num) le_rfl, hup]
        constructor <;> norm_num)
    have := (hcusp a ⟨ha.1, by linarith [ha.2]⟩ hva).trans
      (hcusp b ⟨by linarith [hb.1], by linarith [hb.2]⟩ hvb).symm
    linarith [ha.2, hb.1]

/-- A flat piece whose levels are those of the product over a crossingless link is the trace of an
isotopy that ends where it began. -/
theorem flatEvent_cylinder_toFun {X : DrawnLink} (hX : X.diagram.numCrossings = 0)
    {U : Set (ℝ × ℝ)} {T : LocalTerm N} {d : ℤ} {F : GradedChainMap N X.diagram X.diagram d}
    {z₀ : ℝ} {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hF : IsFlatMap U T F)
    (hH : Continuous (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2))
    (hout : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.EqOn (H t) X.chart (interior U)ᶜ)
    (h0 : Set.EqOn (H 0) X.chart (diagramSupport X.diagram))
    (h1 : Set.EqOn (H 1) X.chart (diagramSupport X.diagram))
    (hin : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U →
      ((x, t) ∈ (LinkCobordism.cylinder X.link).carrier ↔
        x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support)) (i : ℤ) :
    F.toFun i = LinearMap.id := by
  obtain ⟨m, hag, hm, -, hc, hdots, hth, hcomp⟩ := hF
  have : IsEmpty (Fin X.diagram.numCrossings) := ⟨fun c => absurd c.2 (by omega)⟩
  have hinv := Checks.MarkedSurface.continuous_symm_of_locallyConnected hH
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let φ : PlaneIsotopy := ⟨fun t => (H 0).trans (H t).symm,
    hinv.comp (continuous_fst.prodMk ((H 0).continuous.comp continuous_snd)),
    fun x => (H 0).symm_apply_apply x⟩
  have hweb : ∀ r : X.diagram.State,
      webSupport (X.diagram.resolution r) = diagramSupport X.diagram :=
    fun r => (crossingless_resolution X.diagram X.uncoloured r).2
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ interior U → φ.toFun t x = x := by
    intro t ht x hx
    show (H t).symm (H 0 x) = x
    rw [Homeomorph.symm_apply_eq, hout t ht hx, hout 0 h01 hx]
  have himg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U, H t y ∈ X.chart '' U := by
    intro t ht y hy
    obtain ⟨q, hq⟩ := X.chart.surjective (H t y)
    refine ⟨q, ?_, hq⟩
    by_contra hqU
    have h := hout t ht fun h => hqU (interior_subset h)
    exact hqU ((H t).injective (h.trans hq) ▸ hy)
  have hproj := Placement.image_support X.draws
  have h1' : ∀ x ∈ diagramSupport X.diagram, φ.toFun 1 x = x := fun x hx => by
    show (H 1).symm (H 0 x) = x
    rw [Homeomorph.symm_apply_eq, h0 hx, h1 hx]
  have htrace : ∀ (r r' : X.diagram.State) (W : FoamBetween (X.diagram.resolution r)
      (X.diagram.resolution r')), T.IsRealizedBy U W → IsTraceFoam φ W := by
    rintro r r' W ⟨hpieces, hwall, hcover, -, hdec⟩
    refine ⟨?_, ?_⟩
    · rw [hdots] at hdec
      obtain ⟨site, -, hdec⟩ := hdec
      exact fun f => Subtype.ext ((hdec f).trans (by simp))
    · ext ⟨y, t⟩
      rw [hweb r]
      constructor
      · intro hy
        have ht : t ∈ Set.Icc (0 : ℝ) 1 := FlatMap.snd_mem_of_mem W hy
        obtain ⟨τ, hτ⟩ := Set.mem_iUnion.1 hy
        by_cases hall : ∀ i, (W.vertex τ i).1 ∈ U
        · have hyU : y ∈ U := (convexHull_min (t := U ×ˢ (Set.univ : Set ℝ))
            (Set.range_subset_iff.2 fun i => ⟨hall i, Set.mem_univ _⟩)
            (hag.1.convex.prod convex_univ) hτ).1
          have hyT : (y, t) ∈ T.support := Set.mem_iUnion₂.2
            ⟨(fun i => W.vertex τ (i + 0), W.thickness (W.toFoam.facet τ)),
              hpieces.symm.subset ⟨τ, 0, hall, rfl, rfl⟩, by simpa using hτ⟩
          have hx : planeProj (!₂[(H t y).1, (H t y).2, z₀]) = H t y := rfl
          obtain ⟨q, hq, e⟩ := hproj.superset
            ⟨_, (hin t ht _ (hx ▸ himg t ht y hyU)).2 ⟨rfl, y, hyU, hx.symm, hyT⟩, rfl⟩
          exact ⟨ht, q, hq, (H t).symm_apply_eq.2 ((h0 hq).trans (e.trans hx))⟩
        · push Not at hall
          obtain ⟨⟨hy', hyU⟩, -⟩ := hwall τ hall hτ
          exact ⟨ht, y, (hweb r).subset hy', hφ t ht y hyU⟩
      · rintro ⟨ht, q, hq, hy⟩
        dsimp only at ht hy
        by_cases hyU : y ∈ U
        · have e : H t y = X.chart q := ((H t).symm_apply_eq.1 hy).symm.trans (h0 hq)
          obtain ⟨x, hx, hxq⟩ := hproj.subset ⟨q, hq, rfl⟩
          have hxy : planeProj x = H t y := hxq.trans e.symm
          obtain ⟨-, q', -, hq', hT⟩ := (hin t ht x (hxy ▸ himg t ht y hyU)).1 hx
          rw [(H t).injective (hq'.trans hxy)] at hT
          obtain ⟨p, hp, hTp⟩ := Set.mem_iUnion₂.1 hT
          obtain ⟨τ, s, -, hps, -⟩ := hpieces.subset hp
          refine Set.mem_iUnion.2 ⟨τ, convexHull_mono ?_ hTp⟩
          rw [hps]
          rintro _ ⟨i, rfl⟩
          exact ⟨i + s, rfl⟩
        · have hqy : q = y := (φ.toFun t).injective
            (hy.trans (hφ t ht y fun h => hyU (interior_subset h)).symm)
          exact hcover ⟨⟨(hweb r).superset (hqy ▸ hq), hyU⟩, ht⟩
  obtain ⟨G, hG, hid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  have hGt := isTraceMap_of_isTracingMap hG
  refine (Sweep.component_ext (fun r r' => ?_) i).trans (hid i)
  obtain ⟨W, hW, e⟩ := (hcomp r r').2 fun c => isEmptyElim c
  obtain ⟨W', hW', e'⟩ := hGt.component_eq r r' fun c => isEmptyElim c
  have hsub : plainSupport X.diagram ⊆ diagramSupport X.diagram :=
    (plainSupport_subset_freeSupport _).trans fun x hx => hx.1
  have himage : ∀ S ⊆ diagramSupport X.diagram,
      (φ.toFun 1).trans (PlaneIsotopy.refl.toFun 1).symm '' S = S := fun S hS =>
    (Set.image_congr fun x hx => h1' x (hS hx)).trans (Set.image_id' S)
  rw [e, e', foamMap_eq (htrace r r' W hW) hW' (sameEnds_of_respects X.apart X.uncoloured
    (htrace r r' W hW) hW' ⟨himage _ (hweb r).subset, himage _ hsub, fun c => isEmptyElim c,
      fun x hx => ?_⟩)]
  · simp [renumberSign]
  · have hg : (φ.toFun 1).trans (PlaneIsotopy.refl.toFun 1).symm x = x := h1' x (hsub hx)
    rw [hg]
    exact JoinedIn.refl (plainSupport_subset_freeSupport _ hx)

/-- The product over a link without crossings has no map but the identity as a flat piece, whichever
piece and whichever levels are taken. -/
theorem flatEvent_product : ∀ (N : ℕ) (k : Type) [CommRing k] (X : DrawnLink),
    X.diagram.numCrossings = 0 → ∀ f : KhR N k X.diagram →ₗ[k] KhR N k X.diagram,
      IsFlatEvent N k X X (LinkCobordism.cylinder X.link) f → f = LinearMap.id := by
  rintro N k _ X hX f ⟨U, T, d, F, z₀, H, hF, rfl, -, hH, hout, h0, h1, -, hin⟩
  have hsign : CobordismSign.sign (LinkCobordism.cylinder X.link) = 1 :=
    CobordismSign.sign_of_traced _ (fun _ => X.link)
      (fun i => (X.link.contDiff i).comp contDiff_snd) fun _ _ _ => Iff.rfl
  obtain ⟨G, -, hid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  refine ((congrArg (· • F.homologyMap k) hsign).trans (one_smul ℤˣ _)).trans
    ((FlatMap.homologyMap_eq_of_toFun_eq fun i => ?_).trans (homologyMap_eq_id k G hid))
  exact (flatEvent_cylinder_toFun hX hF hH hout h0 h1 hin i).trans (hid i).symm

end FoamCat.MovieMapSanity
