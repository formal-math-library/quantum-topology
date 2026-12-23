/-
The pieces of a cut manifold lifted to the universal cover.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Orientation
import Canon.Lemmas.Covering.ClopenPiece
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.Manifold3.Hierarchy.SplittingMap
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Region

/-!
# The lifted pieces of a cut

Let `q : X' → X` cut a space along a collared set and let `p : W → X` be a universal cover.  The
fibre product of `q` and `p` covers `X'`.  Each of its components is carried by the second
projection homeomorphically onto the closed region of one vertex of the tree of the collared set,
and the vertices correspond to the components.  Over a lifted piece of the set lie exactly two
points, one in the component at each end.

## Main definitions

* `Manifold3.LiftedCut q p`: the fibre product.
* `Manifold3.IsSplitting.vertex`: the vertex of a point of the lifted cut.

## Main results

* `Manifold3.IsSplitting.injOn_lift`: on the points of one vertex the projection is injective.
* `Manifold3.IsSplitting.image_vertex_preimage`: their image is the closed region.
* `Manifold3.IsSplitting.connectedComponent_eq`: they form one component.
* `Manifold3.IsSplitting.regionHomeomorph`: they are the closed region.
* `Manifold3.IsSplitting.isCoveringMap_vertex_preimage`: they cover the cut space.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3

universe u

variable {X X' : Type} {W : Type u}
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]

/-- The pairs of a point of the cut space and a point of the cover over one point of the space. -/
abbrev LiftedCut (q : X' → X) (p : W → X) : Type u :=
  {z : X' × W // q z.1 = p z.2}

namespace IsSplitting

variable {q : X' → X} {p : W → X} {A B : Set X'} {C : Canon.TwoSidedCut X}
  (hq : IsSplitting q C.surface A B) (hp : Canon.IsUniversalCover p) (w₀ : W)
  (hX' : IsTopologicalManifold 3 X')

include hq hp hX' in
/-- Small neighbourhoods in the lifted cut, without the lifted set, are connected and not
empty. -/
theorem exists_nhds_isPreconnected_off (z : LiftedCut q p) {U : Set (LiftedCut q p)}
    (hU : U ∈ 𝓝 z) :
    ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧ IsPreconnected (V ∩ {y | p y.1.2 ∈ C.surfaceᶜ}) ∧
      (V ∩ {y | p y.1.2 ∈ C.surfaceᶜ}).Nonempty := by
  let π : LiftedCut q p → X' := fun y => y.1.1
  have hoff : π ⁻¹' manifoldInterior 3 X' ⊆ {y | p y.1.2 ∈ C.surfaceᶜ} := fun y hy hS => by
    refine KneserMilnor.mem_manifoldInterior_iff.1 hy ?_
    have h : π y ∈ q ⁻¹' C.surface := by rw [mem_preimage, y.2]; exact hS
    rw [hq.preimage_eq] at h
    rw [hq.boundary_eq]
    exact h.elim (fun h => .inl (.inr h)) .inr
  have local_int : ∀ y : LiftedCut q p, ∀ O ∈ 𝓝 y, ∃ V ⊆ O, IsOpen V ∧ y ∈ V ∧
      IsPreconnected (V ∩ π ⁻¹' manifoldInterior 3 X') ∧
      (V ∩ π ⁻¹' manifoldInterior 3 X').Nonempty := fun y O hO => by
    obtain ⟨φ, hy, hφ⟩ := (hp.isCoveringMap.pullback_fst hq.continuous).isLocalHomeomorph y
    have hπ : ∀ u, π u = φ u := fun u => congrFun hφ u
    obtain ⟨N, hN, hNo, hyN, hpre, hne⟩ :=
      KneserMilnor.exists_isOpen_isPreconnected_inter_interior hX'
        (inter_mem (φ.open_target.mem_nhds (φ.map_source hy))
          ((φ.continuousAt_symm (φ.map_source hy)).preimage_mem_nhds
            (by rwa [φ.left_inv hy])))
    have hV : φ.source ∩ φ ⁻¹' N ∩ π ⁻¹' manifoldInterior 3 X' =
        φ.symm '' (N ∩ manifoldInterior 3 X') := by
      ext u
      refine ⟨fun ⟨⟨hu, huN⟩, hui⟩ => ⟨φ u, ⟨huN, hπ u ▸ hui⟩, φ.left_inv hu⟩, ?_⟩
      rintro ⟨a, ⟨haN, hai⟩, rfl⟩
      refine ⟨⟨φ.map_target (hN haN).1, ?_⟩, ?_⟩
      · rwa [mem_preimage, φ.right_inv (hN haN).1]
      · rwa [mem_preimage, hπ, φ.right_inv (hN haN).1]
    refine ⟨φ.source ∩ φ ⁻¹' N, fun u ⟨hu, huN⟩ => ?_, φ.isOpen_inter_preimage hNo, ⟨hy, hyN⟩,
      ?_, ?_⟩
    · simpa [φ.left_inv hu] using (hN huN).2
    · rw [hV]
      exact hpre.image _ (φ.continuousOn_symm.mono fun a ha => (hN ha.1).1)
    · rw [hV]
      exact hne.image _
  obtain ⟨V, hVU, hVo, hzV, hpre, hne⟩ := local_int z U hU
  refine ⟨V, hVU, hVo, hzV,
    hpre.subset_closure (inter_subset_inter_right V hoff) fun y hy => ?_,
    hne.mono (inter_subset_inter_right V hoff)⟩
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨V', hV', -, -, -, u, hu, hui⟩ := local_int y _ (inter_mem hO (hVo.mem_nhds hy.1))
  exact ⟨u, (hV' hu).1, (hV' hu).2, hui⟩

variable [LocallyPathConnectedSpace W] [T2Space X]

/-- The piece of the complement is constant on a connected set off the lifted set. -/
theorem pieceAt_eq_of_isPreconnected {K : Set (LiftedCut q p)}
    (hK : IsPreconnected K) (hKO : ∀ y ∈ K, p y.1.2 ∈ C.surfaceᶜ) {y y' : LiftedCut q p}
    (hy : y ∈ K) (hy' : y' ∈ K) :
    hp.pieceAt w₀ C.surfaceᶜ y.1.2 (hKO y hy) = hp.pieceAt w₀ C.surfaceᶜ y'.1.2 (hKO y' hy') := by
  have := isPreconnected_iff_preconnectedSpace.1 hK
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun u : K => hp.pieceAt w₀ C.surfaceᶜ u.1.1.2 (hKO u.1 u.2))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_) ⟨y, hy⟩ ⟨y', hy'⟩
  have hc : Continuous fun u : K => u.1.1.2 := by fun_prop
  exact (hc.continuousAt.eventually
    (hp.eventually_pieceAt_eq w₀ C.isCompact.isClosed.isOpen_compl (hKO u.1 u.2))).mono
      fun v ⟨_, h⟩ => h

include hq hX' in
/-- Near every point of the lifted cut all points off the lifted set are in one piece. -/
theorem exists_eventually_pieceAt_eq (z : LiftedCut q p) :
    ∃ v, ∀ᶠ y in 𝓝 z, ∀ h : p y.1.2 ∈ C.surfaceᶜ, hp.pieceAt w₀ C.surfaceᶜ y.1.2 h = v := by
  obtain ⟨V, -, hVo, hzV, hpre, y₀, hy₀⟩ :=
    hq.exists_nhds_isPreconnected_off hp hX' z univ_mem
  exact ⟨hp.pieceAt w₀ C.surfaceᶜ y₀.1.2 hy₀.2, eventually_of_mem (hVo.mem_nhds hzV) fun y hy h =>
    pieceAt_eq_of_isPreconnected hp w₀ hpre (fun _ hu => hu.2) ⟨hy, h⟩ hy₀⟩

/-- The vertex of a point of the lifted cut: the piece of the nearby points off the lifted set. -/
def vertex (z : LiftedCut q p) : Canon.Piece (p w₀) C.surfaceᶜ :=
  (hq.exists_eventually_pieceAt_eq hp w₀ hX' z).choose

/-- The nearby points off the lifted set are in the piece of the vertex. -/
theorem eventually_pieceAt_eq_vertex (z : LiftedCut q p) :
    ∀ᶠ y in 𝓝 z, ∀ h : p y.1.2 ∈ C.surfaceᶜ,
      hp.pieceAt w₀ C.surfaceᶜ y.1.2 h = hq.vertex hp w₀ hX' z :=
  (hq.exists_eventually_pieceAt_eq hp w₀ hX' z).choose_spec

/-- Off the lifted set the vertex is the piece. -/
theorem vertex_eq {z : LiftedCut q p} (h : p z.1.2 ∈ C.surfaceᶜ) :
    hq.vertex hp w₀ hX' z = hp.pieceAt w₀ C.surfaceᶜ z.1.2 h :=
  ((hq.eventually_pieceAt_eq_vertex hp w₀ hX' z).self_of_nhds h).symm

include hq hp hX' in
omit [LocallyPathConnectedSpace W] [T2Space X] in
/-- Every point has nearby points off the lifted set with any property that holds near it. -/
theorem exists_off_of_eventually {z : LiftedCut q p} {P : LiftedCut q p → Prop}
    (hP : ∀ᶠ y in 𝓝 z, P y) : ∃ y, p y.1.2 ∈ C.surfaceᶜ ∧ P y := by
  obtain ⟨V, hV, -, -, -, y, hy, hyO⟩ := hq.exists_nhds_isPreconnected_off hp hX' z hP
  exact ⟨y, hyO, hV hy⟩

/-- The vertex is locally constant. -/
theorem isLocallyConstant_vertex : IsLocallyConstant (hq.vertex hp w₀ hX') := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
  filter_upwards [(hq.eventually_pieceAt_eq_vertex hp w₀ hX' z).eventually_nhds] with y hy
  obtain ⟨u, hu, h1, h2⟩ := hq.exists_off_of_eventually hp hX'
    (hy.and (hq.eventually_pieceAt_eq_vertex hp w₀ hX' y))
  exact (h2 hu).symm.trans (h1 hu)

/-- A homeomorphism over the base moves vertices as its loop. -/
theorem vertex_smul (δ : Canon.deckTransformations p) {z z' : LiftedCut q p}
    (h1 : z'.1.1 = z.1.1) (h2 : z'.1.2 = δ • z.1.2) :
    hq.vertex hp w₀ hX' z' = hp.deckLoop w₀ δ • hq.vertex hp w₀ hX' z := by
  let f : LiftedCut q p → LiftedCut q p := fun y =>
    ⟨(y.1.1, δ • y.1.2), y.2.trans (δ.2 _).symm⟩
  have hf : Continuous f := by
    have : Continuous fun w : W => δ • w := δ.1.continuous
    fun_prop
  have hz : f z = z' := Subtype.ext (Prod.ext h1.symm h2.symm)
  subst hz
  obtain ⟨y, hy, h, h'⟩ := hq.exists_off_of_eventually hp hX'
    ((hq.eventually_pieceAt_eq_vertex hp w₀ hX' z).and
      (hf.continuousAt.eventually (hq.eventually_pieceAt_eq_vertex hp w₀ hX' (f z))))
  have hδy : p (δ • y.1.2) ∈ C.surfaceᶜ := (δ.2 _).symm ▸ hy
  rw [← h hy, ← h' hδy]
  exact hp.pieceAt_deck w₀ δ _ hy hδy

/-- Over a lifted piece of the set a vertex is one of its ends. -/
theorem vertex_eq_minus_or_plus {z : LiftedCut q p} (h : p z.1.2 ∈ C.surface) :
    hq.vertex hp w₀ hX' z = C.minus (hp.pieceAt w₀ C.surface z.1.2 h) ∨
      hq.vertex hp w₀ hX' z = C.plus (hp.pieceAt w₀ C.surface z.1.2 h) := by
  have hc : Continuous fun y : LiftedCut q p => y.1.2 := by fun_prop
  obtain ⟨y, hy, hv, hs, he⟩ := hq.exists_off_of_eventually hp hX'
    ((hq.eventually_pieceAt_eq_vertex hp w₀ hX' z).and
      (hc.continuousAt.eventually ((C.isOpen_slab hp w₀ _).mem_nhds
        ⟨C.surface_subset_range h, C.edgeOver_of_mem hp w₀ h⟩)))
  rw [← hv hy, ← he]
  have hne : C.height y.1.2 hs ≠ 0 := fun h0 => hy ((C.height_eq_zero_iff hs).1 h0)
  rcases lt_or_gt_of_ne hne with h0 | h0
  · exact .inl (C.pieceAt_eq_side hp w₀ (neg_ne_zero.2 one_ne_zero) hs hy (by linarith))
  · exact .inr (C.pieceAt_eq_side hp w₀ one_ne_zero hs hy (by linarith))

variable [CompactSpace X']

include hq hp in
omit [LocallyPathConnectedSpace W] in
/-- The projection of the lifted cut is closed and onto. -/
theorem isProperMap_lift : IsProperMap fun z : LiftedCut q p => z.1.2 :=
  hq.continuous.isProperMap.pullback_snd hp.isCoveringMap.continuous

include hq in
omit [TopologicalSpace W] [LocallyPathConnectedSpace W] [T2Space X] [CompactSpace X'] in
/-- Over every point of the cover lies a point of the lifted cut. -/
theorem exists_lift (w : W) : ∃ z : LiftedCut q p, z.1.2 = w := by
  obtain ⟨x, hx⟩ := hq.surjective (p w)
  exact ⟨⟨(x, w), hx⟩, rfl⟩

/-- Over a point of a lifted piece of the set there is a point at either end of the piece. -/
theorem exists_lift_vertex_eq_side {w : W} (h : p w ∈ C.surface) {a : ℝ} (ha : a ≠ 0) :
    ∃ z : LiftedCut q p, z.1.2 = w ∧
      hq.vertex hp w₀ hX' z = C.side ha (hp.pieceAt w₀ C.surface w h) := by
  set e := hp.pieceAt w₀ C.surface w h
  by_contra hno
  push Not at hno
  let Ω := {z : LiftedCut q p | hq.vertex hp w₀ hX' z ≠ C.side ha e}
  have hK : IsClosed ((fun z : LiftedCut q p => z.1.2) '' Ωᶜ) :=
    (hq.isProperMap_lift hp).isClosedMap _
      ((hq.isLocallyConstant_vertex hp w₀ hX') {v | v ≠ C.side ha e}).isClosed_compl
  have hw : w ∈ ((fun z : LiftedCut q p => z.1.2) '' Ωᶜ)ᶜ := by
    rintro ⟨z, hz, hzw⟩
    exact hz (hno z hzw)
  obtain ⟨φ, hwφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph w
  set Z := φ.source ∩ (C.slab hp w₀ e ∩ ((fun z : LiftedCut q p => z.1.2) '' Ωᶜ)ᶜ) with hZ
  have hZo : IsOpen Z := φ.open_source.inter ((C.isOpen_slab hp w₀ e).inter hK.isOpen_compl)
  have hwZ : w ∈ Z :=
    ⟨hwφ, ⟨C.surface_subset_range h, C.edgeOver_of_mem hp w₀ h⟩, hw⟩
  have hpZ : p '' Z ∈ 𝓝 (p w) :=
    (hp.isCoveringMap.isOpenMap _ hZo).mem_nhds (mem_image_of_mem p hwZ)
  let c : ℝ → X := fun t => C.collar (⟨p w, h⟩, a * t)
  have hc : Continuous c := C.isOpenEmbedding.continuous.comp (by fun_prop)
  have hc0 : c 0 = p w := by simp only [c, mul_zero]; exact C.collar_zero _
  obtain ⟨t, ht0, htZ⟩ : ∃ t, 0 < t ∧ c t ∈ p '' Z := by
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (hc0.symm ▸ hpZ))
    exact ⟨ε / 2, half_pos hε, hball (by
      simpa [Metric.mem_ball, abs_of_pos hε] using half_lt_self hε)⟩
  obtain ⟨y, ⟨-, ⟨hys, hye⟩, hyK⟩, hy⟩ := htZ
  have hheight : C.height y hys = a * t := by
    have h1 : (⟨p y, hys⟩ : range C.collar) = ⟨c t, mem_range_self _⟩ := Subtype.ext hy
    rw [Canon.TwoSidedCut.height, h1]
    exact congrArg Prod.snd
      (C.isOpenEmbedding.injective (C.collar_coord ⟨c t, mem_range_self _⟩) :
        C.coord ⟨c t, mem_range_self _⟩ = (⟨p w, h⟩, a * t))
  have hyS : p y ∈ C.surfaceᶜ := fun h0 => by
    have h1 := (C.height_eq_zero_iff hys).2 h0
    rw [hheight] at h1
    exact mul_ne_zero ha ht0.ne' h1
  obtain ⟨z, rfl⟩ := hq.exists_lift (p := p) y
  refine hyK ⟨z, fun hz => hz ?_, rfl⟩
  rw [hq.vertex_eq hp w₀ hX' hyS, C.pieceAt_eq_side hp w₀ ha hys hyS, hye]
  rw [hheight]
  nlinarith [mul_self_pos.2 ha]

omit [TopologicalSpace W] [LocallyPathConnectedSpace W] [T2Space X] [CompactSpace X'] in
include hq in
/-- There are at most two points of the lifted cut over a point, and two only over the set. -/
theorem lift_cases {z z' : LiftedCut q p} (h : z.1.2 = z'.1.2) :
    z = z' ∨ z.1.1 ∈ A ∧ z'.1.1 ∈ B ∨ z.1.1 ∈ B ∧ z'.1.1 ∈ A := by
  have hx : q z.1.1 = q z'.1.1 := by rw [z.2, z'.2, h]
  by_cases hS : q z.1.1 ∈ C.surface
  · have h1 : z.1.1 ∈ q ⁻¹' C.surface := hS
    have h2 : z'.1.1 ∈ q ⁻¹' C.surface := by rwa [mem_preimage, ← hx]
    rw [hq.preimage_eq] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact .inl (Subtype.ext (Prod.ext (hq.injOn_left h1 h2 hx) h))
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inr (.inr ⟨h1, h2⟩)
    · exact .inl (Subtype.ext (Prod.ext (hq.injOn_right h1 h2 hx) h))
  · refine .inl (Subtype.ext (Prod.ext (hq.injOn_compl hS ?_ hx) h))
    rwa [mem_preimage, mem_compl_iff, ← hx]

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- **The projection is injective on the points of one vertex.** -/
theorem injOn_lift (v : Canon.Piece (p w₀) C.surfaceᶜ) :
    InjOn (fun z : LiftedCut q p => z.1.2) (hq.vertex hp w₀ hX' ⁻¹' {v}) := by
  intro z hz z' hz' h
  simp only [mem_preimage, mem_singleton_iff] at hz hz'
  by_cases hS : p z.1.2 ∈ C.surface
  · obtain ⟨a, haw, ha⟩ := hq.exists_lift_vertex_eq_side hp w₀ hX' hS (a := (-1 : ℝ))
      (neg_ne_zero.2 one_ne_zero)
    obtain ⟨b, hbw, hb⟩ := hq.exists_lift_vertex_eq_side hp w₀ hX' hS one_ne_zero
    by_contra hne
    have hne' : ∀ u : LiftedCut q p, u.1.2 = z.1.2 → u = z ∨ u = z' := fun u hu => by
      rcases hq.lift_cases hu with h1 | h1
      · exact .inl h1
      rcases hq.lift_cases (hu.trans h) with h2 | h2
      · exact .inr h2
      rcases hq.lift_cases h with h3 | h3
      · exact absurd h3 hne
      have hu' := fun hA : u.1.1 ∈ A => hq.disjoint.notMem_of_mem_left hA
      have hz₁ := fun hA : z.1.1 ∈ A => hq.disjoint.notMem_of_mem_left hA
      have hz₂ := fun hA : z'.1.1 ∈ A => hq.disjoint.notMem_of_mem_left hA
      exfalso
      tauto
    have ha' : hq.vertex hp w₀ hX' a = v := by rcases hne' a haw with rfl | rfl <;> assumption
    have hb' : hq.vertex hp w₀ hX' b = v := by rcases hne' b hbw with rfl | rfl <;> assumption
    exact C.minus_ne_plus_self hloc _ (ha.symm.trans (ha'.trans (hb'.symm.trans hb)))
  · rcases hq.lift_cases h with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    all_goals
      refine absurd ?_ hS
      rw [← z.2]
      exact hq.preimage_eq.ge (by first | exact .inl h1 | exact .inr h1)

omit hloc [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **The points of one vertex project onto the closed region.** -/
theorem image_vertex_preimage (v : Canon.Piece (p w₀) C.surfaceᶜ) :
    (fun z : LiftedCut q p => z.1.2) '' (hq.vertex hp w₀ hX' ⁻¹' {v}) = C.region hp w₀ v := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, rfl, rfl⟩
    by_cases hS : p z.1.2 ∈ C.surface
    · exact .inr ⟨hS, (hq.vertex_eq_minus_or_plus hp w₀ hX' hS).imp Eq.symm Eq.symm⟩
    · exact .inl ⟨hS, (hq.vertex_eq hp w₀ hX' hS).symm⟩
  · rcases hw with ⟨hw, rfl⟩ | ⟨hw, h | h⟩
    · obtain ⟨z, rfl⟩ := hq.exists_lift (p := p) w
      exact ⟨z, hq.vertex_eq hp w₀ hX' hw, rfl⟩
    · obtain ⟨z, rfl, hz⟩ :=
        hq.exists_lift_vertex_eq_side hp w₀ hX' hw (a := (-1 : ℝ)) (neg_ne_zero.2 one_ne_zero)
      exact ⟨z, hz.trans h, rfl⟩
    · obtain ⟨z, rfl, hz⟩ := hq.exists_lift_vertex_eq_side hp w₀ hX' hw one_ne_zero
      exact ⟨z, hz.trans h, rfl⟩

omit hloc [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CompactSpace X'] in
/-- Each vertex occurs. -/
theorem surjective_vertex : Function.Surjective (hq.vertex hp w₀ hX') := fun v => by
  obtain ⟨w, hw, rfl⟩ := hp.exists_pieceAt_eq w₀ v
  obtain ⟨z, rfl⟩ := hq.exists_lift (p := p) w
  exact ⟨z, hq.vertex_eq hp w₀ hX' hw⟩

/-- The points of one vertex, as the closed region of the vertex. -/
def regionHomeomorph (v : Canon.Piece (p w₀) C.surfaceᶜ) :
    ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) ≃ₜ C.region hp w₀ v :=
  (IsEmbedding.toHomeomorph
    (IsClosedEmbedding.of_continuous_injective_isClosedMap
      (f := fun z : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) => z.1.1.2) (by fun_prop)
      (fun z z' h => Subtype.ext (hq.injOn_lift hp w₀ hX' hloc v z.2 z'.2 h))
      ((hq.isProperMap_lift hp).restrict
        ((hq.isLocallyConstant_vertex hp w₀ hX').isClosed_fiber v)).isClosedMap).isEmbedding).trans
    (Homeomorph.setCongr ((image_eq_range _ _).symm.trans
      (hq.image_vertex_preimage hp w₀ hX' v)))

/-- The homeomorphism is the projection. -/
theorem regionHomeomorph_apply (v : Canon.Piece (p w₀) C.surfaceᶜ)
    (z : ↥(hq.vertex hp w₀ hX' ⁻¹' {v})) :
    (hq.regionHomeomorph hp w₀ hX' hloc v z : W) = z.1.1.2 :=
  rfl

/-- **The points of one vertex form a component.** -/
theorem connectedComponent_eq (z : LiftedCut q p) :
    connectedComponent z = hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z} := by
  set v := hq.vertex hp w₀ hX' z
  refine Subset.antisymm (fun y hy => ?_) (IsPreconnected.subset_connectedComponent ?_ rfl)
  · exact (hq.isLocallyConstant_vertex hp w₀ hX').apply_eq_of_isPreconnected
      isPreconnected_connectedComponent hy mem_connectedComponent
  let e := hq.regionHomeomorph hp w₀ hX' hloc v
  let D : Set ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) := {y | p y.1.1.2 ∈ C.surfaceᶜ}
  have hDpre : IsPreconnected D := by
    have hrange : e '' D = Subtype.val ⁻¹' hp.pieceSet w₀ v := by
      ext ⟨w, hw⟩
      constructor
      · rintro ⟨y, hy, hyw⟩
        obtain rfl : y.1.1.2 = w := congrArg Subtype.val hyw
        exact ⟨hy, (hq.vertex_eq hp w₀ hX' hy).symm.trans y.2⟩
      · rintro ⟨h, he⟩
        refine ⟨e.symm ⟨w, hw⟩, ?_, e.apply_symm_apply _⟩
        have := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
        show p (e.symm ⟨w, hw⟩).1.1.2 ∈ C.surfaceᶜ
        rw [show (e.symm ⟨w, hw⟩).1.1.2 = w from this]
        exact h
    rw [← e.isInducing.isPreconnected_image, hrange,
      ← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 fun w h => (show w ∈ C.region hp w₀ v from .inl h)]
    exact (hp.isPathConnected_pieceSet w₀ v).isConnected.isPreconnected
  have hdense : Dense D := fun y => by
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨O', hO', hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hO
    obtain ⟨V, hVO, -, -, -, u, hu, huO⟩ := hq.exists_nhds_isPreconnected_off hp hX' y.1
      (inter_mem hO' (((hq.isLocallyConstant_vertex hp w₀ hX') {v}).mem_nhds y.2))
    exact ⟨⟨u, (hVO hu).2⟩, hsub (hVO hu).1, huO⟩
  have huniv : IsPreconnected (univ : Set ↥(hq.vertex hp w₀ hX' ⁻¹' {v})) := by
    rw [← hdense.closure_eq]
    exact hDpre.closure
  rw [← Subtype.range_coe (s := hq.vertex hp w₀ hX' ⁻¹' {v}), ← image_univ]
  exact huniv.image _ continuous_subtype_val.continuousOn

omit hloc [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CompactSpace X'] in
/-- **The points of one vertex cover the cut space.** -/
theorem isCoveringMap_vertex_preimage (v : Canon.Piece (p w₀) C.surfaceᶜ) :
    IsCoveringMap fun z : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) => z.1.1.1 :=
  have := hX'.locallyPathConnectedSpace
  (hp.isCoveringMap.pullback_fst hq.continuous).comp_subtypeVal_of_isClopen
    ((hq.isLocallyConstant_vertex hp w₀ hX').isClopen_fiber v)

end IsSplitting

end Manifold3

end
