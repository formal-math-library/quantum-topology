/-
The lifted rim of a developed cut surface, arc by arc.
-/
import Canon.Bridge.Proofs.AnnulusLemma.SideLabels
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SurfaceRegion

/-!
# The arcs of the lifted rim

Over each edge of the boundary circles of a triangulated cut surface lie the lifted edges: arcs
from each lifted position to the next, permuted by the group, meeting only at their ends and
locally finitely many.  Each lies on the lifted surface of its first point, and every point over
such an edge is on one of them.

## Main definitions and results

* `Manifold3.Pattern.LiftedSurface.rimPoint`, `Manifold3.Pattern.LiftedSurface.rimArc`.
* `Manifold3.Pattern.LiftedSurface.rimArc_inter_subset`: arcs meet only at their ends.
* `Manifold3.Pattern.LiftedSurface.exists_mem_rimArc`: they cover the lifted rim.
* `Manifold3.Pattern.LiftedSurface.locallyFinite_rimArc`: they are locally finite.
-/

noncomputable section

open Set Topology Filter TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern.LiftedSurface

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {C : Canon.TwoSidedCut X} {deck : G ≃* Canon.deckTransformations p} {ι : Type} [Fintype ι]
  [DecidableEq ι] [DecidableEq G] {K : AbstractSimplicialComplex ι}
  {e : K.stdRealization ≃ₜ C.surface} (S : LiftedSurface C deck K e) {Pos : Type} {b : Pos → ι}
  {next : Equiv.Perm Pos} (hb : IsBoundary (smallFaces K) b next)

/-- The point of a lifted position. -/
def rimPoint (b : Pos → ι) (y : G × Pos) : W := S.pointAt (y.1, b y.2)

/-- The lift of an edge of the boundary through the unmoved lift of its first vertex. -/
def edgeLift (a : Pos) : closedFace ({b a, b (next a)} : Finset ι) → W :=
  (S.exists_sheet _ (hb.edge_mem a).1 (b a) (Finset.mem_insert_self _ _) 1).choose

/-- The lifted edge from a lifted position to the next. -/
def rimArc (y : G × Pos) : Set W := (deck y.1 • ·) '' range (S.edgeLift hb y.2)

theorem continuous_edgeLift (a : Pos) : Continuous (S.edgeLift hb a) :=
  (S.exists_sheet _ (hb.edge_mem a).1 (b a) (Finset.mem_insert_self _ _) 1).choose_spec.1

theorem proj_edgeLift (a : Pos) (x : closedFace ({b a, b (next a)} : Finset ι)) :
    p (S.edgeLift hb a x) =
      e ⟨x.1, AbstractSimplicialComplex.closedFace_subset_realization K (hb.edge_mem a).1 x.2⟩ :=
  (S.exists_sheet _ (hb.edge_mem a).1 (b a) (Finset.mem_insert_self _ _) 1).choose_spec.2.1 x

theorem edgeLift_corner (a : Pos) {c : ι} (hc : c ∈ ({b a, b (next a)} : Finset ι)) :
    S.edgeLift hb a (corner hc) = S.pointAt (S.shift (b a) c, c) := by
  have h := (S.exists_sheet _ (hb.edge_mem a).1 (b a)
    (Finset.mem_insert_self _ _) 1).choose_spec.2.2 c hc
  rwa [one_mul] at h

/-- Lifted positions move with the group. -/
theorem rimPoint_smul (g : G) (y : G × Pos) :
    S.rimPoint b (g * y.1, y.2) = deck g • S.rimPoint b y := by
  rw [rimPoint, pointAt, map_mul, mul_smul]
  rfl

/-- An arc starts at its position. -/
theorem rimPoint_mem_rimArc (y : G × Pos) : S.rimPoint b y ∈ S.rimArc hb y := by
  refine ⟨_, mem_range_self (corner (Finset.mem_insert_self _ _)), ?_⟩
  show deck y.1 • _ = _
  rw [S.edgeLift_corner hb, S.shift_self, pointAt, map_one, one_smul]
  rfl

/-- It ends at the next one. -/
theorem rimPoint_next_mem_rimArc (y : G × Pos) :
    S.rimPoint b (liftNext hb S.isCocycle y) ∈ S.rimArc hb y := by
  refine ⟨_, mem_range_self (corner (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), ?_⟩
  show deck y.1 • _ = _
  rw [S.edgeLift_corner hb, pointAt, ← mul_smul, ← map_mul]
  rfl

/-- An arc is connected. -/
theorem isPreconnected_rimArc (y : G × Pos) : IsPreconnected (S.rimArc hb y) := by
  have := isPreconnected_iff_preconnectedSpace.1
    (AbstractSimplicialComplex.convex_closedFace ({b y.2, b (next y.2)} : Finset ι)).isPreconnected
  exact (isPreconnected_range (S.continuous_edgeLift hb y.2)).image _
    (deck y.1).1.continuous.continuousOn

/-- An arc is compact. -/
theorem isCompact_rimArc (y : G × Pos) : IsCompact (S.rimArc hb y) := by
  have : CompactSpace (closedFace ({b y.2, b (next y.2)} : Finset ι)) :=
    isCompact_iff_compactSpace.1 (AbstractSimplicialComplex.isCompact_closedFace _)
  exact (isCompact_range (S.continuous_edgeLift hb y.2)).image (deck y.1).1.continuous

/-- What an arc lies over. -/
theorem exists_of_mem_rimArc {y : G × Pos} {z : W} (hz : z ∈ S.rimArc hb y) :
    ∃ x : K.stdRealization, (x : ι → ℝ) ∈ closedFace {b y.2, b (next y.2)} ∧ p z = e x := by
  obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hz
  refine ⟨⟨x.1, AbstractSimplicialComplex.closedFace_subset_realization K
    (hb.edge_mem y.2).1 x.2⟩, x.2, ?_⟩
  rw [show p (deck y.1 • S.edgeLift hb y.2 x) = p (S.edgeLift hb y.2 x) from (deck y.1).2 _,
    S.proj_edgeLift hb]

/-- The piece of an arc: the next position is on the surface of a position. -/
theorem piece_next (hp : Canon.IsUniversalCover p) (w₀ : W) (y : G × Pos) :
    S.piece hp w₀ ((liftNext hb S.isCocycle y).1, b (liftNext hb S.isCocycle y).2) =
      S.piece hp w₀ (y.1, b y.2) :=
  (S.piece_eq hp w₀ ((isBoundary_lift hb S.isCocycle).edge_mem y) (by simp) (by simp)).symm

variable (hp : Canon.IsUniversalCover p)
include hp

/-- The group moves the lifts of a point freely. -/
theorem eq_of_deck_smul_eq {g h : G} {w w' : W} (hw : w = w') (he : deck g • w = deck h • w') :
    g = h := by
  subst hw
  exact (inv_mul_eq_one.1 (deck.injective ((TorusTheorem.eq_one_of_smul_eq hp (t := w)
    (δ := deck (h⁻¹ * g)) (by rw [map_mul, mul_smul, he, map_inv, inv_smul_smul])).trans
      (map_one deck).symm))).symm

/-- Different lifted positions are different points. -/
theorem rimPoint_injective (hb : IsBoundary (smallFaces K) b next) :
    Function.Injective (S.rimPoint b) := by
  rintro ⟨g, a⟩ ⟨h, c⟩ he
  have hproj : ∀ u : G × ι, p (S.pointAt u) = e (K.vertex u.2) := fun u =>
    ((deck u.1).2 _).trans (S.proj_point _)
  have hac : b a = b c := by
    have := congrArg p he
    rw [rimPoint, rimPoint, hproj, hproj] at this
    by_contra hne
    have hv := congrArg Subtype.val (e.injective (Subtype.ext this))
    rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex] at hv
    simpa [hne] using congrFun hv (b a)
  obtain rfl := hb.injective hac
  exact Prod.ext (eq_of_deck_smul_eq hp rfl he) rfl

/-- A position is on the arc of another only as one of its ends. -/
theorem eq_or_eq_of_rimPoint_mem {x y : G × Pos} (h : S.rimPoint b x ∈ S.rimArc hb y) :
    x = y ∨ x = liftNext hb S.isCocycle y := by
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h
  have hpt : (e (K.vertex (b x.2)) : X) = e ⟨t.1,
      AbstractSimplicialComplex.closedFace_subset_realization K (hb.edge_mem y.2).1 t.2⟩ := by
    rw [← S.proj_edgeLift hb, ← show p (deck y.1 • S.edgeLift hb y.2 t) =
      p (S.edgeLift hb y.2 t) from (deck y.1).2 _]
    exact (((congrArg p ht).trans ((deck x.1).2 _)).trans (S.proj_point _)).symm
  have hv : t.1 = Pi.single (b x.2) 1 :=
    (congrArg Subtype.val (e.injective (Subtype.ext hpt))).symm.trans
      (AbstractSimplicialComplex.coe_vertex K _)
  have hmem : b x.2 ∈ ({b y.2, b (next y.2)} : Finset ι) :=
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero t.2 (by simp [hv])
  rw [show t = corner hmem from Subtype.ext hv] at ht
  have hinj := S.rimPoint_injective hp hb
  obtain ⟨g, a⟩ := x
  obtain ⟨h, c⟩ := y
  rcases hb.eq_or_eq hmem with rfl | rfl
  · refine .inl (hinj (ht.symm.trans ?_))
    show deck h • _ = _
    rw [S.edgeLift_corner hb, S.shift_self, pointAt, map_one, one_smul]
    rfl
  · refine .inr (hinj (ht.symm.trans ?_))
    show deck h • _ = _
    rw [S.edgeLift_corner hb, pointAt, ← mul_smul, ← map_mul]
    rfl

/-- **Two arcs meet only in positions.** -/
theorem rimArc_inter_subset {y y' : G × Pos} (hne : y ≠ y') :
    S.rimArc hb y ∩ S.rimArc hb y' ⊆ range (S.rimPoint b) := by
  rintro z ⟨⟨_, ⟨t, rfl⟩, ht⟩, ⟨_, ⟨t', rfl⟩, ht'⟩⟩
  obtain ⟨g, a⟩ := y
  obtain ⟨h, c⟩ := y'
  dsimp only at t t' ht ht'
  have hpt := congrArg p (ht.trans ht'.symm)
  rw [show p (deck g • S.edgeLift hb a t) = p (S.edgeLift hb a t) from (deck g).2 _,
    show p (deck h • S.edgeLift hb c t') = p (S.edgeLift hb c t') from (deck h).2 _,
    S.proj_edgeLift hb, S.proj_edgeLift hb] at hpt
  have htt : t.1 = t'.1 := congrArg Subtype.val (e.injective (Subtype.ext hpt))
  by_cases hac : a = c
  · subst hac
    obtain rfl : t = t' := Subtype.ext htt
    exact absurd (show ((g, a) : G × Pos) = (h, a) from
      Prod.ext (eq_of_deck_smul_eq hp rfl (ht.trans ht'.symm)) rfl) hne
  -- the edges are different, so the point is a common end
  obtain ⟨k, hk, hk'⟩ : ∃ k, (t.1 k ≠ 0) ∧ ∀ i, i ≠ k → t.1 i = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, t.1 k ≠ 0 := by
      by_contra h
      push Not at h
      simpa [h] using t.2.1.2
    refine ⟨k, hk, fun i hi => ?_⟩
    by_contra hi'
    refine hac (hb.pair_injective ?_)
    have hsub : ∀ {s : Finset ι}, t.1 ∈ closedFace s → s.card = 2 → s = {i, k} := fun hs h2 =>
      (Finset.eq_of_subset_of_card_le (Finset.insert_subset
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hs hi')
        (Finset.singleton_subset_iff.2
          (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hs hk)))
        (h2.trans_le (Finset.card_pair hi).ge)).symm
    rw [hsub t.2 (Finset.card_pair fun e => hb.apply_ne a (hb.injective e).symm),
      hsub (htt ▸ t'.2) (Finset.card_pair fun e => hb.apply_ne c (hb.injective e).symm)]
  have hmem := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero t.2 hk
  have hts : t = corner hmem := Subtype.ext (funext fun i => by
    show t.1 i = (Pi.single k 1 : ι → ℝ) i
    rw [Pi.single_apply]
    split_ifs with hik
    · have h1 := t.2.1.2
      rwa [Finset.sum_eq_single k (fun i _ hi => hk' i hi) (by simp), ← hik] at h1
    · exact hk' i hik)
  rw [← ht, hts]
  rcases Finset.mem_insert.1 hmem with rfl | h
  · refine ⟨(g, a), ?_⟩
    rw [S.edgeLift_corner hb, S.shift_self, pointAt, map_one, one_smul]
    rfl
  · obtain rfl := Finset.mem_singleton.1 h
    refine ⟨liftNext hb S.isCocycle (g, a), ?_⟩
    rw [S.edgeLift_corner hb, pointAt, ← mul_smul, ← map_mul]
    rfl

/-- **The arcs cover what lies over the boundary circles.** -/
theorem exists_mem_rimArc [LocallyPathConnectedSpace W] {z : W} {x : K.stdRealization} {a : Pos}
    (hx : (x : ι → ℝ) ∈ closedFace {b a, b (next a)}) (hz : p z = e x) :
    ∃ g, z ∈ S.rimArc hb (g, a) := by
  have := hp.simplyConnectedSpace
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap
    (show p z = p (S.edgeLift hb a ⟨x.1, hx⟩) by rw [S.proj_edgeLift hb]; exact hz)
  exact ⟨deck.symm δ, _, mem_range_self ⟨x.1, hx⟩,
    show deck (deck.symm δ) • _ = z by rw [deck.apply_symm_apply]; exact hδ⟩

/-- A point over a vertex of the boundary circles is a lifted position. -/
theorem exists_rimPoint_eq [LocallyPathConnectedSpace W] {z : W} {a : Pos}
    (hz : p z = e (K.vertex (b a))) : ∃ g, S.rimPoint b (g, a) = z := by
  have := hp.simplyConnectedSpace
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap
    (show p z = p (S.point (b a)) by rw [S.proj_point]; exact hz)
  exact ⟨deck.symm δ, by rw [rimPoint, pointAt, deck.apply_symm_apply]; exact hδ⟩

/-- **The arcs are locally finite.** -/
theorem locallyFinite_rimArc [Finite Pos] [T2Space X] [LocallyPathConnectedSpace W]
    [LocallyCompactSpace W] : LocallyFinite (S.rimArc hb) := fun z => by
  obtain ⟨N, hN, hNz⟩ := exists_compact_mem_nhds z
  refine ⟨N, hNz, ?_⟩
  have hfin : ∀ a, {g : G | (S.rimArc hb (g, a) ∩ N).Nonempty}.Finite := fun a => by
    have : CompactSpace (closedFace ({b a, b (next a)} : Finset ι)) :=
      isCompact_iff_compactSpace.1 (AbstractSimplicialComplex.isCompact_closedFace _)
    refine ((AnnulusLemma.finite_deck_meets hp (isCompact_range (S.continuous_edgeLift hb a))
      hN).preimage deck.injective.injOn).subset ?_
    rintro g ⟨w, ⟨y, hy, rfl⟩, hw⟩
    exact ⟨y, hy, hw⟩
  refine ((finite_iUnion fun a => ((hfin a).image fun g => (g, a)))).subset ?_
  rintro ⟨g, a⟩ h
  exact mem_iUnion.2 ⟨a, g, h, rfl⟩

end Manifold3.Pattern.LiftedSurface

end
