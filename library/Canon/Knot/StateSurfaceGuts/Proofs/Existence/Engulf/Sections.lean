/-
The sections of a normal fibred submanifold in one region of a ball.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Characteristic
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Position
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.GapPartner
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Regions
import Canon.Lemmas.TopManifold.LocalConnectivity
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The sections in a region

In thin position the regions in the balls are balls that meet each side and each face in a
connected set, as the walls run between different sides with their horizontal sides in different
faces.  So a region holds one section on each side, and each face at an edge of a section is at an
edge of the region on another side.

## Main results

* `SkeinStructure.Guts.DiscSystem.notMem_parabolic_of_mem_frontier`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_wall_ends`
* `SkeinStructure.Guts.DiscSystem.ThinPosition.side_mem_region_iff`: one section on a side.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_side_mem_face`: a face reaches another side.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_meetingEdges_ne`: two edges at least.
-/

open Set Topology Metric Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P C : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A preconnected set in the balls lies in one ball or misses it. -/
theorem isPreconnected_inter_ball {F : Set X} (hF : IsPreconnected F) (hFc : F ⊆ D.cut) (x₀ : X) :
    IsPreconnected (F ∩ connectedComponentIn D.cut x₀) := by
  by_cases h : (F ∩ connectedComponentIn D.cut x₀).Nonempty
  · obtain ⟨y, hyF, hy⟩ := h
    rw [inter_eq_left.2 (connectedComponentIn_eq hy ▸ hF.subset_connectedComponentIn hyF hFc)]
    exact hF
  · rw [not_nonempty_iff_eq_empty.1 h]
    exact isPreconnected_empty

/-- The frontier of a fibred submanifold misses the parabolic part. -/
theorem notMem_parabolic_of_mem_frontier [T2Space X] (hX : IsPared P)
    (hC : IsFibredSubmanifold P C) {y : X} (hy : y ∈ frontier C) : y ∉ parabolic P := by
  obtain ⟨k, a, H, hfr⟩ := exists_isBandFamily_frontier (l := 0) (q := fun j => j.elim0)
    hX.subset_boundary hC ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim (fun i => i.elim0) fun j => j.elim0⟩ fun j => j.elim0
  rw [← hfr] at hy
  obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
  intro hp
  have hcl : IsClosed (TopManifold.boundary 3 X) :=
    TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
      hX.isManifold.exists_halfSpace_chart x
  have hb := hcl.closure_subset (closure_mono sdiff_subset hp)
  exact (H.annulus_end i ((H.annulus_boundary i p).1 hb)).2 hp

variable [T2Space X]

namespace ThinPosition

variable (T : D.ThinPosition C)
include T

omit [T2Space X] in
/-- The walls make up the frontier in the balls. -/
theorem iUnion_wall : (⋃ k, range (T.walls.wall k)) = frontier C ∩ D.cut := by
  rw [T.walls.iUnion_wall, union_empty]

/-- A wall is a component of the frontier in the balls. -/
theorem component_eq_wall {k : Fin T.walls.count} {y : X} (hy : y ∈ range (T.walls.wall k)) :
    connectedComponentIn (frontier C ∩ D.cut) y = range (T.walls.wall k) := by
  rw [← T.iUnion_wall]
  exact connectedComponentIn_iUnion_eq_of_pairwise_disjoint
    (fun q => isConnected_range (T.walls.wall q).continuous)
    (fun q => (isCompact_range (T.walls.wall q).continuous).isClosed) T.walls.disjoint_wall hy

/-- **A wall joins chords on two different sides.** -/
theorem exists_wall_ends (hX : IsPared P) (k : Fin T.walls.count) :
    ∃ w : Bool → Fin T.chords.count × Bool,
      (T.chords.disc (w false).1, (w false).2) ≠ (T.chords.disc (w true).1, (w true).2) ∧
      (∀ e : Bool, range (fun u => T.walls.wall k (if e then 1 else 0, u)) =
        D.side (T.chords.disc (w e).1) (w e).2 '' range (T.chords.chord (w e).1)) ∧
      ∀ p i b z, T.walls.wall k p = D.side i b z →
        ∃ e : Bool, p.1 = (if e then 1 else 0) ∧ T.chords.disc (w e).1 = i ∧ (w e).2 = b ∧
          z ∈ range (T.chords.chord (w e).1) := by
  have hsub : ∀ p, T.walls.wall k p ∈ frontier C ∩ D.cut := fun p =>
    T.iUnion_wall.subset (mem_iUnion.2 ⟨k, mem_range_self p⟩)
  have hend : ∀ e : Bool, ∃ w : Fin T.chords.count × Bool,
      range (fun u => T.walls.wall k (if e then 1 else 0, u)) =
        D.side (T.chords.disc w.1) w.2 '' range (T.chords.chord w.1) := by
    intro e
    rcases T.walls.vertical k (if e then 1 else 0) (by cases e <;> simp) with ⟨l, b, h⟩ | ⟨h, -⟩
    · refine ⟨(l, b), ?_⟩
      rw [← range_comp]
      rcases h with h | h
      · exact congrArg range (funext h)
      · refine ((congrArg range (funext h)).trans ?_)
        exact unitInterval.symm_bijective.surjective.range_comp
          fun u => D.side (T.chords.disc l) b (T.chords.chord l u)
    · exact absurd (h 0).1 (notMem_parabolic_of_mem_frontier hX T.isNormal.isFibred (hsub _).1)
  choose w hw using hend
  have hloc : ∀ p i b z, T.walls.wall k p = D.side i b z → ∃ e : Bool,
      p.1 = (if e then 1 else 0) ∧ T.chords.disc (w e).1 = i ∧ (w e).2 = b ∧
        z ∈ range (T.chords.chord (w e).1) := by
    rintro ⟨r, u⟩ i b z h
    obtain ⟨e, rfl⟩ : ∃ e : Bool, r = if e then 1 else 0 :=
      (T.walls.side_end k _ i b z h).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    obtain ⟨v, hv, e'⟩ := (hw e).subset ⟨u, rfl⟩
    obtain ⟨h1, h2, rfl⟩ := side_eq_side_iff.1 (e'.trans h)
    exact ⟨e, rfl, h1, h2, hv⟩
  refine ⟨w, fun hww => ?_, hw, hloc⟩
  obtain ⟨c, v, v', hne, -, hc, hv, hv', -⟩ := T.isNormal.square _ (hsub (0, 0))
  rw [T.component_eq_wall (mem_range_self _)] at hc
  have key : ∀ (u : Fin m × Bool) s, c s ∈ range (D.side u.1 u.2) →
      u = (T.chords.disc (w false).1, (w false).2) := by
    rintro u s ⟨z, hz⟩
    obtain ⟨p, hp⟩ := hc.subset (mem_range_self s)
    obtain ⟨e, -, h1, h2, -⟩ := hloc p _ _ z (hp.trans hz.symm)
    cases e
    · exact Prod.ext h1.symm h2.symm
    · exact (Prod.ext h1.symm h2.symm : u = _).trans hww.symm
  exact hne ((key v _ (hv 0)).trans (key v' _ (hv' 0)).symm)

/-- A wall meets a side in a connected set. -/
theorem isPreconnected_wall_inter_side (hX : IsPared P) (k : Fin T.walls.count) (i : Fin m)
    (b : Bool) : IsPreconnected (range (D.side i b) ∩ range (T.walls.wall k)) := by
  obtain ⟨w, hne, hw, hloc⟩ := T.exists_wall_ends hX k
  by_cases h : ∃ e, (T.chords.disc (w e).1, (w e).2) = (i, b)
  · obtain ⟨e, he⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [show range (D.side (T.chords.disc (w e).1) (w e).2) ∩ range (T.walls.wall k) =
      range fun u => T.walls.wall k (if e then 1 else 0, u) from ?_]
    · exact isPreconnected_range (by fun_prop)
    refine Subset.antisymm ?_ fun y hy => ⟨?_, ?_⟩
    · rintro _ ⟨⟨z, rfl⟩, p, hp⟩
      obtain ⟨e', he', h1, h2, -⟩ := hloc p _ _ z hp
      obtain rfl : e' = e := by
        by_contra hee
        refine hne ?_
        cases e <;> cases e' <;> simp_all
      exact ⟨p.2, by rw [← he']; exact hp⟩
    · exact image_subset_range _ _ ((hw e).subset hy)
    · obtain ⟨u, rfl⟩ := hy
      exact mem_range_self _
  · rw [show range (D.side i b) ∩ range (T.walls.wall k) = ∅ from ?_]
    · exact isPreconnected_empty
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨z, rfl⟩, p, hp⟩
    obtain ⟨e, -, h1, h2, -⟩ := hloc p _ _ z hp
    exact h ⟨e, Prod.ext h1 h2⟩

/-- A wall meets a face in one horizontal side at most. -/
theorem isPreconnected_wall_inter_face (hX : IsPared P) (hD : D.IsPrime) (k : Fin T.walls.count)
    (x : X) : IsPreconnected (D.face x ∩ range (T.walls.wall k)) := by
  obtain ⟨w, -, hw, -⟩ := T.exists_wall_ends hX k
  have hline : ∀ v : I, v = 0 ∨ v = 1 → IsPreconnected (range fun s => T.walls.wall k (s, v)) ∧
      (range fun s => T.walls.wall k (s, v)) ⊆ P ∩ D.cut := fun v hv =>
    ⟨isPreconnected_range (by fun_prop), range_subset_iff.2 fun s =>
      ⟨(T.walls.wall_mem_iff k _).2 hv, (T.iUnion_wall.subset (mem_iUnion.2 ⟨k, _, rfl⟩)).2⟩⟩
  by_cases h : ∃ v : I, (v = 0 ∨ v = 1) ∧ ∃ s, T.walls.wall k (s, v) ∈ D.face x
  · obtain ⟨v, hv, s, hs⟩ := h
    have hsub : (range fun s => T.walls.wall k (s, v)) ⊆ D.face x := by
      rw [face, connectedComponentIn_eq hs]
      exact (hline v hv).1.subset_connectedComponentIn ⟨s, rfl⟩ (hline v hv).2
    rw [show D.face x ∩ range (T.walls.wall k) = range fun s => T.walls.wall k (s, v) from ?_]
    · exact (hline v hv).1
    refine Subset.antisymm ?_ fun y hy => ⟨hsub hy, by
      obtain ⟨s, rfl⟩ := hy
      exact mem_range_self _⟩
    rintro _ ⟨hy, ⟨s', v'⟩, rfl⟩
    by_cases hvv : v' = v
    · exact hvv ▸ mem_range_self s'
    exfalso
    have hv' := (T.walls.wall_mem_iff k _).1 (face_subset x hy).1
    -- the two ends of a chord would be on one face
    have h0 : T.walls.wall k (0, v) ∈ D.face x := hsub ⟨0, rfl⟩
    have h0' : T.walls.wall k (0, v') ∈ D.face x := by
      rw [face, connectedComponentIn_eq hy]
      exact (hline v' hv').1.subset_connectedComponentIn ⟨s', rfl⟩ (hline v' hv').2 ⟨0, rfl⟩
    obtain ⟨z, hz, ez⟩ := (hw false).subset ⟨v, rfl⟩
    obtain ⟨z', hz', ez'⟩ := (hw false).subset ⟨v', rfl⟩
    simp only [Bool.false_eq_true, if_false] at ez ez'
    obtain ⟨u, rfl⟩ := hz
    obtain ⟨u', rfl⟩ := hz'
    set l := (w false).1
    have hedge : ∀ {t : I} {y : X}, y ∈ P → D.side (T.chords.disc l) (w false).2
        (T.chords.chord l t) = y → T.chords.chord l t ∈ D.edges (T.chords.disc l) ∧
          (t = 0 ∨ t = 1) := by
      rintro t _ hy rfl
      have h := (D.slab_mem_iff _ _).1 hy
      exact ⟨h, (T.chords.norm_chord l t).1 h.1⟩
    obtain ⟨he, hu⟩ := hedge (face_subset x h0).1 ez
    obtain ⟨he', hu'⟩ := hedge (face_subset x h0').1 ez'
    have huu : u ≠ u' := fun e => hvv (congrArg Prod.snd ((T.walls.isEmbedding_wall k).injective
      (ez'.symm.trans ((congrArg _ (congrArg _ e.symm)).trans ez))))
    have hf : D.face (D.side (T.chords.disc l) (w false).2 (T.chords.chord l u)) =
        D.face (D.side (T.chords.disc l) (w false).2 (T.chords.chord l u')) := by
      rw [ez, ez']
      exact (connectedComponentIn_eq h0).symm.trans (connectedComponentIn_eq h0')
    have hmem := hD.edge_eq _ _ _ he _ he' hf
    rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
    · exact huu rfl
    · exact T.chords.notMem_component l hmem
    · exact T.chords.notMem_component l (by
        rw [← connectedComponentIn_eq hmem]
        exact mem_connectedComponentIn he)
    · exact huu rfl
  · rw [show D.face x ∩ range (T.walls.wall k) = ∅ from ?_]
    · exact isPreconnected_empty
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hy, ⟨s, v⟩, rfl⟩
    exact h ⟨v, (T.walls.wall_mem_iff k _).1 (face_subset x hy).1, s, hy⟩

/-- **A region meets a connected set of the cut that meets the walls so in a connected set.** -/
theorem isPreconnected_inter_region (hX : IsPared P) (hm : 0 < m) {F : Set X} (hF : IsClosed F)
    (hFc : IsPreconnected F) (hFcut : F ⊆ D.cut)
    (hFw : ∀ k, IsPreconnected (F ∩ range (T.walls.wall k))) (x : X) :
    IsPreconnected (F ∩ D.region C x) := by
  have := hX.connectedSpace
  by_cases hx : x ∈ C ∩ D.cut
  · obtain ⟨𝒦, h𝒦⟩ := T.walls.exists_regions T.isNormal.isFibred.2.1 T.slab_mem_iff isClosed_empty
      (disjoint_empty _) hX.isManifold hm hx.2
    exact (h𝒦 x ⟨hx.1, mem_connectedComponentIn hx.2⟩).2.2 F hF
      (isPreconnected_inter_ball hFc hFcut x) fun k _ => hFw k
  · rw [region, connectedComponentIn_eq_empty hx, inter_empty]
    exact isPreconnected_empty

omit [T2Space X] in
/-- A component of a section lies over one region. -/
theorem side_mem_region_of_mem_component {i : Fin m} {b : Bool} {z z' : closedBall (0 : ℂ) 1}
    (hz : z ∈ D.middleTrace C i) (hz' : z' ∈ connectedComponentIn (D.middleTrace C i) z) :
    D.side i b z' ∈ D.region C (D.side i b z) := by
  refine (isPreconnected_connectedComponentIn.image _
    (continuous_side i b).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_ (mem_image_of_mem _ hz')
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨(T.isNormal.side_mem_iff i b v).2 (connectedComponentIn_subset _ _ hv),
    side_mem_cut i b v⟩

/-- **A region holds one section on a side.** -/
theorem side_mem_region_iff (hX : IsPared P) (hm : 0 < m) {x : X} {i : Fin m} {b : Bool}
    {z z' : closedBall (0 : ℂ) 1} (hz : D.side i b z ∈ D.region C x) :
    D.side i b z' ∈ D.region C x ↔ z' ∈ connectedComponentIn (D.middleTrace C i) z := by
  have hzT : z ∈ D.middleTrace C i :=
    (T.isNormal.side_mem_iff i b z).1 (connectedComponentIn_subset _ _ hz).1
  refine ⟨fun hz' => ?_, fun hz' => ?_⟩
  · have hpre := T.isPreconnected_inter_region hX hm
      (F := range (D.side i b)) (by
        have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
        exact (isCompact_range (continuous_side i b)).isClosed) (by
        have := Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
        exact isPreconnected_range (continuous_side i b))
      (range_side_subset_cut i b) (fun k => T.isPreconnected_wall_inter_side hX k i b) x
    have hind : IsInducing (D.side i b) :=
      ((D.isOpenEmbedding_slab i).isEmbedding.comp (isEmbedding_prodMkLeft _)).isInducing
    have hsub : D.side i b ⁻¹' D.region C x ⊆ D.middleTrace C i := fun v hv =>
      (T.isNormal.side_mem_iff i b v).1 (connectedComponentIn_subset _ _ hv).1
    refine IsPreconnected.subset_connectedComponentIn ?_ (show z ∈ _ from hz) hsub hz'
    rw [← hind.isPreconnected_image, image_preimage_eq_inter_range, inter_comm]
    exact hpre
  · rw [region, connectedComponentIn_eq hz]
    exact T.side_mem_region_of_mem_component hzT hz'

/-- **A face at a section is at the region on another side.** -/
theorem exists_side_mem_face (hX : IsPared P) (hP : IsIncompressiblePair P) (hm : 0 < m)
    (hD : D.IsPrime) (h2 : D.HasTwoSides) {i : Fin m} {b : Bool} {j : Fin (D.sides i)}
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.middleTrace C i) (hzj : z ∈ D.edgeArc i j) :
    ∃ i' b' z' j', (i', b') ≠ (i, b) ∧ D.side i' b' z' ∈ D.region C (D.side i b z) ∧
      z' ∈ D.edgeArc i' j' ∧ D.edgeFace i' b' j' = D.edgeFace i b j := by
  classical
  have := hX.connectedSpace
  have := hX.compactSpace
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by have := hD.two_le_sides i; omega
  have hyC : D.side i b z ∈ C ∩ D.cut :=
    ⟨(T.isNormal.side_mem_iff i b z).2 hz, side_mem_cut i b z⟩
  have hjz : D.face (D.side i b z) = D.edgeFace i b j := by
    obtain ⟨l, hl, -, hf⟩ := exists_face_side_eq_edgeFace (edgeArc_subset_edges i j hzj) (hk i)
    obtain rfl := eq_of_mem_edgeArc hl hzj
    exact hf b
  set F := D.face (D.side i b z) with hF
  have hyP : D.side i b z ∈ P ∩ D.cut := D.side_mem b (edgeArc_subset_edges i j hzj)
  set R := D.region C (D.side i b z) with hR
  -- a point of an edge in the face
  have hfound : ∀ i' b' z', D.side i' b' z' ∈ F → D.side i' b' z' ∈ R → (i', b') ≠ (i, b) →
      ∃ i' b' z' j', (i', b') ≠ (i, b) ∧ D.side i' b' z' ∈ R ∧ z' ∈ D.edgeArc i' j' ∧
        D.edgeFace i' b' j' = D.edgeFace i b j := by
    intro i' b' z' hF' hR' hne
    have he : z' ∈ D.edges i' := (D.slab_mem_iff _ _).1 (face_subset _ hF').1
    obtain ⟨l, hl, -, hf⟩ := exists_face_side_eq_edgeFace he (hk i')
    exact ⟨i', b', z', l, hne, hR', hl, by
      rw [← hjz, ← hf b']
      exact (connectedComponentIn_eq hF').symm⟩
  by_cases hmeet : ∃ y ∈ F ∩ R, y ∈ frontier C
  · -- along an arc of the frontier
    obtain ⟨y, ⟨hyF, hyR⟩, hy⟩ := hmeet
    obtain ⟨k, ⟨s, v⟩, hp⟩ := mem_iUnion.1
      (T.iUnion_wall.symm.subset ⟨hy, (face_subset _ hyF).2⟩)
    obtain ⟨w, hne, hw, -⟩ := T.exists_wall_ends hX k
    have hv : v = 0 ∨ v = 1 := (T.walls.wall_mem_iff k (s, v)).1 (hp ▸ (face_subset _ hyF).1)
    have hwF : ∀ r, T.walls.wall k (r, v) ∈ F := fun r => by
      rw [hF, face, connectedComponentIn_eq hyF]
      exact (isPreconnected_range (f := fun r => T.walls.wall k (r, v))
        (by fun_prop)).subset_connectedComponentIn (F := P ∩ D.cut) ⟨s, hp⟩
          (range_subset_iff.2 fun r => ⟨(T.walls.wall_mem_iff k _).2 hv,
            (T.iUnion_wall.subset (mem_iUnion.2 ⟨k, mem_range_self (r, v)⟩)).2⟩) ⟨r, rfl⟩
    have hwR : range (T.walls.wall k) ⊆ R := by
      rw [hR, region, connectedComponentIn_eq hyR]
      refine (isPreconnected_range (T.walls.wall k).continuous).subset_connectedComponentIn
        ⟨(s, v), hp⟩ fun q hq => ?_
      have h := T.iUnion_wall.subset (mem_iUnion.2 ⟨k, hq⟩)
      exact ⟨T.isNormal.isFibred.1.frontier_subset h.1, h.2⟩
    obtain ⟨e, he⟩ : ∃ e : Bool, (T.chords.disc (w e).1, (w e).2) ≠ (i, b) := by
      by_contra! h
      exact hne ((h false).trans (h true).symm)
    obtain ⟨z', -, hz'⟩ := (hw e).subset ⟨v, rfl⟩
    exact hfound _ _ z' (hz' ▸ hwF _) (hz' ▸ hwR (mem_range_self _)) he
  · -- the face is inside
    simp only [not_exists, not_and] at hmeet
    have hPc := hP.2.2.2.2.1
    obtain ⟨ψ, hψ, hψr, -⟩ := exists_disc_face hX hP hm (fun i _ _ _ => hk i) hyP
    have hcl : IsClosed C := T.isNormal.isFibred.1
    have hsub : F ⊆ R := by
      have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
        (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
      have := Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
      have hRc : IsClosed R := isClosed_component (hcl.inter isClosed_cut) _
      have hopen : IsOpen (ψ ⁻¹' R) := by
        refine isOpen_iff_mem_nhds.2 fun u hu => ?_
        have huF : ψ u ∈ F := hψr.subset (mem_range_self u)
        have hint : ψ u ∈ interior C := by
          by_contra hn
          exact hmeet _ ⟨huF, hu⟩
            ⟨subset_closure (connectedComponentIn_subset _ _ hu).1, hn⟩
        have hN := (isOpen_interior.preimage hψ.continuous).connectedComponentIn.mem_nhds
          (mem_connectedComponentIn (show u ∈ ψ ⁻¹' interior C from hint))
        refine Filter.mem_of_superset hN fun q hq => ?_
        show ψ q ∈ R
        rw [hR, region, connectedComponentIn_eq hu]
        refine (isPreconnected_connectedComponentIn.image ψ
          hψ.continuous.continuousOn).subset_connectedComponentIn
            (mem_image_of_mem ψ (mem_connectedComponentIn (show u ∈ ψ ⁻¹' interior C from hint)))
            ?_ (mem_image_of_mem ψ hq)
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨interior_subset (s := C) (connectedComponentIn_subset _ _ hr :),
          (face_subset _ (hψr.subset (mem_range_self r))).2⟩
      obtain ⟨u₀, hu₀⟩ : D.side i b z ∈ range ψ := hψr.symm.subset (mem_connectedComponentIn hyP)
      have huniv := IsClopen.eq_univ ⟨hRc.preimage hψ.continuous, hopen⟩
        ⟨u₀, show ψ u₀ ∈ R from hu₀ ▸ mem_connectedComponentIn hyC⟩
      intro y hy
      obtain ⟨u, rfl⟩ : y ∈ range ψ := hψr.symm.subset hy
      exact (huniv.symm.subset (mem_univ u) :)
    obtain ⟨i', b', j', hne, hf⟩ := exists_gap_partner hX hP hm hD h2 i b j
    have hjF : D.edgeFace i b j ∈ D.gapFaces i' b' j' := hf ▸ Or.inl rfl
    obtain ⟨l, hl⟩ : ∃ l, D.edgeFace i' b' l = D.edgeFace i b j := by
      rcases hjF with e | e
      exacts [⟨_, e.symm⟩, ⟨_, (mem_singleton_iff.1 e).symm⟩]
    have hlF : D.side i' b' (D.edgePoint i' l) ∈ F := by
      rw [show F = D.edgeFace i b j from hjz, ← hl]
      exact side_mem_edgeFace i' b' l
    exact hfound i' b' _ hlF (hsub hlF) hne

omit [T2Space X] in
/-- **A section meets two edges at least.** -/
theorem exists_meetingEdges_ne (hX : IsPared P) (hD : D.IsPrime) {i : Fin m}
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.middleTrace C i) :
    ∃ j ∈ D.meetingEdges C i z, ∃ j' ∈ D.meetingEdges C i z, j ≠ j' := by
  have := hX.compactSpace
  have hk : 2 ≤ D.sides i := hD.two_le_sides i
  set K := connectedComponentIn (D.middleTrace C i) z
  by_cases h : ∃ w ∈ K, D.slab i (w, 0) ∈ frontier C
  · obtain ⟨w, hwK, hw⟩ := h
    obtain ⟨q, -, hqr, h0, h1, hne, -⟩ := T.isNormal.chord i w hw
    have hqK : range q ⊆ K := by
      rw [show K = connectedComponentIn (D.middleTrace C i) w from connectedComponentIn_eq hwK]
      refine (isPreconnected_range q.continuous).subset_connectedComponentIn
        (hqr.symm.subset (mem_connectedComponentIn hw)) fun v hv => ?_
      exact T.isNormal.isFibred.1.frontier_subset
        (connectedComponentIn_subset (D.middleTrace (frontier C) i) w (hqr.subset hv) :)
    obtain ⟨j, hj, hcj, -⟩ := exists_face_side_eq_edgeFace h0 (by omega)
    obtain ⟨j', hj', -, -⟩ := exists_face_side_eq_edgeFace h1 (by omega)
    refine ⟨j, ⟨q 0, hqK (mem_range_self _), hj⟩, j', ⟨q 1, hqK (mem_range_self _), hj'⟩, ?_⟩
    rintro rfl
    exact hne (hcj ▸ hj')
  · simp only [not_exists, not_and] at h
    have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
    have := Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    have hs : Continuous fun v => D.slab i (v, 0) :=
      (D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)
    have hK : K = univ := by
      refine IsClopen.eq_univ ⟨isClosed_component (T.isNormal.isFibred.1.preimage hs) _,
        isOpen_iff_mem_nhds.2 fun v hv => ?_⟩ ⟨z, mem_connectedComponentIn hz⟩
      have hint : v ∈ (fun v => D.slab i (v, 0)) ⁻¹' interior C := by
        by_contra hn
        exact h v hv ⟨subset_closure (connectedComponentIn_subset (D.middleTrace C i) z hv :), hn⟩
      refine Filter.mem_of_superset ((isOpen_interior.preimage hs).connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hint)) ?_
      rw [show K = connectedComponentIn (D.middleTrace C i) v from connectedComponentIn_eq hv]
      exact connectedComponentIn_mono _ fun r hr => (interior_subset hr :)
    refine ⟨⟨0, by omega⟩, ⟨D.edgePoint i _, hK ▸ mem_univ _, edgePoint_mem_edgeArc _ _⟩,
      ⟨1, by omega⟩, ⟨D.edgePoint i _, hK ▸ mem_univ _, edgePoint_mem_edgeArc _ _⟩, ?_⟩
    simp

end ThinPosition

end SkeinStructure.Guts.DiscSystem

end
