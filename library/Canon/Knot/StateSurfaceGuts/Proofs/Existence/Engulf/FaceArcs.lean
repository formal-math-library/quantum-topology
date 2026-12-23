/-
Arcs in the faces moved into a submanifold in thin position.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.FaceMotion
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Sections
import Canon.Lemmas.SkeinStructure.Guts.ArcsInside

/-!
# Arcs in the faces

A face is a disc whose rim consists of its points on sides and on the parabolic part.  The walls
of a submanifold in thin position meet it in proper arcs, each with the submanifold on one side
only, and a region meets it in a connected set.  So disjoint proper arcs of the faces, each with
both ends inside one region, are moved inside by motions of the faces relative to their rims.

## Main results

* `SkeinStructure.Guts.DiscSystem.mem_boundary_face_iff`: the rim of a face.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.mem_closure_face`: a wall is one-sided in a face.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.exists_keepsSet_faces`: arcs in the faces with
  ends inside go inside.
-/

open Set Metric Function Topology Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Near a point off the sides and the parabolic part the sphere of the cut is the face. -/
theorem face_mem_nhdsWithin_cutSphere {x y : X} (hy : y ∈ D.face x)
    (hs : ¬ ((∃ i b z, y = D.side i b z) ∨ y ∈ parabolic P)) :
    D.face x ∈ 𝓝[D.cutSphere] y := by
  simp only [not_or, not_exists] at hs
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have hsides : IsClosed (⋃ i, ⋃ b, range (D.side i b)) := isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun b => (isCompact_range (continuous_side i b)).isClosed
  have hbd : P ∈ 𝓝[TopManifold.boundary 3 X] y :=
    mem_nhdsWithin.2 ⟨(parabolic P)ᶜ, isClosed_closure.isOpen_compl, hs.2, fun z hz => by
      by_contra hzP
      exact hz.1 (subset_closure ⟨hz.2, hzP⟩)⟩
  rw [cutSphere, nhdsWithin_union, mem_sup]
  refine ⟨?_, nhdsWithin_le_of_mem hbd
    (face_mem_nhdsWithin_of_notMem_side hy fun i b z e => hs.1 i b z e.symm)⟩
  refine mem_nhdsWithin.2 ⟨(⋃ i, ⋃ b, range (D.side i b))ᶜ, hsides.isOpen_compl, ?_, ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists]
    exact fun i b z e => hs.1 i b z e.symm
  · exact fun z hz => absurd hz.2 hz.1

/-- **The rim of a face** is made of its points on sides and on the parabolic part. -/
theorem mem_boundary_face_iff (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) {x y : X} (hy : y ∈ D.face x) :
    (⟨y, hy⟩ : D.face x) ∈ TopManifold.boundary 2 ↥(D.face x) ↔
      (∃ i b z, y = D.side i b z) ∨ y ∈ parabolic P := by
  constructor
  · intro hb
    by_contra hs
    refine notMem_boundary_of_mem_nhdsWithin hX hy ?_ hb
    exact nhdsWithin_mono y subset_union_right (face_mem_nhdsWithin_cutSphere hy hs)
  · rintro (⟨i, b, z, rfl⟩ | hp)
    · obtain ⟨j, hj⟩ := exists_mem_edgeArc ((D.slab_mem_iff i _).1 (face_subset x hy).1)
        (by have := hD.two_le_sides i; omega)
      exact mem_boundary_face_of_side x hj hy
    · by_contra hb
      obtain ⟨V, hV, hyV, hsub⟩ :=
        mem_nhdsWithin.1 (face_mem_nhdsWithin_boundary hX hD hP.2.2.2.2.2.2.1 hy hb)
      obtain ⟨z, hzV, hzb, hzP⟩ := mem_closure_iff.1 hp V hV hyV
      exact hzP (face_subset x (hsub ⟨hzV, hzb⟩)).1

omit [T2Space X] in
/-- A horizontal arc of a square of the balls with its horizontal sides in `P` is in one face. -/
theorem line_mem_face {g : C(I × I, X)} (hcut : range g ⊆ D.cut) {v : I}
    (hv : ∀ s, g (s, v) ∈ P) {x : X} {s : I} (hs : g (s, v) ∈ D.face x) (s' : I) :
    g (s', v) ∈ D.face x := by
  rw [face, connectedComponentIn_eq hs]
  exact (isPreconnected_range (f := fun r => g (r, v))
    (by fun_prop)).subset_connectedComponentIn (F := P ∩ D.cut) ⟨s, rfl⟩
      (range_subset_iff.2 fun r => ⟨hv r, hcut (mem_range_self _)⟩) ⟨s', rfl⟩

omit [T2Space X] in
/-- An embedded arc in an embedded disc is an arc of the disc. -/
private theorem exists_lift_arc {e : closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e) {γ : C(I, X)}
    (hγ : IsEmbedding γ) (hγe : range γ ⊆ range e) :
    ∃ γ' : C(I, closedBall (0 : ℂ) 1), IsEmbedding γ' ∧ ∀ s, e (γ' s) = γ s := by
  choose g hg using fun s => hγe (mem_range_self s)
  have hgc : Continuous g := he.isInducing.continuous_iff.2 (by
    rw [show e ∘ g = γ from funext hg]; exact γ.continuous)
  exact ⟨⟨g, hgc⟩, IsEmbedding.of_comp hgc he.continuous
    (by convert hγ using 1; exact funext hg), hg⟩

/-- The two ends of the interval, listed by the two truth values. -/
private theorem exists_ends : ∃ v : Bool → I, Injective v ∧ (∀ b, v b = 0 ∨ v b = 1) ∧
    ∀ r : I, r = 0 ∨ r = 1 → ∃ b, v b = r :=
  ⟨fun b => if b then 1 else 0, by simp [Injective], by simp,
    fun r h => h.elim (fun h => ⟨false, by simp [h]⟩) fun h => ⟨true, by simp [h]⟩⟩

namespace ThinPosition

variable {C : Set X} (T : D.ThinPosition C)
include T

omit [T2Space X] in
/-- Only the ends of a horizontal side of a wall are on sides or on the parabolic part. -/
theorem wall_end_iff (k : Fin T.walls.count) (s v : I) :
    ((∃ i b z, T.walls.wall k (s, v) = D.side i b z) ∨ T.walls.wall k (s, v) ∈ parabolic P) ↔
      s = 0 ∨ s = 1 := by
  constructor
  · rintro (⟨i, b, z, h⟩ | h)
    exacts [T.walls.side_end k _ i b z h, T.walls.parabolic_end k _ h]
  · intro hs
    rcases T.walls.vertical k s hs with ⟨l, b, h | h⟩ | ⟨h, -⟩
    · exact Or.inl ⟨_, _, _, h v⟩
    · exact Or.inl ⟨_, _, _, h v⟩
    · exact Or.inr (h v).1

/-- **A wall has the submanifold on one side only in a face.** -/
theorem mem_closure_face (hX : IsPared P) (k : Fin T.walls.count) {s v : I} (hv : v = 0 ∨ v = 1)
    (hs : ¬ (s = 0 ∨ s = 1)) {x : X} (hx : T.walls.wall k (s, v) ∈ D.face x) :
    T.walls.wall k (s, v) ∈ closure (D.face x ∩ interior C) ∧
      T.walls.wall k (s, v) ∈ closure (D.face x \ C) := by
  classical
  set y := T.walls.wall k (s, v)
  let others : Set X := ⋃ l ∈ {l | l ≠ k}, range (T.walls.wall l)
  obtain ⟨c, hc, hcsub, hcopen, hcmid, hcoff⟩ := T.walls.exists_collar_disjoint k (A := others)
    ((toFinite _).isClosed_biUnion fun l _ =>
      (isCompact_range (T.walls.wall l).continuous).isClosed)
    (disjoint_iUnion₂_right.2 fun l hl => T.walls.disjoint_wall (Ne.symm hl))
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, c (z₀, 0) = y := hcmid.symm.subset (mem_range_self (s, v))
  have hyP : y ∈ P := (T.walls.wall_mem_iff k _).2 hv
  have hyC : y ∈ frontier C ∩ D.cut := T.iUnion_wall.subset (mem_iUnion.2 ⟨k, mem_range_self _⟩)
  -- the collar is in the ball and meets the frontier in its middle only
  have hpre : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hcB : range c ⊆ connectedComponentIn D.cut y :=
    (isPreconnected_range hc.continuous).subset_connectedComponentIn ⟨_, hz₀⟩ hcsub
  have hfr : ∀ p, c p ∈ frontier C → p.2 = 0 := fun p hp => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (T.iUnion_wall.symm.subset ⟨hp, hcsub (mem_range_self p)⟩)
    by_cases hlk : l = k
    · subst hlk
      obtain ⟨z, hz⟩ := hcmid.symm.subset hl
      exact (congrArg Prod.snd (hc.injective hz)).symm
    · exact absurd (mem_biUnion (x := l) hlk hl) (disjoint_left.1 hcoff (mem_range_self p))
  -- the sphere over the point of the rim
  have hrim : ∀ t, c (z₀, t) ∈ D.cutSphere := by
    have hopenB : IsOpenEmbedding (fun p => (⟨c p, hcB (mem_range_self p)⟩ :
        connectedComponentIn D.cut y)) := by
      refine ⟨hc.codRestrict _ _, ?_⟩
      convert hcopen.preimage (continuous_inclusion (connectedComponentIn_subset D.cut y)) using 1
      ext w
      simp [Subtype.ext_iff, inclusion]
    have hn := mem_sphere_iff_of_isOpenEmbedding (D.isBallPair_cutSphere hX.isManifold hyC.2) hopenB
    intro t
    refine (hn (z₀, t)).2 ((hn (z₀, 0)).1 ?_)
    show c (z₀, 0) ∈ D.cutSphere
    exact hz₀ ▸ Or.inr (hX.subset_boundary hyP)
  have hoff := fun h => hs ((T.wall_end_iff k s v).1 h)
  -- the two sides
  let side : Bool → closedBall (0 : ℂ) 1 × ℝ → X := fun b p =>
    c (p.1, (if b then 1 else -1) * p.2)
  have hside : ∀ b, (∀ p : closedBall (0 : ℂ) 1 × ℝ, 0 < p.2 → side b p ∈ interior C) ∨
      ∀ p : closedBall (0 : ℂ) 1 × ℝ, 0 < p.2 → side b p ∉ C := by
    intro b
    have hS : IsPreconnected (side b '' univ ×ˢ Ioi (0 : ℝ)) :=
      (isPreconnected_univ.prod isPreconnected_Ioi).image _
        (hc.continuous.comp (by fun_prop)).continuousOn
    have hsub : side b '' univ ×ˢ Ioi (0 : ℝ) ⊆ interior C ∪ Cᶜ := by
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      by_contra hn
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
      have h0 := hfr (p.1, _) ⟨subset_closure hn.2, hn.1⟩
      have hp : (0 : ℝ) < p.2 := hp
      cases b <;> simp at h0 <;> linarith
    exact (isPreconnected_iff_subset_of_disjoint.1 hS _ _ isOpen_interior
      T.isNormal.isFibred.1.isOpen_compl hsub
      (by rw [(disjoint_compl_right.mono_left interior_subset).inter_eq, inter_empty])).imp
        (fun h p hp => h ⟨p, ⟨mem_univ _, hp⟩, rfl⟩) fun h p hp => h ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  -- the two limits in the face
  have hlim : ∀ b (A : Set X), (∀ p : closedBall (0 : ℂ) 1 × ℝ, 0 < p.2 → side b p ∈ A) →
      y ∈ closure (D.face x ∩ A) := by
    intro b A hA
    have hg : Continuous fun t => side b (z₀, t) := hc.continuous.comp (by fun_prop)
    have ht : Tendsto (fun t => side b (z₀, t)) (𝓝[>] 0) (𝓝[D.cutSphere] y) :=
      tendsto_nhdsWithin_iff.2 ⟨(hg.tendsto' 0 y (by simp [side, hz₀])).mono_left
        nhdsWithin_le_nhds, Eventually.of_forall fun t => hrim _⟩
    refine mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 ht).1 ?_
    filter_upwards [ht (face_mem_nhdsWithin_cutSphere hx hoff), self_mem_nhdsWithin] with t h h'
    exact ⟨h, hA (z₀, t) h'⟩
  -- a point of the collar off its middle is on a side
  have hcover : ∀ p, p.2 = 0 ∨ ∃ b, ∃ q : closedBall (0 : ℂ) 1 × ℝ, 0 < q.2 ∧ side b q = c p := by
    intro p
    rcases lt_trichotomy p.2 0 with h | h | h
    · exact Or.inr ⟨false, (p.1, -p.2), neg_pos.2 h, by simp [side]⟩
    · exact Or.inl h
    · exact Or.inr ⟨true, p, h, by simp [side]⟩
  obtain ⟨V, hV, hVc⟩ : ∃ V, IsOpen V ∧ V ∩ D.cut = range c := by
    obtain ⟨V, hV, he⟩ := isOpen_induced_iff.1 hcopen
    refine ⟨V, hV, Subset.antisymm (fun z hz => ?_) fun z hz => ⟨?_, hcsub hz⟩⟩
    · exact (he.subset (show (⟨z, hz.2⟩ : D.cut) ∈ Subtype.val ⁻¹' V from hz.1) :)
    · exact (he.symm.subset (show (⟨z, hcsub hz⟩ : D.cut) ∈ Subtype.val ⁻¹' range c from hz) :)
  have hyV : y ∈ V ∩ D.cut := hVc.symm.subset ⟨_, hz₀⟩
  have hmid : ∀ p : closedBall (0 : ℂ) 1 × ℝ, p.2 = 0 → c p ∈ frontier C := fun p hp => by
    obtain ⟨q, hq⟩ := hcmid.subset (show c (p.1, 0) ∈ range fun z => c (z, 0) from ⟨p.1, rfl⟩)
    rw [show p = (p.1, 0) from Prod.ext rfl hp, ← hq]
    exact (T.iUnion_wall.subset (mem_iUnion.2 ⟨k, mem_range_self q⟩)).1
  constructor
  · obtain ⟨b, hb⟩ : ∃ b, ∀ p : closedBall (0 : ℂ) 1 × ℝ, 0 < p.2 → side b p ∈ interior C := by
      by_contra! hn
      obtain ⟨w, hwV, hwi⟩ := mem_closure_iff.1 (mem_closure_interior_inter_cut
        T.isNormal.isFibred.2.1 T.slab_mem_iff ⟨T.isNormal.isFibred.1.frontier_subset hyC.1, hyC.2⟩)
        V hV hyV.1
      obtain ⟨p, rfl⟩ := hVc.subset ⟨hwV, hwi.2⟩
      rcases hcover p with h | ⟨b, q, hq, e⟩
      · exact (hmid p h).2 hwi.1
      · rcases hside b with h | h
        · obtain ⟨q', hq', hn'⟩ := hn b
          exact hn' (h q' hq')
        · exact h q hq (e ▸ interior_subset hwi.1)
    exact hlim b _ hb
  · obtain ⟨b, hb⟩ : ∃ b, ∀ p : closedBall (0 : ℂ) 1 × ℝ, 0 < p.2 → side b p ∉ C := by
      by_contra! hn
      refine hyC.1.2 (mem_interior_iff_mem_nhds.2 (mem_of_superset
        (inter_mem (hV.mem_nhds hyV.1) (mem_interior_iff_mem_nhds.1 (mem_interior_cut hyV.2
          fun i b z e => hoff (Or.inl ⟨i, b, z, e.symm⟩)))) fun w hw => ?_))
      obtain ⟨p, rfl⟩ := hVc.subset hw
      rcases hcover p with h | ⟨b, q, hq, e⟩
      · exact T.isNormal.isFibred.1.frontier_subset (hmid p h)
      · rcases hside b with h | h
        · exact e ▸ interior_subset (h q hq)
        · obtain ⟨q', hq', hn'⟩ := hn b
          exact absurd hn' (h q' hq')
    exact hlim b _ hb

variable (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hm : 0 < m) (hD : D.IsPrime)
include hX hP hm hD

/-- One face: proper arcs with both ends inside one region are moved inside. -/
theorem exists_keepsSet_face_arcs {x : X} (hx : x ∈ P ∩ D.cut) {l : ℕ} (γ : Fin l → C(I, X))
    (hγ : ∀ j, IsEmbedding (γ j))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hγF : ∀ j s, γ j s ∈ D.face x)
    (hγr : ∀ j s, ((∃ i b z, γ j s = D.side i b z) ∨ γ j s ∈ parabolic P) ↔ s = 0 ∨ s = 1)
    (hγC : ∀ j, γ j 0 ∈ interior C ∧ γ j 1 ∈ interior C)
    (hγR : ∀ j, γ j 1 ∈ D.region C (γ j 0)) :
    ∃ h, KeepsSet P h ∧
      (∀ y, y ∉ D.face x → (y ∈ D.cut → y ∈ D.cutSphere) → h 1 y = y) ∧
      (∀ y, (∃ i b z, y = D.side i b z) ∨ y ∈ parabolic P → (y ∈ D.cut → y ∈ D.cutSphere) →
        h 1 y = y) ∧
      (∀ y ∈ D.face x, h 1 y ∈ D.face x) ∧ ∀ j s, h 1 (γ j s) ∈ interior C := by
  classical
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by have := hD.two_le_sides i; omega
  obtain ⟨e, he, her, heb⟩ := exists_disc_face hX hP hm (fun i _ _ _ => hk i) hx
  have heF : ∀ z, e z ∈ D.face x := fun z => her ▸ mem_range_self z
  have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ↔ (∃ i b w, e z = D.side i b w) ∨ e z ∈ parabolic P :=
    fun z => (heb z (heF z)).symm.trans (mem_boundary_face_iff hX hP hD _)
  choose β hβ hβe using fun j =>
    exists_lift_arc he (hγ j) (her.symm ▸ range_subset_iff.2 (hγF j))
  -- the arcs of the frontier
  obtain ⟨v, hvi, hv, hvs⟩ := exists_ends
  let κ := {a : Fin T.walls.count × Bool // T.walls.wall a.1 (0, v a.2) ∈ D.face x}
  let eκ := Fintype.equivFin κ
  let δ : κ → C(I, X) := fun a =>
    ⟨fun s => T.walls.wall a.1.1 (s, v a.1.2), by fun_prop⟩
  have hwcut : ∀ k, range (T.walls.wall k) ⊆ D.cut := fun k z hz =>
    (T.iUnion_wall.subset (mem_iUnion.2 ⟨k, hz⟩)).2
  have hδF : ∀ a s, δ a s ∈ D.face x := fun a s =>
    line_mem_face (hwcut _) (fun s => (T.walls.wall_mem_iff _ _).2 (hv _)) a.2 s
  have hδ : ∀ a, IsEmbedding (δ a) := fun a =>
    (T.walls.isEmbedding_wall a.1.1).comp (isEmbedding_prodMkLeft _)
  choose α hα hαe using fun a => exists_lift_arc he (hδ a) (her.symm ▸ range_subset_iff.2 (hδF a))
  have hαd : Pairwise fun a a' => Disjoint (range (α a)) (range (α a')) := by
    intro a a' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨s', h⟩
    have h' : δ a' s' = δ a s := by rw [← hαe, ← hαe, h]
    have hk' : a'.1.1 = a.1.1 := by
      by_contra hk'
      exact disjoint_left.1 (T.walls.disjoint_wall hk') ⟨_, rfl⟩ ⟨_, h'.symm⟩
    simp only [δ, ContinuousMap.coe_mk, hk'] at h'
    refine hne (Subtype.ext (Prod.ext hk'.symm ?_))
    exact hvi (congrArg Prod.snd ((T.walls.isEmbedding_wall _).injective h')).symm
  let Tz : Set (closedBall (0 : ℂ) 1) := e ⁻¹' C
  have hTz : IsClosed Tz := T.isNormal.isFibred.1.preimage he.continuous
  have hZ : e ⁻¹' frontier C = ⋃ j, range (α (eκ.symm j)) := by
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨k, ⟨s, r⟩, hp⟩ :=
        mem_iUnion.1 (T.iUnion_wall.symm.subset ⟨hz, (face_subset x (heF z)).2⟩)
      obtain ⟨b, rfl⟩ := hvs r ((T.walls.wall_mem_iff k (s, r)).1 (hp ▸ (face_subset x (heF z)).1))
      let a : κ := ⟨(k, b), line_mem_face (hwcut k) (fun s => (T.walls.wall_mem_iff _ _).2 (hv b))
        (hp ▸ heF z) 0⟩
      refine mem_iUnion.2 ⟨eκ a, s, he.injective ?_⟩
      rw [eκ.symm_apply_apply, hαe]
      exact hp
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hz
      rw [mem_preimage, hαe]
      exact (T.iUnion_wall.subset (mem_iUnion.2 ⟨_, mem_range_self _⟩)).1
  have hin : ∀ z, z ∈ interior Tz → e z ∉ frontier C → e z ∈ interior C := fun z hz hz' => by
    rw [← self_sdiff_frontier]
    exact ⟨interior_subset (s := Tz) hz, hz'⟩
  have hmidα : ∀ a (s : I), ¬ (s = 0 ∨ s = 1) →
      α a s ∈ closure (interior Tz) ∧ α a s ∈ frontier Tz := by
    intro a s hs
    have h := T.mem_closure_face hX a.1.1 (hv a.1.2) hs (hδF a s)
    change δ a s ∈ _ ∧ δ a s ∈ _ at h
    rw [← hαe] at h
    have hpull : ∀ A, e (α a s) ∈ closure (D.face x ∩ A) → α a s ∈ closure (e ⁻¹' A) := by
      intro A hA
      rw [he.closure_eq_preimage_closure_image, mem_preimage, image_preimage_eq_inter_range, her,
        inter_comm]
      exact hA
    refine ⟨closure_mono ?_ (hpull _ h.1), ?_, fun hi => ?_⟩
    · exact interior_maximal (preimage_mono interior_subset)
        (isOpen_interior.preimage he.continuous)
    · exact closure_mono (preimage_mono interior_subset) (hpull _ h.1)
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (hpull _ h.2) _ isOpen_interior hi
      exact hw' (interior_subset (s := Tz) hw)
  have hall : ∀ (Q : Set (closedBall (0 : ℂ) 1)), IsClosed Q →
      (∀ a (s : I), ¬ (s = 0 ∨ s = 1) → α a s ∈ Q) → ∀ a s, α a s ∈ Q := by
    intro Q hQ h a s
    have hd : Dense {r : I | ¬ (r = 0 ∨ r = 1)} := by
      refine Dense.mono (s₁ := Ioo (0 : I) 1) (fun r hr h => ?_) ?_
      · rcases h with rfl | rfl
        exacts [lt_irrefl _ hr.1, lt_irrefl _ hr.2]
      · rw [dense_iff_closure_eq, closure_Ioo zero_ne_one]
        exact eq_univ_of_forall fun r => ⟨r.2.1, r.2.2⟩
    exact (hQ.preimage (α a).continuous).closure_subset_iff.2 (fun r hr => h a r hr) (hd s)
  have hfr : frontier Tz = ⋃ j, range (α (eκ.symm j)) := by
    refine Subset.antisymm ((he.continuous.frontier_preimage_subset _).trans hZ.subset) ?_
    rintro _ ⟨_, ⟨j, rfl⟩, s, rfl⟩
    exact hall _ isClosed_frontier (fun a r hr => (hmidα a r hr).2) _ s
  have hcl : Tz ⊆ closure (interior Tz) := by
    intro z hz
    by_cases hzi : z ∈ interior Tz
    · exact subset_closure hzi
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1
      (hfr.subset (show z ∈ frontier Tz from ⟨subset_closure hz, hzi⟩))
    exact hall _ isClosed_closure (fun a r hr => (hmidα a r hr).1) _ s
  have hend : ∀ j, β j 0 ∈ interior Tz ∧ β j 1 ∈ interior Tz := fun j => by
    constructor <;> refine interior_maximal (t := e ⁻¹' interior C)
      (preimage_mono interior_subset) (isOpen_interior.preimage he.continuous) ?_ <;>
      rw [mem_preimage, hβe]
    exacts [(hγC j).1, (hγC j).2]
  have hcomp : ∀ j, β j 1 ∈ connectedComponentIn Tz (β j 0) := by
    intro j
    have h0 : γ j 0 ∈ C ∩ D.cut := ⟨interior_subset (hγC j).1, (face_subset x (hγF j 0)).2⟩
    have hpre := T.isPreconnected_inter_region hX hm (isClosed_face hX.isClosed x)
      isPreconnected_connectedComponentIn (fun y hy => (face_subset x hy).2)
      (fun k => T.isPreconnected_wall_inter_face hX hD k x) (γ j 0)
    have hS : IsPreconnected (e ⁻¹' D.region C (γ j 0)) := by
      rwa [← he.isInducing.isPreconnected_image, image_preimage_eq_inter_range, her, inter_comm]
    refine hS.subset_connectedComponentIn ?_
      (fun w hw => (connectedComponentIn_subset _ _ hw).1) ?_
    · rw [mem_preimage, hβe]
      exact mem_connectedComponentIn h0
    · rw [mem_preimage, hβe]
      exact hγR j
  have hrimα : ∀ a s, ‖(α a s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1 := fun a s => by
    rw [hrim, hαe]
    exact T.wall_end_iff _ _ _
  obtain ⟨Φ, hΦ, hΦi⟩ := exists_homeomorph_arcs_subset_interior (fun j => α (eκ.symm j))
    (fun j => hα _) (fun j => hrimα _) (fun i j hij => hαd (eκ.symm.injective.ne hij)) β hβ
    (fun j s => by rw [hrim, hβe]; exact hγr j s)
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨s, rfl⟩ ⟨s', h⟩
      exact disjoint_left.1 (hγd hij) ⟨s, rfl⟩ ⟨s', by rw [← hβe, ← hβe, h]⟩))
    hTz hcl hfr hend hcomp
  obtain ⟨h, hh, hhe, hfix⟩ := exists_keepsSet_face hX hk hx he her heb Φ hΦ
  refine ⟨h, hh, fun y hy hy' => hfix 1 y fun hc =>
    ⟨hy' (connectedComponentIn_subset _ _ hc), hy⟩, fun y hy hy' => ?_, fun y hy => ?_,
    fun j s => ?_⟩
  · by_cases hyF : y ∈ D.face x
    · obtain ⟨z, rfl⟩ := her.symm.subset hyF
      rw [hhe, hΦ z ((hrim z).2 hy)]
    · exact hfix 1 y fun hc => ⟨hy' (connectedComponentIn_subset _ _ hc), hyF⟩
  · obtain ⟨z, rfl⟩ := her.symm.subset hy
    rw [hhe]
    exact heF _
  · rw [← hβe, hhe]
    exact hin _ (hΦi j s) fun hf => (hfr.symm.subset (hZ.subset hf)).2 (hΦi j s)

/-- **The horizontal sides of squares go inside.**  When both ends of each horizontal side lie
inside one region, motions of the faces relative to their rims carry the sides inside. -/
theorem exists_keepsSet_faces {n : ℕ}
    (f : Fin n → C(I × I, X)) (hf : ∀ k, IsEmbedding (f k))
    (hdis : Pairwise fun k l => Disjoint (range (f k)) (range (f l)))
    (hcut : ∀ k, range (f k) ⊆ D.cut) (hfP : ∀ k p, f k p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hside : ∀ k p, (∃ i b z, f k p = D.side i b z) ∨ f k p ∈ parabolic P → p.1 = 0 ∨ p.1 = 1)
    (hvert : ∀ k p, p.1 = 0 ∨ p.1 = 1 →
      ((∃ i b z, f k p = D.side i b z) ∨ f k p ∈ parabolic P) ∧ f k p ∈ interior C)
    (hreg : ∀ k v, f k (1, v) ∈ D.region C (f k (0, v))) :
    ∃ h, KeepsSet P h ∧
      (∀ y, y ∉ D.cut ∨ (∃ i b z, y = D.side i b z) ∨ y ∈ parabolic P → h 1 y = y) ∧
      ∀ k p, p.2 = 0 ∨ p.2 = 1 → h 1 (f k p) ∈ interior C := by
  classical
  obtain ⟨v, hvi, hv, hvs⟩ := exists_ends
  have hsph : ∀ y, y ∈ P → y ∈ D.cutSphere := fun y hy => Or.inr (hX.subset_boundary hy)
  have hfixed : ∀ y : X, y ∉ D.cut ∨ (∃ i b z, y = D.side i b z) ∨ y ∈ parabolic P →
      y ∈ D.cut → y ∈ D.cutSphere := by
    rintro y (h | ⟨i, b, z, rfl⟩ | h) hy
    · exact absurd hy h
    · exact Or.inl (mem_iUnion₂.2 ⟨i, b, mem_range_self z⟩)
    · refine Or.inr ((TopManifold.isClosed_boundary_of_forall_exists_chart fun w =>
        hX.isManifold.exists_halfSpace_chart w).closure_subset (closure_mono sdiff_subset h))
  have key : ∀ S : Finset (Set X), (∀ F ∈ S, ∃ x ∈ P ∩ D.cut, F = D.face x) →
      ∃ h, KeepsSet P h ∧
        (∀ y, y ∉ D.cut ∨ (∃ i b z, y = D.side i b z) ∨ y ∈ parabolic P → h 1 y = y) ∧
        (∀ y ∈ P, (∀ F ∈ S, y ∉ F) → h 1 y = y) ∧
        ∀ k p, (p.2 = 0 ∨ p.2 = 1) → (∃ F ∈ S, f k p ∈ F) → h 1 (f k p) ∈ interior C := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => Homeomorph.refl X,
        ⟨continuous_snd, rfl, fun _ => image_id _⟩, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ h => by simp at h⟩
    | insert F S hFS ih =>
      intro hS
      rw [Finset.forall_mem_insert] at hS
      obtain ⟨⟨x, hx, rfl⟩, hS⟩ := hS
      obtain ⟨h, hh, hfix, hfixP, hin⟩ := ih hS
      -- the arcs of the face
      let ι := {a : Fin n × Bool // f a.1 (0, v a.2) ∈ D.face x}
      let eι := Fintype.equivFin ι
      let γ : ι → C(I, X) := fun a =>
        ⟨fun s => f a.1.1 (s, v a.1.2), by fun_prop⟩
      have hγF : ∀ (a : ι) (s : I), γ a s ∈ D.face x := fun a s =>
        line_mem_face (hcut a.1.1) (fun s => (hfP a.1.1 _).2 (hv a.1.2)) a.2 s
      have hγr : ∀ (a : ι) (s : I),
          ((∃ i b z, γ a s = D.side i b z) ∨ γ a s ∈ parabolic P) ↔ s = 0 ∨ s = 1 := fun a s =>
        ⟨hside a.1.1 (s, v a.1.2),
          fun hs => (hvert a.1.1 (s, v a.1.2) hs).1⟩
      have hγC : ∀ a : ι, γ a 0 ∈ interior C ∧ γ a 1 ∈ interior C := fun a =>
        ⟨(hvert a.1.1 (0, v a.1.2) (Or.inl rfl)).2,
          (hvert a.1.1 (1, v a.1.2) (Or.inr rfl)).2⟩
      obtain ⟨g, hg, hgfix, hgrim, hgF, hgin⟩ := T.exists_keepsSet_face_arcs hX hP hm hD hx
        (fun j => γ (eι.symm j)) (fun j => (hf _).comp (isEmbedding_prodMkLeft _))
        (fun i j hij => disjoint_left.2 (by
          rintro _ ⟨s, rfl⟩ ⟨s', h'⟩
          refine hij (eι.symm.injective (Subtype.ext ?_))
          have hk' : (eι.symm j).1.1 = (eι.symm i).1.1 := by
            by_contra hk'
            exact disjoint_left.1 (hdis hk') ⟨_, rfl⟩ ⟨_, h'.symm⟩
          simp only [γ, ContinuousMap.coe_mk, hk'] at h'
          refine Prod.ext hk'.symm ?_
          exact hvi (congrArg Prod.snd ((hf _).injective h')).symm))
        (fun j => hγF _) (fun j => hγr _) (fun j => hγC _)
        (fun j => hreg (eι.symm j).1.1 (v (eι.symm j).1.2))
      refine ⟨_, hg.trans hh, fun y hy => ?_, fun y hy hyS => ?_, fun k p hp hF => ?_⟩
      · show h 1 (g 1 y) = y
        rw [show g 1 y = y from ?_, hfix y hy]
        rcases hy with hy | hy
        · exact hgfix y (fun hF => hy (face_subset x hF).2) fun hc => absurd hc hy
        · exact hgrim y hy (hfixed y (Or.inr hy))
      · rw [Finset.forall_mem_insert] at hyS
        show h 1 (g 1 y) = y
        rw [hgfix y hyS.1 fun _ => hsph y hy, hfixP y hy hyS.2]
      · show h 1 (g 1 (f k p)) ∈ interior C
        have hpP : f k p ∈ P := (hfP k p).2 hp
        by_cases hpF : f k p ∈ D.face x
        · obtain ⟨b, hb⟩ := hvs p.2 hp
          let a : ι := ⟨(k, b), line_mem_face (hcut k) (fun s => (hfP k _).2 (hv b))
            (s := p.1) (by rwa [hb]) 0⟩
          have he : f k p = γ (eι.symm (eι a)) p.1 := by
            rw [eι.symm_apply_apply]
            exact congrArg (f k) (Prod.ext rfl hb.symm)
          have hi : g 1 (f k p) ∈ interior C := he ▸ hgin (eι a) p.1
          have hgF' := hgF _ hpF
          rwa [hfixP _ (face_subset x hgF').1 fun F hF hmem => ?_]
          obtain ⟨x', -, rfl⟩ := hS F hF
          refine hFS ?_
          rw [show D.face x = D.face x' from
            (connectedComponentIn_eq hgF').trans (connectedComponentIn_eq hmem).symm]
          exact hF
        · obtain ⟨F, hF, hmem⟩ := hF
          rw [hgfix _ hpF fun _ => hsph _ hpP]
          rcases Finset.mem_insert.1 hF with rfl | hF
          · exact absurd hmem hpF
          · exact hin k p hp ⟨F, hF, hmem⟩
  have hline : ∀ k p, (p.2 = 0 ∨ p.2 = 1) →
      f k p ∈ D.face (f k (0, p.2)) ∧ f k (0, p.2) ∈ P ∩ D.cut := fun k p hp =>
    ⟨line_mem_face (hcut k) (fun s => (hfP k (s, p.2)).2 hp)
      (mem_connectedComponentIn ⟨(hfP k (0, p.2)).2 hp, hcut k (mem_range_self _)⟩) p.1,
      (hfP k (0, p.2)).2 hp, hcut k (mem_range_self _)⟩
  let S : Finset (Set X) := Finset.univ.image fun a : Fin n × Bool =>
    D.face (f a.1 (0, v a.2))
  obtain ⟨h, hh, hfix, -, hin⟩ := key S fun F hF => by
    obtain ⟨⟨k, b⟩, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨_, (hline k (0, v b) (hv b)).2, rfl⟩
  refine ⟨h, hh, hfix, fun k p hp => hin k p hp ⟨_, ?_, (hline k p hp).1⟩⟩
  obtain ⟨b, hb⟩ := hvs p.2 hp
  exact Finset.mem_image.2 ⟨(k, b), Finset.mem_univ _, by rw [hb]⟩

end ThinPosition

end SkeinStructure.Guts.DiscSystem

end
