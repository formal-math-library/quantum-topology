/-
The strips of a bundle component of a normal fibred submanifold off the parabolic locus.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.WordInjective
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Characteristic
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Regions
import Canon.Knot.StateSurfaceGuts.Proofs.Model.NoMonogonGaps
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.Touches.Cyclic

/-!
# Strips off the parabolic locus

In a bundle component of a normal fibred submanifold that misses the parabolic locus each
component of the section of a disc, a strip, meets two edges, and the two strips at the ends of a
square of the frontier are partners.  So the chords of the strips are closed under partners.  When
chords with two partners on a side are facial and their strips hold their gaps, none of the strips
here has such a chord.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_strip_chord`: a strip carries a chord.
* `SkeinStructure.Guts.DiscSystem.isPartnerClosed_stripChords`.
* `SkeinStructure.Guts.DiscSystem.subsingleton_partners_of_mem_stripChords`.
* `SkeinStructure.Guts.DiscSystem.eq_or_partner_of_joinedIn`: the strips at one region.
-/

open Set Topology Metric Manifold3 Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ}

variable (D : DiscSystem P m) in
/-- The component of `z` in the section of `C` on the disc of the chord `c` meets both of its
edges. -/
def MeetsBoth (C : Set X) (c : D.Chord) (z : closedBall (0 : ℂ) 1) : Prop :=
  z ∈ D.middleTrace C c.disc ∧ c.fst ∈ D.meetingEdges C c.disc z ∧
    c.snd ∈ D.meetingEdges C c.disc z

variable (D : DiscSystem P m) in
/-- The chords carried by the strips of the component of `x` in `C`. -/
def stripChords (C : Set X) (x : X) : Set D.Chord :=
  {c | ∃ z, D.slab c.disc (z, 0) ∈ connectedComponentIn C x ∧ D.MeetsBoth C c z}

/-- A strip chord read backwards is one. -/
theorem swap_mem_stripChords {D : DiscSystem P m} {C : Set X} {x : X} {c : D.Chord}
    (h : c ∈ D.stripChords C x) : c.swap ∈ D.stripChords C x :=
  let ⟨z, hz, h0, h1, h2⟩ := h
  ⟨z, hz, h0, h2, h1⟩

/-- A point of a slab above or below the middle is off the middle discs. -/
theorem slab_notMem_middle {D : DiscSystem P m} {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ}
    (ht : t ≠ 0) : D.slab i (z, t) ∉ D.middle := by
  simp only [middle, mem_iUnion, not_exists]
  rintro j ⟨q, hq, e⟩
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_range hne) ⟨q, e⟩ (mem_range_self _)
  exact ht ((congrArg Prod.snd ((D.isOpenEmbedding_slab j).injective e)).symm.trans hq)

/-- A preconnected part of an open part of a locally path-connected set is joined in it. -/
theorem joinedIn_of_isPreconnected {C S V : Set X} [LocallyPathConnectedSpace ↥C]
    (hV : IsOpen V) (hS : IsPreconnected S) (hsub : S ⊆ C ∩ V) {a b : X} (ha : a ∈ S)
    (hb : b ∈ S) : JoinedIn (C ∩ V) a b := by
  have hV' : IsOpen (Subtype.val ⁻¹' V : Set ↥C) := hV.preimage continuous_subtype_val
  have := hV'.locallyPathConnectedSpace
  let f : S → ↥(Subtype.val ⁻¹' V : Set ↥C) := fun s => ⟨⟨s, (hsub s.2).1⟩, (hsub s.2).2⟩
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hj : _root_.Joined (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
    rw [← mem_pathComponent_iff, pathComponent_eq_connectedComponent]
    exact (isPreconnected_range (f := f) (by fun_prop)).subset_connectedComponent
      (mem_range_self (⟨a, ha⟩ : S)) (mem_range_self (⟨b, hb⟩ : S))
  exact ⟨(hj.somePath.map continuous_subtype_val).map continuous_subtype_val,
    fun t => ⟨(hj.somePath t).1.2, (hj.somePath t).2⟩⟩

variable [T2Space X] {D : DiscSystem P m} {C : Set X}

/-- A fibred submanifold of a manifold is locally path connected. -/
theorem locallyPathConnectedSpace_of_isFibred (hX : TopManifold.IsTopologicalManifold 3 X)
    (hC : IsFibredSubmanifold P C) : LocallyPathConnectedSpace ↥C := by
  obtain ⟨k, c, hc, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hC
  exact (hc.isTopologicalManifold (n := 2) hX (TopManifold.isTopologicalManifold_fin_prod
    (TopManifold.isTopologicalManifold_circle.prod_one
      TopManifold.isTopologicalManifold_unitInterval) k)).locallyPathConnectedSpace

/-- Above a section connected in it a normal fibred submanifold is joined off the middle discs. -/
theorem IsNormalFibred.joinedIn_side (hC : D.IsNormalFibred C) [LocallyPathConnectedSpace ↥C]
    (x : X) {i : Fin m} (b : Bool) {z z' : closedBall (0 : ℂ) 1}
    (hz : D.slab i (z, 0) ∈ connectedComponentIn C x)
    (hz' : z' ∈ connectedComponentIn (D.middleTrace C i) z) :
    JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) (D.side i b z) (D.side i b z') := by
  have hmem : z ∈ D.middleTrace C i :=
    (connectedComponentIn_subset C x hz : D.slab i (z, 0) ∈ C)
  set K := connectedComponentIn (D.middleTrace C i) z
  have hK : ∀ w ∈ K, D.side i b w ∈ connectedComponentIn C x := fun w hw => by
    rw [connectedComponentIn_eq hz]
    refine ((isPreconnected_connectedComponentIn.prod isPreconnected_Icc).image _
      (D.isOpenEmbedding_slab i).continuous.continuousOn).subset_connectedComponentIn
        (s := D.slab i '' (K ×ˢ Icc (-1) 1))
        ⟨(z, 0), ⟨mem_connectedComponentIn hmem, by simp⟩, rfl⟩ ?_
        ⟨(w, height b), ⟨hw, by cases b <;> simp [height]⟩, rfl⟩
    rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
    exact (hC.slab_mem_iff i v t (abs_le.2 ht)).2 (connectedComponentIn_subset _ z hv)
  have h := joinedIn_of_isPreconnected (C := C) (D.isClosed_middle.isOpen_compl)
    (isPreconnected_connectedComponentIn.image _ (continuous_side i b).continuousOn)
    (S := D.side i b '' K) (by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨connectedComponentIn_subset C x (hK w hw),
        slab_notMem_middle (by cases b <;> simp [height])⟩)
    (mem_image_of_mem _ (mem_connectedComponentIn hmem)) (mem_image_of_mem _ hz')
  have hs : range h.somePath ⊆ connectedComponentIn C x := by
    rw [connectedComponentIn_eq (hK z (mem_connectedComponentIn hmem))]
    exact (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
      ⟨0, h.somePath.source⟩ (range_subset_iff.2 fun t => (h.somePath_mem t).1)
  exact ⟨h.somePath, fun t => ⟨hs (mem_range_self t), (h.somePath_mem t).2⟩⟩

omit [T2Space X] in
/-- A component of a normal fibred submanifold holds the closed slab over each of its strips. -/
theorem IsNormalFibred.side_mem_component (hC : D.IsNormalFibred C) {x : X} {i : Fin m}
    (b : Bool) {z : closedBall (0 : ℂ) 1} (hz : D.slab i (z, 0) ∈ connectedComponentIn C x) :
    D.side i b z ∈ connectedComponentIn C x := by
  rw [connectedComponentIn_eq hz]
  refine (isPreconnected_Icc.image _ ((D.isOpenEmbedding_slab i).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
      (s := (fun t => D.slab i (z, t)) '' Icc (-1) 1) ⟨0, by simp, rfl⟩ ?_
      ⟨height b, by cases b <;> simp [height], rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (hC.slab_mem_iff i z t (abs_le.2 ht)).2 (connectedComponentIn_subset C x hz)

omit [T2Space X] in
/-- A component of the section of a disc that meets the frontier nowhere is the whole disc. -/
theorem IsNormalFibred.eq_univ_or_exists_chord (hC : D.IsNormalFibred C) (i : Fin m)
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.middleTrace C i) :
    connectedComponentIn (D.middleTrace C i) z = univ ∨
      ∃ w ∈ connectedComponentIn (D.middleTrace C i) z, w ∈ D.middleTrace (frontier C) i := by
  set K := connectedComponentIn (D.middleTrace C i) z
  by_cases h : ∃ w ∈ K, w ∈ D.middleTrace (frontier C) i
  · exact Or.inr h
  simp only [not_exists, not_and] at h
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  refine Or.inl (IsClopen.eq_univ ⟨isClosed_component (hC.isFibred.1.preimage
    ((D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))) z,
    Metric.isOpen_iff.2 fun w hw => ?_⟩ ⟨z, mem_connectedComponentIn hz⟩)
  have hi : D.slab i (w, 0) ∈ interior C := by_contra fun hn =>
    h w hw ⟨subset_closure (connectedComponentIn_subset (D.middleTrace C i) z hw : _), hn⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage
    ((D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))) w hi
  refine ⟨r, hr, ?_⟩
  show ball w r ⊆ K
  have hconn : IsPreconnected (ball w r) := IsInducing.subtypeVal.isPreconnected_image.1 (by
    have : Subtype.val '' (ball w r) = ball (w : ℂ) r ∩ closedBall 0 1 := by
      ext v
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨hv, v.2⟩
      · rintro ⟨hv, hv'⟩; exact ⟨⟨v, hv'⟩, hv, rfl⟩
    rw [this]
    exact ((convex_ball _ _).inter (convex_closedBall _ _)).isPreconnected)
  rw [show K = connectedComponentIn (D.middleTrace C i) w from connectedComponentIn_eq hw]
  exact hconn.subset_connectedComponentIn (mem_ball_self hr) fun v hv =>
    (interior_subset (hball hv) : _)

omit [T2Space X] in
/-- Exchanging the faces of a partner: a chord on another side with the same pair of faces. -/
theorem exists_partner_of_faces {c : D.Chord} {b b' : Bool} {i : Fin m}
    (hne : (c.disc, b) ≠ (i, b')) {p q : Fin (D.sides i)} (hpq : p ≠ q)
    (hf : ({D.edgeFace i b' p, D.edgeFace i b' q} : Set (Set X)) =
      {D.edgeFace c.disc b c.fst, D.edgeFace c.disc b c.snd}) :
    ∃ d : D.Chord, Partner c b d b' ∧ (d = ⟨i, p, q, hpq⟩ ∨ d = ⟨i, q, p, hpq.symm⟩) := by
  rcases Set.pair_eq_pair_iff.1 hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨i, p, q, hpq⟩, ⟨hne, h1.symm, h2.symm⟩, Or.inl rfl⟩
  · exact ⟨⟨i, q, p, hpq.symm⟩, ⟨hne, h2.symm, h1.symm⟩, Or.inr rfl⟩

variable {x : X}

/-- A chord carried by a strip has its faces beside the strip, joined to it off the middle. -/
theorem IsNormalFibred.exists_mem_edgeFace (hC : D.IsNormalFibred C)
    [LocallyPathConnectedSpace ↥C] {i : Fin m} {z : closedBall (0 : ℂ) 1}
    (hz : D.slab i (z, 0) ∈ connectedComponentIn C x) {j : Fin (D.sides i)}
    (hj : j ∈ D.meetingEdges C i z) (b : Bool) :
    D.edgeFace i b j ∈ D.face '' (P ∩ D.cut ∩
      {y | JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) (D.side i b z) y}) := by
  obtain ⟨z', hz', hj'⟩ := hj
  obtain ⟨l, hl, -, hf⟩ := exists_face_side_eq_edgeFace (edgeArc_subset_edges i j hj') j.pos.ne'
  obtain rfl := eq_of_mem_edgeArc hl hj'
  exact ⟨_, ⟨side_mem b (edgeArc_subset_edges i l hj'), hC.joinedIn_side x b hz hz'⟩, hf b⟩

variable (hX : IsPared P) (hD : D.IsPrime) (hC : D.IsNormalFibred C)
  (hW : IsIntervalBundlePiece P (connectedComponentIn C x))
  (hpar : Disjoint (connectedComponentIn C x) (parabolic P))
include hX hD hC hW

/-- The faces joined to a point off the middle discs are two at most. -/
theorem encard_faces_le_two (y : X) :
    (D.face '' (P ∩ D.cut ∩
      {a | JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) y a})).encard ≤ 2 := by
  have := hX.compactSpace
  have hWc : IsCompact (connectedComponentIn C x) :=
    (isClosed_component hC.isFibred.1 x).isCompact
  by_contra! h
  obtain ⟨t, ht, h3⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt h)
  obtain ⟨F, G, H, hFG, hFH, hGH, rfl⟩ := encard_eq_three.1 h3
  simp only [insert_subset_iff, singleton_subset_iff] at ht
  obtain ⟨⟨a, ⟨haP, ha⟩, rfl⟩, ⟨b, ⟨hbP, hb⟩, rfl⟩, ⟨c, ⟨hcP, hc⟩, rfl⟩⟩ := ht
  have hab := ha.symm.trans hb
  have hac := ha.symm.trans hc
  rcases hD.face_eq_or_face_eq_of_intervalBundle hX.isClosed hW hWc
      ⟨⟨ha.target_mem.1, haP.1⟩, haP.2⟩ ⟨⟨hb.target_mem.1, hbP.1⟩, hbP.2⟩
      ⟨⟨hc.target_mem.1, hcP.1⟩, hcP.2⟩
      hab.somePath (fun t => (hab.somePath_mem t).1)
      (D.word_eq_one_of_forall_notMem _ fun t => (hab.somePath_mem t).2)
      hac.somePath (fun t => (hac.somePath_mem t).1)
      (D.word_eq_one_of_forall_notMem _ fun t => (hac.somePath_mem t).2) with e | e | e
  exacts [hFG e, hFH e, hGH e]

/-- The faces of a carried chord are all the faces beside the strip. -/
theorem faces_eq (b : Bool) {c : D.Chord} {z : closedBall (0 : ℂ) 1}
    (hz : D.slab c.disc (z, 0) ∈ connectedComponentIn C x) (hc : D.MeetsBoth C c z) :
    D.face '' (P ∩ D.cut ∩
      {a | JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) (D.side c.disc b z) a}) =
      {D.edgeFace c.disc b c.fst, D.edgeFace c.disc b c.snd} := by
  have := locallyPathConnectedSpace_of_isFibred hX.isManifold hC.isFibred
  refine (((Set.toFinite {D.edgeFace c.disc b c.fst, D.edgeFace c.disc b c.snd})
    ).eq_of_subset_of_encard_le ?_ ?_).symm
  · rintro F (rfl | rfl)
    exacts [hC.exists_mem_edgeFace hz hc.2.1 b, hC.exists_mem_edgeFace hz hc.2.2 b]
  · rw [encard_pair fun e => c.ne (hD.edgeFace_injective _ b e)]
    exact encard_faces_le_two hX hD hC hW _

/-- A strip meets the two edges of its chord only. -/
theorem meetingEdges_eq {c : D.Chord} {z : closedBall (0 : ℂ) 1}
    (hz : D.slab c.disc (z, 0) ∈ connectedComponentIn C x) (hc : D.MeetsBoth C c z) :
    D.meetingEdges C c.disc z = {c.fst, c.snd} := by
  have := locallyPathConnectedSpace_of_isFibred hX.isManifold hC.isFibred
  refine Subset.antisymm (fun j hj => ?_) (pair_subset hc.2.1 hc.2.2)
  rcases (faces_eq hX hD hC hW true hz hc).subset (hC.exists_mem_edgeFace hz hj true) with e | e
  exacts [Or.inl (hD.edgeFace_injective _ true e), Or.inr (hD.edgeFace_injective _ true e)]

omit [T2Space X] hX hD hC hW in
/-- A point beside a strip on the same region has the same faces beside it. -/
theorem faces_eq_of_joinedIn {y y' : X}
    (h : JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) y y') :
    D.face '' (P ∩ D.cut ∩ {a | JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) y a}) =
      D.face '' (P ∩ D.cut ∩ {a | JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) y' a}) := by
  congr 2
  ext a
  exact ⟨fun ha => h.symm.trans ha, fun ha => h.trans ha⟩

/-- **Two strips at one region are one chord or partners.** -/
theorem eq_or_partner_of_joinedIn {c d : D.Chord} {b b' : Bool} {z z' : closedBall (0 : ℂ) 1}
    (hz : D.slab c.disc (z, 0) ∈ connectedComponentIn C x) (hc : D.MeetsBoth C c z)
    (hz' : D.slab d.disc (z', 0) ∈ connectedComponentIn C x) (hd : D.MeetsBoth C d z')
    (hj : JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) (D.side c.disc b z)
      (D.side d.disc b' z')) :
    ((c.disc, b) = (d.disc, b') ∧ (d = c ∨ d = c.swap)) ∨
      Partner c b d b' ∨ Partner c b d.swap b' := by
  have hf := (faces_eq hX hD hC hW b' hz' hd).symm.trans
    ((faces_eq_of_joinedIn hj).symm.trans (faces_eq hX hD hC hW b hz hc))
  by_cases e : (c.disc, b) = (d.disc, b')
  · refine Or.inl ⟨e, ?_⟩
    obtain ⟨i, p, q, hne⟩ := c
    obtain ⟨i', p', q', hne'⟩ := d
    obtain ⟨rfl, rfl⟩ : i = i' ∧ b = b' := Prod.mk.inj e
    dsimp only at hf
    rcases Set.pair_eq_pair_iff.1 hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl := hD.edgeFace_injective i b h1
      obtain rfl := hD.edgeFace_injective i b h2
      exact Or.inl rfl
    · obtain rfl := hD.edgeFace_injective i b h1
      obtain rfl := hD.edgeFace_injective i b h2
      exact Or.inr rfl
  · obtain ⟨d', hp, hd' | hd'⟩ := exists_partner_of_faces e d.ne hf <;> subst hd'
    exacts [Or.inr (Or.inl hp), Or.inr (Or.inr hp)]

omit [T2Space X] hX hW in
include hpar in
/-- **A strip meets two edges at least.** -/
theorem exists_strip_chord {i : Fin m} {z : closedBall (0 : ℂ) 1}
    (hz : D.slab i (z, 0) ∈ connectedComponentIn C x) :
    ∃ c : D.Chord, c.disc = i ∧ D.MeetsBoth C c z := by
  have hmem : z ∈ D.middleTrace C i := connectedComponentIn_subset C x hz
  rcases hC.eq_univ_or_exists_chord i hmem with hu | ⟨w, hw, hwf⟩
  · exfalso
    have hk : 0 < D.sides i := lt_of_lt_of_le two_pos (hD.two_le_sides i)
    set g := D.gapArc i ⟨0, hk⟩ ⟨1 / 2, by norm_num, by norm_num⟩
    refine disjoint_left.1 hpar ?_ (D.slab_gapArc_mem_parabolic i ⟨0, hk⟩
      ⟨1 / 2, by norm_num, by norm_num⟩ 0)
    rw [connectedComponentIn_eq hz]
    exact (isPreconnected_connectedComponentIn.image _
      ((D.isOpenEmbedding_slab i).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      (s := (fun v => D.slab i (v, (0 : ℝ))) '' connectedComponentIn (D.middleTrace C i) z)
      ⟨z, mem_connectedComponentIn hmem, rfl⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact connectedComponentIn_subset (D.middleTrace C i) z hv)
      ⟨g, hu.symm.subset (mem_univ g), rfl⟩
  · obtain ⟨q, -, hq, h0, h1, hne, -⟩ := hC.chord i w hwf
    have hk : D.sides i ≠ 0 := fun e => by have := hD.two_le_sides i; omega
    obtain ⟨j, hj, hjc, -⟩ := exists_face_side_eq_edgeFace h0 hk
    obtain ⟨l, hl, -, -⟩ := exists_face_side_eq_edgeFace h1 hk
    have hjl : j ≠ l := fun e => hne (hjc ▸ e ▸ hl)
    have hsub : ∀ s, q s ∈ connectedComponentIn (D.middleTrace C i) z := fun s => by
      rw [connectedComponentIn_eq hw]
      exact connectedComponentIn_mono w (fun v hv => hC.isFibred.1.frontier_subset hv)
        (hq.subset (mem_range_self s))
    exact ⟨⟨i, j, l, hjl⟩, rfl, hmem, ⟨q 0, hsub 0, hj⟩, ⟨q 1, hsub 1, hl⟩⟩

include hpar

/-- Every strip chord has a partner among them on each side, at the other end of a square of
the frontier. -/
theorem isPartnerClosed_stripChords : D.IsPartnerClosed (D.stripChords C x) := by
  rintro c ⟨z, hz, hc⟩ b
  have := locallyPathConnectedSpace_of_isFibred hX.isManifold hC.isFibred
  have hmem : z ∈ D.middleTrace C c.disc := connectedComponentIn_subset C x hz
  have hcl := hC.isFibred.1
  -- a point of the frontier on the strip
  obtain ⟨w, hw, hwf⟩ : ∃ w ∈ connectedComponentIn (D.middleTrace C c.disc) z,
      w ∈ D.middleTrace (frontier C) c.disc := by
    refine (hC.eq_univ_or_exists_chord c.disc hmem).resolve_left fun hu => ?_
    refine disjoint_left.1 hpar ?_ (D.slab_gapArc_mem_parabolic c.disc c.fst
      ⟨1 / 2, by norm_num, by norm_num⟩ 0)
    rw [connectedComponentIn_eq hz]
    exact (isPreconnected_connectedComponentIn.image _
      ((D.isOpenEmbedding_slab c.disc).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      (s := (fun v => D.slab c.disc (v, (0 : ℝ))) ''
        connectedComponentIn (D.middleTrace C c.disc) z)
      ⟨z, mem_connectedComponentIn hmem, rfl⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact connectedComponentIn_subset (D.middleTrace C c.disc) z hv)
      ⟨_, hu.symm.subset (mem_univ _), rfl⟩
  -- the side of the frontier there
  have hside : D.side c.disc b w ∈ frontier C ∩ D.cut := by
    refine ⟨?_, fun l ⟨p, hp, e⟩ => (slab_mem_cut_iff c.disc (w, height b)).2
      (by cases b <;> simp [height]) l ⟨p, hp, e⟩⟩
    have hclosure : height b ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]
      cases b <;> simp [height]
    refine isClosed_frontier.closure_subset_iff.2 ?_
      (mem_closure_image (f := fun t => D.slab c.disc (w, t))
        ((D.isOpenEmbedding_slab c.disc).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt hclosure)
    rintro _ ⟨t, ht, rfl⟩
    have hC0 : D.slab c.disc (w, 0) ∈ frontier C := hwf
    refine ⟨subset_closure ((hC.slab_mem_iff _ w t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)).2
      (hcl.frontier_subset hC0)), fun hi => hC0.2 ?_⟩
    -- inner at one height, inner in the middle
    have hop := (isOpen_interior (s := C)).preimage (f := fun v => D.slab c.disc (v, t))
      ((D.isOpenEmbedding_slab c.disc).continuous.comp (continuous_id.prodMk continuous_const))
    refine interior_maximal (s := C) (t := D.slab c.disc ''
      (((fun v => D.slab c.disc (v, t)) ⁻¹' interior C) ×ˢ Ioo (-1 : ℝ) 1)) ?_
      ((D.isOpenEmbedding_slab c.disc).isOpenMap _ (hop.prod isOpen_Ioo))
      ⟨(w, 0), ⟨hi, by norm_num⟩, rfl⟩
    rintro _ ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
    exact (hC.slab_mem_iff _ v u (abs_le.2 ⟨hu.1.le, hu.2.le⟩)).2
      ((hC.slab_mem_iff _ v t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)).1 (interior_subset hv))
  obtain ⟨sq, u, u', huu, -, hsq, hu0, hu1, hsqP⟩ := hC.square _ hside
  -- the other end
  obtain ⟨e, v, hev, hvne⟩ : ∃ (e : I) (v : Fin m × Bool),
      sq (e, 0) ∈ range (D.side v.1 v.2) ∧ (c.disc, b) ≠ v := by
    by_cases h : (c.disc, b) = u
    · exact ⟨1, u', hu1 0, h ▸ huu⟩
    · exact ⟨0, u, hu0 0, h⟩
  obtain ⟨z', hz'⟩ := hev
  have hsqC : range sq ⊆ C ∩ D.middleᶜ := by
    rw [hsq]
    exact (connectedComponentIn_subset _ _).trans fun y hy =>
      ⟨hcl.frontier_subset hy.1, notMem_middle_of_mem_cut hy.2⟩
  have hpre : IsPreconnected (range sq) := hsq.symm ▸ isPreconnected_connectedComponentIn
  have hwW : D.side c.disc b w ∈ connectedComponentIn C x :=
    ((hC.joinedIn_side x b hz hw).target_mem).1
  have hwsq : D.side c.disc b w ∈ range sq := hsq.symm ▸ mem_connectedComponentIn hside
  have hsqW : range sq ⊆ connectedComponentIn C x := by
    rw [connectedComponentIn_eq hwW]
    exact hpre.subset_connectedComponentIn hwsq fun y hy => (hsqC hy).1
  have hsqJ : JoinedIn (connectedComponentIn C x ∩ D.middleᶜ) (D.side c.disc b w)
      (D.side v.1 v.2 z') := by
    obtain ⟨p, hp⟩ := hwsq
    rw [← hp, hz']
    have : PathConnectedSpace I :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected ⟨0, by norm_num⟩)
    let γ : Path (sq p) (sq (e, 0)) := ((PathConnectedSpace.somePath p.1 e).prod (PathConnectedSpace.somePath p.2 0)).map sq.continuous
    exact ⟨γ, fun t => show sq _ ∈ _ ∩ _ from ⟨hsqW (mem_range_self _), (hsqC (mem_range_self _)).2⟩⟩
  have hedge : z' ∈ D.edges v.1 :=
    (D.slab_mem_iff v.1 (z', height v.2)).1
      (show D.side v.1 v.2 z' ∈ P from hz' ▸ (hsqP _).2 (Or.inl rfl))
  have hz'C : z' ∈ D.middleTrace C v.1 :=
    (hC.side_mem_iff v.1 v.2 z').1 (hz' ▸ (hsqC (mem_range_self _)).1)
  have hz'W : D.slab v.1 (z', 0) ∈ connectedComponentIn C x := by
    have h1 : D.side v.1 v.2 z' ∈ connectedComponentIn C x := hsqJ.target_mem.1
    rw [connectedComponentIn_eq h1]
    refine (isPreconnected_Icc.image _ ((D.isOpenEmbedding_slab v.1).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn).subset_connectedComponentIn
        (s := (fun t => D.slab v.1 (z', t)) '' Icc (-1) 1)
        ⟨height v.2, by cases v.2 <;> simp [height], rfl⟩ ?_ ⟨0, by simp, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hC.slab_mem_iff _ z' t (abs_le.2 ht)).2 hz'C
  obtain ⟨d, hdd, hd⟩ := exists_strip_chord hD hC hpar hz'W
  obtain ⟨i, b'⟩ := v
  subst hdd
  rcases eq_or_partner_of_joinedIn hX hD hC hW hz hc hz'W hd
      ((hC.joinedIn_side x b hz hw).trans hsqJ) with ⟨h, -⟩ | h | h
  · exact absurd h hvne
  · exact ⟨d, ⟨z', hz'W, hd⟩, b', h⟩
  · exact ⟨d.swap, swap_mem_stripChords ⟨z', hz'W, hd⟩, b', h⟩

/-- The strip chords are chords of the greatest set. -/
theorem mem_chords_of_mem_stripChords {c : D.Chord} (hc : c ∈ D.stripChords C x) :
    c ∈ D.chords :=
  (isPartnerClosed_stripChords hX hD hC hW hpar).subset_chords hc

/-- **A strip chord has one partner on each side** when chords with two are facial and their
strips hold their gaps. -/
theorem subsingleton_partners_of_mem_stripChords
    (hfac : ∀ c ∈ D.chords, ∀ b, ¬ (partners c b).Subsingleton → IsFacial c)
    (hstrip : ∀ c ∈ D.chords, (∃ b, ¬ (partners c b).Subsingleton) →
      (c.snd : ℕ) = ((c.fst : ℕ) + 1) % D.sides c.disc → ∀ z, D.slab c.disc (z, 0) ∈ C →
        D.meetingEdges C c.disc z = {c.fst, c.snd} →
          range (D.gapArc c.disc c.fst) ⊆ connectedComponentIn (D.middleTrace C c.disc) z)
    {c : D.Chord} (hc : c ∈ D.stripChords C x) (b : Bool) : (partners c b).Subsingleton := by
  by_contra hb
  suffices key : ∀ d ∈ D.stripChords C x, (∃ b, ¬ (partners d b).Subsingleton) →
      (d.snd : ℕ) ≠ ((d.fst : ℕ) + 1) % D.sides d.disc by
    rcases hfac c (mem_chords_of_mem_stripChords hX hD hC hW hpar hc) b hb with h | h
    · exact key c hc ⟨b, hb⟩ h
    · refine key c.swap (swap_mem_stripChords hc) ⟨b, fun hs => hb (hs.anti ?_)⟩ h
      rintro w ⟨d, hd, hp, hw⟩
      exact ⟨d.swap, swap_mem_chords hd, hp.swap, hw⟩
  intro d hd hbr hnext
  have hdc := mem_chords_of_mem_stripChords hX hD hC hW hpar hd
  obtain ⟨z, hz, hdz⟩ := hd
  have hsub := hstrip d hdc hbr hnext z (connectedComponentIn_subset C x hz)
    (meetingEdges_eq hX hD hC hW hz hdz) (mem_range_self ⟨1 / 2, by norm_num, by norm_num⟩)
  refine disjoint_left.1 hpar ?_ (D.slab_gapArc_mem_parabolic d.disc d.fst
      ⟨1 / 2, by norm_num, by norm_num⟩ 0)
  rw [connectedComponentIn_eq hz]
  exact (isPreconnected_connectedComponentIn.image _
    ((D.isOpenEmbedding_slab d.disc).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
    (s := (fun v => D.slab d.disc (v, (0 : ℝ))) ''
      connectedComponentIn (D.middleTrace C d.disc) z)
    ⟨z, mem_connectedComponentIn hdz.1, rfl⟩
    (by rintro _ ⟨v, hv, rfl⟩; exact connectedComponentIn_subset (D.middleTrace C d.disc) z hv)
    ⟨_, hsub, rfl⟩

end SkeinStructure.Guts.DiscSystem

end
