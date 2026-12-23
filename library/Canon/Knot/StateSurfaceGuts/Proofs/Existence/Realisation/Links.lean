/-
The rectangles and walls that link the members of the regions.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.GapChains
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Rectangles
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.SectionRims

/-!
# Links between members

From every gap at a member of a region a square leads to a gap at another member of the same
region: over a gap not held the middle of its wall, over a held gap the rectangle of the
parabolic part.  Its long sides lie on the rims of the discs that the region has in the two faces
at the gap.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.memberGaps`, `SkeinStructure.Guts.DiscSystem.linkEdge`.
* `SkeinStructure.Guts.DiscSystem.Links`: the squares over all gaps of members.

## Main results

* `SkeinStructure.Guts.DiscSystem.nonempty_links`.
* `SkeinStructure.Guts.DiscSystem.exists_edgeInterval_of_mem_hull`: the sides in a disc of a region.
* `SkeinStructure.Guts.DiscSystem.Links.link_mem_hull`: the long sides are on the rims.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The gaps after the edges of cells, seen from the two sides. -/
def memberGaps : Set ((Fin m × Bool) × Set (Σ i, Fin (D.sides i)) × Σ i, Fin (D.sides i)) :=
  {g | g.2.1 ∈ D.cellsOn g.1.1 ∧ g.2.2 ∈ g.2.1}

variable (D) in
/-- The edge of the cell at an end of the gap. -/
def linkEdge (g : D.memberGaps) (e : Bool) : Σ i, Fin (D.sides i) :=
  bif e then D.cellNext g.1.2.1 g.1.2.2 else g.1.2.2

variable (D) in
/-- The face at an end of the gap. -/
def linkFace (g : D.memberGaps) (e : Bool) : Set X :=
  D.edgeFace (D.linkEdge g e).1 g.1.1.2 (D.linkEdge g e).2

/-- The edge at an end of a gap is an edge of its cell. -/
theorem linkEdge_mem (hD : D.IsPrime) (g : D.memberGaps) (e : Bool) :
    D.linkEdge g e ∈ g.1.2.1 := by
  cases e
  exacts [g.2.2, (cellNext_spec hD g.2.1.1 g.1.2.2).1]

/-- The face at an end of a gap is a face of its region. -/
theorem linkFace_mem (hD : D.IsPrime) (g : D.memberGaps) (e : Bool) :
    D.linkFace g e ∈ D.cellFaces g.1.1.2 g.1.2.1 :=
  ⟨_, linkEdge_mem hD g e, rfl⟩

/-- The faces at the two ends of a gap differ. -/
theorem linkFace_inj (hD : D.IsPrime) (g : D.memberGaps) {e e' : Bool}
    (h : D.linkFace g e = D.linkFace g e') : e = e' := by
  have h' := eq_of_edgeFace_eq hD g.2.1.1 (linkEdge_mem hD g e) (linkEdge_mem hD g e') h
  have hne := (cellNext_spec hD g.2.1.1 g.1.2.2).2.1
  cases e <;> cases e'
  exacts [rfl, absurd h'.symm hne, absurd h' hne, rfl]

/-- A face of a region at a point of it is the face of the point. -/
theorem eq_edgeFace_of_mem {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions) {F : Set X} (hF : F ∈ Φ)
    {j : Fin m} {b : Bool} {f : Fin (D.sides j)} {x : X} (hx : x ∈ F)
    (hx' : x ∈ D.edgeFace j b f) : F = D.edgeFace j b f := by
  obtain ⟨w, V, -, rfl⟩ := hΦ
  obtain ⟨y, -, rfl⟩ := hF
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm

/-- A piece over a gap ends where the arcs at the two edges begin or end. -/
theorem gapPiece_endPoint (hD : D.IsPrime) (g : D.memberGaps) (e : Bool) :
    D.gapPiece g.1.2.1 g.1.2.2 (endPoint e) =
      D.edgeInterval g.1.2.1 (D.linkEdge g e) (endPoint !e) := by
  cases e
  exacts [edgeInterval_one.symm, gapPiece_one hD g.2.1.1 g.2.2]

variable {M : Mating D}

/-- The squares over the gaps at the members, each leading to another member of its region. -/
structure Links (W : WallFamily M) where
  /-- The gap across the square. -/
  opp : D.memberGaps → D.memberGaps
  /-- Whether the square exchanges the ends. -/
  flip : D.memberGaps → Bool
  /-- The square of a gap. -/
  link : D.memberGaps → C(I × I, X)
  opp_opp (g : D.memberGaps) : opp (opp g) = g
  opp_side_ne (g : D.memberGaps) : (opp g).1.1 ≠ g.1.1
  flip_opp (g : D.memberGaps) : flip (opp g) = flip g
  region_opp (g : D.memberGaps) :
    D.cellFaces (opp g).1.1.2 (opp g).1.2.1 = D.cellFaces g.1.1.2 g.1.2.1
  link_zero (g : D.memberGaps) (u : I) :
    link g (0, u) = D.side g.1.1.1 g.1.1.2 (D.gapPiece g.1.2.1 g.1.2.2 u)
  link_opp (g : D.memberGaps) (a u : I) :
    link (opp g) (a, u) = link g (unitInterval.symm a, turn (flip g) u)
  injective_link (g : D.memberGaps) : Function.Injective (link g)
  link_mem_cut (g : D.memberGaps) (p : I × I) : link g p ∈ D.cut
  link_mem_iff (g : D.memberGaps) (p : I × I) : link g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1
  side_mem_link (g : D.memberGaps) (p : I × I) :
    (∃ i b z, link g p = D.side i b z) → p.1 = 0 ∨ p.1 = 1
  link_mem_boundary_iff (g : D.memberGaps) (p : I × I) :
    link g p ∈ TopManifold.boundary 3 X ↔ D.HoldsGap g.1.2.1 g.1.2.2 ∨ p.2 = 0 ∨ p.2 = 1
  link_mem_wall_iff (g : D.memberGaps) (p : I × I) :
    (∃ q a, link g p = W.wall q (a, 0)) ↔ ¬ D.HoldsGap g.1.2.1 g.1.2.2
  link_eq_wall (g : D.memberGaps) (q : D.gaps) (a : I) (u : I) :
    g.1 = q.1 → link g (a, u) = W.wall q ((a, u), 0)
  link_mem_parabolic (g : D.memberGaps) (p : I × I) :
    D.HoldsGap g.1.2.1 g.1.2.2 → link g p ∈ parabolic P
  disjoint_link (g g' : D.memberGaps) : g' ≠ g → g' ≠ opp g →
    Disjoint (range (link g)) (range (link g'))

variable {W : WallFamily M}

/-- The squares exist. -/
theorem nonempty_links (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P) (hD : D.IsPrime)
    (h2 : D.HasTwoSides) (W : WallFamily M) : Nonempty (Links W) := by
  classical
  have := hX.t2Space
  obtain ⟨across, rev, R, hac, hR, hRd, -⟩ := exists_gapInvolution hX hP hD h2
  let key : D.memberGaps → (Σ i, Fin (D.sides i)) × Bool := fun g => (g.1.2.2, g.1.1.2)
  have hkey : ∀ g : D.memberGaps, ((key g).1.1, (key g).2) = g.1.1 := fun g =>
    Prod.ext (g.2.1.2 _ g.2.2) rfl
  -- held gaps
  have hheld : ∀ g : D.memberGaps, D.HoldsGap g.1.2.1 g.1.2.2 → ∃ g' : D.memberGaps,
      key g' = across (key g) ∧ D.HoldsGap g'.1.2.1 g'.1.2.2 ∧
        D.cellFaces g'.1.1.2 g'.1.2.1 = D.cellFaces g.1.1.2 g.1.2.1 := by
    intro g hg
    obtain ⟨-, hne, -, he⟩ := hac (key g)
    obtain ⟨V', hV', hf, hh⟩ := holdsGap_across hX hP hD h2 (g := key g) (g' := across (key g))
      hne he ((g.2.1.2 _ g.2.2).symm ▸ g.2.1 : g.1.2.1 ∈ D.cellsOn (key g).1.1) hg
    exact ⟨⟨(((across (key g)).1.1, (across (key g)).2), V', (across (key g)).1), hV', hh.1⟩,
      rfl, hh, hf⟩
  choose opph hoppk hopph hoppf using hheld
  have hkey_inj : ∀ g g' : D.memberGaps, D.HoldsGap g.1.2.1 g.1.2.2 →
      D.HoldsGap g'.1.2.1 g'.1.2.2 → key g = key g' → g = g' := by
    intro g g' hg hg' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ h1))
    · rw [← hkey g, ← hkey g', h]
    · exact eq_of_holdsGap hD g.2.1.1 g'.2.1.1 hg (h1 ▸ hg')
  -- gaps not held
  let toGap : ∀ g : D.memberGaps, ¬ D.HoldsGap g.1.2.1 g.1.2.2 → D.gaps :=
    fun g hg => ⟨g.1, g.2.1, g.2.2, hg⟩
  let ofGap : D.gaps → D.memberGaps := fun q => ⟨q.1, q.2.1, q.2.2.1⟩
  let opp : D.memberGaps → D.memberGaps := fun g =>
    if hg : D.HoldsGap g.1.2.1 g.1.2.2 then opph g hg else ofGap (M.mate (toGap g hg))
  let flip : D.memberGaps → Bool := fun g =>
    if hg : D.HoldsGap g.1.2.1 g.1.2.2 then rev (key g) else M.rev (toGap g hg)
  let link : D.memberGaps → C(I × I, X) := fun g =>
    if hg : D.HoldsGap g.1.2.1 g.1.2.2 then R (key g)
    else ⟨fun p => W.wall (toGap g hg) (p, 0),
      (W.isEmbedding_wall _).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hh : ∀ {g} (hg : D.HoldsGap g.1.2.1 g.1.2.2),
      opp g = opph g hg ∧ flip g = rev (key g) ∧ link g = R (key g) :=
    fun hg => ⟨dif_pos hg, dif_pos hg, dif_pos hg⟩
  have hu : ∀ {g} (hg : ¬ D.HoldsGap g.1.2.1 g.1.2.2),
      opp g = ofGap (M.mate (toGap g hg)) ∧ flip g = M.rev (toGap g hg) ∧
        ∀ p, link g p = W.wall (toGap g hg) (p, 0) :=
    fun hg => ⟨dif_neg hg, dif_neg hg, fun p => by simp only [link, dif_neg hg]; rfl⟩
  have hmate : ∀ q : D.gaps, ¬ D.HoldsGap (ofGap q).1.2.1 (ofGap q).1.2.2 := fun q => q.2.2.2
  have hcases : ∀ g : D.memberGaps, D.HoldsGap g.1.2.1 g.1.2.2 →
      key (opp g) = across (key g) ∧ D.HoldsGap (opp g).1.2.1 (opp g).1.2.2 := fun g hg => by
    rw [(hh hg).1]
    exact ⟨hoppk g hg, hopph g hg⟩
  refine ⟨⟨opp, flip, link, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun g u => ?_,
    fun g a u => ?_, fun g => ?_, fun g p => ?_, fun g p => ?_, fun g p => ?_, fun g p => ?_,
    fun g p => ?_, fun g q a u he => ?_, fun g p hg => ?_, fun g g' hne hne' => ?_⟩⟩
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · obtain ⟨hk, hh'⟩ := hcases g hg
      obtain ⟨hk', hh''⟩ := hcases _ hh'
      exact hkey_inj _ _ hh'' hg (hk'.trans (hk ▸ (hac (key g)).1))
    · rw [(hu hg).1, (hu (hmate _)).1]
      show ofGap (M.mate (M.mate (toGap g hg))) = g
      rw [M.mate_mate]
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · rw [← hkey g, ← hkey (opp g), (hcases g hg).1]
      exact (hac (key g)).2.1
    · rw [(hu hg).1]
      exact M.mate_side_ne _
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · obtain ⟨hk, hh'⟩ := hcases g hg
      rw [(hh hh').2.1, (hh hg).2.1, hk, (hac (key g)).2.2.1]
    · rw [(hu hg).1, (hu (hmate _)).2.1, (hu hg).2.1]
      exact M.rev_mate _
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · rw [(hh hg).1]
      exact hoppf g hg
    · rw [(hu hg).1]
      exact M.region_mate (toGap g hg)
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · obtain ⟨⟨⟨i, b⟩, V, ⟨j, f⟩⟩, hV, hs⟩ := g
      obtain rfl : j = i := hV.2 _ hs
      rw [(hh hg).2.2, gapPiece_of_holdsGap hg]
      exact (hR _).2.2.2.2.1 u
    · rw [(hu hg).2.2, W.wall_left, W.width_zero, gapSide, ← gapPiece_eq_gapPoint]
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · obtain ⟨hk, hh'⟩ := hcases g hg
      rw [(hh hh').2.2, (hh hg).2.2, (hh hg).2.1, hk, (hR (key g)).2.2.2.2.2 a u]
      cases rev (key g) <;> rfl
    · rw [(hu hg).1, (hu (hmate _)).2.2, (hu hg).2.2, (hu hg).2.1]
      exact W.wall_mate (toGap g hg) a u 0
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · rw [(hh hg).2.2]
      exact (hR _).1.injective
    · intro p p' h
      rw [(hu hg).2.2, (hu hg).2.2] at h
      exact congrArg Prod.fst ((W.isEmbedding_wall _).injective h)
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · rw [(hh hg).2.2]
      exact ((hR _).2.1 (mem_range_self p)).2
    · rw [(hu hg).2.2]
      exact connectedComponentIn_subset _ _ (W.range_wall_subset _ (mem_range_self _))
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · rw [(hh hg).2.2]
      exact (hR _).2.2.1 p
    · rw [(hu hg).2.2]
      exact W.mem_iff _ _
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · rw [(hh hg).2.2]
      exact (hR _).2.2.2.1 p
    · rw [(hu hg).2.2]
      exact W.side_mem _ _
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · rw [(hh hg).2.2]
      exact iff_of_true (closure_minimal sdiff_subset
        (TopManifold.isClosed_boundary_of_forall_exists_chart hX.isManifold.exists_halfSpace_chart)
        ((hR _).2.1 (mem_range_self p)).1) (Or.inl hg)
    · rw [(hu hg).2.2, W.mem_boundary_iff, or_iff_right hg]
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
    · refine iff_of_false ?_ (not_not.2 hg)
      rintro ⟨q, a, h⟩
      rw [(hh hg).2.2] at h
      exact W.notMem_parabolic q _ (h ▸ ((hR _).2.1 (mem_range_self p)).1)
    · exact iff_of_true ⟨toGap g hg, p, (hu hg).2.2 p⟩ hg
  · have hg : ¬ D.HoldsGap g.1.2.1 g.1.2.2 := by rw [he]; exact q.2.2.2
    rw [(hu hg).2.2, show toGap g hg = q from Subtype.ext he]
  · rw [(hh hg).2.2]
    exact ((hR _).2.1 (mem_range_self p)).1
  · by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2 <;> by_cases hg' : D.HoldsGap g'.1.2.1 g'.1.2.2
    · rw [(hh hg).2.2, (hh hg').2.2]
      obtain ⟨hk, hh'⟩ := hcases g hg
      exact hRd _ _ (fun h => hne (hkey_inj _ _ hg' hg h))
        fun h => hne' (hkey_inj _ _ hg' hh' (h.trans hk.symm))
    · rw [(hh hg).2.2, disjoint_left]
      rintro x hx ⟨p, rfl⟩
      rw [(hu hg').2.2] at hx
      exact W.notMem_parabolic _ _ ((hR _).2.1 hx).1
    · rw [(hh hg').2.2, disjoint_right]
      rintro x hx ⟨p, rfl⟩
      rw [(hu hg).2.2] at hx
      exact W.notMem_parabolic _ _ ((hR _).2.1 hx).1
    · rw [disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨p', h⟩
      rw [(hu hg).2.2, (hu hg').2.2] at h
      refine disjoint_left.1 (W.disjoint_wall (toGap g hg) (toGap g' hg') (fun e => hne ?_)
        fun e => hne' ?_) ⟨_, rfl⟩ ⟨_, h⟩
      · exact Subtype.ext (congrArg Subtype.val e :)
      · rw [(hu hg).1]
        exact Subtype.ext (congrArg Subtype.val e :)

/-- A side in `P` in the disc of a region in a face is on the arc of a member at an edge with
that face. -/
theorem exists_edgeInterval_of_mem_hull (hX : IsPared P) (hD : D.IsPrime) (M : Mating D)
    {Φ : Set (Set X)} (hΦ : Φ ∈ D.regions) {F : Set X} (hF : F ∈ Φ) {w : Fin m × Bool}
    {z : closedBall (0 : ℂ) 1} (h : D.side w.1 w.2 z ∈ range (M.hull Φ F)) :
    ∃ V ∈ D.cellsOn w.1, D.cellFaces w.2 V = Φ ∧ ∃ x ∈ V, D.edgeFace x.1 w.2 x.2 = F ∧
      ∃ u, z = D.edgeInterval V x u := by
  obtain ⟨hmF, w', V, z', hV, hf, hz, he⟩ := (M.side_mem_hull_iff hΦ hF _ _ _).1 h
  obtain ⟨hw, rfl⟩ := side_inj he
  obtain rfl : w' = w := hw
  have hP : D.side w'.1 w'.2 z' ∈ P := by
    obtain ⟨w₀, V₀, -, rfl⟩ := hΦ
    obtain ⟨y, -, rfl⟩ := hF
    exact (connectedComponentIn_subset _ _ hmF).1
  obtain ⟨x, hx, u, hu⟩ := exists_edgeInterval_eq hX hD hV hz ((D.slab_mem_iff _ _).1 hP)
  refine ⟨V, hV, hf, x, hx, ?_, u, hu⟩
  refine (eq_edgeFace_of_mem hΦ hF hmF ?_).symm
  rw [hu, ← hV.2 x hx]
  exact side_edgeInterval_mem hD hV.1 hx w'.2 u

/-- The arc of a member at an edge is on the rim of the disc of its region in the face there. -/
theorem side_edgeInterval_mem_hull (hD : D.IsPrime) (M : Mating D) {w : Fin m × Bool}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1) {x : Σ i, Fin (D.sides i)}
    (hx : x ∈ V) (u : I) :
    D.side w.1 w.2 (D.edgeInterval V x u) ∈
      M.hull (D.cellFaces w.2 V) (D.edgeFace x.1 w.2 x.2) '' {z | ‖(z : ℂ)‖ = 1} := by
  have hΦ : D.cellFaces w.2 V ∈ D.regions := ⟨w, V, hV, rfl⟩
  have hF : D.edgeFace x.1 w.2 x.2 ∈ D.cellFaces w.2 V := ⟨x, hx, rfl⟩
  have hmem : D.side w.1 w.2 (D.edgeInterval V x u) ∈ D.edgeFace x.1 w.2 x.2 := by
    rw [← hV.2 x hx]
    exact side_edgeInterval_mem hD hV.1 hx w.2 u
  rw [M.rim_hull hΦ hF]
  refine ⟨(M.side_mem_hull_iff hΦ hF _ _ _).2 ⟨?_, w, V, _, hV, rfl,
    edgeInterval_mem_cellSection hD hV hx u, rfl⟩, Or.inl ⟨_, _, _, rfl⟩⟩
  exact hmem

namespace Links

variable (L : Links W)

/-- The square of a gap ends on the gap across. -/
theorem link_one (g : D.memberGaps) (u : I) :
    L.link g (1, u) = D.side (L.opp g).1.1.1 (L.opp g).1.1.2
      (D.gapPiece (L.opp g).1.2.1 (L.opp g).1.2.2 (turn (L.flip g) u)) := by
  rw [← L.link_zero, L.link_opp, unitInterval.symm_zero, turn_xor, Bool.xor_self]
  rfl

/-- Gaps across are held together. -/
theorem holdsGap_opp_iff (g : D.memberGaps) :
    D.HoldsGap (L.opp g).1.2.1 (L.opp g).1.2.2 ↔ D.HoldsGap g.1.2.1 g.1.2.2 := by
  rw [← not_iff_not, ← L.link_mem_wall_iff _ (0, 0), L.link_opp, L.link_mem_wall_iff]

/-- A square meets the sides in its two ends only. -/
theorem eq_of_link_eq_side {g : D.memberGaps} {a u : I} {w : Fin m × Bool}
    {z : closedBall (0 : ℂ) 1} (h : L.link g (a, u) = D.side w.1 w.2 z) :
    (a = 0 ∧ g.1.1 = w ∧ z = D.gapPiece g.1.2.1 g.1.2.2 u) ∨
      (a = 1 ∧ (L.opp g).1.1 = w ∧
        z = D.gapPiece (L.opp g).1.2.1 (L.opp g).1.2.2 (turn (L.flip g) u)) := by
  rcases L.side_mem_link g _ ⟨_, _, _, h⟩ with ha | ha <;> simp only at ha <;> subst ha
  · rw [L.link_zero] at h
    exact Or.inl ⟨rfl, (side_inj h).1, (side_inj h).2.symm⟩
  · rw [L.link_one] at h
    exact Or.inr ⟨rfl, (side_inj h).1, (side_inj h).2.symm⟩

/-- The faces across a square. -/
theorem linkFace_opp (hD : D.IsPrime) (g : D.memberGaps) (e : Bool) :
    D.linkFace (L.opp g) (xor (L.flip g) e) = D.linkFace g e := by
  have hsub : range (fun a => L.link g (a, endPoint e)) ⊆ P ∩ D.cut :=
    range_subset_iff.2 fun a => ⟨(L.link_mem_iff _ _).2 (by cases e <;> simp [endPoint]),
      L.link_mem_cut _ _⟩
  have hseg : IsPreconnected (range fun a => L.link g (a, endPoint e)) :=
    isPreconnected_range (by fun_prop)
  have hmem : ∀ (g' : D.memberGaps) (e' : Bool),
      D.side g'.1.1.1 g'.1.1.2 (D.gapPiece g'.1.2.1 g'.1.2.2 (endPoint e')) ∈
        D.linkFace g' e' := fun g' e' => by
    rw [gapPiece_endPoint hD, ← g'.2.1.2 _ (linkEdge_mem hD g' e')]
    exact side_edgeInterval_mem hD g'.2.1.1 (linkEdge_mem hD g' e') _ _
  have h1 := hmem g e
  have h2 := hmem (L.opp g) (xor (L.flip g) e)
  rw [← turn_endPoint, ← L.link_one] at h2
  rw [← L.link_zero] at h1
  exact (connectedComponentIn_eq h2).trans ((connectedComponentIn_eq
    (hseg.subset_connectedComponentIn ⟨0, rfl⟩ hsub ⟨1, rfl⟩)).symm.trans
      (connectedComponentIn_eq h1).symm)

/-- A long side of a square lies in the face at its end. -/
theorem link_mem_face (hD : D.IsPrime) (g : D.memberGaps) (e : Bool) (a : I) :
    L.link g (a, endPoint e) ∈ D.linkFace g e := by
  have h : D.side g.1.1.1 g.1.1.2 (D.gapPiece g.1.2.1 g.1.2.2 (endPoint e)) ∈
      D.linkFace g e := by
    rw [gapPiece_endPoint hD, ← g.2.1.2 _ (linkEdge_mem hD g e)]
    exact side_edgeInterval_mem hD g.2.1.1 (linkEdge_mem hD g e) _ _
  rw [← L.link_zero] at h
  rw [linkFace, edgeFace, face, connectedComponentIn_eq h]
  have hsub : range (fun a => L.link g (a, endPoint e)) ⊆ P ∩ D.cut := range_subset_iff.2 fun a =>
    ⟨(L.link_mem_iff _ _).2 (by cases e <;> simp [endPoint]), L.link_mem_cut _ _⟩
  exact (isPreconnected_range (f := fun a => L.link g (a, endPoint e)) (by fun_prop)
    ).subset_connectedComponentIn ⟨0, rfl⟩ hsub ⟨a, rfl⟩

/-- **The long sides of a square lie on the rims of the discs of its region.** -/
theorem link_mem_hull (hD : D.IsPrime) (g : D.memberGaps) (e : Bool) (a : I) :
    L.link g (a, endPoint e) ∈
      M.hull (D.cellFaces g.1.1.2 g.1.2.1) (D.linkFace g e) '' {z | ‖(z : ℂ)‖ = 1} := by
  have hΦ : D.cellFaces g.1.1.2 g.1.2.1 ∈ D.regions := ⟨g.1.1, g.1.2.1, g.2.1, rfl⟩
  have hF := linkFace_mem hD g e
  have hxF := L.link_mem_face hD g e a
  rw [M.rim_hull hΦ hF]
  by_cases hg : D.HoldsGap g.1.2.1 g.1.2.2
  · have hxp : L.link g (a, endPoint e) ∈ D.linkFace g e ∩ parabolic P :=
      ⟨hxF, L.link_mem_parabolic g _ hg⟩
    refine ⟨(M.parabolic_mem_hull_iff hΦ hF _ hxp).2
      ⟨L.link g (0, endPoint e), ?_, ?_⟩, Or.inr (Or.inl hxp.2)⟩
    · have hsub : range (L.link g) ⊆ parabolic P ∩ D.cut := range_subset_iff.2 fun p =>
        ⟨L.link_mem_parabolic g p hg, L.link_mem_cut g p⟩
      exact (isPreconnected_range (L.link g).continuous).subset_connectedComponentIn
        (mem_range_self _) hsub (mem_range_self _)
    · exact ⟨g.1.1, g.1.2.1, _, g.2.1, rfl, gapPiece_mem_cellSection hD g.2.1 g.2.2 _,
        (L.link_zero g _).symm⟩
  · let q : D.gaps := ⟨g.1, g.2.1, g.2.2, hg⟩
    have hq : L.link g (a, endPoint e) = M.seg q e (0, a) := by
      rw [L.link_eq_wall g q a _ rfl, W.wall_end, W.width_zero]
    rw [hq] at hxF ⊢
    exact ⟨(M.seg_mem_hull_iff hΦ hF q e 0 a (by simp) hxF).2 ⟨rfl, le_rfl⟩,
      Or.inr (Or.inr ⟨q, e, a, rfl⟩)⟩

/-- A square meets the disc of a region in a face only in a long side in that face. -/
theorem eq_of_link_mem_hull (hD : D.IsPrime) {g : D.memberGaps} {a u : I} {Φ : Set (Set X)}
    (hΦ : Φ ∈ D.regions) {F : Set X} (hF : F ∈ Φ) (h : L.link g (a, u) ∈ range (M.hull Φ F)) :
    ∃ e, u = endPoint e ∧ F = D.linkFace g e := by
  have hxF := (M.isEmbedding_hull hΦ hF).2 h
  have hP : L.link g (a, u) ∈ P := by
    obtain ⟨w₀, V₀, -, rfl⟩ := hΦ
    obtain ⟨y, -, rfl⟩ := hF
    exact (connectedComponentIn_subset _ _ hxF).1
  obtain ⟨e, rfl⟩ : ∃ e, u = endPoint e := by
    rcases (L.link_mem_iff g _).1 hP with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  exact ⟨e, rfl, eq_edgeFace_of_mem hΦ hF hxF (L.link_mem_face hD g e a)⟩

end Links

end SkeinStructure.Guts.DiscSystem

end
