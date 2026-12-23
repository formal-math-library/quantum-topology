import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Absorb
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.FlipSetup
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarCells

/-!
# The change of sign at a vertex whose positive link is a disc

When at a negative interior vertex off the base the positive part of the link is connected and of
Euler characteristic one, and the negative part is not empty, the change of the sign at the vertex
keeps the sides of the level up to piecewise-affine bijections, the Euler characteristic of the
level and its connectedness.

* `Canon.Ends.IsDiscFlip`: the hypotheses at the vertex.
* `Canon.Ends.IsDiscFlip.sameRegions`: the sides, in both directions.
* `Canon.Ends.IsDiscFlip.eulerChar_eq`, `Canon.Ends.IsDiscFlip.isConnected`: the level.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v u : E} {P : E → ℝ} {pos : Prop}

/-- A negative interior vertex off the base at which the positive part of the link is connected of
Euler characteristic one and the negative part is not empty. -/
structure IsDiscFlip (K₀ K : SimplicialComplex ℝ E) (v : E) (P : E → ℝ) (hK : K.faces.Finite)
    (u : E) : Prop where
  vertex_mem : ({u} : Finset E) ∈ K.faces
  ne_vertex : u ≠ v
  notMem_baseSet : u ∉ baseSet K₀ v
  neg : P u < 0
  exists_pos : ∃ a, IsOpposite (starTets hK u) (posVertices K P hK) u a
  exists_neg : ∃ b, IsOpposite (starTets hK u) (posVertices K (changedSign P u) hK) u b
  connected : ∀ a b, IsOpposite (starTets hK u) (posVertices K P hK) u a →
    IsOpposite (starTets hK u) (posVertices K P hK) u b →
      Relation.ReflTransGen (OppositeAdj (starTets hK u) (posVertices K P hK) u) a b
  euler_eq : oppositeEuler (starTets hK u) (posVertices K P hK) u = 1

/-- The changed values still form a signed subdivision. -/
theorem IsSignedSubdivision.changedSign (h : IsSignedSubdivision K₀ K v P pos) (huv : u ≠ v)
    (hub : u ∉ baseSet K₀ v) : IsSignedSubdivision K₀ K v (changedSign P u) pos where
  finite := h.finite
  subdivision := h.subdivision
  ne_zero s hs w hw := by
    rcases eq_or_ne w u with rfl | hwu
    · simpa [Ends.changedSign] using h.ne_zero s hs w hw
    · simpa [Ends.changedSign, hwu] using h.ne_zero s hs w hw
  vertex_neg := by simpa [Ends.changedSign, huv.symm] using h.vertex_neg
  base_sign s hs w hw hwb := by
    have hwu : w ≠ u := fun he ↦ hub (he ▸ hwb)
    simpa [Ends.changedSign, hwu] using h.base_sign s hs w hw hwb

variable [FiniteDimensional ℝ E]

/-- An interior vertex has an interior star, of all faces at it. -/
theorem IsSignedSubdivision.isInteriorStar (h : IsSignedSubdivision K₀ K v P pos)
    (hK₀ : IsConeOnSurface K₀ v) (huK : ({u} : Finset E) ∈ K.faces) (huv : u ≠ v)
    (hub : u ∉ baseSet K₀ v) :
    IsInteriorStar (starTets h.finite u) u ∧
      ∀ s ∈ K.faces, u ∈ s → ∃ q ∈ starTets h.finite u, s ⊆ q := by
  have huK' : u ∈ K.space := K.convexHull_subset_space huK (by simp)
  obtain ⟨U, f, hf, huU⟩ := hK₀.exists_chart u (h.subdivision.space_eq ▸ huK') huv
  rw [← h.subdivision.space_eq] at hf
  refine ⟨isInteriorStar_starTets h.finite huK hf huU ?_,
    fun s hs hus ↦ exists_starTets_superset h.finite hf huU hs hus⟩
  rw [h.subdivision.space_eq]
  exact fun hb ↦ hub (hK₀.mem_baseSet_of_mem_plBoundary hb huv)

variable {hK : K.faces.Finite}

/-- The wedge between the levels is a ball bounded by two discs of level. -/
theorem IsDiscFlip.cells (hd : IsDiscFlip K₀ K v P hK u) (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos) :
    IsPLCell 1 (starLevel K P u) (starRim K P u) ∧
      IsPLCell 1 (starLevel K (changedSign P u) u) (starRim K P u) ∧
      IsPLCell 2 (wedge K P u) (starLevel K P u ∪ starLevel K (changedSign P u) u) := by
  obtain ⟨hR, hpure⟩ := h.isInteriorStar hK₀ hd.vertex_mem hd.ne_vertex hd.notMem_baseSet
  have hflip := isFlip_posVertices (hK := hK) hd.vertex_mem hd.neg.ne
  have hdisc := hR.isDisc_frontier hflip hd.exists_pos hd.exists_neg hd.connected hd.euler_eq
  refine isPLCell_wedge hK h.ne_zero hd.neg hd.vertex_mem hpure hR hdisc
    (hR.isDisc_frontier hflip.symm hd.exists_neg hd.exists_pos
      (fun a b ha hb ↦ hR.oppositeAdj_flip_of_isDisc hflip hdisc ha hb) ?_)
  have := hR.oppositeEuler_add hflip
  rw [hd.euler_eq] at this
  linarith

/-- The Euler characteristic of the level is kept. -/
theorem IsDiscFlip.eulerChar_eq (hd : IsDiscFlip K₀ K v P hK u) (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos) :
    eulerChar (levelSurface K (changedSign P u) hK) = eulerChar (levelSurface K P hK) := by
  obtain ⟨hR, -⟩ := h.isInteriorStar hK₀ hd.vertex_mem hd.ne_vertex hd.notMem_baseSet
  have hflip := isFlip_posVertices (hK := hK) hd.vertex_mem hd.neg.ne
  have h1 := hR.eulerChar_frontier_flip (Q := topFaces hK 3) hflip
    (fun q hq ↦ ((mem_topFaces hK).1 hq).2) rfl
  have h2 := hR.oppositeEuler_add hflip
  rw [hd.euler_eq] at h1 h2
  linarith

/-- A connected level stays connected. -/
theorem IsDiscFlip.isConnected (hd : IsDiscFlip K₀ K v P hK u) (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos)
    (hconn : TriangleSurface.IsConnected (levelSurface K P hK)) :
    TriangleSurface.IsConnected (levelSurface K (changedSign P u) hK) := by
  obtain ⟨hR, -⟩ := h.isInteriorStar hK₀ hd.vertex_mem hd.ne_vertex hd.notMem_baseSet
  have hflip := isFlip_posVertices (hK := hK) hd.vertex_mem hd.neg.ne
  have hdisc := hR.isDisc_frontier hflip hd.exists_pos hd.exists_neg hd.connected hd.euler_eq
  exact hR.isConnected_frontier_flip hflip (fun q hq ↦ ((mem_topFaces hK).1 hq).2) rfl hconn
    hd.exists_pos hd.exists_neg fun a b ha hb ↦ hR.oppositeAdj_flip_of_isDisc hflip hdisc ha hb

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E] [FiniteDimensional ℝ E] in
/-- A piece of a set is replaced by a map which carries it onto another and fixes the rest. -/
theorem image_sdiff_union {g : E → E} {L L' D D' : Set E} (hDL : D ⊆ L) (hD'L' : D' ⊆ L')
    (heq : L' \ D' = L \ D) (hg : g '' D = D') (hfix : ∀ x ∈ L' \ D', g x = x) : g '' L = L' := by
  rw [← sdiff_union_of_subset hDL, image_union, hg, ← heq, EqOn.image_eq (f₂ := id) hfix, image_id,
    sdiff_union_of_subset hD'L']

/-- The two sides are carried onto those of the changed values, and back. -/
theorem IsDiscFlip.sameRegions (hd : IsDiscFlip K₀ K v P hK u) (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos) :
    SameRegions K₀ K v P K (changedSign P u) ∧ SameRegions K₀ K v (changedSign P u) K P := by
  obtain ⟨hD, hD', hW⟩ := hd.cells hK₀ h
  have h' := h.changedSign hd.ne_vertex hd.notMem_baseSet
  obtain ⟨hvP, hbP⟩ := h.notMem_levelSet hK₀.vertex_mem
  obtain ⟨hvP', hbP'⟩ := h'.notMem_levelSet hK₀.vertex_mem
  obtain ⟨⟨Kp, hKp, hKps, hKpb⟩, -⟩ := h.exists_complex hK₀
  obtain ⟨-, Km, hKm, hKms, hKmb⟩ := h'.exists_complex hK₀
  -- the neighbourhood missing the vertex and the base
  set N := (baseSet K₀ v ∪ {v})ᶜ with hN
  have hNo : IsOpen N :=
    ((IsConeOnSurface.isClosed_baseSet hK₀.finite).union isClosed_singleton).isOpen_compl
  have hlev : ∀ {Q : E → ℝ}, v ∉ levelSet K Q → (∀ y ∈ baseSet K₀ v, y ∉ levelSet K Q) →
      starLevel K Q u ⊆ N := fun h₁ h₂ y hy ↦ fun hm ↦ hm.elim (fun hb ↦ h₂ y hb hy.1)
    fun hv ↦ h₁ (mem_singleton_iff.1 hv ▸ hy.1)
  have hrim : starLevel K P u ∩ starLevel K (changedSign P u) u = starRim K P u :=
    starLevel_inter hd.neg
  -- the nonpositive sides
  obtain ⟨g, G, hg, hG, hgG, hgD, -, hgfix, hgN⟩ := exists_absorb hKm
    (A := starLevel K (changedSign P u) u) (A' := starLevel K P u)
    (union_comm (starLevel K P u) _ ▸ hW) hD' hD (by rw [inter_comm, hrim])
    (by rw [hKms, nonposSet_inter_wedge hd.neg]) (inter_subset_left.trans hKmb) hNo
    (hlev hvP' hbP')
  rw [hKms, ← nonposSet_eq_union hd.neg] at hg hG hgG
  have hvm : v ∈ nonposSet K (changedSign P u) :=
    ⟨K.convexHull_subset_space (singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem) (by simp), by
      rw [vertexMap_vertex (singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem) (Finset.mem_singleton_self v)]
      exact h'.vertex_neg.le⟩
  have hgv : g v = v := hgN v ⟨hKms ▸ hvm, fun hv ↦ hv (.inr rfl)⟩
  have hGv : G v = v := by
    have := hgG.1 (show v ∈ nonposSet K P by rw [nonposSet_eq_union hd.neg]; exact .inl hvm)
    rwa [hgv] at this
  have hglev : g '' levelSet K P = levelSet K (changedSign P u) :=
    image_sdiff_union inter_subset_left inter_subset_left (levelSet_diff (P := P)) hgD
      fun x hx ↦ hgfix x ⟨hKmb hx.1, hx.2⟩
  have hGlev : G '' levelSet K (changedSign P u) = levelSet K P := by
    rw [← hglev, hgG.1.image_image' fun y hy ↦ ⟨hy.1, hy.2.le⟩]
  -- the nonnegative sides
  obtain ⟨k, L, hk, hL, hkL, hkD, -, hkfix, hkN⟩ := exists_absorb hKp
    (A := starLevel K P u) (A' := starLevel K (changedSign P u) u) hW hD hD' hrim
    (by rw [hKps, nonnegSet_inter_wedge hd.neg]) (inter_subset_left.trans hKpb) hNo
    (hlev hvP hbP)
  rw [hKps, ← nonnegSet_eq_union hd.neg] at hk hL hkL
  have hklev : k '' levelSet K (changedSign P u) = levelSet K P :=
    image_sdiff_union inter_subset_left inter_subset_left (levelSet_diff (P := P)).symm hkD
      fun x hx ↦ hkfix x ⟨hKpb hx.1, hx.2⟩
  have hLlev : L '' levelSet K P = levelSet K (changedSign P u) := by
    rw [← hklev, hkL.1.image_image' fun y hy ↦ ⟨hy.1, hy.2.ge⟩]
  have hkb : ∀ y ∈ baseSet K₀ v, y ∈ nonnegSet K P → k y = y := fun y hy hyn ↦
    hkN y ⟨hKps ▸ hyn, fun hn ↦ hn (.inl hy)⟩
  -- the base is on one side for both
  have hbase : ∀ y ∈ baseSet K₀ v, y ∈ nonnegSet K (changedSign P u) → y ∈ nonnegSet K P :=
    fun y hy hyn ↦ by
      rcases (nonnegSet_eq_union hd.neg).le hyn with h₁ | ⟨hst, h₁, h₂⟩
      · exact h₁
      exfalso
      obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K hyn.1
      have hsub := (isCellUnion_baseSet.of_isSubdivision h.subdivision).convexHull_subset s hs
        ⟨y, hys, hy⟩
      have hus : u ∉ s := fun hus ↦ hd.notMem_baseSet (hsub (subset_convexHull ℝ _ hus))
      have hb : bary K u y = 0 := (bary_spec hs (openFace_subset_convexHull s hys)).2.1 u hus
      rw [vertexMap_changedSign P hyn.1, hb, mul_zero, sub_zero] at h₂
      exact hbP y hy ⟨hyn.1, le_antisymm h₁ h₂⟩
  classical
  refine ⟨⟨⟨G, hG, hGlev, hGv⟩, (nonnegSet K (changedSign P u)).piecewise k id, hk.congr
    fun x hx ↦ piecewise_eq_of_mem _ _ _ hx, ?_, fun y hy ↦ ?_⟩,
    ⟨g, hg, hglev, hgv⟩, (nonnegSet K P).piecewise L id, hL.congr
    fun x hx ↦ piecewise_eq_of_mem _ _ _ hx, ?_, fun y hy ↦ ?_⟩
  · rw [EqOn.image_eq (f₂ := k) fun x hx ↦ piecewise_eq_of_mem _ _ _
      (show x ∈ nonnegSet K (changedSign P u) from ⟨hx.1, hx.2.ge⟩), hklev]
  · by_cases hyn : y ∈ nonnegSet K (changedSign P u)
    · rw [piecewise_eq_of_mem _ _ _ hyn, hkb y hy (hbase y hy hyn)]
    · rw [piecewise_eq_of_notMem _ _ _ hyn, id]
  · rw [EqOn.image_eq (f₂ := L) fun x hx ↦ piecewise_eq_of_mem _ _ _
      (show x ∈ nonnegSet K P from ⟨hx.1, hx.2.ge⟩), hLlev]
  · by_cases hyn : y ∈ nonnegSet K P
    · rw [piecewise_eq_of_mem _ _ _ hyn]
      have := hkL.1 (show y ∈ nonnegSet K (changedSign P u) by
        rw [nonnegSet_eq_union hd.neg]; exact .inl hyn)
      rwa [hkb y hy hyn] at this
    · rw [piecewise_eq_of_notMem _ _ _ hyn, id]

end Canon.Ends
