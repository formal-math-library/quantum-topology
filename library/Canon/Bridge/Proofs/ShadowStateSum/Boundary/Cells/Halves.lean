/-
The halves of the fibres at a vertex of a polyhedron in the plane of a flat chart.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.CutGraph
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.LinkBalls
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Level

/-!
# The halves of the fibres

Let the star of an interior vertex `v` of a four-manifold `K` be halved by full subcomplexes that
are manifolds with boundary, the vertices in `X` lying in the common part.  For a face `s` at `v`
in `X` a point of the fibre is the join of `s`, equally weighted, with a point of the link of `s`,
the part in a half going onto the part of the link in that half where four times each weight in
`X` and their sum add up to at most one.  By `exists_cutGraph` this is a ball, whose sphere is
made of the points in the other half and of those in another piece.

## Main results

* `Canon.ShadowRow.exists_halfFibre_ball`: the half of a fibre is a ball.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines HandleCalculus Topology

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K L : SimplicialComplex ℝ E} {X Q : Set E} {A : Bool → Set E} {v x y : E} {s σ : Finset E}
  {b : Bool}

/-- The star of an interior vertex is halved by full subcomplexes, the vertices in `X` there
lying in their common part. -/
structure IsHalvedAt (K : SimplicialComplex ℝ E) (X : Set E) (A : Bool → Set E) (v : E) :
    Prop where
  /-- The complex is a four-manifold. -/
  manifold : K.IsCombinatorialManifoldWithBoundary 4
  /-- The vertex is inside. -/
  notMem_boundary : v ∉ (K.boundary 4).space
  /-- The halves are four-manifolds. -/
  half : ∀ b, (restrict K (A b)).IsCombinatorialManifoldWithBoundary 4
  /-- Their common part is a three-manifold. -/
  middle : (restrict K (A true ∩ A false)).IsCombinatorialManifoldWithBoundary 3
  /-- The faces at the vertex lie in a half. -/
  cover : ∀ t ∈ K.faces, v ∈ t → ↑t ⊆ A true ∨ ↑t ⊆ A false
  /-- The halves are full. -/
  full : ∀ b, fullSet K (A b) = A b
  /-- The vertices in `X` next to the vertex lie in the common part. -/
  mem_middle : ∀ t ∈ K.faces, v ∈ t → ∀ u ∈ t, u ∈ X → u ∈ A true ∩ A false
  /-- The faces in `X` are at most triangles. -/
  card_le : ∀ r ∈ (restrict K X).faces, r.card ≤ 3

/-- The coordinates are those in any larger complex. -/
theorem bary_eq_of_faces_subset (h : L.faces ⊆ K.faces) (hy : y ∈ L.space) (u : E) :
    bary L u y = bary K u y := by
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
  obtain ⟨hnn, hout, h1, hrep⟩ := bary_spec ht hyt
  conv_rhs => rw [← hrep, bary_eq (h ht) (fun z _ ↦ hnn z) h1]
  split_ifs with hu
  exacts [rfl, hout u hu]

/-- The link of a face of a link is a link. -/
theorem link_link_face (K : SimplicialComplex ℝ E) {t : Finset E} (ht : t ∈ (K.link s).faces) :
    (K.link s).link t = K.link (s ∪ t) := by
  obtain ⟨-, hst, -⟩ := ht
  refine SimplicialComplex.ext (Set.ext fun u ↦ ⟨?_, fun ⟨hu, hd, hf⟩ ↦ ?_⟩)
  · rintro ⟨⟨hu, hd, -⟩, hd', -, -, hf⟩
    exact ⟨hu, Finset.disjoint_union_left.2 ⟨hd, hd'⟩, Finset.union_assoc s t u ▸ hf⟩
  · obtain ⟨hd1, hd2⟩ := Finset.disjoint_union_left.1 hd
    rw [Finset.union_assoc] at hf
    have hne := K.nonempty_of_mem_faces hu
    exact ⟨⟨hu, hd1, K.down_closed hf (Finset.union_subset_union_right Finset.subset_union_right)
      (hne.mono Finset.subset_union_right)⟩, hd2,
      K.down_closed hf Finset.subset_union_right (hne.mono Finset.subset_union_right),
      Finset.disjoint_union_right.2 ⟨hst, hd1⟩, hf⟩

omit [DecidableEq E] in
/-- A point lies in a full subcomplex when the vertices outside have no weight. -/
theorem mem_iff_bary_eq_zero (hQ : fullSet K Q = Q) (hy : y ∈ K.space) :
    y ∈ Q ↔ ∀ w, w ∉ Q → bary K w y = 0 := by
  obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace K hy
  refine ⟨fun h w hw ↦ (bary_spec ht (openFace_subset_convexHull t hyt)).2.1 w
    fun hwt ↦ hw (coe_subset_of_mem_openFace hQ ht hyt h hwt), fun h ↦ ?_⟩
  rw [← hQ]
  exact mem_biUnion (x := t) ⟨ht, fun w hw ↦ by_contra fun hwQ ↦
    ((bary_pos_iff ht hyt w).2 hw).ne' (h w hwQ)⟩ (openFace_subset_convexHull t hyt)

/-- The total weight in `X` is the sum over any set of vertices outside which it vanishes. -/
theorem weightIn_eq_sum_of {V : Finset E} (hx : x ∈ K.space) (hV : ↑V ⊆ X)
    (h0 : ∀ u ∈ X, u ∉ V → bary K u x = 0) : weightIn K X x = ∑ u ∈ V, bary K u x := by
  classical
  obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 hx
  obtain ⟨-, hout, -, -⟩ := bary_spec hr hxr
  rw [weightIn_eq_sum hr hxr, ← Finset.sum_subset
    (Finset.inter_subset_left : r.filter (· ∈ X) ∩ V ⊆ _) fun u hu hu' ↦ h0 u
      (Finset.mem_filter.1 hu).2 fun h ↦ hu' (Finset.mem_inter.2 ⟨hu, h⟩)]
  exact Finset.sum_subset Finset.inter_subset_right fun u hu hu' ↦ hout u fun h ↦
    hu' (Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨h, hV hu⟩, hu⟩)

variable [FiniteDimensional ℝ E] (h : IsHalvedAt K X A v)
include h

/-- The link in a half of a face in `X` at the vertex is a ball, its sphere being the plane. -/
theorem IsHalvedAt.exists_link_ball (hσ : σ ∈ (restrict K X).faces) (hvσ : v ∈ σ)
    {T : SimplicialComplex ℝ E}
    (hsub : ((restrict K (A b)).link σ).faces ⊆ T.faces) :
    ∃ φ : (Fin (4 - σ.card) → ℝ) → E, ContinuousOn φ (closedBall 0 1) ∧
      BijOn φ (closedBall 0 1) ((restrict K (A b)).link σ).space ∧
      ∀ x ∈ closedBall (0 : Fin (4 - σ.card) → ℝ) 1,
        φ x ∈ vertexPlane T (A true ∩ A false) ↔ ‖x‖ = 1 := by
  set C := restrict K (A b)
  set H := A true ∩ A false
  have hσH : ↑σ ⊆ H := fun u hu ↦ h.mem_middle σ hσ.1 hvσ u hu (hσ.2 hu)
  have hc := h.card_le σ hσ
  obtain ⟨n, hn⟩ : ∃ n, 4 - σ.card = n + 1 := ⟨3 - σ.card, by omega⟩
  rw [hn]
  obtain ⟨j, hj, hjR⟩ := isPLCell_link_half (b := b) h.manifold h.notMem_boundary h.half h.middle
    h.cover ⟨hσ.1, hσH⟩ hvσ (n := n) (by omega)
  have hcb := hj.bijOn
  have hcc := hj.isPiecewiseAffineOn.1
  rw [plBall_eq_closedBall] at hcb hcc
  have hR : ∀ z ∈ (C.link σ).space, z ∈ vertexPlane T H ↔
      z ∈ ((restrict K H).link σ).space := fun z hz ↦ by
    have hzT : z ∈ T.space := by
      obtain ⟨t, ht, hzt⟩ := mem_space_iff.1 hz
      exact T.convexHull_subset_space (hsub ht) hzt
    constructor
    · rintro ⟨-, h0⟩
      obtain ⟨t, ht, hzt⟩ := exists_face_mem_openFace (C.link σ) hz
      have htH : ↑t ⊆ H := fun w hw ↦ by_contra fun hwH ↦ by
        have := (bary_pos_iff ht hzt w).2 hw
        rw [bary_eq_of_faces_subset hsub hz, h0 w hwH] at this
        exact lt_irrefl _ this
      obtain ⟨htC, hd, hu⟩ := ht
      exact ((restrict K H).link σ).convexHull_subset_space
        ⟨⟨htC.1, htH⟩, hd, hu.1, by rw [Finset.coe_union]; exact union_subset hσH htH⟩
        (openFace_subset_convexHull t hzt)
    · intro hz'
      obtain ⟨t, ⟨htH, hd, hu⟩, hzt⟩ := mem_space_iff.1 hz'
      have hside : H ⊆ A b := by cases b; exacts [inter_subset_right, inter_subset_left]
      have ht : t ∈ (C.link σ).faces :=
        ⟨⟨htH.1, htH.2.trans hside⟩, hd, hu.1, hu.2.trans hside⟩
      exact ⟨hzT, fun w hw ↦ (bary_spec (hsub ht) hzt).2.1 w fun hwt ↦ hw (htH.2 hwt)⟩
  refine ⟨j, hcc, hcb, fun x hx ↦ ?_⟩
  rw [hR _ (hcb.mapsTo hx), ← hjR, plSphere_eq_sphere,
    hcb.injOn.mem_image_iff (sphere_subset_closedBall) hx, mem_sphere_zero_iff_norm]

/-- **The half of a fibre at the vertex is a ball**, bounded by its points in the other half and in
the other pieces. -/
theorem exists_halfFibre_ball (hs : s ∈ (restrict K X).faces) (hvs : v ∈ s) {n : ℕ}
    (hn : s.card + n = 4) :
    ∃ φ : (Fin n → ℝ) → E, ContinuousOn φ (closedBall 0 1) ∧
      BijOn φ (closedBall 0 1) (levelFibre K X s ∩ A b) ∧
      φ '' sphere 0 1 = levelFibre K X s ∩ A b ∩
        (A (!b) ∪ {x | ∃ t ∈ (restrict K X).faces, t ≠ s ∧ x ∈ levelPiece K X t}) := by
  classical
  obtain rfl : n = 4 - s.card := by omega
  set C := restrict K (A b)
  set H := A true ∩ A false
  set T := C.link s
  have hside : H ⊆ A b := by cases b; exacts [inter_subset_right, inter_subset_left]
  have hsH : ↑s ⊆ H := fun u hu ↦ h.mem_middle s hs.1 hvs u hu (hs.2 hu)
  have hTf : T.faces.Finite := finite_link (h.half b).1 s
  have hTK : T.faces ⊆ K.faces := fun t ⟨ht, _⟩ ↦ ht.1
  have hbT : ∀ {y}, y ∈ T.space → ∀ u, bary T u y = bary K u y := fun hy u ↦
    bary_eq_of_faces_subset hTK hy u
  have hbC : ∀ {y}, y ∈ C.space → ∀ u, bary C u y = bary K u y := fun hy u ↦
    bary_eq_of_faces_subset (fun t (ht : t ∈ C.faces) ↦ ht.1) hy u
  have hTC : T.space ⊆ C.space := fun y hy ↦ by
    obtain ⟨t, ⟨ht, -⟩, hyt⟩ := mem_space_iff.1 hy
    exact C.convexHull_subset_space ht hyt
  have hCK : C.space ⊆ K.space := fun y hy ↦ by
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    exact K.convexHull_subset_space ht.1 hyt
  -- the vertices of the link in `X`
  set Γ := (hTf.toFinset.biUnion id).filter (· ∈ X)
  have hΓmem : ∀ {u}, u ∈ Γ → (∃ t ∈ T.faces, u ∈ t) ∧ u ∈ X := fun hu ↦ by
    obtain ⟨hu, huX⟩ := Finset.mem_filter.1 hu
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.1 hu
    exact ⟨⟨t, hTf.mem_toFinset.1 ht, hut⟩, huX⟩
  have hΓX : ↑Γ ⊆ X := fun u hu ↦ (hΓmem hu).2
  have hΓs : Disjoint s Γ := Finset.disjoint_right.2 fun u hu ↦ by
    obtain ⟨⟨t, ⟨-, hd, -⟩, hut⟩, -⟩ := hΓmem hu
    exact Finset.disjoint_right.1 hd hut
  have hΓP : ↑Γ ⊆ H := fun u hu ↦ by
    obtain ⟨⟨t, ⟨-, -, hu'⟩, hut⟩, huX⟩ := hΓmem hu
    exact h.mem_middle _ hu'.1 (Finset.mem_union_left t hvs) u (Finset.mem_union_right s hut) huX
  have hvanish : ∀ {y}, y ∈ T.space → ∀ u ∈ X, u ∉ Γ → bary K u y = 0 := fun {y} hy u huX hu ↦ by
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    rw [← hbT hy]
    exact (bary_spec ht hyt).2.1 u fun hut ↦ hu (Finset.mem_filter.2
      ⟨Finset.mem_biUnion.2 ⟨t, hTf.mem_toFinset.2 ht, hut⟩, huX⟩)
  have hsΓ : ∀ t ∈ T.faces, s ∪ t ∩ Γ ∈ (restrict K X).faces := fun t ⟨_, _, hu⟩ ↦
    ⟨K.down_closed hu.1 (Finset.union_subset_union_right Finset.inter_subset_left)
      ((K.nonempty_of_mem_faces hs.1).mono Finset.subset_union_left), by
      rw [Finset.coe_union]
      exact union_subset hs.2 fun u hu ↦ hΓX (Finset.mem_inter.1 hu).2⟩
  have hΓ3 : ∀ t ∈ T.faces, s.card + (t ∩ Γ).card ≤ 3 := fun t ht ↦ by
    rw [← Finset.card_union_of_disjoint (hΓs.mono_right Finset.inter_subset_right)]
    exact h.card_le _ (hsΓ t ht)
  have hk : 1 ≤ s.card := (K.nonempty_of_mem_faces hs.1).card_pos
  have hk3 : s.card ≤ 3 := h.card_le s hs
  have hΓ2 : ∀ t ∈ T.faces, (t ∩ Γ).card ≤ 2 := fun t ht ↦ by have := hΓ3 t ht; omega
  have hlink : HasBallLinks T H Γ := fun γ hγ hγΓ ↦ by
    have hσ : s ∪ γ ∈ (restrict K X).faces := by
      have := hsΓ γ hγ
      rwa [Finset.inter_eq_left.2 hγΓ] at this
    obtain ⟨φ, hφ⟩ := h.exists_link_ball (b := b) hσ (Finset.mem_union_left γ hvs)
      (fun t ht ↦ by rw [← link_link_face C hγ] at ht; exact ht.1)
    exact ⟨_, φ, by rwa [link_link_face C hγ]⟩
  -- the cut and the ball
  obtain ⟨G, hGc, hGb, hGp⟩ := exists_cutGraph hTf hΓP hΓ2 hlink
  obtain ⟨φ₀, hφc, hφb, hφp⟩ := h.exists_link_ball (b := b) hs hvs subset_rfl
  set AT := {y | y ∈ T.space ∧ ∀ u ∈ Γ, 4 * bary T u y + ∑ w ∈ Γ, bary T w y ≤ 1}
  have hTcpt : IsCompact T.space :=
    hTf.isCompact_biUnion fun t _ ↦ t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hATcpt : IsCompact AT := by
    have : AT = T.space ∩ ⋂ u ∈ Γ,
        {y | y ∈ T.space ∧ 4 * bary T u y + ∑ w ∈ Γ, bary T w y ∈ Iic 1} := by
      ext y
      simp only [AT, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1, fun u hu ↦ ⟨h.1, h.2 u hu⟩⟩, fun h ↦ ⟨h.1, fun u hu ↦ (h.2 u hu).2⟩⟩
    rw [this]
    exact hTcpt.inter_right (isClosed_biInter fun u _ ↦ isClosed_setOf_mem hTf
      ((continuousOn_const.mul (continuousOn_bary hTf u)).add (continuousOn_sum_bary hTf Γ))
      isClosed_Iic)
  set g := Function.invFunOn G AT
  have hgc : ContinuousOn g T.space := hGb.image_eq ▸ continuousOn_image_of_comp hATcpt hGc
    (continuousOn_id.congr fun y hy ↦ hGb.invOn_invFunOn.1 hy)
  have hgb : BijOn g T.space AT :=
    hGb.invOn_invFunOn.symm.bijOn hGb.surjOn.mapsTo_invFunOn hGb.mapsTo
  -- the radial map
  let W : E → ℝ := fun y ↦ ∑ u ∈ Γ, bary K u y
  let c : E → ℝ := fun y ↦ 1 / (2 * (1 - W y))
  let R : E → E := fun y ↦ ∑ u ∈ s, ((1 - c y) / s.card) • u + c y • y
  have hkR : (1 : ℝ) ≤ s.card := by exact_mod_cast hk
  have hk3R : (s.card : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hspec : ∀ y ∈ AT, (0 < 1 - W y ∧ W y * (7 - s.card) ≤ 3 - s.card) ∧ 0 ≤ W y ∧
      ∀ u ∈ Γ, 4 * bary K u y ≤ 1 - W y := by
    rintro y ⟨hy, hle⟩
    simp only [hbT hy] at hle
    have hnn := fun u ↦ hbT hy u ▸ bary_nonneg hy u
    have hW0 : 0 ≤ W y := Finset.sum_nonneg fun u _ ↦ hnn u
    have hle' : ∀ u ∈ Γ, 4 * bary K u y ≤ 1 - W y := fun u hu ↦ by
      have := hle u hu; simp only [W]; linarith
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    have hW : W y = ∑ u ∈ t ∩ Γ, bary K u y :=
      (Finset.sum_subset Finset.inter_subset_right fun u hu hu' ↦ hbT hy u ▸
        (bary_spec ht hyt).2.1 u fun h ↦ hu' (Finset.mem_inter.2 ⟨h, hu⟩)).symm
    have h1 : W y ≤ 1 := by
      simp only [W, ← hbT hy]; exact sum_bary_le_one hy Γ
    have h4 : 4 * W y ≤ (t ∩ Γ).card * (1 - W y) := by
      have := Finset.sum_le_card_nsmul (t ∩ Γ) (fun u ↦ 4 * bary K u y) (1 - W y)
        fun u hu ↦ hle' u (Finset.mem_inter.1 hu).2
      rwa [← Finset.mul_sum, ← hW, nsmul_eq_mul] at this
    have hm : ((t ∩ Γ).card : ℝ) ≤ 3 - s.card := by
      have : ((s.card + (t ∩ Γ).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hΓ3 t ht
      push_cast at this; linarith
    have := mul_le_mul_of_nonneg_right hm (sub_nonneg.2 h1)
    exact ⟨⟨by nlinarith, by nlinarith⟩, hW0, hle'⟩
  have hc0 : ∀ y ∈ AT, 0 < c y ∧ c y * (1 - W y) = 1 / 2 ∧ 1 / 8 < (1 - c y) / s.card ∧
      c y ≤ 1 := fun y hy ↦ by
    obtain ⟨⟨hW1, hW7⟩, hW0, -⟩ := hspec y hy
    have hc : 0 < c y := by positivity
    have hc' : c y * (1 - W y) = 1 / 2 := by simp only [c]; field_simp
    have hW3 : W y ≤ 1 / 3 := by nlinarith
    refine ⟨hc, hc', ?_, by nlinarith⟩
    rw [lt_div_iff₀ (by linarith)]
    refine lt_of_mul_lt_mul_right ?_ hW1.le
    nlinarith
  have hRb : ∀ y ∈ AT, R y ∈ C.space ∧
      ∀ w, bary K w (R y) = if w ∈ s then (1 - c y) / s.card else c y * bary K w y := by
    intro y hy
    obtain ⟨hc, -, hα, hc1⟩ := hc0 y hy
    have hsum : ∑ _u ∈ s, (1 - c y) / (s.card : ℝ) = 1 - c y := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    have hj := bary_join (T := C) hy.1 (ω := fun _ ↦ (1 - c y) / (s.card : ℝ))
      (fun u _ ↦ by linarith) (by rw [hsum]; linarith)
    simp only [hsum, sub_sub_cancel] at hj
    refine ⟨hj.1, fun w ↦ ?_⟩
    rw [← hbC hj.1, hj.2 w, hbC (hTC hy.1)]
  have hRmem : ∀ y ∈ AT, R y ∈ levelFibre K X s ∩ A b := by
    intro y hy
    obtain ⟨hRC, hb⟩ := hRb y hy
    obtain ⟨hc, hc', hα, -⟩ := hc0 y hy
    obtain ⟨-, -, hle⟩ := hspec y hy
    refine ⟨⟨⟨⟨hCK hRC, ?_⟩, fun u hu ↦ ?_, fun u huX hu ↦ ?_⟩,
      fun u hu w hw ↦ by rw [hb, hb, if_pos hu, if_pos hw]⟩, ?_⟩
    · rw [weightIn_eq_sum_of (V := s ∪ Γ) (hCK hRC)
        (by rw [Finset.coe_union]; exact union_subset hs.2 hΓX) fun u huX hu ↦ by
          rw [Finset.mem_union, not_or] at hu
          rw [hb, if_neg hu.1, hvanish hy.1 u huX hu.2, mul_zero],
        Finset.sum_union hΓs, Finset.sum_congr rfl fun u hu ↦ (hb u).trans (if_pos hu),
        Finset.sum_congr rfl fun u hu ↦ (hb u).trans (if_neg (Finset.disjoint_right.1 hΓs hu)),
        Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), ← Finset.mul_sum]
      simp only [W] at hc'
      linarith
    · rw [hb, if_pos hu]; exact hα.le
    · rw [hb, if_neg hu]
      by_cases huΓ : u ∈ Γ
      · nlinarith [hle u huΓ]
      · rw [hvanish hy.1 u huX huΓ, mul_zero]; norm_num
    · rw [← h.full b]; exact hRC
  have hRbij : BijOn R AT (levelFibre K X s ∩ A b) := by
    refine ⟨hRmem, fun y hy y' hy' he ↦ ?_, ?_⟩
    · obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces hs.1
      have h1 := (hRb y hy).2 u
      rw [he, (hRb y' hy').2 u, if_pos hu, if_pos hu, div_left_inj' (by positivity),
        sub_right_inj] at h1
      simp only [R, h1] at he
      exact (smul_right_injective E (hc0 y hy).1.ne') (add_left_cancel he)
    · rintro x ⟨hx, hxA⟩
      have hxC : x ∈ C.space := by rw [← h.full b] at hxA; exact hxA
      have hpos : ∀ u ∈ s, 0 < bary C u x := fun u hu ↦ by
        rw [hbC hxC]; linarith [hx.1.2.1 u hu]
      have hwt := hx.1.1.2
      have hsle : ∑ u ∈ s, bary C u x ≤ 1 / 2 := by
        classical
        obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 (hCK hxC)
        rw [← hwt, weightIn_eq_sum hr hxr, Finset.sum_congr rfl fun u _ ↦ hbC hxC u]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ Finset.mem_filter.2
          ⟨subset_carrier_of_mem_levelPiece hr hxr hx.1 hu, hs.2 hu⟩)
          fun u _ _ ↦ (bary_spec hr hxr).1 u
      rcases exists_join hxC hpos with ⟨he, -⟩ | ⟨hlt, q, hq, hxq⟩
      · linarith
      set β := ∑ u ∈ s, bary C u x
      have hq' := bary_join (T := C) hq (ω := fun u ↦ bary C u x) (fun u hu ↦ (hpos u hu).le)
        hlt.le
      rw [← hxq] at hq'
      have hbx : ∀ u, u ∉ s → bary K u x = (1 - β) * bary K u q := fun u hu ↦ by
        rw [← hbC hxC, hq'.2, if_neg hu, hbC (hTC hq)]
      have hWq : β + (1 - β) * W q = 1 / 2 := by
        rw [← hwt, weightIn_eq_sum_of (V := s ∪ Γ) (hCK hxC)
          (by rw [Finset.coe_union]; exact union_subset hs.2 hΓX) fun u huX hu ↦ by
            rw [Finset.mem_union, not_or] at hu
            rw [hbx u hu.1, hvanish hq u huX hu.2, mul_zero],
          Finset.sum_union hΓs, Finset.mul_sum]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ ↦ hbC hxC u)
          (Finset.sum_congr rfl fun u hu ↦ (hbx u (Finset.disjoint_right.1 hΓs hu)).symm)
      have hqA : q ∈ AT := ⟨hq, fun u hu ↦ by
        simp only [hbT hq]
        have h8 := hx.1.2.2 u (hΓX hu) (Finset.disjoint_right.1 hΓs hu)
        rw [hbx u (Finset.disjoint_right.1 hΓs hu)] at h8
        refine le_of_mul_le_mul_left ?_ (sub_pos.2 hlt)
        simp only [W] at hWq
        nlinarith⟩
      have hcq : c q = 1 - β := by
        obtain ⟨-, hc', -, -⟩ := hc0 q hqA
        have h1 : 0 < 1 - W q := (hspec q hqA).1.1
        exact mul_right_cancel₀ h1.ne' (hc'.trans (by linarith))
      refine ⟨q, hqA, ?_⟩
      conv_rhs => rw [hxq]
      simp only [R, hcq, sub_sub_cancel]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u hu ↦ ?_) rfl
      have heq : ∀ w ∈ s, bary C w x = bary C u x := fun w hw ↦ by
        rw [hbC hxC, hbC hxC]; exact hx.2 w hw u hu
      rw [show β = s.card * bary C u x by
        rw [show β = ∑ w ∈ s, bary C w x from rfl, Finset.sum_congr rfl heq, Finset.sum_const,
          nsmul_eq_mul],
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by omega))]
  have hRc : ContinuousOn R AT := by
    have hW : ContinuousOn W AT := (continuousOn_sum_bary hTf Γ).mono (fun y hy ↦ hy.1) |>.congr
      fun y hy ↦ Finset.sum_congr rfl fun u _ ↦ (hbT hy.1 u).symm
    have hcc : ContinuousOn c AT := continuousOn_const.div
      (continuousOn_const.mul (continuousOn_const.sub hW))
      fun y hy ↦ (mul_pos two_pos (hspec y hy).1.1).ne'
    exact (continuousOn_finsetSum _ fun u _ ↦
      ((continuousOn_const.sub hcc).div_const _).smul continuousOn_const).add
        (hcc.smul continuousOn_id)
  -- the sphere
  have hrim : ∀ y ∈ AT,
      R y ∈ A (!b) ∪ {x | ∃ t ∈ (restrict K X).faces, t ≠ s ∧ x ∈ levelPiece K X t} ↔
        (y ∈ vertexPlane T H ∨ ∃ u ∈ Γ, 4 * bary T u y + ∑ w ∈ Γ, bary T w y = 1) := by
    intro y hy
    obtain ⟨hRC, hb⟩ := hRb y hy
    obtain ⟨hc, hc', hα, -⟩ := hc0 y hy
    have hlev : ∀ u ∈ Γ, bary K u (R y) = 1 / 8 ↔
        4 * bary T u y + ∑ w ∈ Γ, bary T w y = 1 := fun u hu ↦ by
      simp only [hbT hy.1]
      rw [hb, if_neg (Finset.disjoint_right.1 hΓs hu)]
      refine ⟨fun he ↦ mul_left_cancel₀ hc.ne' ?_, fun he ↦ ?_⟩
      · simp only [W] at hc'; linarith
      · rw [show ∑ w ∈ Γ, bary K w y = W y from rfl] at he
        nlinarith
    refine or_congr ?_ ⟨?_, ?_⟩
    · have hsb : ↑s ⊆ A (!b) := hsH.trans
        (by cases b; exacts [inter_subset_left, inter_subset_right])
      rw [mem_iff_bary_eq_zero (h.full _) (hCK hRC)]
      refine ⟨fun h0 ↦ ⟨hy.1, fun w hw ↦ ?_⟩, fun h0 w hw ↦ ?_⟩
      · rw [hbT hy.1]
        by_cases hwb : w ∈ A (!b)
        · refine (mem_iff_bary_eq_zero (h.full b) (hCK (hTC hy.1))).1 ?_ w fun hwA ↦ hw ?_
          · rw [← h.full b]; exact hTC hy.1
          · cases b; exacts [⟨hwb, hwA⟩, ⟨hwA, hwb⟩]
        · have := h0 w hwb
          rw [hb, if_neg fun hws : w ∈ s ↦ hwb (hsb hws)] at this
          exact (mul_eq_zero.1 this).resolve_left hc.ne'
      · have hwH : w ∉ H := fun hH ↦ hw (by cases b; exacts [hH.1, hH.2])
        rw [hb, if_neg fun hws : w ∈ s ↦ hw (hsb hws), ← hbT hy.1, h0.2 w hwH, mul_zero]
    · rintro ⟨t, ht, hts, hRt⟩
      have hi := (levelPiece_inter (s := s) (t := t)).subset ⟨(hRmem y hy).1.1, hRt⟩
      obtain ⟨u, hu, hu'⟩ : ∃ u, u ∈ t ∧ u ∉ s := by
        by_contra! hsub
        obtain ⟨u, hu, hut⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hts⟩)
        have := hi.2.2 u (hs.2 hu) fun h ↦ hut (Finset.mem_inter.1 h).2
        rw [hb, if_pos hu] at this
        linarith
      have h8 : bary K u (R y) = 1 / 8 := le_antisymm
        (hi.2.2 u (ht.2 hu) fun h ↦ hu' (Finset.mem_inter.1 h).1)
        (hi.2.1 u (Finset.mem_union_right s hu))
      have huΓ : u ∈ Γ := by_contra fun h ↦ by
        rw [hb, if_neg hu', hvanish hy.1 u (ht.2 hu) h, mul_zero] at h8
        norm_num at h8
      exact ⟨u, huΓ, (hlev u huΓ).1 h8⟩
    · rintro ⟨u, hu, he⟩
      have h8 := (hlev u hu).2 he
      have hus := Finset.disjoint_right.1 hΓs hu
      obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 (hCK hRC)
      have hur : u ∈ r := by_contra fun h ↦ by
        rw [(bary_spec hr hxr).2.1 u h] at h8; norm_num at h8
      have hfib := (hRmem y hy).1.1
      refine ⟨insert u s, ⟨K.down_closed hr (Finset.insert_subset hur
        (subset_carrier_of_mem_levelPiece hr hxr hfib)) (Finset.insert_nonempty u s), by
          rw [Finset.coe_insert]; exact Set.insert_subset (hΓX hu) hs.2⟩,
        fun he ↦ hus (he ▸ Finset.mem_insert_self u s), hfib.1, fun w hw ↦ ?_,
        fun w hwX hw ↦ hfib.2.2 w hwX fun h ↦ hw (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      exacts [h8.ge, hfib.2.1 w hw]
  refine ⟨fun a ↦ R (g (φ₀ a)), hRc.comp (hgc.comp hφc hφb.mapsTo)
    (hgb.mapsTo.comp hφb.mapsTo), hRbij.comp (hgb.comp hφb), Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have haB := sphere_subset_closedBall ha
    have hz := hgb.mapsTo (hφb.mapsTo haB)
    refine ⟨hRmem _ hz, (hrim _ hz).2 ((hGp _ hz).2 ?_)⟩
    rw [hGb.invOn_invFunOn.2 (hφb.mapsTo haB)]
    exact (hφp a haB).2 (mem_sphere_zero_iff_norm.1 ha)
  · rintro x ⟨hx, hxr⟩
    obtain ⟨z, hz, rfl⟩ := hRbij.surjOn hx
    obtain ⟨a, ha, hae⟩ := hφb.surjOn (hGb.mapsTo hz)
    refine ⟨a, mem_sphere_zero_iff_norm.2 ((hφp a ha).1 (hae ▸ (hGp z hz).1 ((hrim z hz).1 hxr))),
      ?_⟩
    simp only [hae]
    exact congrArg R (hGb.invOn_invFunOn.1 hz)

end Canon.ShadowRow

end
