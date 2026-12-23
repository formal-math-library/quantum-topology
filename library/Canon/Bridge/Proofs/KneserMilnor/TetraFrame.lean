/-
The tetrahedra of a mesh read in space.
-/
import Canon.Bridge.Proofs.KneserMilnor.ShellCut
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.Induction

/-!
# A tetrahedron of a mesh read in space

A tetrahedron is the affine image of one in space, after which the map of the mesh is a smooth
chart; functions, zeros and facets are carried along.  A function that keeps its signs near the
triangles keeps general position.

* `KneserMilnor.IsTetraFrame`, `KneserMilnor.exists_tetraFrame`
* `KneserMilnor.isTransverseTo_of_eventually_pos`
-/

open Set Metric Filter Function Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- If two numbers have the same sign as seen through a sign, the sign times the first has the
sign of the second. -/
theorem sign_mul_iff_of_iff {σ u v : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : 0 < u ↔ 0 < σ * v)
    (h2 : u = 0 ↔ σ * v = 0) : (0 < σ * u ↔ 0 < v) ∧ (σ * u = 0 ↔ v = 0) := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · simp only [neg_mul, one_mul, neg_eq_zero, Left.neg_pos_iff] at h1 h2 ⊢
    refine ⟨⟨fun hp => ?_, fun hp => ?_⟩, h2⟩
    · exact lt_of_le_of_ne (not_lt.1 fun h' => hp.not_gt (h1.2 h'))
        fun h' => hp.ne (h2.2 h'.symm)
    · exact lt_of_le_of_ne (not_lt.1 fun h' => hp.not_gt (h1.1 h'))
        fun h' => hp.ne' (h2.1 h')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type*} [TopologicalSpace N]
  [ChartedSpace E3 N] {K : SimplicialComplex ℝ E} {φ : E → N} {s : Finset E}
  {b : AffineBasis (Fin 4) ℝ E3} {a : E3 →ᵃ[ℝ] E} {ψ : OpenPartialHomeomorph E3 N}

/-- The tetrahedron `s` of a mesh read in space: it is the image of that of the basis `b` by an
affine map, after which the map of the mesh is the smooth chart `ψ`. -/
structure IsTetraFrame (K : SimplicialComplex ℝ E) (φ : E → N) (s : Finset E)
    (b : AffineBasis (Fin 4) ℝ E3) (a : E3 →ᵃ[ℝ] E) (ψ : OpenPartialHomeomorph E3 N) : Prop where
  mem : s ∈ K.faces
  card_eq : s.card = 4
  injective : Injective a
  image_eq : a '' range b = s
  subset_source : convexHull ℝ (range b) ⊆ ψ.source
  eqOn : EqOn ψ (φ ∘ a) ψ.source
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ.symm ψ.target

namespace IsTetraFrame

/-- The hull goes onto the tetrahedron. -/
theorem image_convexHull (hF : IsTetraFrame K φ s b a ψ) :
    a '' convexHull ℝ (range b) = convexHull ℝ (s : Set E) := by
  rw [a.image_convexHull, hF.image_eq]

/-- Points of the hull lie in the space of the complex. -/
theorem mem_space (hF : IsTetraFrame K φ s b a ψ) {x : E3}
    (hx : x ∈ convexHull ℝ (range b)) :
    a x ∈ K.space :=
  K.convexHull_subset_space hF.mem (hF.image_convexHull ▸ mem_image_of_mem a hx)

/-- The chart carries the hull into the mesh. -/
theorem image_subset (hF : IsTetraFrame K φ s b a ψ) :
    ψ '' convexHull ℝ (range b) ⊆ φ '' K.space := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨a x, hF.mem_space hx, (hF.eqOn (hF.subset_source hx)).symm⟩

/-- The chart carries the open tetrahedron into the inside of the mesh. -/
theorem image_interior_subset (hF : IsTetraFrame K φ s b a ψ) :
    ψ '' interior (convexHull ℝ (range b)) ⊆ interior (φ '' K.space) :=
  interior_maximal ((image_mono interior_subset).trans hF.image_subset)
    (ψ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hF.subset_source))

/-- The open tetrahedron misses the faces that do not hold it. -/
theorem disjoint_face_interior (hF : IsTetraFrame K φ s b a ψ) (hK : IsMesh K φ)
    {t : Finset E}
    (ht : t ∈ K.faces) (hst : ¬ s ⊆ t) :
    Disjoint (φ '' convexHull ℝ (t : Set E)) (ψ '' interior (convexHull ℝ (range b))) := by
  classical
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, hxy⟩
  have hxΔ := interior_subset hx
  obtain rfl : a x = y := hK.injOn (hF.mem_space hxΔ) (K.convexHull_subset_space ht hy)
    ((hF.eqOn (hF.subset_source hxΔ)).symm.trans hxy)
  obtain ⟨v, hvs, hvt⟩ := Finset.not_subset.1 hst
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hF.image_eq.superset (Finset.mem_coe.2 hvs)
  have hxi : a x ∈ a '' convexHull ℝ (range b ∩ a ⁻¹' t) := by
    rw [a.image_convexHull, image_inter_preimage, hF.image_eq, inter_comm]
    exact K.inter_subset_convexHull ht hF.mem
      ⟨hy, hF.image_convexHull ▸ mem_image_of_mem a hxΔ⟩
  obtain ⟨x', hx', he⟩ := hxi
  obtain rfl := hF.injective he
  have h0 : b.coord i x' = 0 := by
    refine (convexHull_min (fun z hz => ?_)
      ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i))) hx'
    obtain ⟨⟨c, rfl⟩, hzt⟩ := hz
    show b.coord i (b c) = 0
    exact b.coord_apply_ne fun h => hvt (h ▸ hzt)
  have := ((mem_interior_convexHull_iff_baryHeight_pos b x').1 hx).2
  rw [baryHeight, Finset.prod_eq_zero (Finset.mem_univ i) h0] at this
  exact lt_irrefl _ this

/-- A smooth function read in the chart agrees near the hull with a smooth function of space,
which is regular on it and, when the function is transverse to the mesh, transverse to the faces
of the hull. -/
theorem exists_contDiff [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ N]
    (hF : IsTetraFrame K φ s b a ψ) (hK : IsMesh K φ) {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ H : E3 → ℝ, ContDiff ℝ ∞ H ∧ H =ᶠ[𝓝ˢ (convexHull ℝ (range b))] f ∘ ψ ∧
      (∀ x ∈ convexHull ℝ (range b), H x = 0 → fderiv ℝ H x ≠ 0) ∧
      (IsTransverseTo K (f ∘ φ) → ∀ u : Finset E3, (u : Set E3) ⊆ range b →
        ∀ y ∈ convexHull ℝ (u : Set E3), H y = 0 →
          ∃ v ∈ vectorSpan ℝ (u : Set E3), fderiv ℝ H y v ≠ 0) := by
  classical
  obtain ⟨F, hFs, hFe⟩ := (hK.isSmoothNear hf).exists_contDiff hK.finite
  let L : E3 →L[ℝ] E := a.linear.toContinuousLinearMap
  have hadec : (a : E3 → E) = fun x => L x + a 0 := a.decomp
  have had : ContDiff ℝ ∞ a := hadec ▸ L.contDiff.add contDiff_const
  have hdaff : ∀ x, HasFDerivAt a L x := fun x => hadec ▸ L.hasFDerivAt.add_const (a 0)
  have heq : F ∘ a =ᶠ[𝓝ˢ (convexHull ℝ (range b))] f ∘ ψ := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    filter_upwards [had.continuous.continuousAt.eventually
      (hFe.filter_mono (nhds_le_nhdsSet (hF.mem_space hx))),
      ψ.open_source.eventually_mem (hF.subset_source hx)] with y hy hys
    exact hy.trans (congrArg f (hF.eqOn hys).symm)
  refine ⟨F ∘ a, hFs.comp had, heq, fun x hx h0 hd => ?_, fun hT u hu y hy h0 => ?_⟩
  · have hxs := hF.subset_source hx
    refine hreg (ψ x) ((heq.self_of_nhdsSet hx).symm.trans h0) ?_
    have hev := heq.filter_mono (nhds_le_nhdsSet hx)
    have h1 := ((hev.hasFDerivAt_iff.1 ((hFs.comp had).differentiable (by simp)
      x).hasFDerivAt).hasMFDerivAt)
    have h2 := ((hF.contMDiffOn_symm.contMDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hxs))).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hd, ← ψ.left_inv hxs] at h1
    have h3 := (h1.comp (ψ x) h2).congr_of_eventuallyEq
      (eventually_of_mem (ψ.open_target.mem_nhds (ψ.map_source hxs)) fun z hz =>
        (congrArg f (ψ.right_inv hz)).symm)
    rw [h3.mfderiv]
    exact ContinuousLinearMap.zero_comp _
  · have hne : u.Nonempty := by
      rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨y, hy⟩
    have hsub : u.image a ⊆ s := by
      rw [← Finset.coe_subset, Finset.coe_image, ← hF.image_eq]
      exact image_mono hu
    have hyu : a y ∈ convexHull ℝ (↑(u.image a) : Set E) := by
      rw [Finset.coe_image, ← a.image_convexHull]
      exact mem_image_of_mem a hy
    obtain ⟨v, hv, hv'⟩ := (hT.congr hFe) (u.image a)
      (K.down_closed hF.mem hsub (hne.image a)) (a y) hyu h0
    rw [Finset.coe_image, ← AffineMap.map_vectorSpan] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨w, hw, ?_⟩
    rw [((hFs.differentiable (by simp) (a y)).hasFDerivAt.comp y (hdaff y)).fderiv]
    exact hv'


/-- The faces of the hull go onto the facets of the tetrahedron. -/
theorem image_frontier (hF : IsTetraFrame K φ s b a ψ) :
    a '' frontier (convexHull ℝ (range b)) =
      {x | ∃ v ∈ s, x ∈ convexHull ℝ ((s : Set E) \ {v})} := by
  classical
  set T := (finite_range b).toFinset
  have hT : (T : Set E3) = range b := (finite_range b).coe_toFinset
  have hT4 : T.card = 4 := by
    rw [← ncard_eq_toFinset_card (range b) (finite_range b),
      ncard_range_of_injective b.ind.injective, Nat.card_fin]
  have himg : ∀ w, a '' convexHull ℝ (range b \ {w}) = convexHull ℝ ((s : Set E) \ {a w}) :=
    fun w => by
      rw [a.image_convexHull, image_sdiff hF.injective, image_singleton, hF.image_eq]
  have hiff : ∀ z, z ∈ frontier (convexHull ℝ (range b)) ↔
      ∃ w ∈ range b, z ∈ convexHull ℝ (range b \ {w}) := fun z => by
    have hfr := mem_frontier_convexHull_iff (z := z) (b.ind.range.mono hT.subset) hT4
    rw [hT] at hfr
    exact hfr.trans (exists_congr fun w => and_congr_left' (Finite.mem_toFinset _))
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hz⟩ := (hiff z).1 hz
    exact ⟨a w, Finset.mem_coe.1 (hF.image_eq ▸ mem_image_of_mem a hw),
      himg w ▸ mem_image_of_mem a hz⟩
  · rintro ⟨v, hv, hx⟩
    obtain ⟨w, hw, rfl⟩ := hF.image_eq.superset (Finset.mem_coe.2 hv)
    obtain ⟨z, hz, rfl⟩ := (himg w).superset hx
    exact mem_image_of_mem a ((hiff z).2 ⟨w, hw, hz⟩)

/-- The affine map of a frame is an embedding. -/
theorem isEmbedding (hF : IsTetraFrame K φ s b a ψ) : IsEmbedding a := by
  rw [a.decomp, show (a.linear : E3 → E) + (fun _ => a 0) = (Homeomorph.addRight (a 0)) ∘ a.linear
    from funext fun _ => rfl]
  exact (Homeomorph.addRight (a 0)).isEmbedding.comp (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (a.linear_injective_iff.2 hF.injective))).isEmbedding

/-- The zeros in the hull go onto the zeros in the tetrahedron. -/
theorem image_zeros (hF : IsTetraFrame K φ s b a ψ) (f : N → ℝ) :
    a '' ({x | f (ψ x) = 0} ∩ convexHull ℝ (range b)) =
      {x | f (φ x) = 0} ∩ convexHull ℝ (s : Set E) := by
  rw [show {x | f (ψ x) = 0} ∩ convexHull ℝ (range b) =
      a ⁻¹' {x | f (φ x) = 0} ∩ convexHull ℝ (range b) from Set.ext fun x =>
    and_congr_left fun hx => iff_of_eq (congrArg (fun y => f y = 0)
      (hF.eqOn (hF.subset_source hx))), image_preimage_inter, hF.image_convexHull]

/-- Where the zeros near the boundary are tubes over the circles at a level, these are finitely
many. -/
theorem finite_tubes [T2Space N] [IsManifold (𝓡 3) ∞ N] (hF : IsTetraFrame K φ s b a ψ)
    {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hfc : IsCompact {x | f x = 0})
    {X : Type} [TopologicalSpace X] [CompactSpace X] {ε : ℝ} (hε : 0 < ε)
    {G : X × Icc (0 : ℝ) ε → E3} (hG : IsEmbedding G)
    (hGr : range G = {x | f (ψ x) = 0} ∩ convexHull ℝ (range b) ∩ {x | baryHeight b x ≤ ε})
    (hht : ∀ q, baryHeight b (G q) = q.2) : Finite (ConnectedComponents X) := by
  set Δ := convexHull ℝ (range b)
  have := (isTopologicalManifoldWithBoundary_zeros hf hreg hfc).locallyPathConnectedSpace
  let ι : X × Ioo (0 : ℝ) ε → X × Icc (0 : ℝ) ε := Prod.map id (inclusion Ioo_subset_Icc_self)
  have hmemG : ∀ q, G q ∈ {x | f (ψ x) = 0} ∩ Δ := fun q =>
    (hGr.subset (mem_range_self q)).1
  let k : X × Ioo (0 : ℝ) ε → {x | f x = 0} := fun q => ⟨ψ (G (ι q)), (hmemG (ι q)).1⟩
  refine finite_connectedComponents hε (k := k) ⟨?_, ?_⟩
  · exact (((ψ.isOpenEmbedding_restrict.isEmbedding.comp
      ((hG.comp (IsEmbedding.id.prodMap
        (IsEmbedding.inclusion Ioo_subset_Icc_self))).codRestrict _ fun q =>
          hF.subset_source (hmemG (ι q)).2)).codRestrict _ fun q => (hmemG (ι q)).1))
  · have hrange : range k = Subtype.val ⁻¹'
        (ψ '' (interior Δ ∩ {x | baryHeight b x < ε})) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨q, hq⟩
        obtain rfl : ψ (G (ι q)) = y := congrArg Subtype.val hq
        have hh : baryHeight b (G (ι q)) = q.2 := hht (ι q)
        exact mem_image_of_mem ψ ⟨(mem_interior_convexHull_iff_baryHeight_pos b _).2
          ⟨(hmemG (ι q)).2, hh ▸ q.2.2.1⟩,
            show baryHeight b (G (ι q)) < ε from hh ▸ q.2.2.2⟩
      · rintro ⟨x, ⟨hint, hlt⟩, rfl⟩
        obtain ⟨hΔ, hpos⟩ := (mem_interior_convexHull_iff_baryHeight_pos b x).1 hint
        obtain ⟨q, hq⟩ := hGr.superset
          ⟨⟨hy, hΔ⟩, le_of_lt (show baryHeight b x < ε from hlt)⟩
        have hq2 : (q.2 : ℝ) = baryHeight b x := by rw [← hht q, hq]
        exact ⟨(q.1, ⟨q.2, hq2 ▸ hpos, hq2 ▸ hlt⟩), Subtype.ext (congrArg ψ hq)⟩
    rw [hrange]
    exact (ψ.isOpen_image_of_subset_source (isOpen_interior.inter
      (isOpen_lt (continuous_baryHeight b) continuous_const)) fun x hx =>
        hF.subset_source (interior_subset hx.1)).preimage continuous_subtype_val

end IsTetraFrame

/-- Each tetrahedron of a mesh has a frame. -/
theorem exists_tetraFrame [T2Space N] [IsManifold (𝓡 3) ∞ N]
    [FiniteDimensional ℝ E] (hK : IsMesh K φ) (hs : s ∈ K.faces) (h4 : s.card = 4) :
    ∃ b a ψ, IsTetraFrame K φ s b a ψ := by
  classical
  obtain ⟨T, a, Ψ, hT, hT4, ha, haT, hTs, hΨa⟩ := hK.exists_tetraChart hs h4
  let k : Fin 4 ≃ T := (T.equivFinOfCardEq hT4).symm
  have hk : AffineIndependent ℝ fun i => (k i : E3) := hT.comp_embedding k.toEmbedding
  let b : AffineBasis (Fin 4) ℝ E3 := ⟨fun i => k i, hk,
    hk.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩
  have hbT : range b = (T : Set E3) := by
    show range (Subtype.val ∘ k) = _
    rw [range_comp, k.range_eq_univ, image_univ, Subtype.range_coe]
  exact ⟨b, a, Ψ.toOpenPartialHomeomorph,
    hs, h4, ha, hbT ▸ haT, hbT ▸ hTs, hΨa, Ψ.contMDiffOn_toFun, Ψ.contMDiffOn_invFun⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- A function that near its zeros on the triangles is positive where a transverse one is, with
zeros there, is transverse. -/
theorem isTransverseTo_of_eventually_pos {g₀ k : N → ℝ} (hm : IsMesh K φ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₀) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (ht' : IsTransverseTo K (g₀ ∘ φ))
    (hlow : ∀ t ∈ K.faces, t.card ≤ 3 → ∀ x ∈ convexHull ℝ (t : Set E), k (φ x) = 0 →
      g₀ (φ x) = 0 ∧ ∀ᶠ y in 𝓝 (φ x), 0 < g₀ y → 0 < k y) :
    IsTransverseTo K (k ∘ φ) := by
  intro t ht x hxt hx0
  obtain ⟨U, hU, hKU, hφ⟩ := hm.contMDiffOn
  have hφx : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) φ x :=
    (hφ.contMDiffAt (hU.mem_nhds (hKU (K.convexHull_subset_space ht hxt)))).mdifferentiableAt
      (by simp)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (φ x) := hk.mdifferentiableAt (by simp)
  have hcomp : ∀ {k : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (φ x) → ∀ v : E,
      fderiv ℝ (k ∘ φ) x v =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (φ x) (mfderiv 𝓘(ℝ, E) (𝓡 3) φ x v) := fun hk v => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x hk hφx]
    rfl
  by_cases hcard : t.card ≤ 3
  · obtain ⟨hg0, hev⟩ := hlow t ht hcard x hxt hx0
    obtain ⟨v, hv, hv'⟩ := ht' t ht x hxt hg0
    have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g₀ (φ x) := hg.mdifferentiableAt (by simp)
    refine ⟨v, hv, ?_⟩
    rw [hcomp hd]
    refine mfderiv_apply_ne_zero_of_eventually_pos hgd hd hg0 hx0 (hreg _ hx0) hev ?_
    rw [← hcomp hgd]
    exact hv'
  · have h4 : t.card = 4 := le_antisymm (hm.isSmoothComplex.card_le_four ht) (not_le.1 hcard)
    by_contra! hall
    refine hreg _ hx0 (ContinuousLinearMap.ext fun u => ?_)
    obtain ⟨v, hv, rfl⟩ := hm.exists_mfderiv_eq ht h4 hxt u
    exact (hcomp hd v).symm.trans (hall v hv)

end KneserMilnor
