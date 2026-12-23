/-
The thickened manifold of a spine and its two product ends.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Lemmas.Topology.ProductEndConstruction
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Topology.PiecewiseLinear.Spine

/-!
# The frame of a spine

A spine of a three-manifold complex `M` lies in a thickened manifold `T`: this is `M`, or `M`
without an open ball.  Its complement there is a collar of the boundary `D`.  A homeomorphism of the
complement with a product takes `D` to the zero level, so `T ∖ D` is a product end about the spine
and `T` without the spine is one about `D`.

## Main results

* `Canon.GluingSpines.IsSpineFrame`: such a manifold.
* `Canon.GluingSpines.IsSpineFrame.exists_ends`: the two product ends.
* `Canon.GluingSpines.IsSpineFrame.nonempty_chartedSpace`: charts on `T ∖ D`.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex Metric

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {M K : SimplicialComplex ℝ E} {T D Q : Set E}

/-- The manifold `T` in `M` with boundary `D`, as it surrounds a spine of `M`. -/
structure IsSpineFrame (M : SimplicialComplex ℝ E) (T D : Set E) : Prop where
  /-- The frame is compact. -/
  isCompact : IsCompact T
  /-- It lies in the complex. -/
  subset : T ⊆ M.space
  /-- The boundary is a compact part. -/
  boundary_subset : IsCompact D ∧ D ⊆ T
  /-- Off the boundary the frame is open in the complex. -/
  isOpen : IsOpen (Subtype.val ⁻¹' (T \ D) : Set M.space)
  /-- Off its boundary it avoids the boundary of the complex. -/
  notMem_boundary : ∀ x ∈ T \ D, x ∉ (M.boundary 3).space
  /-- The boundary is not empty. -/
  nonempty_boundary : D.Nonempty
  /-- Its boundary is that of the space. -/
  mem_boundary_iff : ∀ x : T, (x : E) ∈ D ↔ x ∈ manifoldBoundary 3 T
  /-- The boundary is a surface. -/
  surface : manifoldInterior 2 D = univ

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The boundary complex lies in the space. -/
theorem space_boundary_subset : (K.boundary 3).space ⊆ K.space := fun x hx => by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  exact mem_space_iff.2 ⟨s, hs.1, hxs⟩

/-- The boundary of a triangulated manifold is a surface. -/
theorem manifoldInterior_space_boundary (hK : K.faces.Finite)
    (hT : IsTopologicalManifoldWithBoundary 3 K.space) :
    manifoldInterior 2 (K.boundary 3).space = univ := by
  have hS := mem_manifoldBoundary_iff_mem_space_boundary hK hT
  let h : manifoldBoundary 3 K.space ≃ₜ (K.boundary 3).space :=
    { toFun := fun x => ⟨x.1.1, (hS x.1).1 x.2⟩
      invFun := fun y => ⟨⟨y.1, space_boundary_subset y.2⟩, (hS _).2 y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨e, he⟩ := DehnLemma.hasPlaneCharts_manifoldBoundary hT (h.symm y)
  exact ⟨(h.symm.toOpenPartialHomeomorph.trans e).trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simpa using he⟩

/-- The boundary sphere of a combinatorial ball is in the closure of the open ball. -/
theorem mem_closure_interior_ball (hK : K.IsCombinatorialBall 3) {x : E}
    (hx : x ∈ (K.boundary 3).space) : x ∈ closure (K.space \ (K.boundary 3).space) := by
  obtain ⟨-, φ, hφ⟩ := exists_homeomorph_ball hK
  set x' : K.space := ⟨x, space_boundary_subset hx⟩
  have hcl : φ x' ∈ closure (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Subtype.image_preimage_coe,
      inter_eq_right.2 ball_subset_closedBall, mem_preimage, closure_ball _ one_ne_zero]
    exact (φ x').2
  have hmem : x ∈ (fun z => (φ.symm z).1) '' closure
      (Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    ⟨φ x', hcl, by simp [x']⟩
  refine closure_mono ?_ (image_closure_subset_closure_image
    (continuous_subtype_val.comp φ.symm.continuous) hmem)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(φ.symm z).2, fun hb => ?_⟩
  have := (hφ _).2 hb
  rw [φ.apply_symm_apply] at this
  exact (mem_ball_zero_iff.1 hz).ne this

/-- Taking an open ball out of a closed manifold leaves a frame. -/
theorem isSpineFrame_ball (hM : M.IsCombinatorialManifoldWithBoundary 3)
    (he : (M.boundary 3).space = ∅) {B : SimplicialComplex ℝ E} (hB : B.IsCombinatorialBall 3)
    (hBM : B.space ⊆ M.space) : IsSpineFrame M (M.space \ (B.space \ (B.boundary 3).space))
      (B.boundary 3).space := by
  have hcpt : ∀ K : SimplicialComplex ℝ E, K.faces.Finite → IsCompact K.space := fun K hK =>
    hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcb : ∀ K : SimplicialComplex ℝ E, K.faces.Finite → IsCompact (K.boundary 3).space :=
    fun K hK => hcpt _ (hK.subset fun _ hs => hs.1)
  have hT := isTopologicalManifoldWithBoundary_of_links hM
  have hS := mem_manifoldBoundary_iff_mem_space_boundary hM.1 hT
  obtain ⟨hBT, φ, hφ⟩ := exists_homeomorph_ball hB
  have hBne : (B.boundary 3).space.Nonempty :=
    ⟨_, (hφ (φ.symm ⟨EuclideanSpace.single 0 1, by simp⟩)).1 (by simp)⟩
  have hBf : B.faces.Finite := hB.some.isPLMap_toFun.1
  have hBS := mem_manifoldBoundary_iff_mem_space_boundary hBf hBT
  have hint : ∀ x : M.space, x ∈ manifoldInterior 3 M.space := fun x =>
    not_not.1 fun hx => he.subset ((hS x).1 hx)
  -- the open ball is open in the complex
  let O : Set B.space := manifoldInterior 3 B.space
  have hO : ∀ x : B.space, x ∈ O ↔ (x : E) ∉ (B.boundary 3).space := fun x => by
    rw [← hBS x, manifoldBoundary, mem_compl_iff, not_not]
  have hOi : ∀ x : O, x ∈ manifoldInterior 3 O := fun x => by
    have : Nonempty O := ⟨x⟩
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff (n := 3)
      ((isOpen_manifoldInterior (n := 3) (M := B.space)).isOpenEmbedding_subtypeVal
        |>.toOpenPartialHomeomorph Subtype.val) (x := x) (by simp)).2 x.2
  have hopen : IsOpen (Subtype.val ⁻¹' (B.space \ (B.boundary 3).space) : Set M.space) := by
    have := (isOpenMap_of_injective_interior (n := 3) hOi hint
      (g := fun x : O => (⟨x.1.1, hBM x.1.2⟩ : M.space)) (by fun_prop)
      fun a b hab => Subtype.ext (Subtype.ext (congrArg Subtype.val hab :))).isOpen_range
    convert this using 1
    ext x
    exact ⟨fun hx => ⟨⟨⟨x.1, hx.1⟩, (hO _).2 hx.2⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ ⟨y.1.2, (hO y.1).1 y.2⟩⟩
  set T := M.space \ (B.space \ (B.boundary 3).space) with hTdef
  set D := (B.boundary 3).space
  have hDT : D ⊆ T := fun x hx => ⟨hBM (space_boundary_subset hx), fun h => h.2 hx⟩
  have hTc : IsCompact T := by
    have : CompactSpace M.space := isCompact_iff_compactSpace.1 (hcpt M hM.1)
    have h : T = Subtype.val ''
        (Subtype.val ⁻¹' (B.space \ (B.boundary 3).space) : Set M.space)ᶜ :=
      ext fun x => ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩⟩
    exact h ▸ hopen.isClosed_compl.isCompact.image continuous_subtype_val
  have hTD : T \ D = M.space \ B.space := by
    ext x
    simp only [T, mem_sdiff, not_and, not_not]
    exact ⟨fun hx => ⟨hx.1.1, fun hB' => hx.2 (hx.1.2 hB')⟩,
      fun hx => ⟨⟨hx.1, fun hB' => absurd hB' hx.2⟩,
        fun hD => hx.2 (space_boundary_subset hD)⟩⟩
  have hWo : IsOpen (Subtype.val ⁻¹' (T \ D) : Set M.space) := by
    rw [hTD, preimage_sdiff, Subtype.coe_preimage_self, ← compl_eq_univ_sdiff]
    exact ((hcpt B hBf).isClosed.preimage continuous_subtype_val).isOpen_compl
  have hTM : T ⊆ M.space := fun x hx => hx.1
  refine ⟨hTc, hTM, ⟨hcb B hBf, hDT⟩, hWo,
    fun x _ hx => he.subset hx, hBne, fun x => ⟨fun hx hxi => ?_, fun hx => ?_⟩,
    manifoldInterior_space_boundary hBf hBT⟩
  · -- a point of the sphere is no interior point of the frame
    obtain ⟨c, hc⟩ := hxi
    obtain ⟨ho, -⟩ := isOpen_image_and_subset_manifoldInterior hT c.open_target
      (f := fun v => inclusion hTM (c.symm v))
      ((continuous_inclusion hTM).comp_continuousOn c.continuousOn_symm)
      fun a ha b hb hab => c.symm.injOn ha hb (inclusion_injective _ hab)
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 ho
    have hxU : (x : E) ∈ U := by
      show inclusion hTM x ∈ Subtype.val ⁻¹' U
      rw [hUeq]
      exact ⟨c x, c.map_source hc, congrArg (inclusion hTM) (c.left_inv hc)⟩
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 (mem_closure_interior_ball hB hx) U hU hxU
    obtain ⟨v, -, hv⟩ := hUeq.subset (show (⟨y, hBM hy.1⟩ : M.space) ∈ Subtype.val ⁻¹' U from hyU)
    exact (c.symm v).2.2 (congrArg Subtype.val hv ▸ hy)
  · -- the other points are interior
    by_contra hxD
    have hio : IsOpenEmbedding (inclusion (sdiff_subset : T \ D ⊆ T)) :=
      ⟨IsEmbedding.inclusion _, by
        rw [range_inclusion]
        exact hWo.preimage (continuous_inclusion hTM)⟩
    have hTDM : T \ D ⊆ M.space := fun y hy => hTM hy.1
    have hio' : IsOpenEmbedding (inclusion hTDM) :=
      ⟨IsEmbedding.inclusion _, by rwa [range_inclusion]⟩
    have : Nonempty ↥(T \ D) := ⟨⟨x, x.2, hxD⟩⟩
    refine hx ?_
    have h1 := (OpenPartialHomeomorph.mem_manifoldInterior_iff (n := 3)
      (hio.toOpenPartialHomeomorph _) (x := ⟨x.1, x.2, hxD⟩) (by simp)).1
      ((OpenPartialHomeomorph.mem_manifoldInterior_iff (hio'.toOpenPartialHomeomorph _)
        (by simp)).2 (hint _))
    simpa using h1

namespace IsSpineFrame

variable (hF : IsSpineFrame M T D)
include hF

/-- Off its boundary a frame has charts in space. -/
theorem nonempty_chartedSpace (hM : M.IsCombinatorialManifoldWithBoundary 3) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(T \ D)) :=
  nonempty_chartedSpace_of_subset (sdiff_subset.trans hF.subset) hF.isOpen fun x hx =>
    not_not.1 fun hb => hF.notMem_boundary _ hx ((mem_manifoldBoundary_iff_mem_space_boundary hM.1
      (isTopologicalManifoldWithBoundary_of_links hM) x).1 hb)

omit hF in
/-- In the product of a surface and a half open interval the boundary is the zero level. -/
theorem mem_manifoldBoundary_prod_Ico_iff {A : Type*} [TopologicalSpace A]
    (hA : manifoldInterior 2 A = univ) (p : A × Ico (0 : ℝ) 1) :
    p ∈ manifoldBoundary 3 (A × Ico (0 : ℝ) 1) ↔ (p.2 : ℝ) = 0 := by
  have : Nonempty (A × Ico (0 : ℝ) 1) := ⟨p⟩
  let j : A × Ico (0 : ℝ) 1 → A × unitInterval :=
    Prod.map id (inclusion (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ Icc 0 1))
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.id.prodMap ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert (isOpen_Iio (a := (1 : ℝ))).preimage continuous_subtype_val using 1
    ext t
    exact ⟨fun h => h.2, fun h => ⟨t.2.1, h⟩⟩
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff (hj.toOpenPartialHomeomorph j) (by simp),
    IsOpenEmbedding.toOpenPartialHomeomorph_apply, mem_manifoldBoundary_prod_interval_iff hA]
  simp only [j, Prod.map_snd, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
  exact or_iff_left p.2.2.2.ne

omit hF in
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Without a closed set a space is an open part of itself. -/
theorem isOpenEmbedding_inclusion_sdiff (hQc : IsClosed Q) :
    IsOpenEmbedding (inclusion (sdiff_subset : T \ Q ⊆ T)) :=
  ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    convert (hQc.preimage (continuous_subtype_val (p := (· ∈ T)))).isOpen_compl using 1
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A homeomorphism of the frame without a closed set onto the product takes the boundary to the
zero level. -/
theorem mem_boundary_iff_level_eq_zero (hQc : IsClosed Q) (e : ↥(T \ Q) ≃ₜ D × Ico (0 : ℝ) 1)
    (x : ↥(T \ Q)) : (x : E) ∈ D ↔ ((e x).2 : ℝ) = 0 := by
  have hi : IsOpenEmbedding (inclusion (sdiff_subset : T \ Q ⊆ T)) :=
    isOpenEmbedding_inclusion_sdiff hQc
  have : Nonempty ↥(T \ Q) := ⟨x⟩
  rw [← mem_manifoldBoundary_prod_Ico_iff hF.surface, ← Homeomorph.toOpenPartialHomeomorph_apply,
    ← OpenPartialHomeomorph.mem_manifoldBoundary_iff _ (mem_univ x),
    OpenPartialHomeomorph.mem_manifoldBoundary_iff (hi.toOpenPartialHomeomorph _) (by simp),
    IsOpenEmbedding.toOpenPartialHomeomorph_apply, ← hF.mem_boundary_iff]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- **The two product ends of a spine**: `T ∖ D` about the spine and `T ∖ Q` about the boundary. -/
theorem exists_ends (hQ : IsSpineRelBoundary T D Q) :
    (∃ P : ProductEnd ↥(T \ D), P.core = Subtype.val ⁻¹' Q) ∧
      ∃ P : ProductEnd ↥(T \ Q), P.core = Subtype.val ⁻¹' D := by
  obtain ⟨⟨K, hK, hKQ⟩, hQT, ⟨e⟩⟩ := hQ
  have hQc : IsClosed Q :=
    hKQ ▸ (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have : CompactSpace D := isCompact_iff_compactSpace.1 hF.boundary_subset.1
  have : CompactSpace T := isCompact_iff_compactSpace.1 hF.isCompact
  have hi : IsOpenEmbedding (inclusion (sdiff_subset : T \ Q ⊆ T)) :=
    isOpenEmbedding_inclusion_sdiff hQc
  have hlevel := hF.mem_boundary_iff_level_eq_zero hQc e
  have hcore : (ProductEnd.ofProd e).core = Subtype.val ⁻¹' D := by
    rw [ProductEnd.core_ofProd]
    ext x
    exact (hlevel x).symm
  have hc : inclusion (sdiff_subset : T \ Q ⊆ T) '' (ProductEnd.ofProd e).core =
      Subtype.val ⁻¹' D := by
    rw [hcore]
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy,
      fun hx => ⟨⟨x.1, x.2, fun h => (hQT h).2 hx⟩, hx, rfl⟩⟩
  let η : ↥(inclusion (sdiff_subset : T \ Q ⊆ T) '' (ProductEnd.ofProd e).core)ᶜ ≃ₜ ↥(T \ D) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (hc.superset h)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, fun h => y.2.2 (hc.subset h)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  refine ⟨⟨((ProductEnd.ofProd e).reverse hi).map η, ?_⟩, _, hcore⟩
  rw [ProductEnd.core_map, ProductEnd.core_reverse]
  ext y
  obtain ⟨x, rfl⟩ := η.surjective y
  rw [η.injective.mem_set_image, mem_preimage, mem_compl_iff, range_inclusion]
  show ¬ ((x.1 : E) ∈ T \ Q) ↔ (x.1 : E) ∈ Q
  exact ⟨fun h => by_contra fun hn => h ⟨x.1.2, hn⟩, fun h hn => hn.2 h⟩

end IsSpineFrame

end Canon.GluingSpines
