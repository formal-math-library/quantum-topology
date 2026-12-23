/-
A collar of the boundary of a sutured manifold with its depth and its coordinate across the annuli.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Sutured.BoundaryHeight

/-!
# Depth and height along a collar

A side collar of a sutured manifold without tori is a collar of the boundary with a function on
the boundary that is the saturated coordinate across the annuli near them and lies beyond `±1` on
the rest of `R±`.  Extended over the manifold it gives two functions, the depth and the coordinate.
Along a field with the boundary condition the depth decreases on the open part of `R₊`, increases
on that of `R₋` and is stationary on the annuli, where the coordinate increases.

## Main definitions

* `Sutured.Moves.SideCollar γ`: the collar with the coordinate.
* `Sutured.Moves.rate w f`: the derivative of a function along a field.
* `Sutured.Moves.SideCollar.depth`, `coord`, `cutoff`, `strip`.

## Main results

* `Sutured.Moves.exists_sideCollar`.
* `Sutured.Moves.SideCollar.coord_cases`: the signs on the boundary.
* `Sutured.Moves.SideCollar.exists_bound`: a smooth function changes at most linearly in depth.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Moves

open Manifold (halfLineCoord halfLineMk halfLineInward)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The derivative of a function along a field. -/
def rate (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (q : M) : ℝ :=
  show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)

section Rate

variable {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f u v : M → ℝ} {q : M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The rate only depends on the function near the point. -/
theorem rate_congr (h : u =ᶠ[𝓝 q] v) : rate w u q = rate w v q := by
  rw [rate, h.mfderiv_eq]
  rfl

/-- The rate of a smooth function along a smooth field is smooth. -/
theorem contMDiff_rate
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (rate w f) := fun q =>
  Manifold.contMDiffAt_mfderiv_apply (hf q) (hw q)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The rate of a function of two functions. -/
theorem rate_comp₂ {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ v) :
    rate w (fun q => F (u q, v q)) q = fderiv ℝ F (u q, v q) (rate w u q, rate w v q) := by
  have hu' := (hu q).mdifferentiableAt (by simp)
  have hv' := (hv q).mdifferentiableAt (by simp)
  have hF' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) F (u q, v q) :=
    (hF.differentiable (by simp) _).mdifferentiableAt
  have huv : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) (fun q => (u q, v q)) q _ :=
    ⟨hu'.hasMFDerivAt.1.prodMk hv'.hasMFDerivAt.1, hu'.hasMFDerivAt.2.prodMk hv'.hasMFDerivAt.2⟩
  have h := mfderiv_comp_apply q (g := F) hF' huv.mdifferentiableAt (w q)
  rw [mfderiv_eq_fderiv, huv.mfderiv] at h
  exact h

end Rate

/-- A function that is one up to half of `δ` and zero from `δ` on. -/
def depthBump (δ x : ℝ) : ℝ := 1 - Real.smoothTransition (2 * x / δ - 1)

theorem contDiff_depthBump (δ : ℝ) : ContDiff ℝ ∞ (depthBump δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const))

theorem depthBump_mem_Icc (δ x : ℝ) : depthBump δ x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem depthBump_eq_one {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ δ / 2) : depthBump δ x = 1 := by
  have : 2 * x / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
  rw [depthBump, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem depthBump_eq_zero {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : depthBump δ x = 0 := by
  have : 2 ≤ 2 * x / δ := (le_div_iff₀ hδ).2 (by linarith)
  rw [depthBump, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- A collar of the boundary with a coordinate across the annuli. -/
structure SideCollar (γ : SuturedManifold o) where
  /-- The collar. -/
  collar : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M
  /-- The coordinate on the boundary. -/
  coordinate : (𝓡∂ 3).boundary M → ℝ
  /-- The collar is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ collar
  /-- The collar is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding collar
  /-- The collar starts at the inclusion of the boundary. -/
  apply_zero : ∀ y, collar (halfLineMk 0, y) = y
  /-- The collar is interior at positive depth. -/
  mem_interior : ∀ r y, 0 < halfLineCoord r → (𝓡∂ 3).IsInteriorPoint (collar (r, y))
  /-- The coordinate is smooth. -/
  contMDiff_coordinate : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ coordinate
  /-- Near the annuli it is the saturated coordinate across them. -/
  coordinate_collar : ∀ i p, coordinate (γ.collarToBoundary i p) = Profile.saturate p.2
  /-- It is above one on `R₊` off the annuli. -/
  one_lt : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus \ γ.annuli → 1 < coordinate y
  /-- It is below minus one on `R₋` off the annuli. -/
  lt_neg_one : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus \ γ.annuli → coordinate y < -1
  /-- It is at least one on `R₊`. -/
  one_le : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus → 1 ≤ coordinate y
  /-- It is at most minus one on `R₋`. -/
  le_neg_one : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus → coordinate y ≤ -1
  /-- It is `±1` on the edges only. -/
  mem_edges : ∀ y : (𝓡∂ 3).boundary M, |coordinate y| = 1 → (y : M) ∈ γ.edges

/-- A sutured manifold without tori has a side collar. -/
theorem exists_sideCollar (hT : γ.tori = ∅) : Nonempty (SideCollar γ) := by
  obtain ⟨T, -, hTs, -, hTc, hTp, hTm, hTp', hTm', hTe, -⟩ := γ.exists_boundaryCoordinate hT
  obtain ⟨c, hc, hco, hc0, hcint⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  exact ⟨⟨c, T, hc, hco, hc0, hcint, hTs, hTc, hTp, hTm, hTp', hTm', hTe⟩⟩

namespace SideCollar

variable (C : SideCollar γ)

/-- A function of the collar, extended by zero. -/
def lift (φ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → ℝ) : M → ℝ := extend C.collar φ 0

/-- The depth below the boundary, up to depth two. -/
def depth : M → ℝ := C.lift fun p => depthBump 4 (halfLineCoord p.1) * halfLineCoord p.1

/-- The coordinate across the annuli, up to depth two. -/
def coord : M → ℝ := C.lift fun p => depthBump 4 (halfLineCoord p.1) * C.coordinate p.2

/-- One near the boundary and zero below depth `δ`. -/
def cutoff (δ : ℝ) : M → ℝ := C.lift fun p => depthBump δ (halfLineCoord p.1)

/-- The points at depth below `δ`. -/
def strip (δ : ℝ) : Set M := C.collar '' {p | halfLineCoord p.1 < δ}

theorem lift_apply (φ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → ℝ)
    (p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) : C.lift φ (C.collar p) = φ p :=
  C.isOpenEmbedding.injective.extend_apply _ _ p

theorem lift_of_notMem (φ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → ℝ) {q : M}
    (hq : q ∉ range C.collar) : C.lift φ q = 0 :=
  extend_apply' _ _ _ hq

omit [T2Space M] in
/-- The boundary is compact. -/
theorem compactSpace_boundary : CompactSpace ((𝓡∂ 3).boundary M) :=
  isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact

omit [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The collar points up to a given depth form a compact set. -/
theorem isCompact_slab [CompactSpace ((𝓡∂ 3).boundary M)] (δ : ℝ) :
    IsCompact ((halfLineMk '' Icc 0 δ) ×ˢ (univ : Set ((𝓡∂ 3).boundary M))) :=
  (isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ

omit [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem mem_slab {δ : ℝ} {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M}
    (h : halfLineCoord p.1 ≤ δ) : p ∈ (halfLineMk '' Icc 0 δ) ×ˢ univ :=
  ⟨⟨halfLineCoord p.1, ⟨Manifold.halfLineCoord_nonneg _, h⟩, Manifold.halfLineMk_coord _⟩,
    mem_univ _⟩

/-- A smooth function of the collar that vanishes below some depth extends smoothly. -/
theorem contMDiff_lift {φ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → ℝ}
    (hφ : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ φ) {δ : ℝ}
    (h0 : ∀ p, δ ≤ halfLineCoord p.1 → φ p = 0) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (C.lift φ) := by
  have := compactSpace_boundary (M := M)
  exact Manifold.contMDiff_extend_zero C.isLocalDiffeomorph C.isOpenEmbedding.injective hφ
    (isCompact_slab δ) fun p hp => h0 p (le_of_lt (not_le.1 fun h => hp (mem_slab h)))

omit [CompactSpace M] [T2Space M] in
theorem contMDiff_collarDepth : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
    fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => halfLineCoord p.1 :=
  Manifold.contMDiff_halfLineCoord.comp contMDiff_fst

theorem contMDiff_depth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ C.depth :=
  C.contMDiff_lift (δ := 4)
    (((contDiff_depthBump 4).contMDiff.comp contMDiff_collarDepth).mul contMDiff_collarDepth)
    fun p hp => by rw [depthBump_eq_zero (by norm_num) hp, zero_mul]

theorem contMDiff_coord : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ C.coord :=
  C.contMDiff_lift (δ := 4) (((contDiff_depthBump 4).contMDiff.comp contMDiff_collarDepth).mul
    (C.contMDiff_coordinate.comp contMDiff_snd))
    fun p hp => by rw [depthBump_eq_zero (by norm_num) hp, zero_mul]

theorem contMDiff_cutoff {δ : ℝ} (hδ : 0 < δ) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (C.cutoff δ) :=
  C.contMDiff_lift (δ := δ) ((contDiff_depthBump δ).contMDiff.comp contMDiff_collarDepth)
    fun _ hp => depthBump_eq_zero hδ hp

theorem cutoff_mem_Icc (δ : ℝ) (q : M) : C.cutoff δ q ∈ Icc (0 : ℝ) 1 := by
  by_cases h : q ∈ range C.collar
  · obtain ⟨p, rfl⟩ := h
    rw [cutoff, lift_apply]
    exact depthBump_mem_Icc _ _
  · rw [cutoff, lift_of_notMem C _ h]
    simp

theorem depth_apply {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M}
    (hp : halfLineCoord p.1 ≤ 2) : C.depth (C.collar p) = halfLineCoord p.1 := by
  rw [depth, lift_apply, depthBump_eq_one (by norm_num) (by linarith), one_mul]

theorem coord_apply {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M}
    (hp : halfLineCoord p.1 ≤ 2) : C.coord (C.collar p) = C.coordinate p.2 := by
  rw [coord, lift_apply, depthBump_eq_one (by norm_num) (by linarith), one_mul]

theorem depth_boundary (y : (𝓡∂ 3).boundary M) : C.depth y = 0 := by
  conv_lhs => rw [← C.apply_zero y]
  rw [C.depth_apply (by simp)]
  simp

theorem coord_boundary (y : (𝓡∂ 3).boundary M) : C.coord y = C.coordinate y := by
  conv_lhs => rw [← C.apply_zero y]
  exact C.coord_apply (by simp)

theorem cutoff_eventuallyEq_one {δ : ℝ} (hδ : 0 < δ) {q : M} (hq : q ∈ C.strip (δ / 2)) :
    C.cutoff δ =ᶠ[𝓝 q] fun _ => 1 := by
  have ho : IsOpen (C.strip (δ / 2)) := C.isOpenEmbedding.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  filter_upwards [ho.mem_nhds hq]
  rintro _ ⟨p, hp, rfl⟩
  rw [cutoff, lift_apply, depthBump_eq_one hδ (le_of_lt hp)]

theorem isOpen_strip (δ : ℝ) : IsOpen (C.strip δ) :=
  C.isOpenEmbedding.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)

theorem boundary_subset_strip {δ : ℝ} (hδ : 0 < δ) : (𝓡∂ 3).boundary M ⊆ C.strip δ := fun q hq =>
  ⟨(halfLineMk 0, ⟨q, hq⟩), show halfLineCoord (halfLineMk 0) < δ by simpa using hδ,
    C.apply_zero ⟨q, hq⟩⟩

/-- The strips are neighbourhoods of the boundary. -/
theorem eventually_mem_strip {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), q ∈ C.strip δ :=
  (C.isOpen_strip δ).mem_nhdsSet.2 (C.boundary_subset_strip hδ)

/-- What holds near the boundary holds on a strip. -/
theorem exists_strip {p : M → Prop} (hp : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), p q) :
    ∃ δ > 0, ∀ q ∈ C.strip δ, p q := by
  obtain ⟨U, hU, hbU, hUp⟩ := mem_nhdsSet_iff_exists.1 hp
  have := compactSpace_boundary (M := M)
  obtain ⟨δ, hδ, hin⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hU.preimage C.isLocalDiffeomorph.contMDiff.continuous) fun y => by
      show C.collar _ ∈ U
      rw [C.apply_zero]
      exact hbU y.2
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hUp (hin r hr)

/-- A point of a shallow strip at depth zero is on the boundary, the others are interior. -/
theorem depth_eq_zero_iff {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M}
    (hp : halfLineCoord p.1 ≤ 2) :
    C.depth (C.collar p) = 0 ↔ C.collar p ∈ (𝓡∂ 3).boundary M := by
  rw [C.depth_apply hp]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, y⟩ := p
    obtain rfl : r = halfLineMk 0 := Manifold.halfLine_ext (by simpa using h)
    rw [C.apply_zero]
    exact y.2
  · by_contra h0
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (C.mem_interior p.1 p.2 ((Manifold.halfLineCoord_nonneg _).lt_of_ne' h0)) h

/-- The three kinds of boundary points: beyond the upper edge, beyond the lower one, and in an
annulus. -/
theorem coord_cases (hT : γ.tori = ∅) (y : (𝓡∂ 3).boundary M) :
    (1 < C.coordinate y ∧ (y : M) ∈ γ.rPlus \ γ.annuli) ∨
      (C.coordinate y < -1 ∧ (y : M) ∈ γ.rMinus \ γ.annuli) ∨
      ∃ i z t, t ∈ Icc (-1 : ℝ) 1 ∧ γ.collarToBoundary i (z, t) = y ∧ C.coordinate y = t := by
  by_cases hA : (y : M) ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, h⟩ := mem_iUnion.1 hA
    obtain rfl : γ.collarToBoundary i (z, t) = y := Subtype.ext h
    refine Or.inr (Or.inr ⟨i, z, t, ht, rfl, ?_⟩)
    rw [C.coordinate_collar, Profile.saturate_of_abs_le]
    exact (abs_le.2 ⟨ht.1, ht.2⟩).trans (by norm_num)
  · have h := γ.boundary_eq.subset y.2
    rw [hT, union_empty] at h
    rcases h with (h | h) | h
    · exact Or.inl ⟨C.one_lt y ⟨h, hA⟩, h, hA⟩
    · exact Or.inr (Or.inl ⟨C.lt_neg_one y ⟨h, hA⟩, h, hA⟩)
    · obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 h
      exact absurd (show (y : M) ∈ γ.annuli from
        Set.mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, hpy⟩) hA

variable {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}

/-- At the boundary the first coordinate of a vector is a positive multiple of its rate of
depth. -/
theorem exists_apply_zero_eq (y : (𝓡∂ 3).boundary M) :
    ∃ A > 0, @id (EuclideanSpace ℝ (Fin 3)) (w y) 0 = A * rate w C.depth y := by
  obtain ⟨hA, hB⟩ := apply_zero_collar_velocity_pos C.isLocalDiffeomorph C.apply_zero y
  set p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M := (halfLineMk 0, y)
  have hy : C.collar p = y := C.apply_zero y
  let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) C.collar p
  refine ⟨(D (halfLineInward, 0)) 0, hA, ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2),
      D v = @id (EuclideanSpace ℝ (Fin 3)) (w (C.collar p)) :=
    ((C.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).surjective (w (C.collar p))
  have hev : C.depth ∘ C.collar =ᶠ[𝓝 p] fun r => halfLineCoord r.1 := by
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord p.1 < (2 : ℝ) by simp [p])] with r hr
    exact C.depth_apply (le_of_lt hr)
  have hX : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun r : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => halfLineCoord r.1) p
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin 2)))) :=
    (Manifold.hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst p)
  have hchain := mfderiv_comp_apply p ((C.contMDiff_depth _).mdifferentiableAt (by simp))
    ((C.isLocalDiffeomorph.contMDiff p).mdifferentiableAt (by simp)) v
  rw [hev.mfderiv_eq, hX.mfderiv] at hchain
  have hr : rate w C.depth y = v.1 0 := by
    rw [← hy]
    refine Eq.trans ?_ hchain.symm
    exact (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) C.depth (C.collar p)) hv).symm
  rw [hr, ← hy]
  show @id (EuclideanSpace ℝ (Fin 3)) (w (C.collar p)) 0 = _
  rw [show @id (EuclideanSpace ℝ (Fin 3)) (w (C.collar p)) = D v from hv.symm]
  have hv₁ : v = v.1 0 • ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) +
      (0, v.2) := by
    refine Prod.ext ?_ (by simp)
    ext k
    fin_cases k
    simp [halfLineInward]
  conv_lhs => rw [hv₁, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
    show (D (0, v.2)) 0 = 0 from hB v.2, add_zero,
    smul_eq_mul]
  ring

/-- The rate of depth is negative beyond the upper edge and positive beyond the lower one; on the
annuli it vanishes and the coordinate increases. -/
theorem rate_cases (hT : γ.tori = ∅) (hbv : ∀ q, γ.IsBoundaryVector q (w q))
    (y : (𝓡∂ 3).boundary M) :
    (1 < C.coordinate y ∧ rate w C.depth y < 0) ∨
      (C.coordinate y < -1 ∧ 0 < rate w C.depth y) ∨
      (|C.coordinate y| ≤ 1 ∧ rate w C.depth y = 0 ∧ 0 < rate w C.coord y) := by
  obtain ⟨A, hA, hw⟩ := C.exists_apply_zero_eq (w := w) y
  rcases C.coord_cases hT y with ⟨hlt, hy⟩ | ⟨hlt, hy⟩ | ⟨i, z, t, ht, rfl, hct⟩
  · refine Or.inl ⟨hlt, ?_⟩
    have h : @id (EuclideanSpace ℝ (Fin 3)) (w y) 0 < 0 :=
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbv y).1 hy)).2
    rw [hw] at h
    exact (pos_iff_neg_of_mul_neg h).1 hA
  · refine Or.inr (Or.inl ⟨hlt, ?_⟩)
    have h : -(@id (EuclideanSpace ℝ (Fin 3)) (w y) 0) < 0 :=
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbv y).2.1 hy)).2
    rw [hw, neg_lt_zero] at h
    exact pos_of_mul_pos_right h hA.le
  · refine Or.inr (Or.inr ⟨by rw [hct]; exact abs_le.2 ⟨ht.1, ht.2⟩, ?_⟩)
    obtain ⟨r, hr, hwr⟩ := (hbv (γ.collar i (z, t))).2.2 i z t ht rfl
    have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t :=
      ((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)
    have key : ∀ (φ : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ → ∀ d : ℝ,
        HasDerivAt (fun s : ℝ => φ (γ.collar i (z, s))) d t →
        rate w φ (γ.collarToBoundary i (z, t)) = r * d := by
      intro φ hφ d hd
      have h := mfderiv_comp_apply t ((hφ _).mdifferentiableAt (by simp)) hcurve (1 : ℝ)
      rw [mfderiv_eq_fderiv] at h
      have hd' : fderiv ℝ (fun s : ℝ => φ (γ.collar i (z, s))) t (1 : ℝ) = d := by
        rw [hd.hasFDerivAt.fderiv]; simp
      show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (γ.collar i (z, t)) (w (γ.collar i (z, t))) = r * d
      refine Eq.trans (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ (γ.collar i (z, t))) hwr) ?_
      exact (map_smul _ _ _).trans (congrArg (r * ·) (h.symm.trans hd'))
    constructor
    · rw [key C.depth C.contMDiff_depth 0, mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => C.depth_boundary (γ.collarToBoundary i (z, s)))
    · rw [key C.coord C.contMDiff_coord 1, mul_one]
      · exact hr
      refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show -(3 / 2 : ℝ) < t by linarith [ht.1])
        (show t < 3 / 2 by linarith [ht.2])] with s hs
      refine (C.coord_boundary (γ.collarToBoundary i (z, s))).trans ?_
      rw [C.coordinate_collar]
      exact Profile.saturate_of_abs_le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)

/-- The product of the coordinate and the rate of depth is nowhere positive on the boundary. -/
theorem coord_mul_rate_nonpos (hT : γ.tori = ∅) (hbv : ∀ q, γ.IsBoundaryVector q (w q))
    (y : (𝓡∂ 3).boundary M) : C.coordinate y * rate w C.depth y ≤ 0 := by
  rcases C.rate_cases hT hbv y with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨-, h', -⟩
  · exact (mul_neg_of_pos_of_neg (by linarith) h').le
  · exact (mul_neg_of_neg_of_pos (by linarith) h').le
  · rw [h', mul_zero]

/-- A smooth function changes at most linearly in depth from its values on the boundary. -/
theorem exists_bound {φ : M → ℝ} (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ L, 0 ≤ L ∧ ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M, halfLineCoord p.1 ≤ 2 →
      |φ (C.collar p) - φ p.2| ≤ L * halfLineCoord p.1 := by
  set ψ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → ℝ := φ ∘ C.collar
  have hψ : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ ψ :=
    hφ.comp C.isLocalDiffeomorph.contMDiff
  set dψ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → ℝ := fun p =>
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ψ p
      ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
  have hd : Continuous dψ := ContMDiff.continuous (I := (𝓡∂ 1).prod (𝓡 2)) (I' := 𝓘(ℝ, ℝ))
    (n := ∞) fun p => Manifold.contMDiffAt_mfderiv_apply (hψ p)
      ((Manifold.contMDiff_halfLineInward_prod (J := 𝓡 2)) p)
  have := compactSpace_boundary (M := M)
  obtain ⟨L, hL⟩ := (isCompact_slab (M := M) 2).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun ⟨r, y⟩ hr => ?_⟩
  set x := halfLineCoord r
  have hr' : halfLineMk x = r := Manifold.halfLineMk_coord r
  have hder : ∀ s ∈ Ioo 0 x, HasDerivAt (fun s => ψ (halfLineMk s, y))
      (dψ (halfLineMk s, y)) s := by
    intro s hs
    have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk s
        (ContinuousLinearMap.toSpanSingleton ℝ halfLineInward) := by
      refine ⟨Manifold.continuous_halfLineMk.continuousAt, ?_⟩
      have h : HasFDerivAt (fun u : ℝ => u • halfLineInward)
          (ContinuousLinearMap.toSpanSingleton ℝ halfLineInward) s :=
        ((hasDerivAt_id s).smul_const halfLineInward).hasFDerivAt.congr_fderiv (by ext; simp)
      refine (h.congr_of_eventuallyEq ?_).hasFDerivWithinAt
      filter_upwards [lt_mem_nhds hs.1] with u hu
      simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
      ext k
      fin_cases k
      simp [halfLineMk, halfLineInward, max_eq_left hu.le]
    have hp := hl.prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) y s)
    have h := ((hψ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hp
    have h' : HasDerivAt (fun s => ψ (halfLineMk s, y)) _ s :=
      HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) (hasMFDerivAt_iff_hasFDerivAt.1 h)
    refine h'.congr_deriv ?_
    show mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ψ (halfLineMk s, y)
      (((1 : ℝ) • halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ψ (halfLineMk s, y)
          ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    exact congrArg _ (Prod.ext (one_smul ℝ halfLineInward) rfl)
  have hcont : ContinuousOn (fun s => ψ (halfLineMk s, y)) (Icc 0 x) :=
    (hψ.continuous.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)).continuousOn
  rcases (Manifold.halfLineCoord_nonneg r).eq_or_lt with h0 | h0
  · obtain rfl : r = halfLineMk 0 := Manifold.halfLine_ext (by simpa using h0.symm)
    rw [C.apply_zero, sub_self, abs_zero]
    exact mul_nonneg (le_max_right _ _) (Manifold.halfLineCoord_nonneg _)
  · obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope (fun s => ψ (halfLineMk s, y))
      (fun s => dψ (halfLineMk s, y)) h0 hcont hder
    have hb : ‖dψ (halfLineMk s, y)‖ ≤ L := hL _ (mem_slab (by
      rw [Manifold.halfLineCoord_mk_of_nonneg hs.1.le]
      linarith [hs.2, show x ≤ 2 from hr]))
    have he : φ (C.collar (r, y)) - φ y = dψ (halfLineMk s, y) * x := by
      rw [hs', sub_zero, div_mul_cancel₀ _ (ne_of_gt h0), hr']
      simp [ψ, C.apply_zero]
    show |φ (C.collar (r, y)) - φ y| ≤ max L 0 * x
    rw [he, abs_mul, abs_of_pos (show (0 : ℝ) < x from h0)]
    exact mul_le_mul_of_nonneg_right (hb.trans (le_max_left _ _)) h0.le

end SideCollar

end Sutured.Moves
