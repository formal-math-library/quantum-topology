/-
The surface bounding a tube of a knot with tunnels.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.FloerAnalysis.SURG.TunnelModelSurface
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm
import Canon.Lemmas.Knot.TubeBoundary

/-!
# The surface of a tube with tunnels

The closed tube of a knot with tunnels is bounded by the boundary torus without the feet of the
tunnels, together with the sides of the tunnels. It is the Heegaard surface of all fillings of the
knot at once.

## Main definitions and results

* `FloerAnalysis.Surgery.tunnelBody`, `FloerAnalysis.Surgery.tunnelExterior`: the two sides.
* `FloerAnalysis.Surgery.frontier_tunnelBody`: their common surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold3 Manifold3.TunnelFilling

noncomputable section

namespace FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φ : Fin t → E3 → Y}

/-- The closed tube with its tunnels. -/
def tunnelBody (T : Knot.Tube K) (φ : Fin t → E3 → Y) : Set Y :=
  T.closedTube ∪ ⋃ i, φ i '' tunnelModel

/-- The closure of the complement of the tube with its tunnels. -/
def tunnelExterior (T : Knot.Tube K) (φ : Fin t → E3 → Y) : Set Y :=
  closure (tunnelBody T φ)ᶜ

variable (hφ : IsTunnelCharts T.closedTube φ)

include hφ

/-- A chart of a tunnel is continuous. -/
theorem continuous_chart (i : Fin t) : Continuous (φ i) :=
  (hφ.1 i).1.contMDiff.continuous

/-- A chart of a tunnel is an open embedding. -/
theorem isOpenEmbedding_chart (i : Fin t) : Topology.IsOpenEmbedding (φ i) :=
  .of_continuous_injective_isOpenMap (continuous_chart hφ i) (hφ.1 i).2
    (hφ.1 i).1.isLocalHomeomorph.isOpenMap

/-- The body in terms of the pieces between the planes of the feet. -/
theorem tunnelBody_eq : tunnelBody T φ = T.closedTube ∪ ⋃ i, φ i '' tunnelPiece :=
  union_tunnelModel_eq hφ.2.2

/-- The body is read in a chart as the model. -/
theorem preimage_tunnelBody (i : Fin t) : φ i ⁻¹' tunnelBody T φ = tunnelModel := by
  ext q
  simp only [tunnelBody, mem_preimage, mem_union, mem_iUnion, mem_image]
  constructor
  · rintro (h | ⟨j, x, hx, hxq⟩)
    · have h' : q ∈ φ i ⁻¹' T.closedTube := h
      rw [hφ.2.2 i] at h'
      rw [tunnelModel_eq]
      exact Or.inl h'
    · rcases eq_or_ne j i with rfl | hne
      · rwa [← (hφ.1 j).2 hxq]
      · exact absurd ⟨⟨x, hxq⟩, mem_range_self q⟩ fun hh =>
          (hφ.2.1 hne).le_bot (show φ i q ∈ range (φ j) ∩ range (φ i) from hh)
  · exact fun h => Or.inr ⟨i, q, h, rfl⟩

/-- The boundary torus is read in a chart as the two planes of the feet. -/
theorem preimage_boundaryTorus (i : Fin t) :
    φ i ⁻¹' T.boundaryTorus 0 = {q | |q 2| = 1} := by
  have ho : φ i ⁻¹' T.openTube = {q | 1 < |q 2|} := by
    refine subset_antisymm (fun q hq => ?_) (fun q (hq : 1 < |q 2|) => ?_)
    · have h1 : q ∈ φ i ⁻¹' T.closedTube := T.closedTube_eq ▸ Or.inl hq
      rw [hφ.2.2 i] at h1
      rw [mem_ofPred_eq] at h1
      refine lt_of_le_of_ne h1 fun heq => ?_
      have htend : Tendsto (fun s : ℝ => s • q) (𝓝[<] 1) (𝓝 q) :=
        ((continuous_id.smul continuous_const).tendsto' 1 q (one_smul ℝ q)).mono_left
          nhdsWithin_le_nhds
      obtain ⟨s, hs, hs1, hs0⟩ := ((htend.eventually
        ((continuous_chart hφ i).continuousAt.preimage_mem_nhds
          (T.isOpen_openTube.mem_nhds hq))).and (eventually_mem_nhdsWithin.and
        ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
      have h2 : s • q ∈ φ i ⁻¹' T.closedTube := T.closedTube_eq ▸ Or.inl hs
      rw [hφ.2.2 i, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs0,
        ← heq, mul_one] at h2
      exact not_lt.2 h2 hs1
    · have hopen : IsOpen {x : E3 | 1 < |x 2|} := isOpen_lt continuous_const (by fun_prop)
      have hsub : φ i '' {x : E3 | 1 < |x 2|} ⊆ T.closedTube := by
        rintro _ ⟨x, hx, rfl⟩
        exact (hφ.2.2 i ▸ (le_of_lt hx : (1 : ℝ) ≤ |x 2|) : x ∈ φ i ⁻¹' T.closedTube)
      exact T.interior_closedTube ▸ interior_maximal hsub
        ((isOpenEmbedding_chart hφ i).isOpenMap _ hopen) (mem_image_of_mem _ hq)
  ext q
  constructor
  · intro hq
    have h1 : q ∈ φ i ⁻¹' T.closedTube := T.closedTube_eq ▸ Or.inr (mem_iUnion.2 ⟨0, hq⟩)
    rw [hφ.2.2 i] at h1
    refine le_antisymm (not_lt.1 fun hlt => ?_) h1
    have h2 : q ∈ φ i ⁻¹' T.openTube := ho.symm ▸ hlt
    exact T.boundaryTorus_subset_exterior 0 hq h2
  · intro (hq : |q 2| = 1)
    have h1 : q ∈ φ i ⁻¹' T.closedTube := (hφ.2.2 i).symm ▸ hq.ge
    rw [mem_preimage, T.closedTube_eq] at h1
    rcases h1 with h1 | h1
    · have h2 : q ∈ {x : E3 | 1 < |x 2|} := ho ▸ h1
      exact absurd hq (ne_of_gt h2)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      rwa [Subsingleton.elim j 0] at hj

/-- The surface is read in a chart as the boundary of the model. -/
theorem preimage_frontier_tunnelBody (i : Fin t) :
    φ i ⁻¹' frontier (tunnelBody T φ) = tunnelSide ∪ ({q | |q 2| = 1} \ tunnelFeet) := by
  rw [(isOpenEmbedding_chart hφ i).isOpenMap.preimage_frontier_eq_frontier_preimage
    (continuous_chart hφ i), preimage_tunnelBody hφ, frontier_tunnelModel]

/-- Membership in a union of images of one set under the charts, read in one chart. -/
theorem mem_iUnion_image_iff {i : Fin t} {q : E3} {A : Set E3} :
    φ i q ∈ ⋃ j, φ j '' A ↔ q ∈ A := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩⟩
  obtain ⟨j, x, hx, hxq⟩ := mem_iUnion.1 h
  rcases eq_or_ne j i with rfl | hne
  · rwa [← (hφ.1 j).2 hxq]
  · exact absurd (show φ i q ∈ range (φ j) ∩ range (φ i) from ⟨⟨x, hxq⟩, mem_range_self q⟩)
      fun hh => (hφ.2.1 hne).le_bot hh

variable [T2Space Y]

/-- The tube with its tunnels is compact. -/
theorem isCompact_tunnelBody : IsCompact (tunnelBody T φ) := by
  have hcyl : IsCompact (tunnelModel ∩ {q : E3 | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1}) := by
    refine IsCompact.inter_left ?_ isClosed_tunnelModel
    refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
      ((isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)) fun y hy => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
      Fin.sum_univ_three]
    have h := (sq_le_one_iff_abs_le_one _).2 hy.2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [hy.1]
  have h : tunnelBody T φ =
      T.closedTube ∪ ⋃ i, φ i '' (tunnelModel ∩ {q | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1}) := by
    refine subset_antisymm ?_ ?_
    · rw [tunnelBody_eq hφ]
      exact union_subset_union_right _ (iUnion_mono fun i => image_mono fun q hq =>
        ⟨hq.1, (sq_add_sq_lt_one_of_mem_tunnelPiece hq).le, le_of_lt hq.2⟩)
    · exact union_subset_union_right _ (iUnion_mono fun i => image_mono inter_subset_left)
  rw [h]
  exact T.isCompact_closedTube.union (isCompact_iUnion fun i => hcyl.image (continuous_chart hφ i))

/-- **The surface of a tube with tunnels**: the boundary torus without the feet, and the sides of
the tunnels. -/
theorem frontier_tunnelBody :
    frontier (tunnelBody T φ) =
      (T.boundaryTorus 0 \ ⋃ i, φ i '' tunnelFeet) ∪ ⋃ i, φ i '' tunnelSide := by
  ext y
  by_cases hy : ∃ i, y ∈ range (φ i)
  · obtain ⟨i, q, rfl⟩ := hy
    have hside : φ i q ∈ ⋃ j, φ j '' tunnelSide ↔ q ∈ tunnelSide :=
      mem_iUnion_image_iff hφ
    have hfeet : φ i q ∈ ⋃ j, φ j '' tunnelFeet ↔ q ∈ tunnelFeet :=
      mem_iUnion_image_iff hφ
    rw [mem_union, Set.mem_sdiff, hside, hfeet, ← mem_preimage, preimage_frontier_tunnelBody hφ,
      ← mem_preimage (f := φ i) (s := T.boundaryTorus 0), preimage_boundaryTorus hφ, mem_union,
      Set.mem_sdiff]
    exact or_comm
  · rw [not_exists] at hy
    have hcl : y ∉ ⋃ i, φ i '' (tunnelModel ∩ {q | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1}) := by
      simp only [mem_iUnion, not_exists]
      exact fun i hi => hy i (image_subset_range _ _ hi)
    have hout : y ∈ frontier (tunnelBody T φ) ↔ y ∈ frontier T.closedTube := by
      have hopen : ∀ᶠ x in 𝓝 y,
          x ∉ ⋃ i, φ i '' (tunnelModel ∩ {q | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1}) := by
        refine (IsCompact.isClosed (isCompact_iUnion fun i => ?_)).isOpen_compl.mem_nhds hcl
        refine IsCompact.image ?_ (continuous_chart hφ i)
        refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
          (isClosed_tunnelModel.inter
            ((isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop)
              continuous_const).inter
              (isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)))
          fun y hy => ?_
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
          Fin.sum_univ_three]
        have h := (sq_le_one_iff_abs_le_one _).2 hy.2.2
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [hy.2.1]
      have heq : ∀ᶠ x in 𝓝 y, x ∈ tunnelBody T φ ↔ x ∈ T.closedTube := by
        filter_upwards [hopen] with x hx
        refine ⟨fun h => ?_, fun h => Or.inl h⟩
        rw [tunnelBody_eq hφ] at h
        refine h.resolve_right fun h => hx ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        obtain ⟨q, hq, rfl⟩ := hi
        exact mem_iUnion.2
          ⟨i, q, ⟨hq.1, (sq_add_sq_lt_one_of_mem_tunnelPiece hq).le, le_of_lt hq.2⟩, rfl⟩
      simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently,
        mem_compl_iff]
      exact and_congr (frequently_congr heq)
        (frequently_congr (heq.mono fun x hx => not_congr hx))
    have hno : ∀ A : Set E3, y ∉ ⋃ i, φ i '' A := fun A h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hy i (image_subset_range _ _ hi)
    rw [hout, T.frontier_closedTube, mem_union, Set.mem_sdiff]
    simp only [hno, not_false_eq_true, and_true, or_false, mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ => Subsingleton.elim j 0 ▸ hj, fun h => ⟨0, h⟩⟩

/-- The exterior meets the body in their common surface. -/
theorem tunnelExterior_inter_tunnelBody :
    tunnelExterior T φ ∩ tunnelBody T φ = frontier (tunnelBody T φ) := by
  rw [tunnelExterior, frontier_eq_closure_inter_closure,
    (isCompact_tunnelBody hφ).isClosed.closure_eq, inter_comm]

/-- The tube with its tunnels is the closure of its interior. -/
theorem closure_interior_tunnelBody : closure (interior (tunnelBody T φ)) = tunnelBody T φ := by
  refine ((closure_mono interior_subset).trans
    (isCompact_tunnelBody hφ).isClosed.closure_eq.le).antisymm (union_subset ?_ ?_)
  · rw [← T.closure_openTube, ← T.interior_closedTube]
    exact closure_mono (interior_mono subset_union_left)
  · refine iUnion_subset fun i => ?_
    rw [← closure_interior_tunnelModel]
    refine (image_closure_subset_closure_image (continuous_chart hφ i)).trans (closure_mono ?_)
    refine interior_maximal ?_ ((isOpenEmbedding_chart hφ i).isOpenMap _ isOpen_interior)
    exact (image_mono interior_subset).trans
      ((subset_iUnion (fun j => φ j '' tunnelModel) i).trans subset_union_right)

/-- The exterior of the tube with its tunnels has the same boundary. -/
theorem frontier_tunnelExterior : frontier (tunnelExterior T φ) = frontier (tunnelBody T φ) := by
  rw [tunnelExterior, frontier_eq_closure_inter_closure, closure_closure, ← interior_compl,
    compl_compl, closure_interior_tunnelBody hφ, ← tunnelExterior_inter_tunnelBody hφ,
    tunnelExterior]

omit [T2Space Y] hφ in
/-- The body and the exterior cover the manifold. -/
theorem tunnelBody_union_tunnelExterior : tunnelBody T φ ∪ tunnelExterior T φ = univ :=
  eq_univ_of_univ_subset
    ((union_compl_self _).ge.trans (union_subset_union_right _ subset_closure))

omit hφ in
/-- The exterior lies in the complement of the knot. -/
theorem tunnelExterior_subset_complement : tunnelExterior T φ ⊆ K.complement := by
  refine Subset.trans (closure_minimal ?_ T.isClosed_exterior)
    fun y hy => SurgeryData.exterior_subset_complement T hy
  exact compl_subset_compl.2 ((T.closedTube_eq ▸ subset_union_left).trans subset_union_left)

end FloerAnalysis.Surgery
