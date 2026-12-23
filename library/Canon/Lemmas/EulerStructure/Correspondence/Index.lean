/-
The index of a smooth vector field at a nondegenerate zero, and the signed number of zeros.
-/
import Canon.Lemmas.EulerStructure.Correspondence.HopfExtension
import Canon.Lemmas.EulerStructure.Correspondence.SignSum
import Canon.Lemmas.Manifold.TangentExtension
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The index of a vector field at a nondegenerate zero

A vector field on a manifold is read in a chart.  At a zero in the interior of the manifold its
derivative in the chart has a determinant which does not depend on the chart; the zero is
nondegenerate when the determinant does not vanish, and the index of the field there is its sign.

## Main definitions

* `VectorFieldTrace.fieldIn`: a vector field read in the preferred chart at a point.
* `VectorFieldTrace.index`: the index.

## Main results

* `VectorFieldTrace.det_fderiv_fieldIn_eq`: independence of the chart.
-/

open Set Filter Bundle
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The sign of a nonzero number, as an integer, is not zero. -/
theorem coe_sign_ne_zero {a : ℝ} (h : a ≠ 0) : (SignType.sign a : ℤ) ≠ 0 := by
  rcases h.lt_or_gt with h | h <;> simp [h]

/-- A point in the source of a preferred chart is an interior point exactly when the chart sends
it to an interior point of its target. -/
theorem isInteriorPoint_iff_extChartAt [IsManifold I 1 M] {c x : M}
    (hx : x ∈ (extChartAt I c).source) :
    I.IsInteriorPoint x ↔ extChartAt I c x ∈ interior (extChartAt I c).target := by
  rw [extChartAt_source] at hx
  exact I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H c) hx

variable [IsManifold I 1 M]

/-- The vector field `w` on `M` read in the preferred chart at `c`. -/
def fieldIn (c : M) (w : ∀ x : M, TangentSpace I x) (y : E) : E :=
  tangentCoordChange I ((extChartAt I c).symm y) c ((extChartAt I c).symm y)
    (w ((extChartAt I c).symm y))

variable {I} {c : M} {w w' : ∀ x : M, TangentSpace I x} {x : M} {y : E}

theorem fieldIn_extChartAt (hx : x ∈ (extChartAt I c).source) :
    fieldIn I c w (extChartAt I c x) = tangentCoordChange I x c x (w x) := by
  rw [fieldIn, (extChartAt I c).left_inv hx]

/-- The field read in a chart at its centre. -/
theorem fieldIn_self : fieldIn I x w (extChartAt I x x) = w x :=
  (fieldIn_extChartAt (mem_extChartAt_source x)).trans
    (tangentCoordChange_self (mem_extChartAt_source x))

/-- A change of coordinates is injective. -/
theorem tangentCoordChange_injective {a b : M}
    (h : x ∈ (extChartAt I a).source ∩ (extChartAt I b).source) :
    Function.Injective (tangentCoordChange I a b x) := fun v v' hv => by
  have := congrArg (tangentCoordChange I b a x) hv
  rwa [tangentCoordChange_comp ⟨h, h.1⟩, tangentCoordChange_comp ⟨h, h.1⟩,
    tangentCoordChange_self h.1, tangentCoordChange_self h.1] at this

theorem fieldIn_eq_zero_iff (hx : x ∈ (extChartAt I c).source) :
    fieldIn I c w (extChartAt I c x) = 0 ↔ w x = 0 := by
  rw [fieldIn_extChartAt hx]
  exact map_eq_zero_iff _ (tangentCoordChange_injective ⟨mem_extChartAt_source x, hx⟩)

/-- A smooth vector field read in a chart is smooth at the interior points. -/
theorem contDiffAt_fieldIn [IsManifold I ∞ M]
    (hx : x ∈ (extChartAt I c).source) (hi : I.IsInteriorPoint x)
    (hw : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) x) :
    ContDiffAt ℝ ∞ (fieldIn I c w) (extChartAt I c x) := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) c).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  have h1 := ((trivializationAt E (TangentSpace I) c).contMDiffAt_section_iff hx').1 hw
  have h2 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I c).symm (extChartAt I c x) :=
    (contMDiffOn_extChartAt_symm c).contMDiffAt
      (mem_interior_iff_mem_nhds.1 ((isInteriorPoint_iff_extChartAt I hx).1 hi))
  rw [← (extChartAt I c).left_inv hx] at h1
  exact (h1.comp (extChartAt I c x) h2).contDiffAt

/-- **Independence of the chart.**  At a zero of a vector field in the interior, the determinant
of its derivative is the same in all charts. -/
theorem det_fderiv_fieldIn_eq {d : M} (hc : x ∈ (extChartAt I c).source)
    (hd : x ∈ (extChartAt I d).source) (hi : I.IsInteriorPoint x) (h0 : w x = 0)
    (hw : DifferentiableAt ℝ (fieldIn I d w) (extChartAt I d x)) :
    (fderiv ℝ (fieldIn I c w) (extChartAt I c x)).det =
      (fderiv ℝ (fieldIn I d w) (extChartAt I d x)).det := by
  set y := extChartAt I c x with hy
  have hyi : y ∈ interior (extChartAt I c).target := (isInteriorPoint_iff_extChartAt I hc).1 hi
  have hyr : range I ∈ 𝓝 y := mem_of_superset (mem_interior_iff_mem_nhds.1 hyi)
    (extChartAt_target_subset_range c)
  have hsx : (extChartAt I c).symm y = x := (extChartAt I c).left_inv hc
  -- the change of coordinates
  have hτ : HasFDerivAt (extChartAt I d ∘ (extChartAt I c).symm) (tangentCoordChange I c d x) y :=
    (hasFDerivWithinAt_tangentCoordChange ⟨hc, hd⟩).hasFDerivAt hyr
  have hcs : ContinuousAt (extChartAt I c).symm y :=
    continuousAt_extChartAt_symm'' (interior_subset hyi)
  have hA : ContinuousAt (fun z => tangentCoordChange I d c ((extChartAt I c).symm z)) y := by
    have h := (continuousOn_tangentCoordChange d c).continuousAt (x := x)
      (inter_mem ((isOpen_extChartAt_source (I := I) d).mem_nhds hd)
        ((isOpen_extChartAt_source (I := I) c).mem_nhds hc))
    exact ContinuousAt.comp (by rwa [hsx]) hcs
  have hg : HasFDerivAt (fieldIn I d w ∘ (extChartAt I d ∘ (extChartAt I c).symm))
      ((fderiv ℝ (fieldIn I d w) (extChartAt I d x)).comp (tangentCoordChange I c d x)) y := by
    refine HasFDerivAt.comp y ?_ hτ
    rw [Function.comp_apply, hsx]
    exact hw.hasFDerivAt
  have key := EulerVect.hasFDerivAt_clm_apply hA hg (by
    rw [Function.comp_apply, Function.comp_apply, hsx]
    exact (fieldIn_eq_zero_iff hd).2 h0)
  have heq : fieldIn I c w =ᶠ[𝓝 y] fun z => tangentCoordChange I d c ((extChartAt I c).symm z)
      ((fieldIn I d w ∘ (extChartAt I d ∘ (extChartAt I c).symm)) z) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hyi, hcs.preimage_mem_nhds
      (hsx ▸ (isOpen_extChartAt_source (I := I) d).mem_nhds hd)] with z hz hz'
    have h1 := (extChartAt I c).map_target hz
    simp only [Function.comp_apply]
    rw [fieldIn_extChartAt hz']
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hz'⟩, h1⟩).symm
  rw [(key.congr_of_eventuallyEq heq).fderiv, hsx]
  have hinv : (tangentCoordChange I d c x).comp (tangentCoordChange I c d x) =
      ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext fun v =>
    (tangentCoordChange_comp ⟨⟨hc, hd⟩, hc⟩).trans (tangentCoordChange_self hc)
  have hdet : ∀ A B : E →L[ℝ] E, (A.comp B).det = A.det * B.det := fun A B =>
    LinearMap.det_comp _ _
  have h1 : (tangentCoordChange I d c x).det * (tangentCoordChange I c d x).det = 1 := by
    rw [← hdet, hinv]
    exact LinearMap.det_id
  rw [hdet, hdet, mul_left_comm, h1, mul_one]

/-! ### Indices -/

open Classical in
variable (I) in
/-- The index of the vector field `w` at `x`: the sign of the determinant of its derivative in a
chart if `x` is a zero, and `0` otherwise. -/
def index (w : ∀ x : M, TangentSpace I x) (x : M) : ℤ :=
  if w x = 0 then SignType.sign (fderiv ℝ (fieldIn I x w) (extChartAt I x x)).det else 0

theorem index_eq_zero (h : w x ≠ 0) : index I w x = 0 := if_neg h

/-- The index at a zero, read in any chart. -/
theorem index_eq_sign (hc : x ∈ (extChartAt I c).source) (hi : I.IsInteriorPoint x)
    (h0 : w x = 0) (hw : DifferentiableAt ℝ (fieldIn I c w) (extChartAt I c x)) :
    index I w x = SignType.sign (fderiv ℝ (fieldIn I c w) (extChartAt I c x)).det := by
  rw [index, if_pos h0, det_fderiv_fieldIn_eq (mem_extChartAt_source x) hc hi h0 hw]

/-- The index depends only on the field near the point. -/
theorem index_congr (h : ∀ᶠ z in 𝓝 x, w z = w' z) :
    index I w x = index I w' x := by
  have h1 : fieldIn I x w =ᶠ[𝓝 (extChartAt I x x)] fieldIn I x w' := by
    have hc : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
      continuousAt_extChartAt_symm x
    rw [ContinuousAt, extChartAt_to_inv] at hc
    filter_upwards [hc.eventually h] with z hz
    rw [fieldIn, fieldIn, hz]
  rw [index, index, h1.fderiv_eq, h.self_of_nhds]

variable (I) in
/-- A regular field: a smooth vector field whose zeros are interior points of the manifold and
nondegenerate. -/
structure IsRegular [IsManifold I ∞ M] (w : ∀ x : M, TangentSpace I x) : Prop where
  contMDiff : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)
  isInteriorPoint : ∀ x, w x = 0 → I.IsInteriorPoint x
  index_ne_zero : ∀ x, w x = 0 → index I w x ≠ 0

section Regular

variable [IsManifold I ∞ M]

theorem IsRegular.contDiffAt (hw : IsRegular I w) (hc : x ∈ (extChartAt I c).source)
    (hi : I.IsInteriorPoint x) : ContDiffAt ℝ ∞ (fieldIn I c w) (extChartAt I c x) :=
  contDiffAt_fieldIn hc hi (hw.contMDiff x)

theorem IsRegular.index_eq_sign (hw : IsRegular I w) (hc : x ∈ (extChartAt I c).source)
    (h0 : w x = 0) :
    index I w x = SignType.sign (fderiv ℝ (fieldIn I c w) (extChartAt I c x)).det :=
  VectorFieldTrace.index_eq_sign hc (hw.isInteriorPoint x h0) h0
    ((hw.contDiffAt hc (hw.isInteriorPoint x h0)).differentiableAt (by simp))

theorem IsRegular.det_ne_zero (hw : IsRegular I w) (hc : x ∈ (extChartAt I c).source)
    (h0 : w x = 0) : (fderiv ℝ (fieldIn I c w) (extChartAt I c x)).det ≠ 0 := fun h => by
  have h1 := hw.index_eq_sign hc h0
  rw [h] at h1
  exact hw.index_ne_zero x h0 (by simpa using h1)

variable [FiniteDimensional ℝ E]

/-- The zeros of a regular field are isolated. -/
theorem IsRegular.eventually_ne_zero (hw : IsRegular I w) (x : M) :
    ∀ᶠ z in 𝓝[≠] x, w z ≠ 0 := by
  by_cases h0 : w x = 0
  · have hx := mem_extChartAt_source (I := I) x
    have hd := ((hw.contDiffAt hx (hw.isInteriorPoint x h0)).differentiableAt (by simp)).hasFDerivAt
    have h1 := hd.eventually_ne (c := 0) ⟨_, ((fderiv ℝ (fieldIn I x w)
      (extChartAt I x x)).toContinuousLinearEquivOfDetNeZero (hw.det_ne_zero hx h0)).antilipschitz⟩
    have hs : ∀ᶠ z in 𝓝[≠] x, z ∈ (extChartAt I x).source :=
      nhdsWithin_le_nhds (extChartAt_source_mem_nhds x)
    have h2 : Tendsto (extChartAt I x) (𝓝[≠] x) (𝓝[≠] extChartAt I x x) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(continuousAt_extChartAt x).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hs, self_mem_nhdsWithin] with z hz hz' h
      exact hz' ((extChartAt I x).injOn hz hx h)
    filter_upwards [h2.eventually h1, hs] with z hz hz' h
    exact hz ((fieldIn_eq_zero_iff hz').2 h)
  · exact nhdsWithin_le_nhds ((Manifold.isOpen_setOf_tangent_ne_zero (p := id)
      hw.contMDiff.continuous).mem_nhds h0)

/-- A regular field on a compact manifold has finitely many zeros. -/
theorem IsRegular.finite_zeros [CompactSpace M] (hw : IsRegular I w) : {x | w x = 0}.Finite := by
  have h : ∀ x : M, {z | z = x ∨ w z ≠ 0} ∈ 𝓝 x := fun x => by
    have h1 := eventually_nhdsWithin_iff.1 (hw.eventually_ne_zero x)
    filter_upwards [h1] with z hz
    exact or_iff_not_imp_left.2 hz
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun x _ => h x
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  exact (hxy.resolve_right fun h => h hx) ▸ hy

/-- **The sum of the indices.**  Two regular fields which agree off a compact set in the interior of
a chart have the same sum of indices. -/
theorem IsRegular.finsum_index_eq [CompactSpace M] [T2Space M] (hw : IsRegular I w)
    (hw' : IsRegular I w') {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt I c).source)
    (hKi : K ⊆ I.interior M) (h : ∀ x ∉ K, w x = w' x) :
    ∑ᶠ x, (index I w' x - index I w x) = 0 := by
  set e := extChartAt I c
  -- an open set around the image of `K` without other zeros
  let Z : Set E := e '' (e.source ∩ {x | w x = 0} ∩ Kᶜ)
  let U : Set E := interior e.target \ Z
  have hZ : Z.Finite := (hw.finite_zeros.subset fun x hx => hx.1.2).image e
  have hU : IsOpen U := isOpen_interior.sdiff hZ.isClosed
  have hKe : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)
  have hKU : e '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(isInteriorPoint_iff_extChartAt I (hKc hx)).1 (hKi hx), ?_⟩
    rintro ⟨z, ⟨⟨hz, -⟩, hzK⟩, hzx⟩
    exact hzK (e.injOn hz (hKc hx) hzx ▸ hx)
  have hUm : ∀ y ∈ U, ∃ x ∈ e.source, I.IsInteriorPoint x ∧ e x = y := fun y hy => by
    have hy' := interior_subset hy.1
    refine ⟨e.symm y, e.map_target hy', ?_, e.right_inv hy'⟩
    rw [isInteriorPoint_iff_extChartAt I (e.map_target hy')]
    exact (e.right_inv hy').symm ▸ hy.1
  have hF : ∀ {v : ∀ x : M, TangentSpace I x}, IsRegular I v →
      ContDiffOn ℝ ∞ (fieldIn I c v) U := fun hv y hy => by
    obtain ⟨x, hx, hxi, rfl⟩ := hUm y hy
    exact (hv.contDiffAt hx hxi).contDiffWithinAt
  have key := Degree.finsum_sign_eq hU hKe hKU (hF hw) (hF hw') (fun y hy hyK => ?_)
    (fun y hy hyK => ?_) ?_ ?_
  · have hsum : ∀ {v : ∀ x : M, TangentSpace I x}, IsRegular I v →
        ∑ᶠ y ∈ e '' K ∩ fieldIn I c v ⁻¹' {0},
          (SignType.sign (fderiv ℝ (fieldIn I c v) y).det : ℤ) = ∑ᶠ x ∈ K, index I v x := by
      intro v hv
      have hset : e '' K ∩ fieldIn I c v ⁻¹' {0} = e '' (K ∩ {x | v x = 0}) := by
        ext y
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, h0⟩
          exact ⟨x, ⟨hx, (fieldIn_eq_zero_iff (hKc hx)).1 h0⟩, rfl⟩
        · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, (fieldIn_eq_zero_iff (hKc hx)).2 h0⟩
      rw [hset, finsum_mem_image (e.injOn.mono (inter_subset_left.trans hKc)),
        finsum_mem_congr rfl fun x hx => (hv.index_eq_sign (hKc hx.1) hx.2).symm]
      refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩,
        fun hx => ⟨⟨hx.1, ?_⟩, hx.2⟩⟩)
      by_contra h0
      exact hx.2 (index_eq_zero h0)
    have hfin : ∀ {v : ∀ x : M, TangentSpace I x}, IsRegular I v →
        (Function.support (index I v)).Finite := fun hv =>
      hv.finite_zeros.subset fun x hx => by_contra fun h0 => hx (index_eq_zero h0)
    have hsplit : ∀ {v : ∀ x : M, TangentSpace I x}, IsRegular I v →
        ∑ᶠ x, index I v x = ∑ᶠ x ∈ K, index I v x + ∑ᶠ x ∈ univ \ K, index I v x := fun hv => by
      have h1 := finsum_mem_inter_add_sdiff' (s := univ) K ((hfin hv).subset inter_subset_right)
      rw [finsum_mem_univ, univ_inter] at h1
      exact h1.symm
    rw [finsum_sub_distrib (hfin hw') (hfin hw), hsplit hw, hsplit hw', ← hsum hw, ← hsum hw', key,
      finsum_mem_congr (t := univ \ K) rfl fun x hx => index_congr (w := w) (w' := w') ?_, sub_self]
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx.2] with z hz using h z hz
  · obtain ⟨x, hx, -, rfl⟩ := hUm y hy
    rw [fieldIn_extChartAt hx, fieldIn_extChartAt hx, h x fun hxK => hyK ⟨x, hxK, rfl⟩]
  · obtain ⟨x, hx, -, rfl⟩ := hUm y hy
    exact fun h0 => hy.2 ⟨x, ⟨⟨hx, (fieldIn_eq_zero_iff hx).1 h0⟩,
      fun hxK => hyK ⟨x, hxK, rfl⟩⟩, rfl⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, h0⟩
    exact hw.det_ne_zero (hKc hx) ((fieldIn_eq_zero_iff (hKc hx)).1 h0)
  · rintro _ ⟨⟨x, hx, rfl⟩, h0⟩
    exact hw'.det_ne_zero (hKc hx) ((fieldIn_eq_zero_iff (hKc hx)).1 h0)

end Regular

end VectorFieldTrace
