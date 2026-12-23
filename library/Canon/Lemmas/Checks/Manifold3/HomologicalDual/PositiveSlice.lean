/-
Positive slice charts of an oriented surface in an oriented 3-manifold.
-/
import Canon.Lemmas.Checks.Manifold3.HomologicalDual.SliceSign
import Canon.Lemmas.Manifold3.FlatSides
import Canon.Lemmas.TopManifold.HalfSpaceChart

/-!
# Positive slice charts

A slice chart of a surface in a 3-manifold is a chart to `ℝ²₊ × ℝ` in which the surface is the plane
`ℝ²₊ × 0`.  When the manifold and the surface are oriented, the chart is positive if it compares the
two orientations in the standard way.  There is a positive slice chart at every point of the
surface, and two positive charts agree on which side of the surface is above it.

## Main definition

* `Checks.HomologicalDual.IsPositiveSlice`

## Main results

* `Checks.HomologicalDual.exists_isPositiveSlice`: positive charts exist.
* `Checks.HomologicalDual.IsPositiveSlice.sameSideAt`: they have the same side above the surface.
-/

open AlgebraicTopology Set Topology Filter TopManifold FurtherTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks.HomologicalDual

section Param

variable {N : Type*} [TopologicalSpace N] {S : Set N}
  (e : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ))

/-- The inverse of a chart to the product of the closed half-plane with the line, as a map of
`ℝ² × ℝ`. -/
def sliceParam (q : EuclideanSpace ℝ (Fin 2) × ℝ) : N := e.symm (clampZeroth q.1, q.2)

/-- The part of `ℝ² × ℝ` that parametrises the interior points of the chart. -/
def sliceDom : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {q | 0 < q.1 0 ∧ (clampZeroth q.1, q.2) ∈ e.target}

/-- The coordinates of the chart in `ℝ² × ℝ`. -/
def sliceCoord (p : N) : EuclideanSpace ℝ (Fin 2) × ℝ := ((e p).1.1, (e p).2)

/-- A point of the half-space is kept by the retraction onto the half-space. -/
theorem clampZeroth_val {n : ℕ} [NeZero n] (w : EuclideanHalfSpace n) : clampZeroth w.1 = w := by
  refine Subtype.ext ?_
  show setZeroth w.1 (max (w.1 0) 0) = w.1
  rw [max_eq_left w.2, setZeroth_self]

/-- A point with positive first coordinate is kept by the retraction onto the half-space. -/
theorem val_clampZeroth {n : ℕ} [NeZero n] {v : EuclideanSpace ℝ (Fin n)} (hv : 0 < v 0) :
    (clampZeroth v).1 = v :=
  congrArg Subtype.val (clampZeroth_val (⟨v, hv.le⟩ : EuclideanHalfSpace n))

variable {e}

/-- The domain of the parametrisation is open. -/
theorem isOpen_sliceDom : IsOpen (sliceDom e) := by
  have h : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ => q.1 0 := by fun_prop
  exact (isOpen_lt continuous_const h).inter (e.open_target.preimage
    ((continuous_clampZeroth.comp continuous_fst).prodMk continuous_snd))

/-- The parametrisation has its values in the domain of the chart. -/
theorem sliceParam_mem_source {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q ∈ sliceDom e) :
    sliceParam e q ∈ e.source := e.map_target hq.2

/-- The coordinates are a left inverse of the parametrisation. -/
theorem sliceCoord_sliceParam {q : EuclideanSpace ℝ (Fin 2) × ℝ} (hq : q ∈ sliceDom e) :
    sliceCoord e (sliceParam e q) = q := by
  rw [sliceCoord, sliceParam, e.right_inv hq.2]
  exact Prod.ext (val_clampZeroth hq.1) rfl

/-- The coordinates are a right inverse of the parametrisation. -/
theorem sliceParam_sliceCoord {p : N} (hp : p ∈ e.source) : sliceParam e (sliceCoord e p) = p := by
  rw [sliceParam, sliceCoord, clampZeroth_val]
  exact e.left_inv hp

/-- The coordinates of a point with positive first coordinate lie in the domain of the
parametrisation. -/
theorem sliceCoord_mem {p : N} (hp : p ∈ e.source) (h : 0 < (e p).1.1 0) :
    sliceCoord e p ∈ sliceDom e := by
  refine ⟨h, ?_⟩
  rw [sliceCoord, clampZeroth_val]
  exact e.map_source hp

/-- The parametrisation is continuous. -/
theorem continuousOn_sliceParam : ContinuousOn (sliceParam e) (sliceDom e) :=
  e.continuousOn_symm.comp ((continuous_clampZeroth.comp continuous_fst).prodMk
    continuous_snd).continuousOn fun _ hq => hq.2

/-- The coordinates are continuous. -/
theorem continuousOn_sliceCoord : ContinuousOn (sliceCoord e) e.source :=
  ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp_continuousOn
    e.continuousOn

/-- The parametrisation is injective. -/
theorem injOn_sliceParam : InjOn (sliceParam e) (sliceDom e) := fun _ hq _ hr h => by
  rw [← sliceCoord_sliceParam hq, h, sliceCoord_sliceParam hr]

end Param

section Sides

variable {N : Type*} [TopologicalSpace N] {S : Set N}
  {e₁ e₂ : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ)}

/-- Near a point of the surface one side of a slice chart lies on one side of another one. -/
theorem eventually_chartAbove (he₁ : IsSliceChart S e₁) (he₂ : IsSliceChart S e₂) {y : N}
    (hy : y ∈ S) (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source) :
    (∀ᶠ p in 𝓝[chartAbove e₁] y, 0 < (e₂ p).2) ∨ ∀ᶠ p in 𝓝[chartAbove e₁] y, (e₂ p).2 < 0 := by
  obtain ⟨C, -, hC, hCsub, hCy⟩ := exists_isPreconnected_chartAbove hy₁ ((he₁ y hy₁).1 hy).ge
    (e₂.open_source.mem_nhds hy₂)
  have hc : ContinuousOn (fun p => (e₂ p).2) C :=
    continuous_snd.comp_continuousOn (e₂.continuousOn.mono fun p hp => (hCsub hp).1)
  have h0 : ∀ p ∈ C, (e₂ p).2 ≠ 0 := fun p hp h =>
    he₁.notMem (hCsub hp).2 ((he₂ p (hCsub hp).1).2 h)
  by_cases h : ∃ a ∈ C, 0 < (e₂ a).2
  · obtain ⟨a, ha, ha0⟩ := h
    refine Or.inl (mem_of_superset hCy fun b hb => ?_)
    by_contra hb0
    obtain ⟨p, hp, hp0⟩ := hC.intermediate_value hb ha hc ⟨not_lt.1 hb0, ha0.le⟩
    exact h0 p hp hp0
  · push Not at h
    exact Or.inr (mem_of_superset hCy fun b hb => lt_of_le_of_ne (h b hb) (h0 b hb))

/-- Both sides of a slice chart come near every point of the surface. -/
theorem frequently_chartAbove (he : IsSliceChart S e₁) {y : N} (hy : y ∈ S) (hy₁ : y ∈ e₁.source) :
    ∃ᶠ p in 𝓝 y, p ∈ chartAbove e₁ := frequently_iff.2 fun hU => by
  obtain ⟨C, ⟨p, hp⟩, -, hCsub, -⟩ := exists_isPreconnected_chartAbove hy₁ ((he y hy₁).1 hy).ge hU
  exact ⟨p, (hCsub hp).1, (hCsub hp).2⟩

/-- Two slice charts agree or are opposite near a common point of the surface. -/
theorem sameSideAt_or_chartFlip (he₁ : IsSliceChart S e₁) (he₂ : IsSliceChart S e₂) {y : N}
    (hy : y ∈ S) (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source) :
    SameSideAt S (fun p => (e₁ p).2) (fun p => (e₂ p).2) y ∨
      SameSideAt S (fun p => (e₁ p).2) (fun p => (chartFlip e₂ p).2) y := by
  have hsrc := e₁.open_source.mem_nhds hy₁
  have key : ∀ {f : N → ℝ}, (∀ᶠ p in 𝓝[chartAbove e₁] y, 0 < f p) →
      (∀ᶠ p in 𝓝[chartAbove (chartFlip e₁)] y, f p < 0) →
      SameSideAt S (fun p => (e₁ p).2) f y := fun {f} h1 h2 => by
    filter_upwards [eventually_nhdsWithin_iff.1 h1, eventually_nhdsWithin_iff.1 h2, hsrc] with
      p hp hp' hps
    rw [he₁ p hps]
    rcases lt_trichotomy (e₁ p).2 0 with h | h | h
    · exact Or.inr (mul_pos_of_neg_of_neg h (hp' ⟨hps, neg_pos.2 h⟩))
    · exact Or.inl h
    · exact Or.inr (mul_pos h (hp ⟨hps, h⟩))
  have hno : ∀ {e : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ)}, IsSliceChart S e →
      y ∈ e.source → ¬ ((∀ᶠ p in 𝓝[chartAbove e₁] y, 0 < (e p).2) ∧
        ∀ᶠ p in 𝓝[chartAbove (chartFlip e₁)] y, 0 < (e p).2) := fun {e} he hye ⟨h1, h2⟩ => by
    obtain ⟨p, hp, hp1, hp2, hps⟩ := ((frequently_chartAbove he.flip hy hye).and_eventually
      ((eventually_nhdsWithin_iff.1 h1).and ((eventually_nhdsWithin_iff.1 h2).and hsrc))).exists
    have hp0 : (e p).2 < 0 := neg_pos.1 hp.2
    rcases lt_trichotomy (e₁ p).2 0 with h | h | h
    · exact (hp2 ⟨hps, neg_pos.2 h⟩).not_gt hp0
    · exact hp0.ne ((he p hp.1).1 ((he₁ p hps).2 h))
    · exact (hp1 ⟨hps, h⟩).not_gt hp0
  rcases eventually_chartAbove he₁ he₂ hy hy₁ hy₂ with h1 | h1 <;>
    rcases eventually_chartAbove he₁.flip he₂ hy hy₁ hy₂ with h2 | h2
  · exact (hno he₂ hy₂ ⟨h1, h2⟩).elim
  · exact Or.inl (key h1 h2)
  · exact Or.inr (key (h1.mono fun _ => neg_pos.2) (h2.mono fun _ => neg_neg_iff_pos.2))
  · exact (hno he₂.flip hy₂ ⟨h1.mono fun _ => neg_pos.2, h2.mono fun _ => neg_pos.2⟩).elim

end Sides

section Sign

variable {H H' N W : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace N]
  [TopologicalSpace W] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H N]
  [IsManifold I 1 N] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'} [ChartedSpace H' W]
  [IsManifold J 1 W] [Nonempty W] {o : Manifold.Orientation I N} {oW : Manifold.Orientation J W}
  {L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ} {ι : W → N} {S : Set N}
  {e e₁ e₂ : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ)}

/-- The parametrisation of the surface by the plane of a slice chart. -/
def surfaceParam (ι : W → N) (e : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ))
    (v : EuclideanSpace ℝ (Fin 2)) : W := Function.invFun ι (sliceParam e (v, 0))

omit [TopologicalSpace W] [ChartedSpace H N] [ChartedSpace H' W] in
/-- The parametrisation of the surface is the restriction of that of the manifold. -/
theorem apply_surfaceParam (he : IsSliceChart S e) (hι : S ∩ e.source ⊆ range ι)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : (v, (0 : ℝ)) ∈ sliceDom e) :
    ι (surfaceParam ι e v) = sliceParam e (v, 0) :=
  Function.invFun_eq (hι ⟨(he _ (sliceParam_mem_source hv)).2
    (congrArg Prod.snd (sliceCoord_sliceParam hv)), sliceParam_mem_source hv⟩)

omit [ChartedSpace H N] [ChartedSpace H' W] in
/-- The parametrisation of the surface is continuous. -/
theorem continuousOn_surfaceParam (he : IsSliceChart S e) (hι : S ∩ e.source ⊆ range ι)
    (hιe : IsEmbedding ι) : ContinuousOn (surfaceParam ι e) {v | (v, (0 : ℝ)) ∈ sliceDom e} := by
  rw [hιe.continuousOn_iff]
  exact (continuousOn_sliceParam.comp (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
    (v, (0 : ℝ))).continuousOn fun _ h => h).congr fun v hv => apply_surfaceParam he hι hv

omit [TopologicalSpace W] [ChartedSpace H N] [ChartedSpace H' W] in
/-- The parametrisation of the surface is injective. -/
theorem injOn_surfaceParam (he : IsSliceChart S e) (hι : S ∩ e.source ⊆ range ι) :
    InjOn (surfaceParam ι e) {v | (v, (0 : ℝ)) ∈ sliceDom e} := fun v hv w hw h => by
  have h1 := congrArg ι h
  rw [apply_surfaceParam he hι hv, apply_surfaceParam he hι hw] at h1
  exact congrArg Prod.fst (injOn_sliceParam hv hw h1)

/-- Two slice charts with the same side above the surface have the same sign. -/
theorem mul_eq_mul_of_sameSideAt (he₁ : IsSliceChart S e₁) (he₂ : IsSliceChart S e₂)
    (hι₁ : S ∩ e₁.source ⊆ range ι) (hιe : IsEmbedding ι) {y : N} (hy : y ∈ S)
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source) (hpos : 0 < (e₁ y).1.1 0)
    (hside : SameSideAt S (fun p => (e₁ p).2) (fun p => (e₂ p).2) y) {s₁ s₂ t₁ t₂ : ℤ}
    (hs₁ : o.HasLocalSign (sliceParam e₁ ∘ L) (L.symm ((e₁ y).1.1, 0)) s₁)
    (hs₂ : o.HasLocalSign (sliceParam e₂ ∘ L) (L.symm ((e₂ y).1.1, 0)) s₂)
    (ht₁ : oW.HasLocalSign (surfaceParam ι e₁) (e₁ y).1.1 t₁)
    (ht₂ : oW.HasLocalSign (surfaceParam ι e₂) (e₂ y).1.1 t₂) : s₁ * t₁ = s₂ * t₂ := by
  set u := (e₁ y).1.1
  have hyu : sliceCoord e₁ y = (u, 0) := Prod.ext rfl ((he₁ y hy₁).1 hy)
  have hpu : sliceParam e₁ (u, 0) = y := by rw [← hyu, sliceParam_sliceCoord hy₁]
  let D := sliceDom e₁ ∩ sliceParam e₁ ⁻¹' e₂.source
  have hD : IsOpen D := continuousOn_sliceParam.isOpen_inter_preimage isOpen_sliceDom e₂.open_source
  have huD : (u, (0 : ℝ)) ∈ D := ⟨hyu ▸ sliceCoord_mem hy₁ hpos, by rwa [mem_preimage, hpu]⟩
  let T : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun q => sliceCoord e₂ (sliceParam e₁ q)
  have hTc : ContinuousOn T D := continuousOn_sliceCoord.comp
    (continuousOn_sliceParam.mono inter_subset_left) fun q hq => hq.2
  have hTi : InjOn T D := fun q hq r hr h => by
    have h1 := congrArg (sliceParam e₂) h
    rw [sliceParam_sliceCoord hq.2, sliceParam_sliceCoord hr.2] at h1
    exact injOn_sliceParam hq.1 hr.1 h1
  have hι0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => (v, (0 : ℝ)) := by fun_prop
  have hT0 : ∀ v, (v, (0 : ℝ)) ∈ D → T (v, 0) = ((T (v, 0)).1, 0) := fun v hv =>
    Prod.ext rfl ((he₂ _ hv.2).1 ((he₁ _ (sliceParam_mem_source hv.1)).2
      (congrArg Prod.snd (sliceCoord_sliceParam hv.1))))
  have hDu : ∀ᶠ v in 𝓝 u, (v, (0 : ℝ)) ∈ D := hι0.continuousAt.eventually (hD.mem_nhds huD)
  have hTu : T (u, 0) = ((e₂ y).1.1, 0) := by
    rw [hT0 u huD]
    exact Prod.ext (congrArg (fun p => (e₂ p).1.1) hpu) rfl
  have hTu1 : (T (u, 0)).1 = (e₂ y).1.1 := congrArg Prod.fst hTu
  refine mul_eq_mul_of_keeps_sides L (T := T) (τ := fun v => (T (v, 0)).1) hD
    (continuousOn_sliceParam.mono inter_subset_left) (injOn_sliceParam.mono inter_subset_left) huD
    (hD.preimage hι0) ((continuousOn_surfaceParam he₁ hι₁ hιe).mono fun v hv => hv.1)
    ((injOn_surfaceParam he₁ hι₁).mono fun v hv => hv.1) huD
    (continuous_fst.comp_continuousOn (hTc.comp hι0.continuousOn fun v hv => hv)) ?_ ?_ ?_ ?_ ?_ ?_
    hs₁ (by rwa [hTu1]) ht₁ (by rwa [hTu1])
  · intro v hv w hw h
    refine congrArg Prod.fst (hTi hv hw ?_)
    rw [hT0 v hv, hT0 w hw]
    exact Prod.ext h rfl
  · filter_upwards [hD.mem_nhds huD] with q hq
    exact hTc.continuousAt (hD.mem_nhds hq)
  · exact hDu.mono hT0
  · have h1 : ContinuousAt (sliceParam e₁) (u, 0) :=
      continuousOn_sliceParam.continuousAt (isOpen_sliceDom.mem_nhds huD.1)
    have h2 : Tendsto (sliceParam e₁) (𝓝 (u, 0)) (𝓝 y) := by
      rw [← hpu]
      exact h1
    filter_upwards [hD.mem_nhds huD, h2.eventually hside] with q hq h
    have hq2 : (e₁ (sliceParam e₁ q)).2 = q.2 := congrArg Prod.snd (sliceCoord_sliceParam hq.1)
    rw [he₁ _ (sliceParam_mem_source hq.1), hq2] at h
    constructor
    · exact fun h3 => pos_of_mul_pos_right (h.resolve_left h3.ne') h3.le
    · exact fun h3 => neg_of_mul_pos_right (h.resolve_left h3.ne) h3.le
  · filter_upwards [hD.mem_nhds huD] with q hq
    exact sliceParam_sliceCoord hq.2
  · filter_upwards [hDu] with v hv
    show Function.invFun ι (sliceParam e₂ ((T (v, 0)).1, 0)) = _
    rw [← hT0 v hv, sliceParam_sliceCoord hv.2]
    rfl

/-- The chart `e` is **positive**: the orientations of the manifold and of the surface, read in the
chart and in its plane, have the same sign. -/
def IsPositiveSlice (o : Manifold.Orientation I N) (oW : Manifold.Orientation J W)
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ) (ι : W → N)
    (e : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ)) : Prop :=
  ∀ u s t, (u, (0 : ℝ)) ∈ sliceDom e → o.HasLocalSign (sliceParam e ∘ L) (L.symm (u, 0)) s →
    oW.HasLocalSign (surfaceParam ι e) u t → s * t = 1

omit [TopologicalSpace W] [ChartedSpace H N] [ChartedSpace H' W] [Nonempty W] in
/-- The domain of the parametrisation of a chart that is turned over. -/
theorem mem_sliceDom_chartFlip {q : EuclideanSpace ℝ (Fin 2) × ℝ} :
    q ∈ sliceDom (chartFlip e) ↔ (q.1, -q.2) ∈ sliceDom e := Iff.rfl

omit [TopologicalSpace W] [ChartedSpace H N] [ChartedSpace H' W] [Nonempty W] in
/-- The parametrisation of a chart that is turned over. -/
theorem sliceParam_chartFlip (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    sliceParam (chartFlip e) q = sliceParam e (q.1, -q.2) := rfl

/-- Turning the chart over changes the sign. -/
theorem hasLocalSign_chartFlip {u : EuclideanSpace ℝ (Fin 2)} {s : ℤ}
    (h : o.HasLocalSign (sliceParam e ∘ L) (L.symm (u, 0)) s) :
    o.HasLocalSign (sliceParam (chartFlip e) ∘ L) (L.symm (u, 0)) (-s) := by
  let P : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr (.neg ℝ)
  let B : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := L.trans (P.trans L.symm)
  have hdet : LinearMap.det B.toLinearEquiv.toLinearMap = -1 := by
    refine (LinearMap.det_conj (LinearMap.id.prodMap (-LinearMap.id)) L.symm.toLinearEquiv).trans ?_
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← neg_one_smul ℝ, LinearMap.det_smul]
    simp
  have h1 := FurtherProofs.InstantonKnot.hasLocalSign_of_factor (o := o)
    (f := sliceParam e ∘ L) (f' := sliceParam (chartFlip e) ∘ L) (y := L.symm (u, 0)) (a := s) B
    (.inr ⟨rfl, by rw [hdet]; norm_num⟩) (isOrientationPreservingAt_id _) (by simpa [B, P] using h)
    (.of_forall fun z => by simp [B, P, sliceParam_chartFlip])
  rwa [neg_one_mul] at h1

/-- A slice chart has signs at the points of its plane. -/
theorem exists_hasLocalSign_slice (he : IsSliceChart S e) (hι : S ∩ e.source ⊆ range ι)
    (hιe : IsEmbedding ι) {u : EuclideanSpace ℝ (Fin 2)} (hu : (u, (0 : ℝ)) ∈ sliceDom e) :
    ∃ s t, o.HasLocalSign (sliceParam e ∘ L) (L.symm (u, 0)) s ∧
      oW.HasLocalSign (surfaceParam ι e) u t := by
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o
    (isOpen_sliceDom.preimage L.continuous)
    (continuousOn_sliceParam.comp L.continuous.continuousOn fun _ h => h)
    (fun v hv w hw h => L.injective (injOn_sliceParam hv hw h)) (y := L.symm (u, 0))
    (by rwa [mem_preimage, L.apply_symm_apply])
  obtain ⟨t, ht⟩ := Manifold.Orientation.exists_hasLocalSign le_rfl oW
    (isOpen_sliceDom.preimage (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
      (v, (0 : ℝ)))) (continuousOn_surfaceParam he hι hιe) (injOn_surfaceParam he hι) hu
  exact ⟨s, t, hs, ht⟩

/-- **Positive charts exist.**  A slice chart at a point of the surface becomes positive on a
smaller domain, if it is turned over when needed. -/
theorem exists_isPositiveSlice (he : IsSliceChart S e) (hι : S ∩ e.source ⊆ range ι)
    (hιe : IsEmbedding ι) {x : N} (hx : x ∈ e.source) (hxS : x ∈ S) :
    ∃ e' : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ), IsSliceChart S e' ∧ x ∈ e'.source ∧
      e'.source ⊆ e.source ∧ IsPositiveSlice o oW L ι e' := by
  have hx0 : e x = ((e x).1, 0) := Prod.ext rfl ((he x hx).1 hxS)
  have hi : Continuous fun a : EuclideanHalfSpace 2 => (a, (0 : ℝ)) := by fun_prop
  obtain ⟨V, hV, hVt⟩ := isOpen_induced_iff.1 (e.open_target.preimage hi)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV (e x).1.1 (by
    have h : (e x).1 ∈ (fun a : EuclideanHalfSpace 2 => (a, (0 : ℝ))) ⁻¹' e.target := by
      rw [mem_preimage, ← hx0]
      exact e.map_source hx
    rwa [← hVt] at h)
  have hO : IsOpen (e.source ∩ e ⁻¹' ((fun a => a.1.1) ⁻¹' Metric.ball (e x).1.1 r)) :=
    e.isOpen_inter_preimage (Metric.isOpen_ball.preimage (by fun_prop))
  let e' := e.restrOpen _ hO
  have hsub : e'.source ⊆ e.source := inter_subset_left
  have he' : IsSliceChart S e' := fun p hp => he p (hsub hp)
  have hι' : S ∩ e'.source ⊆ range ι := (inter_subset_inter_right _ hsub).trans hι
  have hxe' : x ∈ e'.source := ⟨hx, hx, Metric.mem_ball_self hr⟩
  -- the plane of the restricted chart is a half-disc
  set C := {v : EuclideanSpace ℝ (Fin 2) | (v, (0 : ℝ)) ∈ sliceDom e'} with hC
  have hCe : C = Metric.ball (e x).1.1 r ∩ {v | 0 < v 0} := by
    ext v
    constructor
    · rintro ⟨hv, h1, -, h2⟩
      refine ⟨?_, hv⟩
      have h3 : e (e.symm (clampZeroth v, 0)) = (clampZeroth v, 0) := e.right_inv h1
      have h4 : (e (e.symm (clampZeroth v, 0))).1.1 ∈ Metric.ball (e x).1.1 r := h2
      rwa [h3, val_clampZeroth hv] at h4
    · rintro ⟨h1, hv⟩
      have h2 : (clampZeroth v, (0 : ℝ)) ∈ e.target := by
        have h : clampZeroth v ∈ Subtype.val ⁻¹' V := by
          rw [mem_preimage, val_clampZeroth hv]
          exact hball h1
        rwa [hVt] at h
      refine ⟨hv, h2, e.map_target h2, ?_⟩
      show (e (e.symm (clampZeroth v, 0))).1.1 ∈ Metric.ball (e x).1.1 r
      rwa [e.right_inv h2, val_clampZeroth hv]
  have hCc : IsPreconnected C := by
    rw [hCe]
    exact ((convex_ball _ _).inter (convex_halfSpace_gt
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).isLinear 0)).isPreconnected
  rcases C.eq_empty_or_nonempty with hne | ⟨u₀, hu₀⟩
  · exact ⟨e', he', hxe', hsub, fun u _ _ hu => (hne.subset hu).elim⟩
  have hι0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => L.symm (v, (0 : ℝ)) :=
    L.symm.continuous.comp (by fun_prop)
  have hDo : IsOpen (L ⁻¹' sliceDom e') := isOpen_sliceDom.preimage L.continuous
  have hDc : ContinuousOn (sliceParam e' ∘ L) (L ⁻¹' sliceDom e') :=
    continuousOn_sliceParam.comp L.continuous.continuousOn fun _ h => h
  have hDi : InjOn (sliceParam e' ∘ L) (L ⁻¹' sliceDom e') := fun v hv w hw h =>
    L.injective (injOn_sliceParam hv hw h)
  have hmem : ∀ v ∈ C, L.symm (v, (0 : ℝ)) ∈ L ⁻¹' sliceDom e' := fun v hv => by
    rwa [mem_preimage, L.apply_symm_apply]
  have hCo : IsOpen C := isOpen_sliceDom.preimage (by fun_prop)
  have hgc := continuousOn_surfaceParam he' hι' hιe
  have hgi := injOn_surfaceParam he' hι'
  obtain ⟨s₀, t₀, hs₀, ht₀⟩ := exists_hasLocalSign_slice (o := o) (oW := oW) (L := L) he' hι' hιe
    hu₀
  have hconst : ∀ u s t, u ∈ C → o.HasLocalSign (sliceParam e' ∘ L) (L.symm (u, 0)) s →
      oW.HasLocalSign (surfaceParam ι e') u t → s * t = s₀ * t₀ := fun u s t hu hs ht => by
    rw [hs.unique hDo hDc hDi (hmem u hu) (hs₀.of_isPreconnected (by norm_num) hDo hDc hDi
        (hCc.image _ hι0.continuousOn) (image_subset_iff.2 hmem) (mem_image_of_mem _ hu₀)
        (mem_image_of_mem _ hu)),
      ht.unique hCo hgc hgi hu (ht₀.of_isPreconnected le_rfl hCo hgc hgi hCc subset_rfl hu₀ hu)]
  have h1 : s₀ * t₀ = 1 ∨ s₀ * t₀ = -1 := by
    rcases hs₀.eq_one_or_neg_one with rfl | rfl <;> rcases ht₀.eq_one_or_neg_one with rfl | rfl <;>
      norm_num
  rcases h1 with h1 | h1
  · exact ⟨e', he', hxe', hsub, fun u s t hu hs ht => (hconst u s t hu hs ht).trans h1⟩
  · refine ⟨chartFlip e', he'.flip, hxe', hsub, fun u s t hu hs ht => ?_⟩
    have hu' : u ∈ C := by
      have := mem_sliceDom_chartFlip.1 hu
      rwa [neg_zero] at this
    have h2 := hasLocalSign_chartFlip hs
    have h3 := hconst u (-s) t hu' (h2.congr (.of_forall fun z => ?_)) (ht.congr
      (.of_forall fun z => ?_))
    · linarith
    · simp [sliceParam_chartFlip]
    · simp [surfaceParam, sliceParam_chartFlip]

/-- **Positive charts have the same side above the surface.** -/
theorem IsPositiveSlice.sameSideAt (h₁ : IsPositiveSlice o oW L ι e₁)
    (h₂ : IsPositiveSlice o oW L ι e₂) (he₁ : IsSliceChart S e₁) (he₂ : IsSliceChart S e₂)
    (hι₁ : S ∩ e₁.source ⊆ range ι) (hι₂ : S ∩ e₂.source ⊆ range ι) (hιe : IsEmbedding ι) {y : N}
    (hy : y ∈ S) (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source) (hpos₁ : 0 < (e₁ y).1.1 0)
    (hpos₂ : 0 < (e₂ y).1.1 0) : SameSideAt S (fun p => (e₁ p).2) (fun p => (e₂ p).2) y := by
  refine (sameSideAt_or_chartFlip he₁ he₂ hy hy₁ hy₂).resolve_right fun h => ?_
  have hmem : ∀ {e : OpenPartialHomeomorph N (EuclideanHalfSpace 2 × ℝ)}, IsSliceChart S e →
      y ∈ e.source → 0 < (e y).1.1 0 → ((e y).1.1, (0 : ℝ)) ∈ sliceDom e := fun he hye h => by
    have h0 := sliceCoord_mem hye h
    rwa [sliceCoord, (he y hye).1 hy] at h0
  obtain ⟨s₁, t₁, hs₁, ht₁⟩ := exists_hasLocalSign_slice (o := o) (oW := oW) (L := L) he₁ hι₁ hιe
    (hmem he₁ hy₁ hpos₁)
  obtain ⟨s₂, t₂, hs₂, ht₂⟩ := exists_hasLocalSign_slice (o := o) (oW := oW) (L := L) he₂ hι₂ hιe
    (hmem he₂ hy₂ hpos₂)
  have h3 := mul_eq_mul_of_sameSideAt he₁ he₂.flip hι₁ hιe hy hy₁ hy₂ hpos₁ h hs₁
    (hasLocalSign_chartFlip hs₂) ht₁ (ht₂.congr (.of_forall fun z => by
      simp [surfaceParam, sliceParam_chartFlip]))
  have h4 := h₁ _ _ _ (hmem he₁ hy₁ hpos₁) hs₁ ht₁
  have h5 := h₂ _ _ _ (hmem he₂ hy₂ hpos₂) hs₂ ht₂
  linarith

end Sign

end Checks.HomologicalDual
