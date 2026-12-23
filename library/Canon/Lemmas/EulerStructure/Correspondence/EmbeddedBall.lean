/-
Finitely many points of a manifold lie in the interior of an embedded closed ball.
-/
import Canon.Lemmas.EulerStructure.Correspondence.SpikeAttach
import Canon.Lemmas.Manifold.InteriorConnected
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.LinearAlgebra.FreeModule.Determinant
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Finitely many points in a ball

In a connected manifold of dimension at least two, finitely many points lie in the interior of an
embedded closed ball, also if some of them lie on the boundary of the manifold.  A ball of a chart
is moved by a diffeomorphism so that it contains the interior points among them and, for every
boundary point `b`, a point `y` near `b`; then it is enlarged along a segment from `b` to `y`.  The
radius of the ball is chosen so that these segments are nowhere tangent to its boundary.

## Main results

* `EulerVect.isPreconnected_inter_interior`: the interior points of a connected open set of a
  manifold form a connected set.
* `EulerVect.exists_isEmbedding_closedBall`: finitely many points of a connected open set lie in
  the interior of an embedded closed ball.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace EulerVect

section Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The interior points of a connected open set of a manifold with boundary form a connected set. -/
theorem isPreconnected_inter_interior {C : Set M} (hCo : IsOpen C) (hC : IsPreconnected C) :
    IsPreconnected (C ∩ I.interior M) := by
  rintro u v hu hv huv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  by_contra hne
  have hcl : C ⊆ closure (C ∩ I.interior M ∩ u) ∪ closure (C ∩ I.interior M ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 huv]
    exact (ModelWithCorners.dense_interior (I := I)).open_subset_closure_inter hCo
  obtain ⟨x, hxC, hxu, hxv⟩ := isPreconnected_closed_iff.1 hC _ _ isClosed_closure
    isClosed_closure hcl ⟨a, ha.1, subset_closure ⟨ha, hau⟩⟩ ⟨b, hb.1, subset_closure ⟨hb, hbv⟩⟩
  obtain ⟨N, hN, hNC, hNc⟩ := Manifold.exists_nhds_isPreconnected_inter_interior I x
    (hCo.mem_nhds hxC)
  obtain ⟨a', ha'N, ha', ha'u⟩ := mem_closure_iff_nhds.1 hxu N hN
  obtain ⟨b', hb'N, hb', hb'v⟩ := mem_closure_iff_nhds.1 hxv N hN
  obtain ⟨z, hz, hzuv⟩ := hNc u v hu hv (fun z hz => huv ⟨hNC hz.1, hz.2⟩)
    ⟨a', ⟨ha'N, ha'.2⟩, ha'u⟩ ⟨b', ⟨hb'N, hb'.2⟩, hb'v⟩
  exact hne ⟨z, ⟨hNC hz.1, hz.2⟩, hzuv⟩

end Interior

/-- If a set can be enlarged to a neighbourhood of each one of finitely many points, by maps that
only change it in disjoint sets, it can be enlarged to a neighbourhood of all of them. -/
theorem exists_enlarge {M : Type*} [TopologicalSpace M] (S : Finset M) {V : M → Set M}
    (hdisj : (S : Set M).PairwiseDisjoint V) {D : Set M}
    (h : ∀ b ∈ S, ∀ D' : Set M, D' ∩ V b = D ∩ V b → ∃ ψ : M → M, ContinuousOn ψ D' ∧ InjOn ψ D' ∧
      D' ⊆ ψ '' D' ∧ ψ '' D' ∈ 𝓝 b ∧ ∀ x ∉ V b, x ∈ ψ '' D' → x ∈ D') :
    ∃ ψ : M → M, ContinuousOn ψ D ∧ InjOn ψ D ∧ D ⊆ ψ '' D ∧ (∀ b ∈ S, ψ '' D ∈ 𝓝 b) ∧
      ∀ x ∈ ψ '' D, x ∈ D ∨ ∃ b ∈ S, x ∈ V b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, continuousOn_id, injOn_id _, by simp, by simp, by simp⟩
  | insert c S hc ih =>
    obtain ⟨ψ, hψc, hψi, hψD, hψS, hψV⟩ := ih (hdisj.subset (by simp)) fun b hb =>
      h b (Finset.mem_insert_of_mem hb)
    have hD' : ψ '' D ∩ V c = D ∩ V c := by
      refine subset_antisymm (fun x hx => ⟨?_, hx.2⟩) (inter_subset_inter_left _ hψD)
      refine (hψV x hx.1).resolve_right ?_
      rintro ⟨b, hb, hxb⟩
      exact Set.disjoint_left.1 (hdisj (Finset.mem_coe.2 (Finset.mem_insert_self c S))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hb)) fun h => hc (h ▸ hb)) hx.2 hxb
    obtain ⟨φ, hφc, hφi, hφD, hφS, hφV⟩ := h c (Finset.mem_insert_self c S) _ hD'
    refine ⟨φ ∘ ψ, hφc.comp hψc (mapsTo_image ψ D), hφi.comp hψi (mapsTo_image ψ D), ?_, ?_, ?_⟩
    · rw [image_comp]
      exact hψD.trans hφD
    · rw [image_comp]
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hφS
      · exact mem_of_superset (hψS b hb) hφD
    · rw [image_comp]
      intro x hx
      by_cases hxc : x ∈ V c
      · exact Or.inr ⟨c, Finset.mem_insert_self c S, hxc⟩
      · exact (hψV x (hφV x hxc hx)).imp_right fun ⟨b, hb, hxb⟩ =>
          ⟨b, Finset.mem_insert_of_mem hb, hxb⟩

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A short segment of a chart leads from a point of a manifold to an interior point. -/
theorem exists_segment (b : M) {V : Set M} (hV : V ∈ 𝓝 b) :
    ∃ w : E, extChartAt I b b + w ∈ interior (range I) ∧ (b ∈ I.interior M → w = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, extChartAt I b b + s • w ∈ (extChartAt I b).target ∧
        (extChartAt I b).symm (extChartAt I b b + s • w) ∈ V := by
  by_cases hb : b ∈ I.interior M
  · refine ⟨0, ?_, fun _ => rfl, fun s _ => ?_⟩
    · rw [add_zero]
      exact hb
    · rw [smul_zero, add_zero, extChartAt_to_inv]
      exact ⟨mem_extChartAt_target b, mem_of_mem_nhds hV⟩
  · set e := extChartAt I b with he
    set p := e b with hp
    obtain ⟨q, hq⟩ := I.nonempty_interior
    have hpR : p ∈ range I := extChartAt_target_subset_range b (mem_extChartAt_target b)
    have h1 : e.target ∩ e.symm ⁻¹' V ∈ 𝓝[range I] p :=
      inter_mem (extChartAt_target_mem_nhdsWithin b) (mem_nhdsWithin_of_mem_nhds
        ((continuousAt_extChartAt_symm b).preimage_mem_nhds (by rwa [extChartAt_to_inv])))
    have h2 : Tendsto (fun t : ℝ => p + t • (q - p)) (𝓝[≥] 0) (𝓝[range I] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => p + t • (q - p) := by fun_prop
        simpa using this.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 0))
      · filter_upwards [Icc_mem_nhdsGE one_pos] with t ht
        exact I.convex_range.add_smul_sub_mem hpR (interior_subset hq) ht
    obtain ⟨u, hu, hA⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (h2 h1)
    have hu' : 0 < min u 1 := lt_min hu one_pos
    refine ⟨min u 1 • (q - p), ?_, fun h => absurd h hb, fun s hs => ?_⟩
    · exact I.convex_range.add_smul_sub_mem_interior hpR hq ⟨hu', min_le_right _ _⟩
    · rw [smul_smul]
      exact hA ⟨mul_nonneg hs.1 hu'.le, (mul_le_of_le_one_left hu'.le hs.2).trans (min_le_left _ _)⟩

end Segment

section Ball

/-- **Finitely many points lie in a ball.**  Finitely many points of a connected open set of a
manifold of dimension at least two, some of which may lie on the boundary, lie in the interior of an
embedded closed ball. -/
theorem exists_isEmbedding_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 < finrank ℝ E) {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] {C : Set M} (hCo : IsOpen C) (hC : IsPreconnected C) (hCne : C.Nonempty)
    {S : Set M} (hS : S.Finite) (hSC : S ⊆ C) :
    ∃ φ : Metric.closedBall (0 : E) 1 → M, IsEmbedding φ ∧ S ⊆ interior (range φ) ∧
      range φ ⊆ C := by
  classical
  have hM1 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  have hSfin : Finite S := hS
  obtain ⟨V, hV, hVd⟩ := hS.t2_separation
  have hVn : ∀ b : S, V b ∩ C ∈ 𝓝 (b : M) := fun b =>
    ((hV b).2.inter hCo).mem_nhds ⟨(hV b).1, hSC b.2⟩
  choose w hw hw0 hws using fun b : S => exists_segment I b.1 (hVn b)
  set y : S → M := fun b => (extChartAt I b.1).symm (extChartAt I b.1 b + w b) with hy
  have hyV : ∀ b : S, y b ∈ V b ∩ C := fun b => by
    have := (hws b 1 ⟨zero_le_one, le_rfl⟩).2
    rwa [one_smul] at this
  have hyi : ∀ b, y b ∈ I.interior M := fun b => by
    have h1 := (hws b 1 ⟨zero_le_one, le_rfl⟩).1
    rw [one_smul] at h1
    have h2 : y b ∈ (chartAt H (b : M)).source := by
      have := (extChartAt I b.1).map_target h1
      rwa [extChartAt_source] at this
    refine (I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H _) h2).2 ?_
    have h3 : I (chartAt H b.1 (y b)) = extChartAt I b.1 b + w b :=
      (extChartAt I b.1).right_inv h1
    exact (chartAt H b.1).mem_interior_extend_target ((chartAt H b.1).map_source h2) (h3 ▸ hw b)
  have hyinj : Function.Injective y := fun a b hab => by
    by_contra hne
    exact Set.disjoint_left.1 (hVd a.2 b.2 fun h => hne (Subtype.ext h)) (hyV a).1
      (hab ▸ (hyV b).1)
  set W := C ∩ I.interior M with hW
  have hWo : IsOpen W := hCo.inter (ModelWithCorners.isOpen_interior one_ne_zero)
  obtain ⟨x₀, hx₀⟩ : W.Nonempty :=
    (ModelWithCorners.dense_interior (I := I)).inter_open_nonempty C hCo hCne
  set e₀ := extChartAt I x₀ with he₀
  set p₀ := e₀ x₀ with hp₀
  have htgt : e₀.target ∩ e₀.symm ⁻¹' W ∈ 𝓝 p₀ := by
    refine inter_mem ?_ ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds ?_)
    · exact mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx₀.2)
    · rw [extChartAt_to_inv]
      exact hWo.mem_nhds hx₀
  obtain ⟨r₁, hr₁, hball⟩ := Euclidean.nhds_basis_closedBall.mem_iff.1 htgt
  -- distinct points in the half ball
  obtain ⟨x, hxinj, hx⟩ : ∃ x : S → E, Function.Injective x ∧
      ∀ b, x b ∈ Euclidean.ball p₀ (r₁ / 2) := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    have := Module.punctured_nhds_neBot ℝ E p₀
    have h1 := (infinite_of_mem_nhds p₀ (Euclidean.ball_mem_nhds (half_pos hr₁))).to_subtype
    obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin S
    refine ⟨fun b => Infinite.natEmbedding (Euclidean.ball p₀ (r₁ / 2)) (g b), fun a b hab => ?_,
      fun b => Subtype.property _⟩
    exact g.injective (Fin.ext ((Infinite.natEmbedding _).injective (Subtype.ext hab)))
  have hxball : ∀ b, x b ∈ Euclidean.closedBall p₀ r₁ := fun b =>
    (le_of_lt (hx b)).trans (half_le_self hr₁.le)
  obtain ⟨φ, hφ, hφW, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected hE hWo
    (isPreconnected_inter_interior hCo hC) (fun z hz => hz.2) (x := fun b => e₀.symm (x b)) (y := y)
    (fun a b hab => hxinj (e₀.symm.injOn (hball (hxball a)).1 (hball (hxball b)).1 hab)) hyinj
    (fun b => (hball (hxball b)).2) (fun b => ⟨(hyV b).2, hyi b⟩)
  -- the balls, as the sets where a function is small
  set q : E → ℝ := fun v => ‖toEuclidean (v - p₀)‖ ^ 2 with hq
  have hqball : ∀ v r, 0 ≤ r → (v ∈ Euclidean.closedBall p₀ r ↔ q v ≤ r ^ 2) := fun v r hr => by
    show dist (toEuclidean v) (toEuclidean p₀) ≤ r ↔ ‖toEuclidean (v - p₀)‖ ^ 2 ≤ r ^ 2
    rw [map_sub, ← dist_eq_norm, sq_le_sq₀ dist_nonneg hr]
  set F : M → ℝ := fun z => q (e₀ (φ.symm z)) with hF
  set O : Set M := φ.symm ⁻¹' (e₀.source ∩ e₀ ⁻¹' {v | q v < r₁ ^ 2}) with hO
  have hqc : ContDiff ℝ ∞ q :=
    (toEuclidean.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ
  have hOo : IsOpen O := (isOpen_extChartAt_preimage' x₀
    (isOpen_lt hqc.continuous continuous_const)).preimage φ.symm.continuous
  have hFO : ContMDiffOn I 𝓘(ℝ, ℝ) 1 F O := by
    have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ e₀ e₀.source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact ((hqc.contMDiff.comp_contMDiffOn h1).comp φ.symm.contMDiff.contMDiffOn
      fun z hz => hz.1).of_le (by norm_cast)
  -- a regular value
  set g : S → ℝ → ℝ := fun b t => F ((extChartAt I b.1).symm (extChartAt I b.1 b + t • w b)) with hg
  set J : S → Set ℝ := fun b => {s | s ∈ Ioc (0 : ℝ) 1 ∧
    (extChartAt I b.1).symm (extChartAt I b.1 b + s • w b) ∈ O ∧ deriv (g b) s = 0} with hJ
  have hJ0 : ∀ b, MeasureTheory.volume (g b '' J b) = 0 := fun b => by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fun _ => 0) (fun s hs => ?_) fun s hs => LinearMap.det_zero''
    · have h1 := (hws b s (Ioc_subset_Icc_self hs.1)).1
      have h2 : (extChartAt I b.1).target ∈ 𝓝 (extChartAt I b.1 b + s • w b) := by
        have h3 := I.convex_range.add_smul_mem_interior
          (extChartAt_target_subset_range b.1 (mem_extChartAt_target b.1)) (hw b) hs.1
        have := extChartAt_target_mem_nhdsWithin_of_mem (I := I) h1
        rwa [mem_interior_iff_mem_nhds.1 h3 |> nhdsWithin_eq_nhds.2] at this
      have h4 : DifferentiableAt ℝ (fun v => F ((extChartAt I b.1).symm v))
          (extChartAt I b.1 b + s • w b) :=
        ((hFO.contMDiffAt (hOo.mem_nhds hs.2.1)).comp _
          ((contMDiffOn_extChartAt_symm b.1).contMDiffAt h2)).contDiffAt.differentiableAt (by simp)
      have h5 : DifferentiableAt ℝ (fun t : ℝ => extChartAt I b.1 b + t • w b) s := by fun_prop
      have h6 := h4.comp s h5
      have h7 : HasDerivAt (g b) (deriv (g b) s) s := DifferentiableAt.hasDerivAt h6
      rw [hs.2.2] at h7
      simpa using h7.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨r, hr, hrJ⟩ : ∃ r ∈ Ioo ((r₁ / 2) ^ 2) (r₁ ^ 2), ∀ b, r ∉ g b '' J b := by
    have h1 : MeasureTheory.volume (Ioo ((r₁ / 2) ^ 2) (r₁ ^ 2) \ ⋃ b, g b '' J b) ≠ 0 := by
      rw [MeasureTheory.measure_sdiff_null (MeasureTheory.measure_iUnion_null hJ0), Real.volume_Ioo]
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      nlinarith
    obtain ⟨r, hr, hr'⟩ := MeasureTheory.nonempty_of_measure_ne_zero h1
    exact ⟨r, hr, fun b hb => hr' (mem_iUnion.2 ⟨b, hb⟩)⟩
  have hr0 : 0 ≤ r := (sq_nonneg _).trans hr.1.le
  set K : Set E := Euclidean.closedBall p₀ (√r) with hK
  have hqK : ∀ v, v ∈ K ↔ q v ≤ r := fun v => by
    rw [hK, hqball v _ (Real.sqrt_nonneg r), Real.sq_sqrt hr0]
  have hKt : ∀ v ∈ K, v ∈ e₀.target ∧ e₀.symm v ∈ W := fun v hv =>
    hball ((hqball v _ hr₁.le).2 (((hqK v).1 hv).trans hr.2.le))
  set D : Set M := φ.symm ⁻¹' (e₀.source ∩ e₀ ⁻¹' K) with hD
  have hDeq : D = (fun v => φ (e₀.symm v)) '' K := by
    ext z
    refine ⟨fun hz => ⟨e₀ (φ.symm z), hz.2, ?_⟩, ?_⟩
    · simp only [e₀.left_inv hz.1, φ.apply_symm_apply]
    · rintro ⟨v, hv, rfl⟩
      rw [hD, mem_preimage, φ.symm_apply_apply]
      exact ⟨e₀.map_target (hKt v hv).1, by rwa [mem_preimage, e₀.right_inv (hKt v hv).1]⟩
  have hec : ContinuousOn (fun v => φ (e₀.symm v)) K := φ.continuous.comp_continuousOn
    ((continuousOn_extChartAt_symm x₀).mono fun v hv => (hKt v hv).1)
  have hDc : IsCompact D := hDeq ▸ Euclidean.isCompact_closedBall.image_of_continuousOn hec
  have hDW : D ⊆ W := fun z hz => by
    rw [hDeq] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    by_contra h
    exact h (mem_of_eq_of_mem (φ.injective (hφW _ h)) (hKt v hv).2)
  have hDO : D ⊆ O := fun z hz => ⟨hz.1, ((hqK _).1 hz.2).trans_lt hr.2⟩
  have hyD : ∀ b, y b ∈ interior D := fun b => by
    refine mem_interior.2 ⟨φ.symm ⁻¹' (e₀.source ∩ e₀ ⁻¹' {v | q v < r}), fun z hz =>
      ⟨hz.1, (hqK _).2 (le_of_lt hz.2)⟩, (isOpen_extChartAt_preimage' x₀
      (isOpen_lt hqc.continuous continuous_const)).preimage φ.symm.continuous, ?_⟩
    rw [← hφ, mem_preimage, φ.symm_apply_apply]
    have h1 := (hball (hxball b)).1
    refine ⟨e₀.map_target h1, ?_⟩
    rw [mem_preimage, e₀.right_inv h1]
    exact ((hqball _ _ (half_pos hr₁).le).1 (Euclidean.ball_subset_closedBall (hx b))).trans_lt hr.1
  set B : Finset M := hS.toFinset.filter (· ∈ I.boundary M) with hB
  have hBS : ∀ b ∈ B, b ∈ S := fun b hb => by simpa using (Finset.mem_filter.1 hb).1
  have hBd : (B : Set M).PairwiseDisjoint fun b => V b ∩ C := fun a ha b hb hab =>
    (hVd (hBS a ha) (hBS b hb) hab).mono inter_subset_left inter_subset_left
  obtain ⟨ψ, hψc, hψi, hψD, hψS, hψV⟩ := exists_enlarge B hBd (D := D) fun b hb D' hD' => by
    have hbM : b ∈ I.boundary M := (Finset.mem_filter.1 hb).2
    refine exists_attach hbM (hw ⟨b, hBS b hb⟩) ((hV b).2.inter hCo) (hws ⟨b, hBS b hb⟩)
      hDc.isClosed ?_ hOo hDO hFO (r := r) ?_ (interior_subset (hyD ⟨b, hBS b hb⟩)) ?_ hD'
    · exact fun h => (I.isInteriorPoint_iff_not_isBoundaryPoint b).1 (hDW h).2 hbM
    · exact fun z hz => ⟨fun h => (hqK _).1 h.2, fun h => ⟨hz.1, (hqK _).2 h⟩⟩
    · exact fun s hs hsO hsr hsd => hrJ ⟨b, hBS b hb⟩ ⟨s, ⟨hs, hsO, hsd⟩, hsr⟩
  -- the parametrised ball
  have hr0' : 0 < √r := Real.sqrt_pos.2 ((sq_nonneg _).trans_lt hr.1)
  obtain ⟨h, -, hh, -⟩ := exists_homeomorph_image_eq (s := Metric.closedBall (0 : E) 1) (t := K)
    (convex_closedBall _ _)
    ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ one_pos)⟩
    (NormedSpace.isVonNBounded_of_isBounded _ Metric.isBounded_closedBall)
    (by
      rw [hK, Euclidean.closedBall_eq_preimage]
      exact (convex_closedBall _ _).linear_preimage toEuclidean.toLinearEquiv.toLinearMap)
    ⟨p₀, mem_interior_iff_mem_nhds.2 (Euclidean.closedBall_mem_nhds hr0')⟩
    (NormedSpace.isVonNBounded_of_isBounded _ Euclidean.isCompact_closedBall.isBounded)
  rw [Metric.isClosed_closedBall.closure_eq, Euclidean.isClosed_closedBall.closure_eq] at hh
  set Φ : Metric.closedBall (0 : E) 1 → M := fun v => ψ (φ (e₀.symm (h v))) with hΦ
  have hhK : ∀ v : Metric.closedBall (0 : E) 1, h v ∈ K := fun v =>
    hh.subset (mem_image_of_mem h v.2)
  have hhD : ∀ v : Metric.closedBall (0 : E) 1, φ (e₀.symm (h v)) ∈ D := fun v =>
    hDeq.superset (mem_image_of_mem _ (hhK v))
  have hΦr : range Φ = ψ '' D := by
    rw [hDeq, hK, ← hh, image_image, image_image]
    exact (image_eq_range (fun v => ψ (φ (e₀.symm (h v)))) _).symm
  have hΦc : Continuous Φ := hψc.comp_continuous
    (hec.comp_continuous (h.continuous.comp continuous_subtype_val) hhK) hhD
  have hΦi : Function.Injective Φ := fun a b hab => Subtype.ext (h.injective
    (e₀.symm.injOn (hKt _ (hhK a)).1 (hKt _ (hhK b)).1
      (φ.injective (hψi (hhD a) (hhD b) hab))))
  refine ⟨Φ, (hΦc.isClosedEmbedding hΦi).isEmbedding, fun b hb => ?_, ?_⟩
  · rw [hΦr]
    by_cases hbM : b ∈ I.interior M
    · have h1 : y ⟨b, hb⟩ = b := by
        simp only [hy, hw0 ⟨b, hb⟩ hbM, add_zero, extChartAt_to_inv]
      exact interior_mono hψD (h1 ▸ hyD ⟨b, hb⟩)
    · exact mem_interior_iff_mem_nhds.2 (hψS b (Finset.mem_filter.2 ⟨by simpa using hb,
        (I.isBoundaryPoint_iff_not_isInteriorPoint b).2 hbM⟩))
  · rw [hΦr]
    intro x hx
    rcases hψV x hx with hx | ⟨b, -, hx⟩
    · exact (hDW hx).1
    · exact hx.2

end Ball

end EulerVect
