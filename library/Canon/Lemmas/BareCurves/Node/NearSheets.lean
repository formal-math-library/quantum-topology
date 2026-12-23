/-
Lemmas only: surfaces near a curve with sheets, in coordinates.
-/
import Canon.Lemmas.BareCurves.NearTangent
import Canon.Lemmas.BareCurves.Node.ChartInverse
import Canon.Lemmas.BareCurves.Node.SheetCharts

/-!
# Surfaces near a curve with sheets

A surface is near a curve with sheets, with its tangent planes, if this holds off the sheets and the
sheets are near in the coordinates, with their derivatives.

## Main results

* `BareCurves.HasSheets.eventually_norm_sub_le`: the sheets of near surfaces are near.
* `BareCurves.HasSheets.exists_forall_mem`: the converse.
-/

open Filter Function Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {u : S → X} {α : Type*} {l : Filter α} {w : α → S → X}

variable {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] in
theorem HasSheets.isCompact (h : HasSheets J' i t₀ u φ U Ω κ) {s : ℝ} (hs : s < 2) :
    IsCompact {a ∈ Ω | ‖a‖ ≤ s} := by
  refine (isCompact_closedBall (0 : ℂ) s).of_isClosed_subset ?_
    fun a ha => mem_closedBall_zero_iff.2 ha.2
  obtain rfl | rfl := h.domain
  · have h1 : {a ∈ halfDisc 2 | ‖a‖ ≤ s} = {a | 0 ≤ a.im} ∩ {a | ‖a‖ ≤ s} := by
      ext a
      exact ⟨fun ha => ⟨ha.1.1, ha.2⟩, fun ha => ⟨⟨ha.1, ha.2.trans_lt hs⟩, ha.2⟩⟩
    rw [h1]
    exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)
  · have h1 : {a ∈ ball (0 : ℂ) 2 | ‖a‖ ≤ s} = {a | ‖a‖ ≤ s} := by
      ext a
      exact ⟨fun ha => ha.2, fun ha => ⟨mem_ball_zero_iff.2 (ha.trans_lt hs), ha⟩⟩
    rw [h1]
    exact isClosed_le continuous_norm continuous_const

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] in
theorem HasSheets.isClosed_sheets [T2Space S] (h : HasSheets J' i t₀ u φ U Ω κ) {s : ℝ}
    (hs : s < 2) : IsClosed {p | ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ s ∧ κ k a = p} := by
  have h1 : {p | ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ s ∧ κ k a = p} = ⋃ k, κ k '' {a ∈ Ω | ‖a‖ ≤ s} := by
    ext p
    simp [and_assoc]
  rw [h1]
  exact isClosed_iUnion_of_finite fun k => ((h.isCompact hs).image_of_continuousOn
    ((h.contMDiffOn k).continuousOn.mono (sep_subset _ _))).isClosed

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] in
theorem HasSheets.isOpen_sheet (h : HasSheets J' i t₀ u φ U Ω κ) (k : Fin n) :
    IsOpen (κ k '' Ω) := by
  have := (h.isOpenEmbedding k).isOpen_range
  rwa [← image_eq_range] at this

/-- The coordinates and their derivatives are continuous functions of the time and the tangent
vector. -/
theorem IsFlatChart.continuousOn_mfderiv (h : IsFlatChart J' i φ U) :
    ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X =>
      ((φ q.1 q.2.1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ q.1) q.2.1 q.2.2) :
        (Fin 3 → ℂ) × (Fin 3 → ℂ))) {q | (q.1, q.2.1) ∈ U} := by
  have h1 := h.contMDiffOn.continuousOn_tangentMapWithin (by simp) h.isOpen.uniqueMDiffOn
  have h2 : Continuous fun q : ℝ × TangentBundle 𝓘(ℝ, E) X =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, E) X).symm (⟨q.1, (0 : ℝ)⟩, q.2) := by
    refine (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      (Continuous.prodMk ?_ continuous_snd)
    have h3 : Continuous fun t : ℝ => (t, (0 : ℝ)) := by fun_prop
    exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp h3).comp continuous_fst
  have h3 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℂ)).continuous.comp_continuousOn
    (h1.comp h2.continuousOn fun q hq => hq)
  refine h3.congr fun ⟨t, x, v⟩ hq => Prod.ext rfl ?_
  have h4 := ((h.contMDiffOn _ hq).contMDiffAt (h.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)
  have h5 := h4.hasMFDerivAt.comp x ((mdifferentiableAt_const (c := t)).prodMk
    (mdifferentiableAt_id (I := 𝓘(ℝ, E)))).hasMFDerivAt
  have h6 := congrArg (fun L : E →L[ℝ] ℝ × E => L v)
    (mfderiv_prod_right (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (x₀ := t) (y₀ := x))
  have h7 := congrArg (fun L : E →L[ℝ] Fin 3 → ℂ => L v) h5.mfderiv
  have h8 := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ, Fin 3 → ℂ))
    (f := fun q : ℝ × X => φ q.1 q.2) (h.isOpen.mem_nhds hq)
  exact h7.trans ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ)
    (fun q : ℝ × X => φ q.1 q.2) (t, x)) h6).trans
      (congrArg (fun L : ℝ × E →L[ℝ] Fin 3 → ℂ => L (0, v)) h8.symm))

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The derivative of a sheet in the coordinates. -/
theorem HasSheets.fderivWithin_apply (h : HasSheets J' i t₀ u φ U Ω κ) {t : ℝ} {w : S → X}
    (k : Fin n) {a : ℂ} (ha : a ∈ Ω) (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) w (κ k a))
    (hU : (t, w (κ k a)) ∈ U) :
    DifferentiableWithinAt ℝ (fun a => φ t (w (κ k a))) Ω a ∧ ∀ ξ,
      fderivWithin ℝ (fun a => φ t (w (κ k a))) Ω a ξ =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (w (κ k a)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) w (κ k a)
          (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a ξ)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (w (κ k a)) := by
    have h2 := ((h.isFlatChart.contMDiffOn _ hU).contMDiffAt
      (h.isFlatChart.isOpen.mem_nhds hU)).mdifferentiableAt (by simp)
    exact h2.comp (w (κ k a)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h2 := (h1.hasMFDerivAt.comp (κ k a) hw.hasMFDerivAt).comp_hasMFDerivWithinAt a
    ((h.contMDiffOn k).mdifferentiableOn (by simp) a ha).hasMFDerivWithinAt
  have h3 := h2.mfderivWithin (h.uniqueDiffOn a ha).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h3
  exact ⟨h2.mdifferentiableWithinAt.differentiableWithinAt, fun ξ =>
    congrArg (fun L : ℂ →L[ℝ] Fin 3 → ℂ => L ξ) h3⟩

/-- The sheets of near surfaces are near, with their derivatives. -/
theorem HasSheets.tendsto_sheet (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {t : α → ℝ} (ht : Tendsto t l (𝓝 t₀))
    (hw : Tendsto w l (nearTangent E u)) (hw' : ∀ᶠ q in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w q))
    (k : Fin n) {a₀ : ℂ} (ha₀ : a₀ ∈ Ω) (ξ : ℂ) :
    (∀ᶠ q in l ×ˢ 𝓝[Ω] a₀, (t q.1, w q.1 (κ k q.2)) ∈ U) ∧
      Tendsto (fun q : α × ℂ => (φ (t q.1) (w q.1 (κ k q.2)),
        fderivWithin ℝ (fun a => φ (t q.1) (w q.1 (κ k a))) Ω q.2 ξ)) (l ×ˢ 𝓝[Ω] a₀)
          (𝓝 (φ t₀ (u (κ k a₀)), fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a₀ ξ)) := by
  let τ (a : ℂ) : TangentBundle (𝓡∂ 2) S :=
    tangentMapWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω ⟨a, ξ⟩
  have h1 : Tendsto τ (𝓝[Ω] a₀) (𝓝 (τ a₀)) := by
    have h2 : Continuous fun a : ℂ => (⟨a, ξ⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := by
      have h3 : Continuous fun a : ℂ => (a, ξ) := by fun_prop
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp h3
    exact ((h.contMDiffOn k).continuousOn_tangentMapWithin (by simp)
      h.uniqueDiffOn.uniqueMDiffOn).comp h2.continuousOn (fun a ha => ha) a₀ ha₀
  have h2 := ((tendsto_nearTangent_iff hu).1 hw (τ a₀) (mem_univ _)).comp
    (tendsto_fst.prodMk (h1.comp tendsto_snd) : Tendsto (fun q : α × ℂ => (q.1, τ q.2))
      (l ×ˢ 𝓝[Ω] a₀) (l ×ˢ 𝓝 (τ a₀)))
  have h3 := (ht.comp tendsto_fst).prodMk_nhds h2
  have h4 : IsOpen {q : ℝ × TangentBundle 𝓘(ℝ, E) X | (q.1, q.2.1) ∈ U} :=
    h.isFlatChart.isOpen.preimage
      (continuous_fst.prodMk ((FiberBundle.continuous_proj E _).comp continuous_snd))
  have h5 := h4.mem_nhds (show (t₀, tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u (τ a₀)) ∈ _ from
    (h.mem k a₀ ha₀).1)
  have h6 : ∀ᶠ q in l ×ˢ 𝓝[Ω] a₀, (t q.1, w q.1 (κ k q.2)) ∈ U := h3.eventually_mem h5
  have h7 := ((h.isFlatChart.continuousOn_mfderiv.continuousAt h5).tendsto.comp h3)
  refine ⟨h6, ?_⟩
  rw [(h.fderivWithin_apply k ha₀ (hu.mdifferentiableAt (by simp)) (h.mem k a₀ ha₀).1).2]
  refine h7.congr' ?_
  filter_upwards [h6, hw'.prod_inl (𝓝[Ω] a₀), tendsto_snd.eventually_mem self_mem_nhdsWithin]
    with q h6 h8 h9
  exact Prod.ext rfl ((h.fderivWithin_apply k h9 (h8.mdifferentiableAt (by simp)) h6).2 ξ).symm

theorem norm_le_add_apply_I {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : ℂ →L[ℝ] V) : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  refine L.opNorm_le_bound (by positivity) fun z => ?_
  have h1 : L z = z.re • L 1 + z.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (norm_nonneg _)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (norm_nonneg _)

/-- The sheets of near surfaces are uniformly near, with their derivatives. -/
theorem HasSheets.eventually_norm_sub_le (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {s : ℝ} (hs : s < 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ nearTangent E u, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2 → ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s →
      (q.1, q.2 (κ k a)) ∈ U ∧ ‖φ q.1 (q.2 (κ k a)) - φ t₀ (u (κ k a))‖ ≤ ε ∧
        ‖fderivWithin ℝ (fun a => φ q.1 (q.2 (κ k a))) Ω a -
          fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a‖ ≤ ε := by
  refine (eventually_inf_principal
    (s := {q : ℝ × (S → X) | ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2})).1 ?_
  set l := (𝓝 t₀ ×ˢ nearTangent E u) ⊓ 𝓟 {q | ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2} with hl
  have h1 : Tendsto (fun q : ℝ × (S → X) => q.1) l (𝓝 t₀) := tendsto_fst.mono_left inf_le_left
  have h2 : Tendsto (fun q : ℝ × (S → X) => q.2) l (nearTangent E u) :=
    tendsto_snd.mono_left inf_le_left
  have h3 : ∀ᶠ q in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2 := mem_inf_of_right (mem_principal_self _)
  refine eventually_all.2 fun k => ?_
  suffices h4 : ∀ a₀ ∈ {a ∈ Ω | ‖a‖ ≤ s}, {q : (ℝ × (S → X)) × ℂ | q.2 ∈ Ω →
      (q.1.1, q.1.2 (κ k q.2)) ∈ U ∧ ‖φ q.1.1 (q.1.2 (κ k q.2)) - φ t₀ (u (κ k q.2))‖ ≤ ε ∧
        ‖fderivWithin ℝ (fun a => φ q.1.1 (q.1.2 (κ k a))) Ω q.2 -
          fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω q.2‖ ≤ ε} ∈ l ×ˢ 𝓝 a₀ by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 ((h.isCompact hs).mem_prod_nhdsSet_of_forall h4)
    filter_upwards [hA] with q hq a ha has
    exact hAB (mk_mem_prod hq (subset_of_mem_nhdsSet hB ⟨ha, has⟩)) ha
  rintro a₀ ⟨ha₀, -⟩
  have h4 : Tendsto (fun _ : ℝ × (S → X) => u) l (nearTangent E u) :=
    (tendsto_nearTangent_iff hu).2 fun v _ =>
      (hu.continuous_tangentMap (by simp)).continuousAt.tendsto.comp tendsto_snd
  have h5 (ξ : ℂ) : ∀ᶠ q in l ×ˢ 𝓝[Ω] a₀, (q.1.1, q.1.2 (κ k q.2)) ∈ U ∧
      ‖φ q.1.1 (q.1.2 (κ k q.2)) - φ t₀ (u (κ k q.2))‖ ≤ ε ∧
        ‖fderivWithin ℝ (fun a => φ q.1.1 (q.1.2 (κ k a))) Ω q.2 ξ -
          fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω q.2 ξ‖ ≤ ε / 2 := by
    obtain ⟨h6, h7⟩ := h.tendsto_sheet hu h1 h2 h3 k ha₀ ξ
    obtain ⟨-, h8⟩ := h.tendsto_sheet hu (tendsto_const_nhds (x := t₀)) h4
      (.of_forall fun _ => hu) k ha₀ ξ
    have h9 := h7.sub h8
    rw [sub_self] at h9
    filter_upwards [h6, h9.eventually (Metric.closedBall_mem_nhds _ (half_pos hε))] with q h6 h9
    have h10 := (mem_closedBall_zero_iff.1 h9)
    exact ⟨h6, (norm_fst_le _).trans (h10.trans (by linarith)), (norm_snd_le _).trans h10⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 ((h5 1).and (h5 Complex.I))
  refine mem_of_superset (prod_mem_prod hA (mem_nhdsWithin_iff_eventually.1 hB)) fun q hq hqΩ => ?_
  have h6 := hAB (mk_mem_prod hq.1 (hq.2 hqΩ))
  exact ⟨h6.1.1, h6.1.2.1, (norm_le_add_apply_I _).trans
    ((add_le_add h6.1.2.2 h6.2.2.2).trans_eq (add_halves ε))⟩

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The inverse of the derivative of a sheet is the first coordinate. -/
theorem HasSheets.mfderivWithin_apply (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (k : Fin n) {a : ℂ} (ha : a ∈ Ω)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a ((show Fin 3 → ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u (κ k a)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (κ k a) v)) 0) =
        v := by
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a
  let N : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) 0).comp
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u (κ k a)) : E →L[ℝ] Fin 3 → ℂ).comp
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (κ k a) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
  have h1 (ξ : ℂ) : N (L ξ) = ξ := by
    obtain ⟨h2, h3⟩ := h.fderivWithin_apply k ha (hu.mdifferentiableAt (by simp)) (h.mem k a ha).1
    have h4 := (hasFDerivWithinAt_pi'.1 h2.hasFDerivWithinAt 0).congr
      (fun b hb => (h.apply_zero k b hb).symm) (h.apply_zero k a ha).symm
    exact (congrFun (h3 ξ) 0).symm.trans
      (DFunLike.congr_fun ((h.uniqueDiffOn a ha).eq h4 (hasFDerivWithinAt_id a Ω)) ξ)
  have h2 : Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  obtain ⟨ξ, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) h2).1 (LeftInverse.injective h1) v
  exact congrArg L (h1 ξ)

/-- The derivatives of maps of a vector space, with a parameter. -/
theorem continuousOn_tangentMap_right {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Z : Set (ℝ × V)} (hZ : IsOpen Z) {ψ : ℝ → V → X}
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ (fun q => ψ q.1 q.2) Z) :
    ContinuousOn (fun q : ℝ × V × V => tangentMap 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ q.1) ⟨q.2.1, q.2.2⟩)
      {q | (q.1, q.2.1) ∈ Z} := by
  have h1 := hψ.continuousOn_tangentMapWithin (by simp) hZ.uniqueMDiffOn
  have h2 : Continuous fun q : ℝ × V × V =>
      (⟨(q.1, q.2.1), ((0 : ℝ), q.2.2)⟩ : TangentBundle 𝓘(ℝ, ℝ × V) (ℝ × V)) := by
    have h3 : Continuous fun q : ℝ × V × V => ((q.1, q.2.1), ((0 : ℝ), q.2.2)) := by fun_prop
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × V)).symm.continuous.comp h3
  refine (h1.comp h2.continuousOn fun q hq => hq).congr fun ⟨t, z, ζ⟩ hq => ?_
  have h3 := ((hψ _ hq).contMDiffAt (hZ.mem_nhds hq)).mdifferentiableAt (by simp)
  have h4 := h3.hasMFDerivAt.comp z
    (((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)).hasMFDerivAt)
  have h5 := congrArg (fun L : V →L[ℝ] E => L ζ) h4.mfderiv
  have h6 := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ × V)) (I' := 𝓘(ℝ, E))
    (f := fun q : ℝ × V => ψ q.1 q.2) (hZ.mem_nhds hq)
  refine congrArg (Bundle.TotalSpace.mk (E := (TangentSpace 𝓘(ℝ, E) : X → Type)) (ψ t z)) ?_
  exact h5.trans (congrArg (fun L : ℝ × V →L[ℝ] E => L (0, ζ)) h6.symm)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
private theorem mk_eq_mk {x y : X} {e e' : E} (hx : x = y) (he : e = e') :
    (⟨x, e⟩ : TangentBundle 𝓘(ℝ, E) X) = ⟨y, e'⟩ := by rw [hx, he]

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) ∞ S] in
/-- In the coordinates, a surface near a sheet is given by the inverse of the chart. -/
theorem HasSheets.tangentMap_eq (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {Z : Set (ℝ × (Fin 3 → ℂ))} {ψ : ℝ → (Fin 3 → ℂ) → X}
    (hZ : IsOpen Z) (hψ : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 3 → ℂ)) 𝓘(ℝ, E) ∞ (fun q => ψ q.1 q.2) Z)
    (hφψ : ∀ q ∈ U, (q.1, φ q.1 q.2) ∈ Z ∧ ψ q.1 (φ q.1 q.2) = q.2) {t : ℝ} {w : S → X}
    {k : Fin n} {a : ℂ} (ha : a ∈ Ω) (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) w (κ k a))
    (hU : (t, w (κ k a)) ∈ U) (v : EuclideanSpace ℝ (Fin 2)) :
    tangentMap (𝓡∂ 2) 𝓘(ℝ, E) w ⟨κ k a, v⟩ = tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (ψ t)
      ⟨φ t (w (κ k a)), fderivWithin ℝ (fun a => φ t (w (κ k a))) Ω a ((show Fin 3 → ℂ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u (κ k a))
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (κ k a) v)) 0)⟩ := by
  have h1 : w =ᶠ[𝓝 (κ k a)] fun p => ψ t (φ t (w p)) := by
    have h2 : ContinuousAt (fun p => (t, w p)) (κ k a) :=
      continuousAt_const.prodMk hw.continuousAt
    filter_upwards [h2.preimage_mem_nhds (h.isFlatChart.isOpen.mem_nhds hU)] with p hp
    exact (hφψ _ hp).2.symm
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (w (κ k a)) := by
    have h2 := ((h.isFlatChart.contMDiffOn _ hU).contMDiffAt
      (h.isFlatChart.isOpen.mem_nhds hU)).mdifferentiableAt (by simp)
    exact h2.comp (w (κ k a)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h3 : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (ψ t) (φ t (w (κ k a))) := by
    have h3 := ((hψ _ (hφψ _ hU).1).contMDiffAt (hZ.mem_nhds (hφψ _ hU).1)).mdifferentiableAt
      (by simp)
    exact h3.comp (φ t (w (κ k a))) ((differentiableAt_const t).prodMk
      differentiableAt_id).mdifferentiableAt
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
    (h1.mfderiv_eq.trans (h3.hasMFDerivAt.comp (κ k a)
      (h2.hasMFDerivAt.comp (κ k a) hw.hasMFDerivAt)).mfderiv)
  refine mk_eq_mk (hφψ _ hU).2.symm (h4.trans (congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (ψ t)
    (φ t (w (κ k a)))) ?_))
  refine Eq.trans ?_ ((h.fderivWithin_apply k ha hw hU).2 _).symm
  rw [h.mfderivWithin_apply hu k ha v]
  rfl

/-- Surfaces tend to `u` if off the sheets they agree with surfaces that do, and the sheets
converge in the coordinates, with their derivatives. -/
theorem HasSheets.tendsto_nearTangent [T2Space S] (h : HasSheets J' i t₀ u φ U Ω κ)
    (hE : Module.finrank ℝ E = 6) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {t : α → ℝ}
    (ht : Tendsto t l (𝓝 t₀)) {w₀ : α → S → X} (hw₀ : Tendsto w₀ l (nearTangent E u)) {s : ℝ}
    (hs : s < 2) (h1 : ∀ᶠ q in l, ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a) →
      w q =ᶠ[𝓝 p] w₀ q)
    (h2 : ∀ᶠ q in l, ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) (w q) (κ k a) ∧
      (t q, w q (κ k a)) ∈ U)
    (h3 : ∀ ε > 0, ∀ᶠ q in l, ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s →
      ‖φ (t q) (w q (κ k a)) - φ t₀ (u (κ k a))‖ ≤ ε ∧
        ‖fderivWithin ℝ (fun a => φ (t q) (w q (κ k a))) Ω a -
          fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a‖ ≤ ε) :
    Tendsto w l (nearTangent E u) := by
  obtain ⟨Z, ψ, hZ, hψ, -, hφψ, -⟩ := h.exists_inverse hE
  refine (tendsto_nearTangent_iff hu).2 fun v _ => ?_
  let D : Set S := {p | ∃ k, ∃ a ∈ Ω, ‖a‖ ≤ s ∧ κ k a = p}
  have hD : IsClosed D := h.isClosed_sheets hs
  let A : Set (TangentBundle (𝓡∂ 2) S) := {v | v.1 ∈ D}
  have hA : IsClosed A := hD.preimage (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2)) _)
  have h4 : l ×ˢ 𝓝 v = l ×ˢ 𝓝[A] v ⊔ l ×ˢ 𝓝[Aᶜ] v := by
    rw [← prod_sup, ← nhdsWithin_union, union_compl_self, nhdsWithin_univ]
  rw [h4]
  refine Tendsto.sup ?_ ?_
  · by_cases hv : v ∈ A
    swap
    · rw [show 𝓝[A] v = ⊥ from notMem_closure_iff_nhdsWithin_eq_bot.1 (hA.closure_eq.symm ▸ hv),
        prod_bot]
      exact tendsto_bot
    obtain ⟨k, a₀, ha₀, -, hv'⟩ := hv
    obtain ⟨p₀, η₀⟩ := v
    obtain rfl : κ k a₀ = p₀ := hv'
    set v : TangentBundle (𝓡∂ 2) S := ⟨κ k a₀, η₀⟩
    -- the point and the tangent vector in the coordinates
    let Λ (v : TangentBundle (𝓡∂ 2) S) : (Fin 3 → ℂ) × (Fin 3 → ℂ) := (φ t₀ (u v.1),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u v.1) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u v.1 v.2))
    have hΛ {a : ℂ} (ha : a ∈ Ω) (η : EuclideanSpace ℝ (Fin 2)) :
        fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a ((Λ ⟨κ k a, η⟩).2 0) =
          (Λ ⟨κ k a, η⟩).2 := by
      rw [(h.fderivWithin_apply k ha (hu.mdifferentiableAt (by simp)) (h.mem k a ha).1).2]
      exact congrArg (fun e : EuclideanSpace ℝ (Fin 2) => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀)
        (u (κ k a)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (κ k a) e)) (h.mfderivWithin_apply hu k ha η)
    have h5 : ContinuousAt Λ v := by
      have h6 : ContinuousAt (fun v => (t₀, tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u v)) v :=
        continuousAt_const.prodMk (hu.continuous_tangentMap (by simp)).continuousAt
      have h7 : IsOpen {q : ℝ × TangentBundle 𝓘(ℝ, E) X | (q.1, q.2.1) ∈ U} :=
        h.isFlatChart.isOpen.preimage
          (continuous_fst.prodMk ((FiberBundle.continuous_proj E _).comp continuous_snd))
      exact ContinuousAt.comp (f := fun v => (t₀, tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u v))
        (h.isFlatChart.continuousOn_mfderiv.continuousAt (h7.mem_nhds
          (show (t₀, u v.1) ∈ U from (h.mem k a₀ ha₀).1))) h6
    have h6 : ∀ᶠ q in l ×ˢ 𝓝[A] v, ∃ a ∈ Ω, ‖a‖ ≤ s ∧ κ k a = q.2.1 := by
      have h7 : ∀ᶠ v' in 𝓝 v, v'.1 ∈ κ k '' Ω := by
        exact (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2)) _).continuousAt
          |>.preimage_mem_nhds ((h.isOpen_sheet k).mem_nhds ⟨a₀, ha₀, rfl⟩)
      filter_upwards [tendsto_snd.eventually_mem (mem_nhdsWithin_of_mem_nhds h7),
        tendsto_snd.eventually_mem self_mem_nhdsWithin] with q h8 h9
      obtain ⟨a, ha, h8⟩ := h8
      obtain ⟨k', a', ha', has, h9⟩ := h9
      obtain ⟨rfl, -⟩ := h.eq_and_eq ha' ha (h9.trans h8.symm)
      exact ⟨a', ha', has, h9⟩
    let f (q : α × TangentBundle (𝓡∂ 2) S) : (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
      (φ (t q.1) (w q.1 q.2.1), fderivWithin ℝ (fun a => φ (t q.1) (w q.1 (κ k a))) Ω
        ((Λ q.2).1 0) ((Λ q.2).2 0))
    have h7 : Tendsto f (l ×ˢ 𝓝[A] v) (𝓝 (Λ v)) := by
      have h8 : Tendsto (fun q : α × TangentBundle (𝓡∂ 2) S => Λ q.2) (l ×ˢ 𝓝[A] v) (𝓝 (Λ v)) :=
        (h5.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_snd
      refine tendsto_of_tendsto_of_dist h8 (Metric.tendsto_nhds.2 fun δ hδ => ?_)
      have h9 : 0 < ‖Λ v‖ + 2 := by positivity
      filter_upwards [(h3 (δ / (‖Λ v‖ + 2)) (by positivity)).prod_inl _, h6,
        h8.norm.eventually_lt_const (lt_add_one _)] with ⟨q, p, η⟩ h10 ⟨a, ha, has, hq⟩ h11
      obtain rfl : κ k a = p := hq
      obtain ⟨h12, h13⟩ := h10 k a ha has
      have h14 : (Λ ⟨κ k a, η⟩).1 0 = a := h.apply_zero k a ha
      rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
      have h16 : ‖f (q, ⟨κ k a, η⟩) - Λ ⟨κ k a, η⟩‖ ≤ δ / (‖Λ v‖ + 2) * (‖Λ v‖ + 1) := by
        refine norm_prod_le_iff.2 ⟨h12.trans (le_mul_of_one_le_right (by positivity)
          (by linarith [norm_nonneg (Λ v)])), ?_⟩
        have h17 : (f (q, ⟨κ k a, η⟩) - Λ ⟨κ k a, η⟩).2 =
            (fderivWithin ℝ (fun a => φ (t q) (w q (κ k a))) Ω a -
              fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a) ((Λ ⟨κ k a, η⟩).2 0) := by
          rw [sub_apply, hΛ ha η]
          exact congrArg (fun b => fderivWithin ℝ (fun a => φ (t q) (w q (κ k a))) Ω b
            ((Λ ⟨κ k a, η⟩).2 0) - (Λ ⟨κ k a, η⟩).2) h14
        rw [h17]
        exact (ContinuousLinearMap.le_of_opNorm_le _ h13 _).trans (mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm _ 0).trans ((norm_snd_le _).trans h11.le)) (by positivity))
      refine h16.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ h9]
      nlinarith
    have h8 := (continuousOn_tangentMap_right hZ hψ).continuousAt (x := (t₀, Λ v))
      ((hZ.preimage (continuous_fst.prodMk continuous_snd.fst)).mem_nhds
        (hφψ _ (h.mem k a₀ ha₀).1).1)
    have h9 := h8.tendsto.comp ((ht.comp tendsto_fst).prodMk_nhds h7)
    have h10 := h.tangentMap_eq hu hZ hψ hφψ ha₀ (hu.mdifferentiableAt (by simp))
      (h.mem k a₀ ha₀).1 η₀
    have h11 : tangentMap (𝓡∂ 2) 𝓘(ℝ, E) u v =
        tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (ψ t₀) ⟨(Λ v).1, (Λ v).2⟩ :=
      h10.trans (congrArg (fun ζ : Fin 3 → ℂ => tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (ψ t₀)
        ⟨(Λ v).1, ζ⟩) (hΛ ha₀ η₀))
    rw [h11]
    refine h9.congr' ?_
    filter_upwards [h6, h2.prod_inl _] with ⟨q, p, η⟩ ⟨a, ha, has, hq⟩ h12
    obtain rfl : κ k a = p := hq
    obtain ⟨h13, h14⟩ := h12 k a ha has
    refine Eq.trans ?_ (h.tangentMap_eq hu hZ hψ hφψ ha h13 h14 η).symm
    exact congrArg (fun b => tangentMap 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, E) (ψ (t q)) ⟨φ (t q) (w q (κ k a)),
      fderivWithin ℝ (fun a => φ (t q) (w q (κ k a))) Ω b ((Λ ⟨κ k a, η⟩).2 0)⟩)
        (h.apply_zero k a ha)
  · refine (((tendsto_nearTangent_iff hu).1 hw₀ v (mem_univ _)).mono_left
      (prod_mono_right l nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [h1.prod_inl _, tendsto_snd.eventually_mem self_mem_nhdsWithin] with q hq hq'
    have h5 := hq q.2.1 fun k a ha has h6 => hq' ⟨k, a, ha, has, h6.symm⟩
    exact mk_eq_mk h5.self_of_nhds.symm (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
      L q.2.2) h5.mfderiv_eq.symm)

/-- A criterion for surfaces near `u`: off the sheets they agree with surfaces near `u`, and the
sheets are near in the coordinates, with their derivatives. -/
theorem HasSheets.exists_forall_mem [T2Space S] (h : HasSheets J' i t₀ u φ U Ω κ)
    (hE : Module.finrank ℝ E = 6) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {s : ℝ} (hs : s < 2)
    {𝒰 : Set (S → X)} (h𝒰 : 𝒰 ∈ nearTangent E u) :
    ∃ ε > 0, ∀ᶠ q in 𝓝 t₀ ×ˢ nearTangent E u, ∀ w : S → X,
      (∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a) → w =ᶠ[𝓝 p] q.2) →
      (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) w (κ k a) ∧
        (q.1, w (κ k a)) ∈ U ∧ ‖φ q.1 (w (κ k a)) - φ t₀ (u (κ k a))‖ ≤ ε ∧
          ‖fderivWithin ℝ (fun a => φ q.1 (w (κ k a))) Ω a -
            fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a‖ ≤ ε) → w ∈ 𝒰 := by
  let C (ε : {ε : ℝ // 0 < ε}) : Set ((ℝ × (S → X)) × (S → X)) := {q |
    (∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a) → q.2 =ᶠ[𝓝 p] q.1.2) ∧
      ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) q.2 (κ k a) ∧
        (q.1.1, q.2 (κ k a)) ∈ U ∧ ‖φ q.1.1 (q.2 (κ k a)) - φ t₀ (u (κ k a))‖ ≤ ε ∧
          ‖fderivWithin ℝ (fun a => φ q.1.1 (q.2 (κ k a))) Ω a -
            fderivWithin ℝ (fun a => φ t₀ (u (κ k a))) Ω a‖ ≤ ε}
  let l := (𝓝 t₀ ×ˢ nearTangent E u).comap Prod.fst ⊓ ⨅ ε, 𝓟 (C ε)
  have hC (ε) : ∀ᶠ q in l, q ∈ C ε :=
    mem_inf_of_right (mem_iInf_of_mem ε (mem_principal_self _))
  have h0 : Tendsto Prod.fst l (𝓝 t₀ ×ˢ nearTangent E u) := tendsto_comap.mono_left inf_le_left
  have h1 : Tendsto Prod.snd l (nearTangent E u) :=
    h.tendsto_nearTangent hE hu (tendsto_fst.comp h0) (tendsto_snd.comp h0) hs
      ((hC ⟨1, one_pos⟩).mono fun q hq => hq.1)
      ((hC ⟨1, one_pos⟩).mono fun q hq k a ha has => ⟨(hq.2 k a ha has).1, (hq.2 k a ha has).2.1⟩)
      fun ε hε => (hC ⟨ε, hε⟩).mono fun q hq k a ha has => (hq.2 k a ha has).2.2
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff_superset.1 (h1 h𝒰)
  obtain ⟨A', hA', hA''⟩ := hA
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  have h2 {ε ε' : {ε : ℝ // 0 < ε}} (h : ε ≤ ε') : C ε ⊆ C ε' := fun q hq => ⟨hq.1,
    fun k a ha has => ⟨(hq.2 k a ha has).1, (hq.2 k a ha has).2.1, (hq.2 k a ha has).2.2.1.trans h,
      (hq.2 k a ha has).2.2.2.trans h⟩⟩
  obtain ⟨ε, hε⟩ := (mem_iInf_of_directed (f := fun ε => 𝓟 (C ε)) (fun ε ε' => ⟨min ε ε',
    principal_mono.2 (h2 (min_le_left _ _)), principal_mono.2 (h2 (min_le_right _ _))⟩) B).1 hB
  exact ⟨ε, ε.2, mem_of_superset hA' fun q hq w h1 h2 => hAB ⟨hA'' (a := (q, w)) hq, hε ⟨h1, h2⟩⟩⟩

end BareCurves
