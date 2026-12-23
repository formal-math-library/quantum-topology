/-
Smooth maps of bounded continuous functions with values in a Banach space.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Multiplier
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth maps of bounded functions

A map which is smooth on an open set acts on the bounded continuous functions near one whose values
lie in a compact part of the set.  The action is smooth, and its derivative is the derivative at
each point.  Here the spaces may have infinite dimension.

## Main definitions

* `SemilinearFlow.superpose f c`: the function `t ↦ f (c t)`.
* `SemilinearFlow.pairPath`: two bounded functions as one.

## Main results

* `SemilinearFlow.contDiffAt_superpose`: smoothness.
* `SemilinearFlow.eventually_superpose_apply`: the values.
* `SemilinearFlow.eventually_hasFDerivAt_superpose`: the derivative, for paths.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (mulOp mulOp_apply)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {α : Type*} [TopologicalSpace α]

/-- The function `t ↦ f (c t)`, zero if it is not bounded and continuous. -/
def superpose (f : E → F) (c : α →ᵇ E) : α →ᵇ F :=
  open Classical in
  if h : Continuous (fun t => f (c t)) ∧ ∃ C, ∀ t, ‖f (c t)‖ ≤ C then
    .ofNormedAddCommGroup _ h.1 _ h.2.choose_spec
  else 0

/-- The map is bounded and Lipschitz on the balls round the values of a function. -/
structure IsTame (f : E → F) (c₀ : α →ᵇ E) (δ C : ℝ) : Prop where
  norm_le (t : α) (z : E) : z ∈ ball (c₀ t) δ → ‖f z‖ ≤ C
  norm_sub_le (t : α) (z w : E) : z ∈ ball (c₀ t) δ → w ∈ ball (c₀ t) δ → ‖f z - f w‖ ≤ C * ‖z - w‖

variable {c₀ : α →ᵇ E} {δ C : ℝ}

omit [NormedSpace ℝ E] in
theorem apply_mem_ball {c : α →ᵇ E} (hc : c ∈ ball c₀ δ) (t : α) : c t ∈ ball (c₀ t) δ :=
  (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hc

namespace IsTame

variable {f : E → F} (h : IsTame f c₀ δ C)
include h

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem superpose_apply {c : α →ᵇ E} (hc : c ∈ ball c₀ δ) (t : α) : superpose f c t = f (c t) := by
  have h1 : Continuous fun t => f (c t) := continuous_iff_continuousAt.2 fun t => by
    have h2 : ContinuousOn f (ball (c₀ t) δ) := by
      refine LipschitzOnWith.continuousOn (K := C.toNNReal) (.of_dist_le_mul fun z hz w hw => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      exact (h.norm_sub_le t z w hz hw).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
    exact ContinuousAt.comp (f := c) (h2.continuousAt (isOpen_ball.mem_nhds (apply_mem_ball hc t)))
      c.continuous.continuousAt
  have h2 : Continuous (fun t => f (c t)) ∧ ∃ C, ∀ t, ‖f (c t)‖ ≤ C :=
    ⟨h1, C, fun t => h.norm_le t _ (apply_mem_ball hc t)⟩
  simp [superpose, h2]

omit [NormedSpace ℝ E] in
theorem isometry_comp (L : F ≃ₗᵢ[ℝ] G) : IsTame (L ∘ f) c₀ δ C :=
  ⟨fun t z hz => (L.norm_map _).trans_le (h.norm_le t z hz), fun t z w hz hw => by
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, L.norm_map]
    exact h.norm_sub_le t z w hz hw⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuousOn_superpose : ContinuousOn (superpose f) (ball c₀ δ) := by
  refine LipschitzOnWith.continuousOn (K := C.toNNReal) (.of_dist_le_mul fun c hc c' hc' => ?_)
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
  rw [h.superpose_apply hc, h.superpose_apply hc', dist_eq_norm]
  refine (h.norm_sub_le t _ _ (apply_mem_ball hc t) (apply_mem_ball hc' t)).trans
    (mul_le_mul (Real.le_coe_toNNReal C) ?_ (norm_nonneg _) NNReal.zero_le_coe)
  rw [← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist t

/-- The derivative of the action of a map with a Lipschitz derivative. -/
theorem hasFDerivAt_superpose [Nonempty α] {f' : E → E →L[ℝ] F} (h' : IsTame f' c₀ δ C)
    (hf : ∀ t, ∀ z ∈ ball (c₀ t) δ, HasFDerivAt f (f' z) z) {c : α →ᵇ E} (hc : c ∈ ball c₀ δ)
    {L : (α →ᵇ E) →L[ℝ] α →ᵇ F} (hL : ∀ u t, L u t = superpose f' c t (u t)) :
    HasFDerivAt (superpose f) L c := by
  have hC : 0 ≤ C := (norm_nonneg _).trans
    (h.norm_le (Classical.arbitrary α) _ (apply_mem_ball hc (Classical.arbitrary α)))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hr : 0 < δ - dist c c₀ := sub_pos.2 hc
  filter_upwards [ball_mem_nhds (0 : α →ᵇ E) (lt_min hr (div_pos hε (by positivity : 0 < C + 1)))]
    with u hu
  rw [mem_ball_zero_iff, lt_min_iff] at hu
  have hcu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : c + s • u ∈ ball c₀ δ := by
    refine (dist_triangle (c + s • u) c c₀).trans_lt ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    nlinarith [hu.1, norm_nonneg u, hs.2]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
  have h1 := hcu 1 ⟨zero_le_one, le_rfl⟩
  rw [one_smul] at h1
  rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sub_apply, hL,
    h.superpose_apply h1, h.superpose_apply hc, h'.superpose_apply hc]
  have hseg : segment ℝ (c t) ((c + u) t) ⊆ ball (c₀ t) δ :=
    (convex_ball _ _).segment_subset (apply_mem_ball hc t) (apply_mem_ball h1 t)
  have h2 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (f' := f')
    (φ := f' (c t)) (C := C * ‖u t‖) (fun z hz => (hf t z (hseg hz)).hasFDerivWithinAt)
    (fun z hz => ?_) (convex_segment (𝕜 := ℝ) (c t) ((c + u) t))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  · rw [BoundedContinuousFunction.add_apply, add_sub_cancel_left] at h2
    refine h2.trans ?_
    have h3 : C * ‖u t‖ ≤ ε := by
      have h4 := (u.norm_coe_le_norm t).trans hu.2.le
      calc C * ‖u t‖ ≤ (C + 1) * (ε / (C + 1)) :=
            mul_le_mul (by linarith) h4 (norm_nonneg _) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact mul_le_mul h3 (u.norm_coe_le_norm t) (norm_nonneg _) hε.le
  · refine (h'.norm_sub_le t z (c t) (hseg hz) (apply_mem_ball hc t)).trans
      (mul_le_mul_of_nonneg_left ?_ hC)
    obtain ⟨s, hs, rfl⟩ := (segment_eq_image' ℝ (c t) ((c + u) t)) ▸ hz
    simp only [BoundedContinuousFunction.add_apply, add_sub_cancel_left, norm_smul]
    rw [Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2

end IsTame

/-- Bounded families of multilinear maps act on bounded functions. -/
def applyPaths (k : ℕ) : (α →ᵇ (E [×k]→L[ℝ] F)) →L[ℝ] ((α →ᵇ E) [×k]→L[ℝ] (α →ᵇ F)) :=
  have hle (A : α →ᵇ (E [×k]→L[ℝ] F)) (m : Fin k → α →ᵇ E) (t : α) :
      ‖A t fun i => m i t‖ ≤ ‖A‖ * ∏ i, ‖m i‖ :=
    ((A t).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm t)
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (m i).norm_coe_le_norm t)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg A))
  LinearMap.mkContinuous
    { toFun := fun A => MultilinearMap.mkContinuous
        { toFun := fun m => .ofNormedAddCommGroup (fun t => A t fun i => m i t)
            (ContinuousEval.continuous_eval.comp
              (A.continuous.prodMk (continuous_pi fun i => (m i).continuous))) _ (hle A m)
          map_update_add' := fun m i x y => by
            ext t
            simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
              BoundedContinuousFunction.add_apply,
              Function.apply_update (fun _ (u : α →ᵇ E) => u t)]
            exact (A t).map_update_add _ _ _ _
          map_update_smul' := fun m i r x => by
            ext t
            simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
              BoundedContinuousFunction.coe_smul, Function.apply_update (fun _ (u : α →ᵇ E) => u t)]
            exact (A t).map_update_smul _ _ _ _ }
        ‖A‖ fun m => (BoundedContinuousFunction.norm_le
          (mul_nonneg (norm_nonneg A) (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2 (hle A m)
      map_add' := fun A A' => rfl
      map_smul' := fun c A => rfl }
    1 fun A => by
      rw [one_mul]
      exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A) fun m =>
        (BoundedContinuousFunction.norm_le
          (mul_nonneg (norm_nonneg A) (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2 (hle A m)

theorem applyPaths_apply (k : ℕ) (A : α →ᵇ (E [×k]→L[ℝ] F)) (m : Fin k → α →ᵇ E) (t : α) :
    applyPaths k A m t = A t fun i => m i t := rfl

/-- Two bounded functions as one. -/
def pairPath : (α →ᵇ E) × (α →ᵇ F) →L[ℝ] (α →ᵇ E × F) :=
  (ContinuousLinearMap.inl ℝ E F).compLeftContinuousBounded α ∘L .fst ℝ _ _ +
    (ContinuousLinearMap.inr ℝ E F).compLeftContinuousBounded α ∘L .snd ℝ _ _

theorem pairPath_apply (q : (α →ᵇ E) × (α →ᵇ F)) (t : α) : pairPath q t = (q.1 t, q.2 t) := by
  simp [pairPath]

section Smooth

variable {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) {K : Set E}
  (hK : IsCompact K) (hKU : K ⊆ U) (hc₀ : ∀ t, c₀ t ∈ K)
include hU hf hK hKU hc₀

/-- Near a function with values in a compact set the derivatives up to a given order are bounded and
Lipschitz. -/
theorem exists_isTame (n : ℕ) : ∃ δ > 0, ∃ C, (∀ t, ball (c₀ t) δ ⊆ U) ∧
    ∀ k ≤ n, IsTame (iteratedFDeriv ℝ k f) c₀ δ C := by
  have hle (k : ℕ) : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h1 : ContinuousOn (fun z => ∑ k ∈ Finset.range (n + 2), ‖iteratedFDeriv ℝ k f z‖) U :=
    continuousOn_finsetSum _ fun k _ => ((hf.continuousOn_iteratedFDerivWithin (hle k)
      hU.uniqueDiffOn).congr fun z hz => (iteratedFDerivWithin_of_isOpen k hU hz).symm).norm
  obtain ⟨V, hKV, hV, hb⟩ := exists_isOpen_isBounded_image_of_isCompact_of_continuousOn hK hU hKU h1
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open (hV.inter hU) (subset_inter hKV hKU)
  have h2 (t : α) : ball (c₀ t) δ ⊆ V ∩ U := (ball_subset_thickening (hc₀ t) δ).trans hδV
  have h3 (k : ℕ) (hk : k ≤ n + 1) (z : E) (hz : z ∈ V) : ‖iteratedFDeriv ℝ k f z‖ ≤ C :=
    (Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k f z‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans
        ((le_abs_self _).trans (hC _ (mem_image_of_mem _ hz)))
  refine ⟨δ, hδ, C, fun t => (h2 t).trans inter_subset_right, fun k hk =>
    ⟨fun t z hz => h3 k (by lia) z (h2 t hz).1, fun t z w hz hw => ?_⟩⟩
  refine (convex_ball (c₀ t) δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x hx => ?_)
    (fun x hx => ?_) hw hz
  · exact (hf.contDiffAt (hU.mem_nhds (h2 t hx).2)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top k)
  · rw [norm_fderiv_iteratedFDeriv]
    exact h3 (k + 1) (by lia) x (h2 t hx).1

/-- **The action of a smooth map on bounded functions is smooth.** -/
theorem contDiffAt_superpose [Nonempty α] : ContDiffAt ℝ ∞ (superpose f) c₀ := by
  intro n _
  obtain ⟨δ, hδ, C, hδU, h⟩ := exists_isTame hU hf hK hKU hc₀ (n + 1)
  rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ]
  refine ⟨ball c₀ δ, ball_mem_nhds _ hδ, fun c k =>
    applyPaths k (superpose (iteratedFDeriv ℝ k f) c), fun c hc => ?_, fun k hk c hc => ?_,
    fun k hk => ?_⟩
  · have h0 : IsTame f c₀ δ C := (h 0 (Nat.zero_le _)).isometry_comp
      (continuousMultilinearCurryFin0 ℝ E F)
    ext t
    rw [ContinuousMultilinearMap.curry0, applyPaths_apply,
      (h 0 (Nat.zero_le _)).superpose_apply hc, h0.superpose_apply hc, iteratedFDeriv_zero_apply]
  · have hk' : k + 1 ≤ n + 1 := by
      have := Nat.cast_lt.1 hk
      lia
    have h1 : IsTame (fderiv ℝ (iteratedFDeriv ℝ k f)) c₀ δ C := by
      rw [fderiv_iteratedFDeriv]
      exact (h (k + 1) hk').isometry_comp (G := E →L[ℝ] (E [×k]→L[ℝ] F))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F)
    have h1' : IsTame ((continuousMultilinearCurryFin1 ℝ E (E [×k]→L[ℝ] F)).symm ∘
        fderiv ℝ (iteratedFDeriv ℝ k f)) c₀ δ C := h1.isometry_comp _
    have h2 := (h k (by lia)).hasFDerivAt_superpose h1 (fun t z hz =>
      ((hf.contDiffAt (hU.mem_nhds (hδU t hz))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top k)).hasFDerivAt) hc
      (L := continuousMultilinearCurryFin1 ℝ (α →ᵇ E) (α →ᵇ (E [×k]→L[ℝ] F)) (applyPaths 1
        (superpose ((continuousMultilinearCurryFin1 ℝ E (E [×k]→L[ℝ] F)).symm ∘
          fderiv ℝ (iteratedFDeriv ℝ k f)) c))) fun u t => by
        rw [continuousMultilinearCurryFin1_apply, applyPaths_apply, h1'.superpose_apply hc,
          h1.superpose_apply hc]
        rfl
    refine (((applyPaths k).hasFDerivAt.comp c h2).congr_fderiv ?_).hasFDerivWithinAt
    ext u m t
    have h3 := h1'.superpose_apply hc t
    have h4 := (h (k + 1) hk').superpose_apply hc t
    show (superpose ((continuousMultilinearCurryFin1 ℝ E (E [×k]→L[ℝ] F)).symm ∘
        fderiv ℝ (iteratedFDeriv ℝ k f)) c t fun _ => u t) (fun i => m i t) =
      superpose (iteratedFDeriv ℝ (k + 1) f) c t
        fun i => (Fin.cons u m : Fin (k + 1) → α →ᵇ E) i t
    rw [h3, h4, iteratedFDeriv_succ_apply_left]
    rfl
  · exact (applyPaths k).continuous.comp_continuousOn
      (h k (by have := Nat.cast_le.1 hk; lia)).continuousOn_superpose

/-- The values of the action near the function. -/
theorem eventually_superpose_apply :
    ∀ᶠ c in 𝓝 c₀, ∀ t, c t ∈ U ∧ superpose f c t = f (c t) := by
  obtain ⟨δ, hδ, C, hδU, h⟩ := exists_isTame hU hf hK hKU hc₀ 0
  have h0 : IsTame f c₀ δ C := (h 0 le_rfl).isometry_comp (continuousMultilinearCurryFin0 ℝ E F)
  filter_upwards [ball_mem_nhds _ hδ] with c hc t
  exact ⟨hδU t (apply_mem_ball hc t), h0.superpose_apply hc t⟩

end Smooth

/-- The derivative of the action on paths near a path. -/
theorem eventually_hasFDerivAt_superpose {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {c₀ : ℝ →ᵇ E}
    (hc₀ : ∀ t, c₀ t ∈ K) :
    ∀ᶠ c in 𝓝 c₀, HasFDerivAt (superpose f) (mulOp (superpose (fderiv ℝ f) c)) c ∧
      ∀ t, superpose (fderiv ℝ f) c t = fderiv ℝ f (c t) := by
  obtain ⟨δ, hδ, C, hδU, h⟩ := exists_isTame hU hf hK hKU hc₀ 1
  have h0 : IsTame f c₀ δ C := (h 0 zero_le_one).isometry_comp
    (continuousMultilinearCurryFin0 ℝ E F)
  have h1 : IsTame (fderiv ℝ f) c₀ δ C := by
    rw [show fderiv ℝ f = continuousMultilinearCurryFin1 ℝ E F ∘ iteratedFDeriv ℝ 1 f by
      ext z u
      simp]
    exact (h 1 le_rfl).isometry_comp _
  filter_upwards [ball_mem_nhds _ hδ] with c hc
  exact ⟨h0.hasFDerivAt_superpose h1 (fun t z hz => ((hf.contDiffAt (hU.mem_nhds
    (hδU t hz))).differentiableAt (by simp)).hasFDerivAt) hc fun u t => mulOp_apply _ u t,
    h1.superpose_apply hc⟩

end SemilinearFlow
