/-
Smooth families of maps near a bounded path.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Superposition

/-!
# Smooth families of maps near a path

Near a path in a compact set a smooth family of maps depends on the point and on the parameter in a
Lipschitz way.  So do the differences of the maps of the family, with small constants.

## Main results

* `SemilinearFlow.exists_forall_norm_sub_le`: the estimates.
* `SemilinearFlow.exists_forall_abs_sub_le`: functions along the paths near a given one.
* `SemilinearFlow.exists_map_add_smul`: maps of paths with a further small term.
-/

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

variable {H P X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ P] in
/-- Small parameters and small positive numbers. -/
theorem eventually_norm_le_and_pos {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), ‖p.1‖ ≤ r ∧ 0 < p.2 :=
  (tendsto_fst.eventually ((continuous_norm.tendsto' (0 : P) 0 norm_zero).eventually_le_const
    hr)).and (tendsto_snd.eventually self_mem_nhdsWithin)

/-- **Smooth families of maps near a path** in a compact set: they depend on the point and on the
parameter in a Lipschitz way, and so do the differences. -/
theorem exists_forall_norm_sub_le {U : Set H} (hU : IsOpen U) {F : P × H → X}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) {y : ℝ →ᵇ H} {K : Set H} (hK : IsCompact K) (hKU : K ⊆ U)
    (hy : ∀ t, y t ∈ K) : ∃ r > 0, ∃ C > 0, (∀ t, closedBall (y t) r ⊆ U) ∧
      ∀ ε, ‖ε‖ ≤ r → ∀ t, ∀ a ∈ closedBall (y t) r, ∀ a' ∈ closedBall (y t) r, ‖F (ε, a)‖ ≤ C ∧
        ‖F (ε, a) - F (ε, a')‖ ≤ C * ‖a - a'‖ ∧ ‖F (ε, a) - F (0, a)‖ ≤ C * ‖ε‖ ∧
        ‖F (ε, a) - F (0, a) - (F (ε, a') - F (0, a'))‖ ≤ C * ‖ε‖ * ‖a - a'‖ := by
  set c₀ : ℝ →ᵇ P × H := .ofNormedAddCommGroup (fun t => (0, y t)) (by fun_prop) ‖y‖
    fun t => by simpa using y.norm_coe_le_norm t with hc₀
  have hV : IsOpen ((univ : Set P) ×ˢ U) := isOpen_univ.prod hU
  obtain ⟨δ, hδ, C, hδU, h⟩ := exists_isTame hV hF (K := {0} ×ˢ K) (c₀ := c₀)
    (isCompact_singleton.prod hK) (prod_mono (subset_univ _) hKU) (fun t => ⟨rfl, hy t⟩) 1
  have h0 : IsTame F c₀ δ C := (h 0 zero_le_one).isometry_comp
    (continuousMultilinearCurryFin0 ℝ (P × H) X)
  have h1 : IsTame (fderiv ℝ F) c₀ δ C := by
    have h2 := (h 1 le_rfl).isometry_comp (continuousMultilinearCurryFin1 ℝ (P × H) X)
    convert h2 using 1
    refine funext fun x => ContinuousLinearMap.ext fun v => ?_
    simp [iteratedFDeriv_one_apply]
  have hmem {ε : P} (hε : ‖ε‖ ≤ δ / 2) {t : ℝ} {a : H} (ha : a ∈ closedBall (y t) (δ / 2)) :
      (ε, a) ∈ ball (c₀ t) δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_zero_right ε).trans_lt (hε.trans_lt (half_lt_self hδ)),
      (mem_closedBall.1 ha).trans_lt (half_lt_self hδ)⟩
  have hnorm (ε ε' : P) (a a' : H) : ‖(ε, a) - (ε', a')‖ = max ‖ε - ε'‖ ‖a - a'‖ := rfl
  have hC : C ≤ max C 1 := le_max_left _ _
  have hsmall : ‖(0 : P)‖ ≤ δ / 2 := norm_zero.trans_le (half_pos hδ).le
  refine ⟨δ / 2, half_pos hδ, max C 1, by positivity, fun t a ha => (hδU t (hmem hsmall ha)).2,
    fun ε hε t a ha a' ha' => ⟨(h0.norm_le t _ (hmem hε ha)).trans hC, ?_, ?_, ?_⟩⟩
  · have h2 := h0.norm_sub_le t _ _ (hmem hε ha) (hmem hε ha')
    rw [hnorm, sub_self, norm_zero, max_eq_right (norm_nonneg _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  · have h2 := h0.norm_sub_le t _ _ (hmem hε ha) (hmem hsmall ha)
    rw [hnorm, sub_self, norm_zero, max_eq_left (norm_nonneg _), sub_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  · have hd {ε : P} (hε : ‖ε‖ ≤ δ / 2) {a : H} (ha : a ∈ closedBall (y t) (δ / 2)) :
        HasFDerivAt (fun a => F (ε, a)) (fderiv ℝ F (ε, a) ∘L .inr ℝ P H) a :=
      ((hF.contDiffAt (hV.mem_nhds (hδU t (hmem hε ha)))).differentiableAt
        (by simp)).hasFDerivAt.comp a (hasFDerivAt_prodMk_right ε a)
    refine (convex_closedBall (y t) (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun a => F (ε, a) - F (0, a)) (fun z hz =>
        ((hd hε hz).sub (hd hsmall hz)).hasFDerivWithinAt) (fun z hz => ?_) ha' ha
    have h2 := h1.norm_sub_le t _ _ (hmem hε hz) (hmem hsmall hz)
    rw [hnorm, sub_self, norm_zero, max_eq_left (norm_nonneg _), sub_zero] at h2
    rw [← ContinuousLinearMap.sub_comp]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ P H))).trans (h2.trans
        (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))

/-- **Smooth families of functions along the paths near a given one.** -/
theorem exists_forall_abs_sub_le {U : Set H} (hU : IsOpen U) {f : P → H → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun p : P × H => f p.1 p.2) (univ ×ˢ U)) {y : ℝ →ᵇ H} {K : Set H}
    (hK : IsCompact K) (hKU : K ⊆ U) (hy : ∀ t, y t ∈ K) :
    ∃ C > 0, ∀ σ > 0, ∃ r > 0, ∀ ε, ‖ε‖ ≤ r → ∀ z ∈ closedBall y r,
      Continuous (fun t => f ε (z t)) ∧ ∀ t, z t ∈ U ∧ |f ε (z t)| ≤ C ∧
        |f ε (z t) - f 0 (y t)| ≤ σ ∧ ∀ z' ∈ closedBall y r,
          |f ε (z t) - f ε (z' t)| ≤ C * ‖z - z'‖ := by
  obtain ⟨r, hr, C, hC, hrU, hF⟩ := exists_forall_norm_sub_le hU hf hK hKU hy
  refine ⟨C, hC, fun σ hσ => ⟨min r (σ / (2 * C)), by positivity, fun ε hε z hz => ?_⟩⟩
  have hball {z : ℝ →ᵇ H} (hz : z ∈ closedBall y (min r (σ / (2 * C)))) (t : ℝ) :
      z t ∈ closedBall (y t) r :=
    (z.dist_coe_le_dist t).trans ((mem_closedBall.1 hz).trans (min_le_left _ _))
  have hεr := hε.trans (min_le_left _ _)
  refine ⟨hf.continuousOn.comp_continuous (f := fun t => (ε, z t)) (by fun_prop) fun t =>
    ⟨mem_univ _, hrU t (hball hz t)⟩, fun t => ⟨hrU t (hball hz t),
      (hF ε hεr t (z t) (hball hz t) (z t) (hball hz t)).1, ?_, fun z' hz' => ?_⟩⟩
  · have h2 := (hF ε hεr t (z t) (hball hz t) (z t) (hball hz t)).2.2.1
    have h3 := (hF 0 (norm_zero.trans_le hr.le) t (z t) (hball hz t) (y t)
      (mem_closedBall_self hr.le)).2.1
    have h4 : ‖z t - y t‖ ≤ σ / (2 * C) := by
      rw [← dist_eq_norm]
      exact (z.dist_coe_le_dist t).trans ((mem_closedBall.1 hz).trans (min_le_right _ _))
    have h5 : C * (σ / (2 * C)) = σ / 2 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hC.le
    have h7 := mul_le_mul_of_nonneg_left h4 hC.le
    have h8 := abs_sub_le (f ε (z t)) (f 0 (z t)) (f 0 (y t))
    rw [Real.norm_eq_abs] at h2 h3
    linarith
  · exact (hF ε hεr t (z t) (hball hz t) (z' t) (hball hz' t)).2.1.trans
      (mul_le_mul_of_nonneg_left ((z - z').norm_coe_le_norm t) hC.le)

omit [NormedSpace ℝ H] [NormedSpace ℝ X] in
/-- Maps of bounded paths from functions of the time. -/
private theorem exists_boundedPath {ι' : Type*} (f : ι' → (ℝ →ᵇ H) → ℝ → X) :
    ∃ M : ι' → (ℝ →ᵇ H) → ℝ →ᵇ X, ∀ i z, Continuous (f i z) → ∀ C, (∀ t, ‖f i z t‖ ≤ C) →
      ∀ t, M i z t = f i z t :=
  ⟨fun i z => Classical.epsilon fun m => ∀ t, m t = f i z t, fun _ _ h C hC =>
    Classical.epsilon_spec (p := fun m : ℝ →ᵇ X => ∀ t, m t = f _ _ t)
      ⟨.ofNormedAddCommGroup _ h C hC, fun _ => rfl⟩⟩

/-- **A further term with a small coefficient.**  If the coefficient is given by the path and tends
to zero with its Lipschitz constants, then the maps of paths tend to the first term near a path in a
compact set, with their Lipschitz constants. -/
theorem exists_map_add_smul {U : Set H} (hU : IsOpen U) {I : P → H → X} {E : H → X}
    (hI : ContDiffOn ℝ ∞ (fun p : P × H => (I p.1 p.2, E p.2)) (univ ×ˢ U)) {y : ℝ →ᵇ H} {K : Set H}
    (hK : IsCompact K) (hKU : K ⊆ U) (hy : ∀ t, y t ∈ K) {ι' : Type*} {l : Filter ι'} {ε : ι' → P}
    (hε : Tendsto ε l (𝓝 0)) {β : ι' → (ℝ →ᵇ H) → ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hβ : ∀ η > 0, ∀ᶠ i in l, ∀ z ∈ closedBall y s, Continuous (β i z) ∧
      ∀ z' ∈ closedBall y s, ∀ t, |β i z t| ≤ η ∧ |β i z t - β i z' t| ≤ η * ‖z - z'‖) :
    ∃ r > 0, r ≤ s ∧ (∀ z ∈ closedBall y r, ∀ t, z t ∈ U) ∧ ∃ M : ι' → (ℝ →ᵇ H) → ℝ →ᵇ X,
      (∀ᶠ i in l, ∀ z ∈ closedBall y r, ∀ t, M i z t = I (ε i) (z t) + β i z t • E (z t)) ∧
      ∀ η > 0, ∀ᶠ i in l, ∀ z ∈ closedBall y r, ∀ z' ∈ closedBall y r, ∀ t,
        ‖M i z t - I 0 (z t)‖ ≤ η ∧
          ‖M i z t - I 0 (z t) - (M i z' t - I 0 (z' t))‖ ≤ η * ‖z - z'‖ := by
  obtain ⟨r₀, hr₀, C, hC, hrU, hF⟩ := exists_forall_norm_sub_le hU hI hK hKU hy
  obtain ⟨M, hM⟩ := exists_boundedPath fun i z t => I (ε i) (z t) + β i z t • E (z t)
  have hball {z : ℝ →ᵇ H} (hz : z ∈ closedBall y (min r₀ s)) : z ∈ closedBall y s ∧
      ∀ t, z t ∈ closedBall (y t) r₀ :=
    ⟨closedBall_subset_closedBall (min_le_right _ _) hz, fun t =>
      (z.dist_coe_le_dist t).trans ((mem_closedBall.1 hz).trans (min_le_left _ _))⟩
  have hsmall {r : ℝ} (hr : 0 < r) : ∀ᶠ i in l, ‖ε i‖ ≤ r :=
    hε.eventually ((continuous_norm.tendsto' (0 : P) 0 norm_zero).eventually_le_const hr)
  have hval : ∀ᶠ i in l, ∀ z ∈ closedBall y (min r₀ s), ∀ t,
      M i z t = I (ε i) (z t) + β i z t • E (z t) := by
    filter_upwards [hsmall hr₀, hβ 1 one_pos] with i hi hβ z hz
    obtain ⟨h1, h2⟩ := hβ z (hball hz).1
    have h3 := hI.continuousOn.comp_continuous (f := fun t => (ε i, z t)) (by fun_prop) fun t =>
      ⟨mem_univ _, hrU t ((hball hz).2 t)⟩
    refine hM i z (h3.fst.add (h1.smul h3.snd)) (C + 1 * C) fun t => ?_
    have h4 := (hF (ε i) hi t (z t) ((hball hz).2 t) (z t) ((hball hz).2 t)).1
    refine (norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans h4) ?_)
    rw [norm_smul]
    exact mul_le_mul (h2 z (hball hz).1 t).1 ((norm_snd_le _).trans h4) (norm_nonneg _) zero_le_one
  refine ⟨min r₀ s, lt_min hr₀ hs, min_le_right _ _, fun z hz t => hrU t ((hball hz).2 t), M, hval,
    fun η hη => ?_⟩
  have hη' : 0 < η / (3 * C) := by positivity
  filter_upwards [hsmall hr₀, hval, hβ _ hη', hsmall hη'] with i hi hval hβ hi' z hz z' hz' t
  have h2 := hF (ε i) hi t (z t) ((hball hz).2 t) (z' t) ((hball hz').2 t)
  obtain ⟨h3, h4⟩ := (hβ z (hball hz).1).2 z' (hball hz').1 t
  have h5 := ((hβ z' (hball hz').1).2 z (hball hz).1 t).1
  have hzz : ‖z t - z' t‖ ≤ ‖z - z'‖ := (z - z').norm_coe_le_norm t
  have hCη : η / (3 * C) * C = η / 3 := by field_simp
  have hE : ‖E (z t)‖ ≤ C := (norm_snd_le _).trans h2.1
  have hE' : ‖E (z t) - E (z' t)‖ ≤ C * ‖z - z'‖ :=
    (norm_snd_le _).trans (h2.2.1.trans (mul_le_mul_of_nonneg_left hzz hC.le))
  have hεC : C * ‖ε i‖ ≤ η / 3 := hCη ▸ mul_comm C ‖ε i‖ ▸ mul_le_mul_of_nonneg_right hi' hC.le
  rw [hval z hz, hval z' hz']
  constructor
  · have h6 : ‖β i z t • E (z t)‖ ≤ η / 3 := by
      rw [norm_smul, ← hCη]
      exact mul_le_mul h3 hE (norm_nonneg _) hη'.le
    rw [add_sub_right_comm]
    have h7 : ‖I (ε i) (z t) - I 0 (z t)‖ ≤ η / 3 := (norm_fst_le _).trans (h2.2.2.1.trans hεC)
    exact (norm_add_le _ _).trans (by linarith)
  · have h6 : ‖(β i z t - β i z' t) • E (z t)‖ ≤ η / 3 * ‖z - z'‖ := by
      rw [norm_smul, ← hCη, mul_right_comm]
      exact mul_le_mul h4 hE (norm_nonneg _) (by positivity)
    have h7 : ‖β i z' t • (E (z t) - E (z' t))‖ ≤ η / 3 * ‖z - z'‖ := by
      rw [norm_smul, ← hCη, mul_assoc]
      exact mul_le_mul h5 hE' (norm_nonneg _) hη'.le
    have h8 : ‖I (ε i) (z t) - I 0 (z t) - (I (ε i) (z' t) - I 0 (z' t))‖ ≤ η / 3 * ‖z - z'‖ :=
      (norm_fst_le _).trans (h2.2.2.2.trans (mul_le_mul hεC hzz (norm_nonneg _) (by positivity)))
    have h9 : I (ε i) (z t) + β i z t • E (z t) - I 0 (z t) -
        (I (ε i) (z' t) + β i z' t • E (z' t) - I 0 (z' t)) =
        I (ε i) (z t) - I 0 (z t) - (I (ε i) (z' t) - I 0 (z' t)) +
          (β i z t - β i z' t) • E (z t) + β i z' t • (E (z t) - E (z' t)) := by
      module
    rw [h9]
    exact norm_add₃_le.trans (by linarith)

end SemilinearFlow
