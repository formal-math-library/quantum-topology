/-
Paths of almost complex structures that are flat near a threefold.
-/
import Canon.Lemmas.BareCurves.ConjugateFamily
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.BareCurves.RealCoordinates

/-!
# Flat paths near a path

A path of almost complex structures, tamed by symplectic forms for which a threefold is Lagrangian,
is changed near the threefold so that it becomes flat there: the threefold is the real part of
holomorphic coordinates.  The structures at the points of the threefold stay, the change is small,
and the first derivatives stay bounded.

## Main results

* `BareCurves.exists_truncatedPath`: paths in a family of structures around a given path.
* `BareCurves.exists_flatPath`: flat paths near a path.
-/

open Bundle Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff NNReal

noncomputable section

namespace BareCurves

/-- Maps that keep small vectors and are small, with a Lipschitz constant that does not depend on
the scale. -/
private theorem exists_truncation (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : ∃ C : ℝ≥0, ∀ c > 0, ∃ T : F → F, ContDiff ℝ ∞ T ∧ LipschitzWith C T ∧
      (∀ v, ‖v‖ ≤ c → T v = v) ∧ ∀ v, ‖T v‖ ≤ ‖v‖ ∧ ‖T v‖ ≤ 2 * c := by
  let f : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ fun v => f v • v := f.contDiff.smul contDiff_id
  obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport (f.hasCompactSupport.smul_right) (by simp)
  refine ⟨C, fun c hc => ⟨fun v => c • (f (c⁻¹ • v) • c⁻¹ • v), ?_, ?_, fun v hv => ?_,
    fun v => ?_⟩⟩
  · exact contDiff_const.smul (hf.comp (contDiff_const.smul contDiff_id))
  · refine LipschitzWith.of_dist_le_mul fun v w => ?_
    have h1 := hC.dist_le_mul (c⁻¹ • v) (c⁻¹ • w)
    rw [dist_smul₀] at h1
    rw [dist_smul₀, Real.norm_of_nonneg hc.le]
    rw [Real.norm_of_nonneg (inv_nonneg.2 hc.le)] at h1
    calc _ ≤ c * (C * (c⁻¹ * dist v w)) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = _ := by field_simp
  · beta_reduce
    rw [f.one_of_mem_closedBall, one_smul, smul_inv_smul₀ hc.ne']
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    exact inv_mul_le_one_of_le₀ hv hc.le
  · have h1 : c • f (c⁻¹ • v) • c⁻¹ • v = f (c⁻¹ • v) • v := by
      rw [smul_comm, smul_inv_smul₀ hc.ne']
    have h2 : ‖c • f (c⁻¹ • v) • c⁻¹ • v‖ ≤ ‖v‖ := by
      rw [h1, norm_smul, Real.norm_of_nonneg f.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg v) f.le_one
    refine ⟨h2, ?_⟩
    by_cases hv : ‖v‖ ≤ 2 * c
    · exact h2.trans hv
    · beta_reduce
      rw [h1, f.zero_of_le_dist, zero_smul, norm_zero]
      · positivity
      · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
        exact (le_inv_mul_iff₀ hc).2 (by change c * 2 ≤ ‖v‖; linarith)

/-- Smooth maps are Lipschitz near a point, uniformly for parameters in a compact set. -/
private theorem exists_lipschitzOnWith_prod {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : P × E → G} {z₀ : E} {Q : Set P} (hQ : IsCompact Q) (hQ' : Convex ℝ Q)
    (hf : ∀ p ∈ Q, ContDiffAt ℝ 1 f (p, z₀)) :
    ∃ C : ℝ≥0, ∃ ε > 0, LipschitzOnWith C f (Q ×ˢ closedBall z₀ ε) := by
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ p ∈ Q, ContDiffAt ℝ 1 f (p, z) :=
    hQ.eventually_forall_of_forall_eventually fun p hp =>
      (continuous_swap.tendsto _).eventually ((hf p hp).eventually (by simp))
  obtain ⟨ε, hε, h2⟩ := nhds_basis_closedBall.eventually_iff.1 h1
  obtain ⟨C, hC⟩ := ContDiffOn.exists_lipschitzOnWith
    (fun q hq => (h2 hq.2 q.1 hq.1).contDiffWithinAt) one_ne_zero
    (hQ'.prod (convex_closedBall z₀ ε)) (hQ.prod (isCompact_closedBall z₀ ε))
  exact ⟨C, ε, hε, hC⟩

/-- Composites with truncations of a smooth function are Lipschitz near a point, with a constant
that does not depend on the scale. -/
private theorem exists_lipschitzOnWith_truncation {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : (ℝ × F) × E → G}
    {e : ℝ × E → F} {z₀ : E} {r : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ r → ContDiffAt ℝ 1 g ((t, v), z₀))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 e (t, z₀)) (C : ℝ≥0) :
    ∃ C' : ℝ≥0, ∃ N ∈ 𝓝 z₀, ∀ T : F → F, LipschitzWith C T → (∀ v, ‖T v‖ ≤ r) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        LipschitzOnWith C' (fun z => g ((t, s • T (e (t, z))), z)) N := by
  obtain ⟨C₁, ε₁, hε₁, h1⟩ := exists_lipschitzOnWith_prod (f := g) (z₀ := z₀)
    (isCompact_Icc.prod (isCompact_closedBall (0 : F) r))
    ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall 0 r))
    fun p hp => hg p.1 hp.1 p.2 (mem_closedBall_zero_iff.1 hp.2)
  obtain ⟨C₂, ε₂, hε₂, h2⟩ := exists_lipschitzOnWith_prod isCompact_Icc (convex_Icc (0 : ℝ) 1) he
  refine ⟨C₁ * max (C * C₂) 1, closedBall z₀ ε₁ ∩ closedBall z₀ ε₂,
    inter_mem (closedBall_mem_nhds z₀ hε₁) (closedBall_mem_nhds z₀ hε₂),
    fun T hT hT' s hs t ht => ?_⟩
  have h3 : LipschitzOnWith (max (C * C₂) 1) (fun z => ((t, s • T (e (t, z))), z))
      (closedBall z₀ ε₁ ∩ closedBall z₀ ε₂) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    have h4 := h2.dist_le_mul (t, z) ⟨ht, hz.2⟩ (t, w) ⟨ht, hw.2⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h4
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_smul₀,
      Real.norm_of_nonneg hs.1]
    refine max_le ?_ ?_
    · calc s * dist (T (e (t, z))) (T (e (t, w))) ≤ dist (T (e (t, z))) (T (e (t, w))) :=
            mul_le_of_le_one_left dist_nonneg hs.2
        _ ≤ C * (C₂ * dist z w) := (hT.dist_le_mul _ _).trans (by gcongr)
        _ = (C * C₂ : ℝ≥0) * dist z w := by push_cast; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · calc dist z w = (1 : ℝ≥0) * dist z w := by simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
  refine h1.comp h3 fun z hz => ⟨⟨ht, mem_closedBall_zero_iff.2 ?_⟩, hz.1⟩
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hT' _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℝ → EndoField E X} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- Members of a family of structures around a path are uniformly close to the path. -/
private theorem eventually_forall_isWithin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : ℝ × V → EndoField E X} (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hJ : ∀ t, IsSmoothFamily J t) (hB : ∀ t, IsSmoothFamily B (t, 0)) (hB0 : ∀ t, B (t, 0) = J t)
    {C : Set (ℝ × X)} (hC : IsCompact C) (hBC : ∀ t v x, (t, x) ∉ C → B (t, v) x = J t x) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ v in 𝓝 (0 : V), ∀ t x, IsWithin (σ t) (J t) η x (B (t, v) x) (J t x) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have h1 : ∀ᶠ v in 𝓝 (0 : V), ∀ q ∈ C,
      IsWithin (σ q.1) (J q.1) η q.2 (B (q.1, v) q.2) (J q.1 q.2) := by
    refine hC.eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨t₀, x₀⟩ := q
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x₀
    obtain ⟨δ, hδ, -, hδt⟩ := hσ'.exists_forall_le_two_mul (hJ t₀).isAlmostComplexStructure
      (hσ t₀) hK one_pos
    have h2 : Tendsto (Prod.snd : V × (ℝ × X) → ℝ × X) (𝓝 (0, (t₀, x₀))) (𝓝 (t₀, x₀)) :=
      continuous_snd.tendsto _
    have h3 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z : V × (ℝ × X) in 𝓝 (0, (t₀, x₀)),
        IsWithin (σ t₀) (J t₀) ε z.2.2 (J z.2.1 z.2.2) (J t₀ z.2.2) := by
      obtain ⟨N, hN, -, h⟩ := hJ t₀
      exact h2.eventually (eventually_isWithin_of_continuousAt
        (h.contMDiffAt (prod_mem_nhds hN univ_mem)).continuousAt (hσ t₀) hε)
    have h4 : ∀ᶠ z : V × (ℝ × X) in 𝓝 (0, (t₀, x₀)),
        IsWithin (σ t₀) (J t₀) (η / 4) z.2.2 (B (z.2.1, z.1) z.2.2) (J t₀ z.2.2) := by
      have h5 : Tendsto (fun z : V × (ℝ × X) => ((z.2.1, z.1), z.2.2)) (𝓝 (0, (t₀, x₀)))
          (𝓝 ((t₀, 0), x₀)) := Continuous.tendsto (by fun_prop) _
      obtain ⟨N, hN, -, h⟩ := hB t₀
      have h6 := h5.eventually (eventually_isWithin_of_continuousAt (σ := σ t₀)
        (h.contMDiffAt (prod_mem_nhds hN univ_mem)).continuousAt (by rw [hB0]; exact hσ t₀)
        (by positivity : 0 < η / 4))
      simpa only [hB0] using h6
    filter_upwards [h3 hδ, h3 (by positivity : 0 < η / 4), h4, h2.eventually
      (continuousAt_fst.eventually hδt), h2.eventually (continuousAt_snd.eventually hxK)] with
      z h5 h6 h7 h8 h9
    have h10 := isWithin_two_mul (hσ t₀) (isWithin_symm h7) (isWithin_symm h6)
    intro w
    have h11 := (h8 _ h9 _ h5 w).1
    have h12 := (h8 _ h9 _ h5 ((B (z.2.1, z.1) z.2.2 - J z.2.1 z.2.2) w)).2
    have h13 := h10 w
    have h14 := mul_le_mul_of_nonneg_left h11 (sq_nonneg η)
    linarith
  filter_upwards [h1] with v hv t x
  by_cases hx : (t, x) ∈ C
  · exact hv (t, x) hx
  · rw [hBC t v x hx]
    intro w
    have h2 : (σ t).toFun x ![(J t x - J t x) w, J t x ((J t x - J t x) w)] = 0 :=
      ((σ t).toFun x).map_coord_zero 0 (by rw [sub_self]; rfl)
    rw [h2]
    exact mul_nonneg (sq_nonneg η) (apply_nonneg_of_isTamed (σ t) (hσ t) x w)

/-- Structures that are near a tame path are positive, on compact sets. -/
theorem IsContinuousFamily.exists_forall_pos (hσ' : IsContinuousFamily σ J)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) {T : Set ℝ} (hT : IsCompact T)
    {K : Set X} (hK : IsCompact K) : ∃ η > 0, ∀ t ∈ T, ∀ x ∈ K,
      ∀ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsWithin (σ t) (J t) η x A (J t x) → ∀ v ≠ 0, 0 < (σ t).toFun x ![v, A v] := by
  choose η hη N hN htN h using fun t => hσ'.exists_nearby (hJ t) hσ hK one_pos
  obtain ⟨F, -, hF⟩ := hT.elim_nhds_subcover N fun t _ => (hN t).mem_nhds (htN t)
  obtain ⟨r, hrF, hr⟩ := (((eventually_all_finset F).2 fun t _ => Ioc_mem_nhdsGT (hη t)).and
    self_mem_nhdsWithin).exists
  refine ⟨r, hr, fun t ht x hx A hA v hv => ?_⟩
  obtain ⟨t₀, ht₀, htt⟩ := mem_iUnion₂.1 (hF ht)
  have h1 := (((h t₀ t htt x hx).1 A (isWithin_mono (hσ t) (le_of_lt hr) (hrF t₀ ht₀).2 hA)).2.2 t
    htt).2 v
  linarith [hσ t x v hv]

/-- In a family of structures around a path there are paths near it that are equal to the members
with the parameters `e` where `e` is small, with bounds on their first derivatives. -/
theorem exists_truncatedPath {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : ℝ × X → W} {B : ℝ × W → EndoField E X} {C : Set (ℝ × X)}
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, W) ∞ e)
    (hB : ∀ t v, ‖v‖ < 1 / 2 → IsSmoothFamily B (t, v)) (hB0 : ∀ t, B (t, 0) = J t)
    (hC : IsCompact C) (hBC : ∀ t v x, (t, x) ∉ C → B (t, v) x = J t x) :
    ∃ J' : ℝ → ℝ → EndoField E X,
      (∀ δ ∈ Ioo (0 : ℝ) (1 / 2), (∀ t, IsSmoothFamily (J' δ) t) ∧
        (∀ t x, e (t, x) = 0 → J' δ t x = J t x) ∧ (∀ t ∉ Ioo (0 : ℝ) 1, J' δ t = J t) ∧
        ∀ t ∈ Icc δ (1 - δ), ∀ x, e (t, x) = 0 →
          ∀ᶠ q in 𝓝 (t, x), J' δ q.1 q.2 = B (q.1, e q) q.2) ∧
      (∀ η > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ t x, IsWithin (σ t) (J t) η x (J' δ t x) (J t x)) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ t, (σ t).IsTamed (J' δ t)) ∧
      ∀ x, ∃ C, ∃ N ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x), ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
        ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith C (structureInChart (J' δ t) x) N := by
  obtain ⟨C', hT⟩ := exists_truncation W
  choose! T hTs hTL hT1 hT2 using hT
  have hτ : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∉ Ioo (0 : ℝ) 1, τ t = 0) ∧ ∀ t ∈ Icc δ (1 - δ), ∀ᶠ s in 𝓝 t, τ s = 1 := by
    rintro δ ⟨h0, h1⟩
    let τ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - δ / 2, 1 / 2, by linarith, by linarith⟩
    refine ⟨τ, τ.contDiff, fun t => ⟨τ.nonneg, τ.le_one⟩, fun t ht => τ.zero_of_le_dist ?_,
      fun t ht => ?_⟩
    · rw [Real.dist_eq, le_abs]
      change 1 / 2 ≤ t - 1 / 2 ∨ 1 / 2 ≤ -(t - 1 / 2)
      by_contra! h
      exact ht ⟨by linarith, by linarith⟩
    · have h2 : t ∈ ball (1 / 2 : ℝ) (1 / 2 - δ / 2) := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      filter_upwards [isOpen_ball.mem_nhds h2] with s hs
      exact τ.one_of_mem_closedBall (ball_subset_closedBall hs)
  choose! τ hτs hτ01 hτ0 hτ1 using hτ
  let V (δ : ℝ) (q : ℝ × X) : W := τ δ q.1 • T (δ / 4) (e q)
  have hV {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (q : ℝ × X) : ‖V δ q‖ ≤ δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (hτ01 δ hδ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hτ01 δ hδ _).2).trans
      ((hT2 _ (by linarith [hδ.1]) _).2.trans (by linarith))
  have hV' {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (q : ℝ × X) : ‖V δ q‖ < 1 / 2 :=
    (hV hδ q).trans_lt (by linarith [hδ.2])
  have hclose (η : ℝ) (hη : 0 < η) : ∀ᶠ δ in 𝓝[>] 0, ∀ t x,
      IsWithin (σ t) (J t) η x (B (t, V δ (t, x)) x) (J t x) := by
    obtain ⟨ρ, hρ, h1⟩ := nhds_basis_ball.eventually_iff.1 (eventually_forall_isWithin hσ hσ' hJ
      (fun t => hB t 0 (by simp)) hB0 hC hBC hη)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hρ one_half_pos)] with δ hδ t x
    have h2 : δ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
    exact h1 (mem_ball_zero_iff.2 ((hV h2 (t, x)).trans_lt
      (by linarith [hδ.1, hδ.2.trans_le (min_le_left _ _)]))) t x
  have hfam (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (t : ℝ) :
      IsSmoothFamily (fun t x => B (t, V δ (t, x)) x) t := by
    have h1 (q : ℝ × X) : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : ℝ × X => TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (B (q.1, V δ q) q.2)) q := by
      obtain ⟨N, hN, -, h⟩ := hB q.1 (V δ q) (hV' hδ q)
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, W) ∞ (V δ) q :=
        ((hτs δ hδ).contMDiff.comp contMDiff_fst).contMDiffAt.smul
          ((hTs _ (by linarith [hδ.1])).contMDiff.comp he).contMDiffAt
      exact ContMDiffAt.comp q (h.contMDiffAt (prod_mem_nhds hN univ_mem))
        ((contMDiffAt_fst.prodMk_space h2).prodMk contMDiffAt_snd)
    exact ⟨univ, univ_mem, fun t _ => ⟨fun x =>
      (hB t _ (hV' hδ (t, x))).isAlmostComplexStructure.comp_self x, fun x =>
        (h1 (t, x)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)⟩,
          fun q _ => (h1 q).contMDiffWithinAt⟩
  refine ⟨fun δ t x => B (t, V δ (t, x)) x, fun δ hδ => ⟨hfam δ hδ, fun t x hx => ?_,
    fun t ht => funext fun x => ?_, fun t ht x hx => ?_⟩, hclose, ?_, fun x => ?_⟩
  · have h1 : V δ (t, x) = 0 := by
      simp only [V, hx, hT1 _ (by linarith [hδ.1] : 0 < δ / 4) 0 (by simp; linarith [hδ.1]),
        smul_zero]
    beta_reduce
    rw [h1, hB0]
  · have h1 : V δ (t, x) = 0 := by simp only [V, hτ0 δ hδ t ht, zero_smul]
    beta_reduce
    rw [h1, hB0]
  · have h1 : ∀ᶠ q in 𝓝 (t, x), ‖e q‖ < δ / 4 := by
      refine he.continuous.continuousAt.norm.eventually_lt continuousAt_const ?_
      rw [hx, norm_zero]
      linarith [hδ.1]
    filter_upwards [h1, continuousAt_fst.eventually (hτ1 δ hδ t ht)] with q h2 h3
    have h4 : V δ q = e q := by
      simp only [V, h3, one_smul, hT1 _ (by linarith [hδ.1] : 0 < δ / 4) _ h2.le]
    rw [← h4]
  · obtain ⟨η, hη, h1⟩ := hσ'.exists_forall_pos hJ hσ (hC.image continuous_fst)
      (hC.image continuous_snd)
    filter_upwards [hclose η hη, Ioo_mem_nhdsGT one_half_pos] with δ hδ hδ' t
    refine ⟨(hfam δ hδ' t).isAlmostComplexStructure, fun x v hv => ?_⟩
    by_cases h : (t, x) ∈ C
    · exact h1 t ⟨_, h, rfl⟩ x ⟨_, h, rfl⟩ _ (hδ t x) v hv
    · rw [hBC t _ x h]
      exact hσ t x v hv
  · let c := extChartAt 𝓘(ℝ, E) x
    have h1 (t : ℝ) (v : W) (hv : ‖v‖ ≤ 1 / 4) : ContDiffAt ℝ 1
        (fun p : (ℝ × W) × E => structureInChart (B p.1) x p.2) ((t, v), c x) := by
      obtain ⟨N, hN, -, h⟩ := hB t v (by linarith)
      exact (contDiffAt_structureInChart_family (h.contMDiffAt
        (prod_mem_nhds hN univ_mem))).of_le (by simp)
    have h2 (t : ℝ) : ContDiffAt ℝ 1 (fun p : ℝ × E => e (p.1, c.symm p.2)) (t, c x) := by
      have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun q : ℝ × E => (q.1, c.symm q.2)) (t, c x) :=
        contMDiffAt_fst.prodMk (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
          (extChartAt_target_mem_nhds x)).comp (t, c x) contMDiffAt_snd)
      have h4 := he.contMDiffAt.comp (t, c x) h3
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h4
      exact h4.contDiffAt.of_le (by simp)
    obtain ⟨C₀, N, hN, h3⟩ := exists_lipschitzOnWith_truncation (fun t _ => h1 t)
      (fun t _ => h2 t) C'
    refine ⟨C₀, N, hN, fun δ hδ t ht => ?_⟩
    exact h3 (T (δ / 4)) (hTL _ (by linarith [hδ.1]))
      (fun v => (hT2 _ (by linarith [hδ.1]) v).2.trans (by linarith [hδ.2])) (τ δ t)
      (hτ01 δ hδ t) t ht

/-- **Flat paths.** Near a path of almost complex structures there are paths that are equal to it on
a closed Lagrangian threefold and at the ends, and flat near the threefold at inner times, with
bounds on their first derivatives. -/
theorem exists_flatPath [T2Space X] [SecondCountableTopology X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {K : Set X} (hK : IsCompact K) {d : M → EuclideanSpace ℝ (Fin 3)}
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ d) :
    ∃ J' : ℝ → ℝ → EndoField E X,
      (∀ δ ∈ Ioo (0 : ℝ) (1 / 2), (∀ t, IsSmoothFamily (J' δ) t) ∧
        (∀ t m, J' δ t (i m) = J t (i m)) ∧ (∀ t ∉ Ioo (0 : ℝ) 1, J' δ t = J t) ∧
        ∀ t ∈ Icc δ (1 - δ), IsFlat (J' δ) i K t) ∧
      (∀ η > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ t x, IsWithin (σ t) (J t) η x (J' δ t x) (J t x)) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ t, (σ t).IsTamed (J' δ t)) ∧
      ∀ x, ∃ C, ∃ N ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x x), ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
        ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith C (structureInChart (J' δ t) x) N := by
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_forall_isRealAt hJ hσ hi hc hd
  let j : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ := Complex.I • .id ℝ (Fin 3 → ℂ)
  have hj : j * j = -1 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [j, smul_smul]
  have hθ (t : ℝ) (m : M) : (show E →L[ℝ] Fin 3 → ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Ψ t) (i m)).IsInvertible := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (Ψ t) (i m) :=
      (hΨ (t, i m)).comp (i m) (contMDiffAt_const.prodMk contMDiffAt_id)
    exact isInvertible_mfderiv_of_isRealAt (by rw [(hi t).2.1, finrank_euclideanSpace_fin])
      (h1.mdifferentiableAt (by simp)) (hΨ' t) (((hi t).1.contMDiff m).mdifferentiableAt (by simp))
      (hd m)
  obtain ⟨e, B, C, hC, he, he0, hB, hB0, hBC, hBZ⟩ := exists_conjFamily hJ hΨ hj
    (S := {q : ℝ × X | q.2 ∈ range i}) (fun q ⟨m, hm⟩ => by
      obtain ⟨t, x⟩ := q
      obtain rfl : i m = x := hm
      exact ⟨hθ t m, (hΨ' t m).2⟩) (isCompact_Icc.prod (hK.inter_right hc)) fun q hq => hq.2.2
  obtain ⟨J', hJ', hJw, hJt, hJL⟩ := exists_truncatedPath hJ hσ hσ' he hB hB0 hC hBC
  refine ⟨J', fun δ hδ => ?_, hJw, hJt, hJL⟩
  obtain ⟨h1, h2, h3, h4⟩ := hJ' δ hδ
  refine ⟨h1, fun t m => h2 t (i m) (he0 (t, i m) ⟨m, rfl⟩), h3, fun t ht m hm => ?_⟩
  obtain ⟨U, hU, hmU, hUi, hUr⟩ := exists_isOpen_injOn (hΨ (t, i m)) hΨ'
    (hi t).1.contMDiff.continuous (hd m) (hθ t m)
  have h5 := eventually_nhdsSet_iff_forall.1 hBZ (t, i m)
    ⟨⟨hδ.1.le.trans ht.1, ht.2.trans (sub_le_self 1 hδ.1.le)⟩, hm, m, rfl⟩
  obtain ⟨N, hN, hNo, hmN⟩ := mem_nhds_iff.1 (h5.and (h4 t ht (i m) (he0 (t, i m) ⟨m, rfl⟩)))
  refine ⟨U ∩ N, Ψ, hU.inter hNo, ⟨hmU, hmN⟩, hΨ.contMDiffOn,
    fun s => (hUi s).mono fun x hx => hx.1,
    fun q hq => ⟨hUr q hq.1, (hN hq.2).1.1.injective, fun v => ?_⟩⟩
  rw [(hN hq.2).2]
  exact (hN hq.2).1.2 v

end BareCurves
