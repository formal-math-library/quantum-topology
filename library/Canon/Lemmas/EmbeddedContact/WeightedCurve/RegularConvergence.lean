/-
Convergence of curves in a symplectisation at regular points.
-/
import Canon.Lemmas.EmbeddedContact.Index.Finite
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularLimit

/-!
# Convergence at regular points

A sequence of curves tends to a curve with multiplicities if its limits lie in the support of this
one, and the multiplicities at regular points are right. Along an immersed holomorphic plane it is
enough to have this at one point.

## Main results

* `EmbeddedContact.tendstoCurve_of_isRegularLimit`: convergence at regular points is enough.
* `EmbeddedContact.IsRegularLimit.of_isHolomorphicMap`: regular points along a holomorphic plane.
* `EmbeddedContact.IsHolomorphicMap.exists_disc_across_set`: small discs across a holomorphic disc.
-/

open Complex Filter Metric Set Topology Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- A compact set without limits is left by the sets. -/
theorem eventually_forall_notMem_of_notMem_limitSet {Y Y' : Type*} [TopologicalSpace Y]
    [TopologicalSpace Y'] {Z : ℕ → Set Y'} {A : Set Y} (hA : IsCompact A) {f : Y → Y'}
    (hf : Continuous f) (h : ∀ y ∈ A, f y ∉ limitSet Z) : ∀ᶠ n in atTop, ∀ y ∈ A, f y ∉ Z n :=
  eventually_forall_notMem_of_isCompact hA (fun _ _ => hf.continuousAt) fun y hy => by
    simpa [limitSet] using h y hy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {Ω : Set (ℝ × M)} {m : ℝ × M → ℕ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Intersections with a disc that meets the limit set only in the centre, and with smaller
discs. -/
theorem eventually_eq_comp_mul (hc : ∀ n, IsDiscCount (Z n) (c n)) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ limitSet Z → z = 0) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, c n D = c n fun z => D (s * z) := by
  have h1 := eventually_forall_notMem_of_notMem_limitSet (Z := Z)
    ((isCompact_closedBall (0 : ℂ) 1).diff (isOpen_ball (x := 0) (ε := s))) hD.continuous
    fun z hz hzZ => hz.2 (h z hz.1 hzZ ▸ mem_ball_self hs.1)
  filter_upwards [h1] with n h1
  have h2 := (hc n).eq_sum D {(0, s)} hD ?_ (by simp) fun z hz hzZ => ?_
  · simpa using h2
  · simpa using ⟨hs.1, closedBall_subset_ball hs.2⟩
  · by_contra h8
    exact h1 z ⟨mem_closedBall_zero_iff.2 hz,
      fun h => h8 ⟨_, Finset.mem_singleton_self _, h⟩⟩ hzZ

/-- **Convergence at regular points** is enough. -/
theorem tendstoCurve_of_isRegularLimit (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hΩ : IsOpen Ω)
    (h1 : ∀ p ∈ Ω, p ∈ limitSet Z → m p ≠ 0) (h2 : ∀ p ∈ Ω, m p ≠ 0 →
      ∃ᶠ q in 𝓝 p, m q ≠ 0 ∧ IsRegularLimit α X Z c q (m q)) : TendstoCurve α X Ω Z c 0 m where
  eventually_notMem K hK hKΩ hK0 := by
    have h3 := eventually_forall_notMem_of_notMem_limitSet (Z := Z) hK continuous_id
      fun p hp h => h1 p (hKΩ hp) h (hK0 p hp)
    simpa [raise] using h3
  eventually_eq φ D hφ hD hDΩ hD0 hr hm hs := by
    have hp : φ 0 ∈ Ω := hD0 ▸ hDΩ (by simp)
    have hm0 : m (φ 0) ≠ 0 := hD0 ▸ (hm 0 (by simp)).2 rfl
    have h0 := curveDeriv_ne_zero_of_intersectionSign hs
    obtain ⟨C, hC⟩ := hφ.exists_count hX hc h0 fun U hU => by
      filter_upwards [hr U hU, hΩ.eventually_mem hp] with q hq hqΩ hqS
      exact (hq (h1 q hqΩ hqS)).2
    obtain ⟨r, hr0, hr1, -, hr'⟩ := hφ.exists_injOn hX.toIsInvariantStructure h0
    have h4 : ∀ᶠ n in atTop, C n = m (φ 0) := by
      obtain ⟨q, ⟨h5, h6⟩, h7⟩ := ((h2 _ hp hm0).and_eventually
        (hr _ (hC.and (ball_mem_nhds (0 : ℂ) hr0)))).exists
      obtain ⟨h8, w, ⟨h9, hw⟩, rfl⟩ := h7 h5
      obtain ⟨χ, hχ, hχ0, hχd, -, h10⟩ := h6.exists_disc hX hc
      obtain ⟨E, hE, hE0, h11, h12⟩ := hφ.exists_disc_across hX (ball_subset_ball hr1 hw) (hr' w hw)
        hχ (mem_ball_self one_pos) hχd hχ0.symm
      obtain ⟨s, h13, h14⟩ := ((h9 E hE hE0 (by simp [h11])).and (h10.self_of_nhds E hE
        (hE0.trans hχ0.symm) (by simp [h12]))).exists
      filter_upwards [h13, h14] with n h13 h14
      rw [h13, h11, h12, one_mul, one_mul, h8] at h14
      exact h14
    obtain ⟨s, h5, hs⟩ := ((hC.self_of_nhds D hD hD0 hs).and (Ioo_mem_nhdsGT one_pos)).exists
    filter_upwards [h4, h5, eventually_eq_comp_mul hc hD
      (fun z hz h => (hm z hz).1 (h1 _ (hDΩ hz) h)) hs] with n h4 h5 h6
    simpa [raise, ← h4, ← h5] using h6


/-- **Regular points along a holomorphic map**: if the limit set is near each point of an immersed
holomorphic plane in it, and one of its points is regular, then all of them are. -/
theorem IsRegularLimit.of_isHolomorphicMap (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) {ψ : ℂ → ℝ × M} (hψ : IsHolomorphicMap X univ ψ)
    (h0 : ∀ w : ℂ, curveDeriv (planeMap ∅ ψ) w ≠ 0)
    (hS : ∀ w : ℂ, ∀ U ∈ 𝓝 w, ∀ᶠ q in 𝓝 (ψ w), q ∈ limitSet Z → ∃ z ∈ U, ψ z = q) {w₀ : ℂ} {k : ℕ}
    (h : IsRegularLimit α X Z c (ψ w₀) k) (w : ℂ) : IsRegularLimit α X Z c (ψ w) k := by
  let φ (w ζ : ℂ) : ℝ × M := ψ (w + (1 : ℝ) * ζ)
  have hφ (w : ℂ) : IsHolomorphicMap X (ball 0 1) (φ w) :=
    hψ.comp_add_mul isOpen_univ fun _ _ => mem_univ _
  have hs (w ζ : ℂ) (D : ℂ → ℝ × M) :
      intersectionSign α (φ w) D ζ 0 = intersectionSign α ψ D (w + (1 : ℝ) * ζ) 0 :=
    intersectionSign_add_mul_left one_ne_zero (hψ.mdifferentiableAt isOpen_univ (mem_univ _))
  have hφS (w : ℂ) : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ w 0), q ∈ limitSet Z → ∃ z ∈ U, φ w z = q := by
    intro U hU
    have h1 := (continuous_sub_right w).tendsto' w 0 (sub_self w)
    have h2 : φ w 0 = ψ w := by simp [φ]
    rw [h2]
    refine (hS w _ (h1 hU)).mono fun q h3 hq => ?_
    obtain ⟨z, hz, rfl⟩ := h3 hq
    exact ⟨_, hz, by simp [φ]⟩
  have key (w : ℂ) : ∀ᶠ w' in 𝓝 w, IsRegularLimit α X Z c (ψ w') k ↔
      IsRegularLimit α X Z c (ψ w) k := by
    obtain ⟨E, hE, hE0, hE1, -⟩ := hψ.exists_disc_across hX (mem_univ w) (h0 w) hψ
      (mem_univ w) (h0 w) rfl
    obtain ⟨C, hC⟩ := (hφ w).exists_count hX hc (curveDeriv_ne_zero_of_intersectionSign (α := α)
      (D := E) (z := 0) (by rw [hs]; simp [hE1])) (hφS w)
    have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), IsRegularLimit α X Z c (φ w ζ) k ↔ ∀ᶠ n in atTop, C n = k := by
      filter_upwards [hC] with ζ hζ
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · obtain ⟨χ, hχ, hχ0, hχd, -, h3⟩ := h2.exists_disc hX hc
        obtain ⟨D, hD, hD0, h4, h5⟩ := hψ.exists_disc_across hX (mem_univ _) (h0 _) hχ
          (mem_ball_self one_pos) hχd hχ0.symm
        obtain ⟨s, h6, h7⟩ := ((hζ D hD hD0 (by rw [hs, h4]; simp)).and (h3.self_of_nhds D hD
          (hD0.trans hχ0.symm) (by simp [h5]))).exists
        filter_upwards [h6, h7] with n h6 h7
        rw [h6, hs, h4, h5, one_mul, one_mul] at h7
        exact h7
      · obtain ⟨D, hD, hD0, h4, -⟩ := hψ.exists_disc_across hX (mem_univ (w + (1 : ℝ) * ζ))
          (h0 _) hψ (mem_univ _) (h0 _) rfl
        refine ⟨φ (w + (1 : ℝ) * ζ), D, hφ _, by simp [φ], ?_, hD, hD0, ?_, ?_⟩
        · have h5 := hφS (w + (1 : ℝ) * ζ)
          simpa [φ] using h5
        · rw [hs, mul_zero, add_zero, h4]
        · refine (hζ D hD hD0 (by rw [hs, h4]; simp)).mono fun s h5 => ?_
          filter_upwards [h5, h2] with n h5 h2
          rw [h5, hs, h4, one_mul, h2]
    have h2 := (continuous_sub_right w).tendsto' w 0 (sub_self w)
    filter_upwards [h2.eventually h1] with w' h3
    have h4 := h1.self_of_nhds
    simp only [φ, ofReal_one, one_mul, add_sub_cancel, add_zero] at h3 h4
    exact h3.trans h4.symm
  have h1 : IsLocallyConstant fun w => IsRegularLimit α X Z c (ψ w) k :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun w => (key w).mono fun w' h => propext h
  exact (h1.apply_eq_of_preconnectedSpace w w₀).mpr h

/-- **A small disc across an immersed disc** meets a set near the disc only in its centre. -/
theorem IsHolomorphicMap.exists_disc_across_set (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    {φ : ℂ → ℝ × M} (hφ : IsHolomorphicMap X (ball 0 1) φ)
    (h0 : curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0) {S : Set (ℝ × M)}
    (hS : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), q ∈ S → ∃ z ∈ U, φ z = q) :
    ∃ D : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = φ 0 ∧
      intersectionSign α φ D 0 0 = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, D z ∈ S → z = 0 := by
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨D, hD, hD0, h1, -⟩ := hφ.exists_disc_across hX hb h0 hφ hb h0 rfl
  have h2 := eventually_eq_of_intersectionSign_ne_zero hα (r := ((0 : ℂ), (0 : ℂ))) (g := φ)
    (g' := D) ((hφ.1.contMDiffAt (isOpen_ball.mem_nhds hb)).of_le (by simp))
    ((hD 0).of_le (by simp)) hD0.symm (by simp [h1])
  rw [nhds_prod_eq] at h2
  obtain ⟨U, hU, V, hV, h3⟩ := Filter.eventually_prod_iff.1 h2
  have h4 := hS _ hU
  rw [← hD0] at h4
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1
    ((hD.continuous.continuousAt.eventually h4).and hV)
  have hε2 : ε / 2 ≠ 0 := (half_pos hε).ne'
  refine ⟨fun z => D (0 + (ε / 2 : ℝ) * z), hD.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff, by simpa using hD0, ?_,
    fun z hz hzS => ?_⟩
  · rw [intersectionSign_add_mul (hD.mdifferentiable (by simp) _) hε2, h1]
  · obtain ⟨h6, h7⟩ := h5 (0 + (ε / 2 : ℝ) * z) (by
      rw [zero_add, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (half_pos hε).le]
      nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z])
    obtain ⟨ζ, hζ, h8⟩ := h6 hzS
    have h9 := congrArg Prod.snd (h3 hζ h7 h8)
    have h10 : (0 : ℂ) + (ε / 2 : ℝ) * z = 0 := h9
    rw [zero_add] at h10
    exact (mul_eq_zero.1 h10).resolve_left (ofReal_ne_zero.2 hε2)

end EmbeddedContact
