/-
Points at which the limit of curves in a symplectisation is an immersed disc.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.AcrossDiscs
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Germs
import Mathlib.GroupTheory.CosetCover

/-!
# Regular points of limits

A point is a regular point of the limit of a sequence of curves if the limit lies near the point in
an immersed holomorphic disc and the numbers of intersections with small discs across this one tend
to a number, the multiplicity of the limit at the point.

## Main definitions

* `EmbeddedContact.IsRegularLimit α X Z c q k`: the point `q` is regular, with multiplicity `k`.

## Main results

* `EmbeddedContact.IsHolomorphicMap.exists_disc_across`: discs across two holomorphic discs.
* `EmbeddedContact.IsRegularLimit.eq`: the multiplicity is unique.
* `EmbeddedContact.IsRegularLimit.exists_branch`: the points near a regular point.
-/

open Complex Filter Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- Two planes do not contain a space of dimension four. -/
theorem exists_forall_ne_smul_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : Module.finrank ℝ E = 4) (u₁ v₁ u₂ v₂ : E) :
    ∃ w : E, (∀ a b : ℝ, w ≠ a • u₁ + b • v₁) ∧ ∀ a b : ℝ, w ≠ a • u₂ + b • v₂ := by
  classical
  have h1 (u v : E) : Submodule.span ℝ {u, v} ≠ ⊤ := fun h => by
    have h2 := finrank_span_finset_le_card (R := ℝ) ({u, v} : Finset E)
    rw [Finset.coe_pair, Set.finrank, h, finrank_top, hE] at h2
    exact absurd (h2.trans Finset.card_le_two) (by norm_num)
  have h2 := Subspace.biUnion_ne_univ_of_top_notMem
    (s := {Submodule.span ℝ {u₁, v₁}, Submodule.span ℝ {u₂, v₂}}) (by simp [(h1 _ _).symm])
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
    iUnion_iUnion_eq_left, mem_union, SetLike.mem_coe, Submodule.mem_span_pair, not_or,
    not_exists] at hw
  exact ⟨w, fun a b h => hw.1 a b h.symm, fun a b h => hw.2 a b h.symm⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {φ ψ D : ℂ → ℝ × M} {w z : ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a holomorphic map is determined by one vector. -/
theorem IsHolomorphicMap.pairDeriv_one_ne_zero {U : Set ℂ} (hφ : IsHolomorphicMap X U φ)
    (hw : w ∈ U) (h : curveDeriv (planeMap ∅ φ) w ≠ 0) : pairDeriv φ w 1 ≠ 0 := fun h0 => h <| by
  have h0 : curveDeriv (planeMap ∅ φ) w 1 = 0 := h0
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := hφ.2 w hw 1
  rw [h0, map_zero, mul_one] at h1
  have h2 : v = v.re • (1 : ℂ) + v.im • I := by simp
  rw [h2, map_add, map_smul, map_smul, h0, h1]
  simp

/-- A disc with a given complex tangent line. -/
theorem IsInvariantStructure.exists_disc (hX : IsInvariantStructure X) (x : ℝ × M) (v : ℝ × Space) :
    ∃ D : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = x ∧
      ∃ r > (0 : ℝ), pairDeriv D 0 1 = r • v ∧ pairDeriv D 0 I = X x.2 (r • v) := by
  obtain ⟨Φ, J, hΦ, hx, hJ, -⟩ := hX.exists_isBox_apply_zero_eq x
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 3 := mem_ball_self three_pos
  obtain ⟨p, hp⟩ : ∃ p, boxDeriv Φ 0 p = v := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
      (hΦ.injective_boxDeriv 0 h0) v
    simp [Module.finrank_prod]
  obtain ⟨g, hg, hg2, hg1⟩ := exists_contDiff_eventuallyEq_id
    (isOpen_ball (x := (0 : ℂ)) (ε := 2)) (closedBall_subset_ball one_lt_two)
  have hr : 0 < (1 + ‖p‖)⁻¹ := by positivity
  set r := (1 + ‖p‖)⁻¹
  have hG : ContDiff ℝ ∞ fun z => g z • r • p := hg.smul contDiff_const
  have hG3 (z : ℂ) : g z • r • p ∈ ball (0 : ℂ × ℂ) 3 := by
    have h1 : r * ‖p‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [mem_ball_zero_iff, norm_smul, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [mem_ball_zero_iff.1 (hg2 z), norm_nonneg (g z), mul_nonneg hr.le (norm_nonneg p)]
  have h1 (v : ℂ) : pairDeriv (fun z => Φ (g z • r • p)) 0 v = boxDeriv Φ 0 (v • r • p) := by
    have h2 : HasFDerivAt (fun z : ℂ => g z • r • p)
        ((ContinuousLinearMap.id ℝ ℂ).smulRight (r • p)) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).smul_const (r • p)).congr_of_eventuallyEq
        ((hg1 0 (by simp)).mono fun z hz => by simp [hz])
    have h3 := hΦ.pairDeriv_eq (g := fun z => g z • r • p) (D := fun z => Φ (g z • r • p))
      (isOpen_ball.mem_nhds (hG3 0)) h2 .rfl v
    have h4 : g 0 = 0 := (hg1 0 (by simp)).self_of_nhds
    simpa [h4] using h3
  refine ⟨fun z => Φ (g z • r • p), contMDiffOn_univ.1 (hΦ.contMDiffOn.comp hG.contMDiff.contMDiffOn
    fun z _ => hG3 z), ?_, r, hr, ?_, ?_⟩
  · have h4 : g 0 = 0 := (hg1 0 (by simp)).self_of_nhds
    simp only [h4, zero_smul, hx]
  · rw [h1, one_smul, map_smul, hp]
  · rw [h1, ← hJ, hΦ.boxDeriv_apply 0 h0, map_smul, hp, hx]

/-- The differential of a holomorphic map is not zero at a transverse intersection. -/
theorem curveDeriv_ne_zero_of_intersectionSign
    (h : intersectionSign α φ D w z ≠ 0) : curveDeriv (planeMap ∅ φ) w ≠ 0 := fun h0 => h <| by
  have h1 (v : ℂ) : pairDeriv φ w v = 0 := congrArg (fun A : ℂ →L[ℝ] ℝ × Space => A v) h0
  rw [intersectionSign, ← volumeForm_apply, (volumeForm α (φ w).2).map_coord_zero 0 (h1 1),
    sign_zero]
  rfl

/-- The sign of an intersection with a smaller disc. -/
theorem intersectionSign_add_mul_left {ρ : ℝ} (hρ : ρ ≠ 0)
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ (w + ρ * z)) :
    intersectionSign α (fun z : ℂ => φ (w + ρ * z)) D z 0 =
      intersectionSign α φ D (w + ρ * z) 0 := by
  obtain ⟨A, hA⟩ := exists_pairDeriv_eq φ (w + ρ * z)
  obtain ⟨B, hB⟩ := exists_pairDeriv_eq D (0 : ℂ)
  have h1 := sign_volume_mul (α := α) (φ (w + ρ * z)).2 A B (ofReal_ne_zero.2 hρ) one_ne_zero
  simp only [one_mul] at h1
  simp only [intersectionSign, pairDeriv_add_mul hφ, hA, hB, mul_one, h1]

/-- **Discs across two holomorphic discs** with a common point. -/
theorem IsHolomorphicMap.exists_disc_across (hX : IsTamedStructure α X) {U V : Set ℂ}
    (hφ : IsHolomorphicMap X U φ) (hw : w ∈ U) (hφ0 : curveDeriv (planeMap ∅ φ) w ≠ 0)
    (hψ : IsHolomorphicMap X V ψ) (hz : z ∈ V) (hψ0 : curveDeriv (planeMap ∅ ψ) z ≠ 0)
    (h : φ w = ψ z) :
    ∃ D : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = φ w ∧
      intersectionSign α φ D w 0 = 1 ∧ intersectionSign α ψ D z 0 = 1 := by
  obtain ⟨v, h1, h2⟩ := exists_forall_ne_smul_add_smul (E := ℝ × Space)
    (by simp [Module.finrank_prod]) (pairDeriv φ w 1) (X (φ w).2 (pairDeriv φ w 1))
    (pairDeriv ψ z 1) (X (φ w).2 (pairDeriv ψ z 1))
  obtain ⟨D, hD, hD0, r, hr, hD1, hDI⟩ := hX.toIsInvariantStructure.exists_disc (φ w) v
  have h3 {u u' : ℝ × Space} (h : ∀ a b : ℝ, v ≠ a • u + b • u') (a b : ℝ) :
      r • v ≠ a • u + b • u' := fun h' => h (r⁻¹ * a) (r⁻¹ * b) (by
        rw [← smul_smul, ← smul_smul, ← smul_add, ← h', inv_smul_smul₀ hr.ne'])
  have h4 := hX.volume_pos _ (hφ.pairDeriv_one_ne_zero hw hφ0) (h3 h1)
  have h5 := hX.volume_pos _ (hψ.pairDeriv_one_ne_zero hz hψ0) (h3 h2)
  have h6 : pairDeriv φ w I = X (φ w).2 (pairDeriv φ w 1) := by
    have := hφ.2 w hw 1
    rwa [mul_one] at this
  have h7 : pairDeriv ψ z I = X (ψ z).2 (pairDeriv ψ z 1) := by
    have := hψ.2 z hz 1
    rwa [mul_one] at this
  refine ⟨D, hD, hD0, ?_, ?_⟩
  · rw [intersectionSign, hD1, hDI, h6, sign_pos h4]
    rfl
  · rw [intersectionSign, hD1, hDI, h7, ← h, sign_pos h5]
    rfl

variable {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {q : ℝ × M} {k k' : ℕ}

variable (α X Z c) in
/-- Near `q` the limit set of the `Z n` lies in an immersed holomorphic disc, and the numbers of
intersections with small discs across it tend to `k`. -/
def IsRegularLimit (q : ℝ × M) (k : ℕ) : Prop :=
  ∃ φ D : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = q ∧
    (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q' in 𝓝 q, q' ∈ limitSet Z → ∃ z ∈ U, φ z = q') ∧
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = q ∧ intersectionSign α φ D 0 0 = 1 ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, c n (fun w => D (s * w)) = k

/-- The numbers of intersections with discs near a regular point. -/
theorem IsRegularLimit.exists_disc (hX : IsTamedStructure α X) (hc : ∀ n, IsDiscCount (Z n) (c n))
    (h : IsRegularLimit α X Z c q k) :
    ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = q ∧
      curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0 ∧
      (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q' in 𝓝 q, q' ∈ limitSet Z → ∃ z ∈ U, φ z = q') ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ∀ D : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
        D 0 = φ w → intersectionSign α φ D w 0 ≠ 0 → ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
          c n (fun z => D (s * z)) = intersectionSign α φ D w 0 * k := by
  obtain ⟨φ, D, hφ, rfl, hS, hD, hD0, hs, hk⟩ := h
  have h1 : intersectionSign α φ D 0 0 ≠ 0 := by simp [hs]
  have h0 := curveDeriv_ne_zero_of_intersectionSign h1
  obtain ⟨C, hC⟩ := hφ.exists_count hX hc h0 hS
  obtain ⟨s, h2, h3⟩ := ((hC.self_of_nhds D hD hD0 h1).and hk).exists
  have h4 : ∀ᶠ n in atTop, C n = k := by
    filter_upwards [h2, h3] with n h2 h3
    rw [← h3, h2, hs, one_mul]
  refine ⟨φ, hφ, rfl, h0, hS, hC.mono fun w hw D hD hD0 h5 => (hw D hD hD0 h5).mono fun s hs => ?_⟩
  filter_upwards [hs, h4] with n h6 h7
  rw [h6, h7]

/-- The multiplicity at a regular point is unique. -/
theorem IsRegularLimit.eq (hX : IsTamedStructure α X) (hc : ∀ n, IsDiscCount (Z n) (c n))
    (h : IsRegularLimit α X Z c q k) (h' : IsRegularLimit α X Z c q k') : k = k' := by
  obtain ⟨φ, hφ, rfl, h0, -, h1⟩ := h.exists_disc hX hc
  obtain ⟨ψ, hψ, h2, h0', -, h3⟩ := h'.exists_disc hX hc
  obtain ⟨D, hD, hD0, h4, h5⟩ := hφ.exists_disc_across hX (mem_ball_self one_pos) h0 hψ
    (mem_ball_self one_pos) h0' h2.symm
  have h6 := h1.self_of_nhds D hD hD0 (by simp [h4])
  have h7 := h3.self_of_nhds D hD (hD0.trans h2.symm) (by simp [h5])
  obtain ⟨s, h6, h7⟩ := (h6.and h7).exists
  obtain ⟨n, h6, h7⟩ := (h6.and h7).exists
  rw [h6, h4, h5, one_mul, one_mul] at h7
  exact_mod_cast h7


/-- An immersed holomorphic disc is injective and immersed near its centre. -/
theorem IsHolomorphicMap.exists_injOn (hX : IsInvariantStructure X)
    (hφ : IsHolomorphicMap X (ball 0 1) φ) (h0 : curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0) :
    ∃ r > 0, r ≤ 1 ∧ InjOn φ (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, curveDeriv (planeMap ∅ φ) z ≠ 0 := by
  obtain ⟨r, Φ, J, hr0, hr1, hΦ, -, hΦφ, -⟩ := hX.exists_isBox hφ.1 h0
    (hφ.2 0 (mem_ball_self one_pos)) univ_mem
  have hr : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have hi : InjOn φ (ball 0 r) := fun z hz z' hz' h2 => by
    have h3 {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
        ‖(r : ℂ)⁻¹ * z‖ < 3 ∧ Φ ((r : ℂ)⁻¹ * z, 0) = φ z := by
      have h4 : ‖(r : ℂ)⁻¹ * z‖ < 3 := by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0]
        linarith [mem_ball_zero_iff.1 hz]
      rw [hΦφ _ h4, mul_inv_cancel_left₀ hr]
      exact ⟨h4, rfl⟩
    have h5 := congrArg Prod.fst (hΦ.injOn (by simpa using (h3 hz).1) (by simpa using (h3 hz').1)
      ((h3 hz).2.trans (h2.trans (h3 hz').2.symm)))
    exact mul_left_cancel₀ (inv_ne_zero hr) h5
  have hφr : IsHolomorphicMap X (ball 0 r) φ := ⟨hφ.1.mono (ball_subset_ball (by linarith)),
    fun z hz => hφ.2 z (ball_subset_ball (by linarith) hz)⟩
  have h2 : ∀ᶠ z : ℂ in 𝓝 0, z ≠ 0 → curveDeriv (planeMap ∅ φ) z ≠ 0 :=
    eventually_nhdsWithin_iff.1 (hφr.eventually_curveDeriv_ne_zero hX isOpen_ball
      (mem_ball_self hr0) (hi.mono sdiff_subset))
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min ρ r, lt_min hρ hr0, (min_le_right _ _).trans (by linarith),
    hi.mono (ball_subset_ball (min_le_right _ _)), fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · exact h0
  · exact h3 z (ball_subset_ball (min_le_left _ _) hz) hz0

/-- Near a regular point the limit has one branch. -/
theorem IsRegularLimit.exists_branch (hX : IsTamedStructure α X) (hc : ∀ n, IsDiscCount (Z n) (c n))
    (h : IsRegularLimit α X Z c q k) :
    ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = q ∧ InjOn φ (ball 0 1) ∧
      (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q' in 𝓝 q, q' ∈ limitSet Z → ∃ z ∈ U, φ z = q') ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ∃ D : ℂ → ℝ × M,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = φ z ∧ intersectionSign α φ D z 0 = 1 ∧
          ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, c n (fun w => D (s * w)) = k := by
  obtain ⟨φ, hφ, rfl, h0, hS, h1⟩ := h.exists_disc hX hc
  obtain ⟨r, hr0, hr1, hi, h2⟩ := hφ.exists_injOn hX.toIsInvariantStructure h0
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds (0 : ℂ) hr0))
  have h4 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 + ρ * z ∈ ball (0 : ℂ) ρ := by
    rw [zero_add, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hz)
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have h5 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 + ρ * z ∈ ball (0 : ℂ) 1 :=
    ball_subset_ball hr1 (h3 _ (h4 hz)).2
  refine ⟨fun z => φ (0 + ρ * z), hφ.comp_add_mul isOpen_ball fun z => h5,
    by simp, fun z hz z' hz' h6 => ?_, fun U hU => ?_, fun z hz => ?_⟩
  · exact mul_left_cancel₀ hρ' (add_left_cancel (hi (h3 _ (h4 hz)).2 (h3 _ (h4 hz')).2 h6))
  · have h6 : Tendsto (fun z : ℂ => (ρ : ℂ)⁻¹ * z) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul (ρ : ℂ)⁻¹
    refine (hS _ (h6 hU)).mono fun q h7 hq => ?_
    obtain ⟨z, hz, rfl⟩ := h7 hq
    exact ⟨_, hz, by simp only [zero_add, mul_inv_cancel_left₀ hρ']⟩
  · obtain ⟨h6, h7⟩ := h3 _ (h4 hz.1)
    have h8 := h2 _ h7
    obtain ⟨D, hD, hD0, h9, -⟩ := hφ.exists_disc_across hX (h5 hz.1) h8 hφ (h5 hz.1) h8 rfl
    refine ⟨D, hD, hD0, ?_, ?_⟩
    · rw [intersectionSign_add_mul_left hρ.ne' (hφ.mdifferentiableAt isOpen_ball (h5 hz.1)), h9]
    · have h10 := h6 D hD hD0 (by rw [h9]; exact one_ne_zero)
      simpa only [h9, one_mul] using h10

/-- Regular points are limits. -/
theorem IsRegularLimit.mem_limitSet (hc : ∀ n, IsDiscCount (Z n) (c n)) (hk : 0 < k)
    (h : IsRegularLimit α X Z c q k) : q ∈ limitSet Z := by
  obtain ⟨φ, D, -, -, -, hD, rfl, -, h1⟩ := h
  intro U hU
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hD.continuous.continuousAt hU)
  obtain ⟨s, h3, hs⟩ := (h1.and (Ioo_mem_nhdsGT hε)).exists
  refine (h3.mono fun n h3 => ?_).frequently
  by_contra h4
  refine hk.ne' (Int.natCast_eq_zero.1 (h3.symm.trans ((hc n).eq_zero (hD.comp
    (contDiff_const.mul contDiff_id).contMDiff) fun z hz hz' => h4 ⟨_, h2 (s * z) ?_, hz'⟩)))
  rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hs.1.le]
  exact (mul_le_of_le_one_right hs.1.le (mem_closedBall_zero_iff.1 hz)).trans_lt hs.2

end EmbeddedContact
