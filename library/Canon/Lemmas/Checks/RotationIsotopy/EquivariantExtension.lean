/-
Isotopy extension for links that a linear map of finite order carries to themselves.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.IsotopyVelocityField
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Equivariant isotopy extension

Let a linear map `A` of finite order carry every link of a smooth family to itself.  Diffeomorphisms
of space that commute with `A` then follow the family.

The velocity of the family is extended to space and averaged over the powers of `A`.  Since `A`
keeps every link of the family, the mean differs from the velocity by tangent vectors of the links,
so its flow carries the links to each other.

## Main results

* `Checks.RotationIsotopy.exists_tangent`: an invariant moving link and its velocity.
* `Checks.RotationIsotopy.exists_commuting`: equivariant isotopy extension.
-/

open Set Function
open scoped Manifold ContDiff Topology NNReal InnerProductSpace

namespace Checks.RotationIsotopy

open Knot

/-! ### Flows -/

/-- The smooth step is at rest outside the unit interval. -/
theorem deriv_smoothTransition_eq_zero {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition u = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  have h : ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 u] fun _ => c := by
    rcases hu with hu | hu
    · exact ⟨0, by
        filter_upwards [Iio_mem_nhds hu] with v hv using Real.smoothTransition.zero_of_nonpos
          (le_of_lt hv)⟩
    · exact ⟨1, by
        filter_upwards [Ioi_mem_nhds hu] with v hv using Real.smoothTransition.one_of_one_le
          (le_of_lt hv)⟩
  obtain ⟨c, hc⟩ := h
  rw [hc.deriv_eq, deriv_const]

/-- A continuous map of the plane, periodic in the second variable and zero unless the first
variable is in the unit interval, is bounded. -/
theorem exists_bound_of_periodic {V : Type*} [NormedAddCommGroup V] {f : ℝ × ℝ → V}
    (hf : Continuous f) (hper : ∀ u, Periodic (fun t => f (u, t)) (2 * Real.pi))
    (h0 : ∀ u ∉ Icc (0 : ℝ) 1, ∀ t, f (u, t) = 0) : ∃ C : ℝ≥0, ∀ q, ‖f q‖₊ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi))).exists_bound_of_continuousOn
      hf.continuousOn
  refine ⟨C.toNNReal, fun q => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
  · obtain ⟨s, hs, hst⟩ := (hper q.1).exists_mem_Ico₀ Real.two_pi_pos q.2
    have h : f q = f (q.1, s) := hst
    rw [h]
    exact (hC (q.1, s) ⟨hq, hs.1, hs.2.le⟩).trans (Real.le_coe_toNNReal C)
  · have h : f q = 0 := h0 q.1 hq q.2
    simp [h]

/-- The flow of a periodic field on the line which is at rest outside the unit interval of times. -/
theorem exists_periodic_flow {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hper : ∀ u, Periodic (fun t => b (u, t)) (2 * Real.pi))
    (h0 : ∀ u ∉ Icc (0 : ℝ) 1, ∀ t, b (u, t) = 0) :
    ∃ τ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => τ q.1 q.2) ∧ (∀ t, τ 0 t = t) ∧
      (∀ u t, HasDerivAt (fun v => τ v t) (b (u, τ u t)) u) ∧
      ∀ u t, τ u (t + 2 * Real.pi) = τ u t + 2 * Real.pi := by
  obtain ⟨C, hC⟩ := exists_bound_of_periodic hb.continuous hper h0
  obtain ⟨K, hK⟩ := exists_bound_of_periodic (f := fderiv ℝ b) (hb.continuous_fderiv (by simp))
    (fun u t => by
      have h := fderiv_comp_add_right (𝕜 := ℝ) (f := b) (x := (u, t)) ((0, 2 * Real.pi) : ℝ × ℝ)
      rw [show (fun x : ℝ × ℝ => b (x + (0, 2 * Real.pi))) = b from
        funext fun x => by
          show b (x.1 + 0, x.2 + 2 * Real.pi) = b x
          rw [add_zero]
          exact hper x.1 x.2] at h
      simpa using h.symm)
    (fun u hu t => by
      have h : b =ᶠ[𝓝 (u, t)] fun _ => 0 := by
        filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds
          (show (u, t) ∈ Prod.fst ⁻¹' (Icc (0 : ℝ) 1)ᶜ from hu)] with q hq using h0 q.1 hq q.2
      rw [h.fderiv_eq]
      simp)
  have hL : LipschitzWith K b :=
    lipschitzWith_of_nnnorm_fderiv_le (hb.differentiable (by simp)) hK
  let V : ℝ × ℝ → ℝ × ℝ := fun q => (1, b q)
  have hV : LipschitzWith K V := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [V, Prod.dist_eq] using hL.dist_le_mul x y
  have hVC : ∀ q, ‖V q‖ ≤ (max 1 C : ℝ≥0) := fun q => by
    simp only [V, Prod.norm_def, norm_one, NNReal.coe_max, NNReal.coe_one]
    exact max_le_max le_rfl (hC q)
  obtain ⟨Φ, hΦ, hΦ0, hΦd, -⟩ :=
    SmoothFlow.exists_contDiff_flow_of_bounded (contDiff_const.prodMk hb) hV hVC
  have hfst : ∀ q u, (Φ u q).1 = q.1 + u := fun q u => by
    have hd : ∀ s, HasDerivAt (fun s => (Φ s q).1 - s) 0 s := fun s => by
      refine ((((hΦd s q).hasFDerivAt.fst).hasDerivAt).sub (hasDerivAt_id s)).congr_deriv ?_
      simp
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) u 0
    simp only [hΦ0, sub_zero] at h
    linarith
  have hd : ∀ u t, HasDerivAt (fun v => (Φ v (0, t)).2) (b (u, (Φ u (0, t)).2)) u := fun u t => by
    have h := ((hΦd u (0, t)).hasFDerivAt.snd).hasDerivAt
    refine h.congr_deriv ?_
    have e : Φ u (0, t) = (u, (Φ u (0, t)).2) := Prod.ext (by rw [hfst, zero_add]) rfl
    conv_rhs => rw [← e]
    simp
  refine ⟨fun u t => (Φ u (0, t)).2, contDiff_snd.comp (hΦ.comp (contDiff_fst.prodMk
    (contDiff_const.prodMk contDiff_snd))), fun t => by simp [hΦ0], hd, fun u t => ?_⟩
  refine congrFun (LipschitzFlow.IsSol.eq_of_eq (v := fun u x => b (u, x)) (K := K) (fun u => ?_)
    (f := fun u => (Φ u (0, t + 2 * Real.pi)).2) (g := fun u => (Φ u (0, t)).2 + 2 * Real.pi)
    (fun u => hd u _) (fun u => ?_) (s := 0) (by simp [hΦ0])) u
  · simpa [Function.comp_def] using hL.comp (LipschitzWith.prodMk_left u)
  · exact ((hd u t).add_const _).congr_deriv (hper u _).symm

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solutions of the equation of a field with compact support which meet are equal. -/
theorem eq_of_hasDerivAt {w : ℝ × E → E} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {f g : ℝ → E}
    (hf : ∀ u, HasDerivAt f (w (u, f u)) u) (hg : ∀ u, HasDerivAt g (w (u, g u)) u)
    (h0 : f 0 = g 0) : f = g := by
  obtain ⟨κ, hκ⟩ := hw.lipschitzWith_of_hasCompactSupport hwc (by simp)
  refine LipschitzFlow.IsSol.eq_of_eq (v := fun u x => w (u, x)) (K := κ) (fun u => ?_) hf hg h0
  simpa [Function.comp_def] using hκ.comp (LipschitzWith.prodMk_left u)

/-- The velocity of a point that moves along a moving curve. -/
theorem hasDerivAt_along {g : ℝ × ℝ → E} (hg : ContDiff ℝ ∞ g) {σ : ℝ → ℝ} {σ' u : ℝ} {x : E}
    (hσ : HasDerivAt σ σ' u) (hx : HasDerivAt (fun v => g (v, σ u)) x u) :
    HasDerivAt (fun v => g (v, σ v)) (x + σ' • deriv (fun t => g (u, t)) (σ u)) u := by
  have hD := (hg.differentiable (by simp) (u, σ u)).hasFDerivAt
  have h1 := (hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u (σ u)))).unique hx
  have h2 := (hD.comp_hasDerivAt (σ u) ((hasDerivAt_const (σ u) u).prodMk
    (hasDerivAt_id (σ u)))).deriv
  refine (hD.comp_hasDerivAt u ((hasDerivAt_id u).prodMk hσ)).congr_deriv ?_
  rw [← h1]
  refine Eq.trans ?_ (congrArg (fun y => _ + σ' • y) h2.symm)
  rw [← map_smul, ← map_add]
  simp

/-- Mean of a field over the powers of a linear map of finite order. -/
theorem exists_average {X : ℝ × E → E} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (h0 : ∀ u ∉ Icc (0 : ℝ) 1, ∀ x, X (u, x) = 0) (A : E ≃L[ℝ] E) {p : ℕ} (hp : p ≠ 0)
    (hA : A ^ p = 1) :
    ∃ W : ℝ × E → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ u ∉ Icc (0 : ℝ) 1, ∀ x, W (u, x) = 0) ∧ (∀ u x, W (u, A x) = A (W (u, x))) ∧
      ∀ u x v, (∀ k : ℕ, ∃ a : ℝ, X (u, (A ^ k) x) = (A ^ k) (X (u, x) + a • v)) →
        ∃ a : ℝ, W (u, x) = X (u, x) + a • v := by
  refine ⟨fun q => (p : ℝ)⁻¹ • ∑ k ∈ Finset.range p, (A ^ k).symm (X (q.1, (A ^ k) q.2)),
    ?_, ?_, fun u hu x => ?_, fun u x => ?_, fun u x v h => ?_⟩
  · exact contDiff_const.smul (ContDiff.sum fun k _ => (A ^ k).symm.contDiff.comp
      (hX.comp (contDiff_fst.prodMk ((A ^ k).contDiff.comp contDiff_snd))))
  · refine HasCompactSupport.intro (K := ⋃ k ∈ Finset.range p,
      (fun q : ℝ × E => (q.1, (A ^ k).symm q.2)) '' tsupport X)
      ((Finset.range p).isCompact_biUnion fun k _ => hXc.image
        (continuous_fst.prodMk ((A ^ k).symm.continuous.comp continuous_snd))) fun q hq => ?_
    rw [Finset.sum_eq_zero, smul_zero]
    intro k hk
    rw [image_eq_zero_of_notMem_tsupport fun h => hq (mem_biUnion hk ⟨_, h, by simp⟩), map_zero]
  · simp [h0 u hu]
  · let T : ℕ → E := fun k => A ((A ^ k).symm (X (u, (A ^ k) x)))
    have hT : ∀ k, (A ^ k).symm (X (u, (A ^ k) (A x))) = T (k + 1) := fun k => by
      have h1 : (A ^ k) (A x) = (A ^ (k + 1)) x := by rw [pow_succ]; rfl
      have h2 : ∀ y, A ((A ^ (k + 1)).symm y) = (A ^ k).symm y := fun y => by
        rw [ContinuousLinearEquiv.eq_symm_apply,
          show (A ^ k) (A ((A ^ (k + 1)).symm y)) = (A ^ (k + 1)) ((A ^ (k + 1)).symm y) by
            conv_rhs => rw [pow_succ]
            rfl, ContinuousLinearEquiv.apply_symm_apply]
      simp only [T, h1, h2]
    have hTp : T p = T 0 := by simp only [T, hA, pow_zero]
    show (p : ℝ)⁻¹ • _ = A ((p : ℝ)⁻¹ • _)
    rw [map_smul, map_sum, Finset.sum_congr rfl fun k _ => hT k]
    congr 1
    have h := Finset.sum_range_succ T p
    rw [Finset.sum_range_succ', hTp] at h
    exact add_right_cancel h
  · choose a ha using h
    refine ⟨(p : ℝ)⁻¹ * ∑ k ∈ Finset.range p, a k, ?_⟩
    simp only [ha, ContinuousLinearEquiv.symm_apply_apply, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, ← Finset.sum_smul, smul_add, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hp), one_smul]

/-! ### The velocity of a family of links -/

/-- A smooth section of the tangent bundle of a vector space is a smooth map. -/
theorem contDiff_of_section {c : ChartedSpace E E} (hc : c = chartedSpaceSelf E)
    {J : ModelWithCorners ℝ E E} (hJ : J = 𝓘(ℝ, E)) [IsManifold J 1 E] {s : E → E}
    (hs : ContMDiff J J.tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle J E))) :
    ContDiff ℝ ∞ s := by
  subst hc hJ
  exact contMDiff_vectorSpace_iff_contDiff.1 hs

variable [FiniteDimensional ℝ E] {n : ℕ}

/-- The velocity of a smooth family of links extends to a smooth field. -/
theorem exists_velocity {F : ℝ → Link 𝓘(ℝ, E) E n} (hF : Link.IsSmoothFamily F) :
    ∃ X : ℝ × E → E, ContDiff ℝ ∞ X ∧
      ∀ u i t, X (u, F u i t) = deriv (fun v => F v i t) u := by
  obtain ⟨s, hs, -, hsF, -⟩ := IsotopyExtension.exists_velocity_section hF isOpen_univ
    fun _ _ _ => mem_univ _
  refine ⟨fun y => (show ℝ × E from s y).2, contDiff_snd.comp (@contDiff_of_section (ℝ × E) _ _ _
    chartedSpaceSelf_prod _ modelWithCornersSelf_prod.symm (IsManifold.prod ℝ E) _ hs),
    fun u i t => (hsF u i t).trans ?_⟩
  exact (congrArg (fun A : ℝ →L[ℝ] E => A 1) mfderiv_eq_fderiv).trans fderiv_apply_one_eq_deriv

/-- A smooth family of links, run along the smooth step, moves with the velocity of one field with
compact support. -/
theorem exists_supported_velocity {F : ℝ → Link 𝓘(ℝ, E) E n} (hF : Link.IsSmoothFamily F) :
    ∃ X : ℝ × E → E, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ u ∉ Icc (0 : ℝ) 1, ∀ x, X (u, x) = 0) ∧ ∀ u i t, HasDerivAt
        (fun v => F (Real.smoothTransition v) i t) (X (u, F (Real.smoothTransition u) i t)) u := by
  obtain ⟨X, hX, hXF⟩ := exists_velocity hF
  have hFs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 := fun i =>
    Link.contMDiff_prod_iff_contDiff.1 (hF i)
  have hη : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hK : IsCompact (⋃ i : Fin n, (fun q : ℝ × ℝ => F q.1 i q.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (0 + 2 * Real.pi))) :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hFs i).continuous
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : E)
  let χ : ContDiffBump (0 : E) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  have hχ : ∀ u i t, χ (F (Real.smoothTransition u) i t) = 1 := fun u i t => by
    refine χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall ?_ (hr ?_))
    · exact (le_abs_self r).trans (by show |r| ≤ |r| + 1; linarith)
    · obtain ⟨s, hs, hst⟩ := ((F (Real.smoothTransition u)).periodic i).exists_mem_Ico₀
        Real.two_pi_pos t
      rw [hst]
      exact mem_iUnion.2 ⟨i, (Real.smoothTransition u, s), ⟨⟨Real.smoothTransition.nonneg u,
        Real.smoothTransition.le_one u⟩, hs.1, by linarith [hs.2]⟩, rfl⟩
  refine ⟨fun q => deriv Real.smoothTransition q.1 • χ q.2 • X (Real.smoothTransition q.1, q.2),
    ?_, ?_, fun u hu x => ?_, fun u i t => ?_⟩
  · exact ((contDiff_infty_iff_deriv.1 hη).2.comp contDiff_fst).smul
      ((χ.contDiff.comp contDiff_snd).smul
        (hX.comp ((hη.comp contDiff_fst).prodMk contDiff_snd)))
  · refine HasCompactSupport.intro (isCompact_Icc.prod (isCompact_closedBall (0 : E) (|r| + 2)))
      (K := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E) (|r| + 2)) fun q hq => ?_
    rw [mem_prod, not_and_or] at hq
    rcases hq with h | h
    · simp [deriv_smoothTransition_eq_zero h]
    · have : χ q.2 = 0 := χ.zero_of_le_dist (by
        rw [Metric.mem_closedBall, not_le] at h
        exact h.le)
      simp [this]
  · simp [deriv_smoothTransition_eq_zero hu]
  · have h1 : HasDerivAt (fun v => F v i t) (deriv (fun v => F v i t) (Real.smoothTransition u))
        (Real.smoothTransition u) :=
      (((hFs i).comp (contDiff_id.prodMk contDiff_const)).differentiable (n := ∞) (by simp)
        _).hasDerivAt
    have h2 := h1.scomp u (hη.differentiable (by simp) u).hasDerivAt
    refine h2.congr_deriv ?_
    simp only [hχ, one_smul, hXF]

/-- A linear map that carries every link of a moving family to itself moves the velocity of the
family by a multiple of the tangent vector. -/
theorem exists_tangent {G : ℝ → Link 𝓘(ℝ, E) E n}
    (hG : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 i q.2) {X : ℝ × E → E} (hX : ContDiff ℝ ∞ X)
    (hXc : HasCompactSupport X)
    (hXG : ∀ u i t, HasDerivAt (fun v => G v i t) (X (u, G u i t)) u) (A : E →L[ℝ] E)
    (hA : ∀ u i t, ∃ (j : Fin n) (s r : ℝ), 0 < r ∧ A (G u i t) = G u j s ∧
      A (deriv (G u i) t) = r • deriv (G u j) s) (u : ℝ) (i : Fin n) (t : ℝ) :
    ∃ a : ℝ, X (u, A (G u i t)) = A (X (u, G u i t) + a • deriv (G u i) t) := by
  obtain ⟨θ, θi, hθ, hθi, hli, -, h0, hd, -⟩ :=
    HandleCalculus.Gamma4.exists_isotopy_keeping_sign hX hXc
  have hfol : ∀ u i t, θ u (G 0 i t) = G u i t := fun u i t =>
    congrFun (eq_of_hasDerivAt hX hXc (f := fun u => θ u (G 0 i t)) (g := fun u => G u i t)
      (fun u => hd u _) (fun u => hXG u i t) (h0 _)) u
  obtain ⟨j, s, r, hr, hj, hj'⟩ := hA u i t
  obtain ⟨U, hU, hsU, ϑ, hϑ, hϑU⟩ := exists_local_parameter (γ := fun i => G 0 i)
    (fun i => (G 0).contDiff i) (fun i => (G 0).periodic i) (fun i => (G 0).deriv_ne_zero i)
    (fun _ _ _ _ h => (G 0).injective h) j s
  -- the moving image of a point, brought back to the first link
  let d : ℝ → E := fun v => θi v (A (G v i t))
  have hds : ContDiff ℝ ∞ d := hθi.comp (contDiff_id.prodMk (A.contDiff.comp
    ((hG i).comp (contDiff_id.prodMk contDiff_const))))
  have hdu : d u = G 0 j s := by
    show θi u (A (G u i t)) = G 0 j s
    rw [hj, ← hfol, hli]
  have hdU : ∀ᶠ v in 𝓝 u, d v ∈ U :=
    hds.continuous.continuousAt.eventually_mem (hU.mem_nhds (hdu ▸ hsU))
  have hkey : ∀ v, d v ∈ U → A (G v i t) = G v j (ϑ (d v)) := fun v hv => by
    obtain ⟨j', s', -, -, h1, -⟩ := hA v i t
    have hdv : G 0 j' s' = d v := by
      show G 0 j' s' = θi v (A (G v i t))
      rw [h1, ← hfol v, hli]
    obtain ⟨rfl, k, hk⟩ := hϑU _ hv j' s' hdv
    rw [h1, sub_eq_iff_eq_add'.1 hk]
    exact (((G v).periodic j').int_mul k s').symm
  have hσ : DifferentiableAt ℝ (fun v => ϑ (d v)) u :=
    ((hϑ.contDiffAt (hU.mem_nhds (hdu ▸ hsU))).comp u hds.contDiffAt).differentiableAt (by simp)
  set σ' := deriv (fun v => ϑ (d v)) u
  obtain ⟨-, k, hk⟩ := hϑU (d u) (hdu ▸ hsU) j s hdu.symm
  have hσu : ϑ (d u) = s + k * (2 * Real.pi) := sub_eq_iff_eq_add'.1 hk
  have hGu : ∀ v, G u j (v + k * (2 * Real.pi)) = G u j v := fun v =>
    ((G u).periodic j).int_mul k v
  have hder : deriv (G u j) (ϑ (d u)) = deriv (G u j) s := by
    rw [hσu, ← deriv_comp_add_const]
    congr 1
    exact funext hGu
  -- differentiate the identity of `hkey` at `u`
  have h1 : HasDerivAt (fun v => A (G v i t)) (A (X (u, G u i t))) u :=
    A.hasFDerivAt.comp_hasDerivAt u (hXG u i t)
  set D := fderiv ℝ (fun q : ℝ × ℝ => G q.1 j q.2) (u, ϑ (d u))
  have hH : ∀ {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {v : ℝ}, HasDerivAt f f' v → f v = (u, ϑ (d u)) →
      HasDerivAt (fun v => G (f v).1 j (f v).2) (D f') v := fun {f f' v} hf hv => by
    have h := ((hG j).differentiable (by simp) (f v)).hasFDerivAt.comp_hasDerivAt v hf
    rwa [hv] at h
  have hD1 : D (1, 0) = X (u, G u j (ϑ (d u))) :=
    (hH ((hasDerivAt_id u).prodMk (hasDerivAt_const u (ϑ (d u)))) rfl).unique
      (hXG u j (ϑ (d u)))
  have hD2 : D (0, 1) = deriv (G u j) (ϑ (d u)) :=
    (hH ((hasDerivAt_const (ϑ (d u)) u).prodMk (hasDerivAt_id (ϑ (d u)))) rfl).deriv.symm
  have h2 : HasDerivAt (fun v => G v j (ϑ (d v))) (D (1, σ')) u :=
    hH ((hasDerivAt_id u).prodMk hσ.hasDerivAt) rfl
  have h3 : A (X (u, G u i t)) = D (1, σ') := h1.unique
    (h2.congr_of_eventuallyEq (hdU.mono hkey))
  have h4 : D (1, σ') = D (1, 0) + σ' • D (0, 1) := by
    rw [← map_smul, ← map_add]
    simp
  refine ⟨-(σ' * r⁻¹), ?_⟩
  rw [map_add, map_smul, hj', h3, h4, hD1, hD2, hder, ← hkey u (hdu ▸ hsU), smul_smul, neg_mul,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, neg_smul, add_neg_cancel_right]

end Field

/-- A change of parameter of a closed curve without stops runs forwards. -/
theorem deriv_pos_of_ne_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hper : φ (0 + 2 * Real.pi) = φ 0 + 2 * Real.pi) (h : ∀ t, deriv φ t ≠ 0) (t : ℝ) :
    0 < deriv φ t := by
  by_contra hle
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope φ Real.two_pi_pos hφ.continuous.continuousOn
    (hφ.differentiable (by simp)).differentiableOn
  rw [zero_add] at hper
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (hφ.continuous_deriv (by simp))
    (c := (0 : ℝ)) ⟨t, not_lt.1 hle⟩ ⟨c, by rw [hc, hper]; simp [Real.pi_pos.ne']⟩
  exact h s hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **Equivariant isotopy extension.**  A smooth family of links which a linear map `A` of finite
order carries to themselves, with their orientations, is followed by diffeomorphisms that commute
with `A`. -/
theorem exists_commuting {F : ℝ → Link 𝓘(ℝ, E) E n} (hF : Link.IsSmoothFamily F) (A : E ≃L[ℝ] E)
    {p : ℕ} (hp : p ≠ 0) (hAp : A ^ p = 1)
    (hA : ∀ u i t, ∃ (j : Fin n) (s r : ℝ), 0 < r ∧ A (F u i t) = F u j s ∧
      A (deriv (F u i) t) = r • deriv (F u j) s) :
    ∃ θ θi : ℝ → E → E, ContDiff ℝ ∞ (fun q : ℝ × E => θ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × E => θi q.1 q.2) ∧ (∀ u x, θi u (θ u x) = x) ∧
      (∀ u x, θ u (θi u x) = x) ∧ (∀ x, θ 0 x = x) ∧ (∀ u x, θ u (A x) = A (θ u x)) ∧
      ∃ φ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i t, 0 < deriv (φ i) t) ∧
        (∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
        ∀ i t, θ 1 (F 0 i t) = F 1 i (φ i t) := by
  obtain ⟨X, hX, hXc, hX0, hXG⟩ := exists_supported_velocity hF
  obtain ⟨W, hW, hWc, hW0, hWA, hWt⟩ := exists_average hX hXc hX0 A hp hAp
  let G : ℝ → Link 𝓘(ℝ, E) E n := fun u => F (Real.smoothTransition u)
  have hG : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 i q.2 := fun i =>
    Link.contMDiff_prod_iff_contDiff.1
      (Link.IsSmoothFamily.comp hF Real.smoothTransition.contDiff i)
  have hpow : ∀ (k : ℕ) u i t, ∃ (j : Fin n) (s r : ℝ), 0 < r ∧ (A ^ k) (G u i t) = G u j s ∧
      (A ^ k) (deriv (G u i) t) = r • deriv (G u j) s := fun k => by
    induction k with
    | zero => exact fun u i t => ⟨i, t, 1, one_pos, rfl, (one_smul ℝ _).symm⟩
    | succ k ih =>
      intro u i t
      obtain ⟨j, s, r, hr, h1, h2⟩ := ih u i t
      obtain ⟨j', s', r', hr', h1', h2'⟩ := hA (Real.smoothTransition u) j s
      have h : ∀ x, (A ^ (k + 1)) x = A ((A ^ k) x) := fun x => by rw [pow_succ']; rfl
      exact ⟨j', s', r * r', mul_pos hr hr', by rw [h, h1]; exact h1', by
        rw [h, h2, map_smul, mul_smul]; exact congrArg (r • ·) h2'⟩
  have htan : ∀ u i t, ∃ a : ℝ, W (u, G u i t) = X (u, G u i t) + a • deriv (G u i) t :=
    fun u i t => hWt u _ _ fun k =>
      exists_tangent hG hX hXc hXG ((A ^ k : E ≃L[ℝ] E) : E →L[ℝ] E) (hpow k) u i t
  -- the speed along the links
  let T : Fin n → ℝ × ℝ → E := fun i q => fderiv ℝ (fun q : ℝ × ℝ => G q.1 i q.2) q (0, 1)
  have hT : ∀ i, ContDiff ℝ ∞ (T i) := fun i =>
    ((hG i).fderiv_right (by simp)).clm_apply contDiff_const
  have hTd : ∀ i u t, T i (u, t) = deriv (G u i) t := fun i u t =>
    (((hG i).differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv.symm
  have hTn : ∀ i q, ‖T i q‖ ^ 2 ≠ 0 := fun i q => by
    have h : T i q ≠ 0 := (hTd i q.1 q.2).symm ▸ (G q.1).deriv_ne_zero i q.2
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have hTp : ∀ i u t, T i (u, t + 2 * Real.pi) = T i (u, t) := fun i u t => by
    rw [hTd, hTd, ← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext ((G u).periodic i))
  let b : Fin n → ℝ × ℝ → ℝ := fun i q =>
    ⟪T i q, W (q.1, G q.1 i q.2) - X (q.1, G q.1 i q.2)⟫_ℝ / ‖T i q‖ ^ 2
  have hb : ∀ i, ContDiff ℝ ∞ (b i) := fun i =>
    ((hT i).inner ℝ ((hW.comp (contDiff_fst.prodMk (hG i))).sub
      (hX.comp (contDiff_fst.prodMk (hG i))))).div ((hT i).norm_sq ℝ) (hTn i)
  have hbW : ∀ u i t, W (u, G u i t) = X (u, G u i t) + b i (u, t) • deriv (G u i) t :=
    fun u i t => by
      obtain ⟨a, ha⟩ := htan u i t
      have h : b i (u, t) = a := by
        show ⟪T i (u, t), W (u, G u i t) - X (u, G u i t)⟫_ℝ / ‖T i (u, t)‖ ^ 2 = a
        rw [ha, add_sub_cancel_left, ← hTd, inner_smul_right, real_inner_self_eq_norm_sq,
          mul_div_cancel_right₀ _ (hTn i _)]
      rw [h, ha]
  choose τ hτ hτ0 hτd hτp using fun i => exists_periodic_flow (hb i)
    (fun u t => by
      show ⟪T i (u, t + 2 * Real.pi), W (u, G u i (t + 2 * Real.pi)) -
        X (u, G u i (t + 2 * Real.pi))⟫_ℝ / ‖T i (u, t + 2 * Real.pi)‖ ^ 2 = b i (u, t)
      rw [hTp, (G u).periodic i])
    (fun u hu t => by simp [b, hW0 u hu, hX0 u hu])
  obtain ⟨θ, θi, hθ, hθi, hli, hri, h0, hd, -⟩ :=
    HandleCalculus.Gamma4.exists_isotopy_keeping_sign hW hWc
  have hfol : ∀ u i t, θ u (G 0 i t) = G u i (τ i u t) := fun u i t =>
    congrFun (eq_of_hasDerivAt hW hWc (f := fun u => θ u (G 0 i t)) (g := fun u => G u i (τ i u t))
      (fun u => hd u _) (fun u => by
        rw [hbW]
        exact hasDerivAt_along (hG i) (hτd i u t) (hXG u i _))
      (by simp only [h0, hτ0])) u
  have hend : ∀ i t, θ 1 (F 0 i t) = F 1 i (τ i 1 t) := fun i t => by
    simpa [G] using hfol 1 i t
  have hφ : ∀ i, ContDiff ℝ ∞ (τ i 1) := fun i =>
    (hτ i).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨θ, θi, hθ, hθi, hli, hri, h0, fun u x => ?_, fun i => τ i 1, hφ, fun i => ?_,
    fun i => hτp i 1, hend⟩
  · exact congrFun (eq_of_hasDerivAt hW hWc (f := fun u => θ u (A x)) (g := fun u => A (θ u x))
      (fun u => hd u _) (fun u => by
        rw [hWA]
        exact A.hasFDerivAt.comp_hasDerivAt u (hd u x)) (by simp only [h0])) u
  · refine deriv_pos_of_ne_zero (hφ i) (hτp i 1 0) fun t ht => (F 0).deriv_ne_zero i t ?_
    have h1 : HasDerivAt (fun t => F 1 i (τ i 1 t)) ((0 : ℝ) • deriv (F 1 i) (τ i 1 t)) t :=
      (((F 1).contDiff i).differentiable (by simp) _).hasDerivAt.scomp t
        (ht ▸ ((hφ i).differentiable (by simp) t).hasDerivAt)
    have h2 : ContDiff ℝ ∞ (θi 1) := hθi.comp (contDiff_const.prodMk contDiff_id)
    have h3 := (h2.differentiable (by simp) (F 1 i (τ i 1 t))).hasFDerivAt.comp_hasDerivAt t h1
    rw [zero_smul, map_zero] at h3
    rw [show F 0 i = θi 1 ∘ fun t => F 1 i (τ i 1 t) from funext fun t => by
      rw [comp_apply, ← hend, hli]]
    exact h3.deriv

end Checks.RotationIsotopy
