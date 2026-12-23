/-
Bounds for linear equations on a punctured surface that change slowly on the ends.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.LinearEstimate
import Canon.Lemmas.EmbeddedContact.Nearby.TermBound

/-!
# Linear equations that change slowly on the ends

On a punctured surface let a linear equation have bounded solutions.  We change it far out, so that
on each piece of the ends it is near an equation `∂k/∂S + i ∂k/∂t + A k = 0`, where the loop `A`
satisfies the estimate of the cylinder and changes slowly from piece to piece.  Then the solutions
of the new equation are bounded, with a constant that does not depend on the change: we use a
partition of unity with small slopes.

## Main result

* `EmbeddedContact.exists_forall_hasTermBound_of_slow`: the bound.
-/

universe u

open Complex FarFloer.Taubes MeasureTheory Set Manifold
open FurtherProofs.InstantonKnot FurtherProofs.PropertyP
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {hY : IsSurfaceField v σ l Y}

/-- A function is the sum of its products with the functions of a partition of unity. -/
private theorem sum_jetSmul {ι : Type*} {s : Finset ι} {φ : ι → surface v → ℝ}
    (hφ : ∀ i, IsBoundedCutoff (surfaceMetric hY).frame (φ i)) (h : ∀ z, ∑ i ∈ s, φ i z = 1)
    (K : SobolevField hY) :
    ∑ i ∈ s, (MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul (hφ i) K = K := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  refine MetricBundle.jets_induction (P := fun K => ∑ i ∈ s, F.jetSmul (hφ i) K = K)
    (isClosed_eq (by fun_prop) continuous_id) (fun J u _ hJ => Subtype.ext ?_) K
  have h1 : F.IsJet (∑ i ∈ s, F.jetSmul (hφ i) J).1 fun z => (∑ i ∈ s, φ i z) • u z := by
    clear h
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_smul]
      exact MetricBundle.IsJet.zero
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, add_smul]
      exact (hJ.smulJet (hφ a)).add ih
  simp only [h, one_smul] at h1
  exact h1.eq hJ

variable {B D : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {b δ η : ℝ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {χ : surface v → ℝ} {K : SobolevField hY} {g : SquareField hY}

/-- The product of a solution with a cut-off. -/
private theorem exists_jetSmul (hD : ContinuousOn D v.interior) (hb : ∀ z ∈ v.interior, ‖D z‖ ≤ b)
    (hb0 : 0 ≤ b) (hδ : 0 ≤ δ) (hχ : IsBoundedCutoff (surfaceMetric hY).frame χ)
    (hχδ : ∀ z, |χ z| ≤ 1 ∧ ∀ i, |frameDeriv (surfaceFrame Y) i χ z| ≤ δ)
    (hK : ∀ᵐ z ∂(surfaceMetric hY).volume,
      (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 = D z (weakJet hY K z) + g z) :
    ∃ G : SquareField hY, (∀ᵐ z : surface v ∂(surfaceMetric hY).volume,
      let q := weakJet hY ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hχ K) z
      q.2.1 + I * q.2.2 = D z q + G z) ∧ ‖G‖ ≤ ‖g‖ + (2 + b) * δ * ‖K‖ := by
  have h1 := exists_norm_jetSmul_le hY hD hb hχ hb0 hδ le_rfl hχδ K g 0 ?_
  · simpa using h1
  · filter_upwards [hK, Lp.coeFn_zero ℂ 2 (surfaceMetric hY).volume] with z h1 h2
    refine .inr ?_
    rw [h1, h2]
    simp

/-- The bound on an end. -/
private theorem mul_norm_jetSmul_le (hD : ContinuousOn D v.interior)
    (hb : ∀ z ∈ v.interior, ‖D z‖ ≤ b) (hb0 : 0 ≤ b) (hδ : 0 ≤ δ)
    (hχ : IsBoundedCutoff (surfaceMetric hY).frame χ)
    (hχδ : ∀ z, |χ z| ≤ 1 ∧ ∀ i, |frameDeriv (surfaceFrame Y) i χ z| ≤ δ)
    (hK : ∀ᵐ z ∂(surfaceMetric hY).volume,
      (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 = D z (weakJet hY K z) + g z)
    (hT : MemLp (fun z : surface v => T z) ⊤ (surfaceMetric hY).volume) (hη : 0 ≤ η)
    (hTD : ∀ z : surface v, (χ z = 0 ∧ ∀ i, frameDeriv (surfaceFrame Y) i χ z = 0) ∨
      ∀ q, ‖D z q + T z q.1‖ ≤ 3 * η * ‖q‖)
    (h4 : 4 * η * ‖(MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hχ K‖ ≤
      ‖surfaceMap hY hT ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hχ K)‖) :
    η * ‖(MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hχ K‖ ≤
      ‖g‖ + (2 + b) * δ * ‖K‖ := by
  obtain ⟨G, hG, hG'⟩ := exists_jetSmul hD hb hb0 hδ hχ hχδ hK
  have h5 := ae_weakJet_jetSmul hY hχ K
  set k := (MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hχ K
  have h6 : ‖surfaceMap hY hT k - G‖ ≤ 3 * η * ‖k‖ := by
    refine norm_le_mul_of_weakJet (by positivity) ?_
    filter_upwards [hG, h5, surfaceMap_weakJet_ae hT k, Lp.coeFn_sub (surfaceMap hY hT k) G]
      with z k1 k2 k3 k4
    rw [k4, Pi.sub_apply, k3]
    dsimp only at k1
    rw [k1, add_right_comm, add_sub_cancel_right]
    obtain h | h := hTD z
    · have k5 : weakJet hY k z = 0 := by
        rw [k2, h.1, h.2, h.2]
        simp
      rw [k5]
      simp
    · exact h _
  have h7 := norm_le_norm_add_norm_sub' (surfaceMap hY hT k) G
  linarith

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Functions of an exhaustion as cut-offs. -/
private theorem exists_isBoundedCutoff {τ : surface v → ℝ} (hτ : IsExhaustion (surfaceFrame Y) τ)
    {c : ℝ} (hc : ∀ z i, |frameDeriv (surfaceFrame Y) i τ z| ≤ c) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) (h1 : ∀ x, |deriv ψ x| ≤ δ) :
    IsBoundedCutoff (surfaceFrame Y) (fun z => ψ (τ z)) ∧
      (∀ z, |ψ (τ z)| ≤ 1 ∧ ∀ i, |frameDeriv (surfaceFrame Y) i (fun z => ψ (τ z)) z| ≤ δ * c) ∧
      ∀ z, ψ (τ z) = 0 → ∀ i, frameDeriv (surfaceFrame Y) i (fun z => ψ (τ z)) z = 0 := by
  have h2 (x : ℝ) : |ψ x| ≤ 1 := by
    rw [abs_of_nonneg (h0 x).1]
    exact (h0 x).2
  refine ⟨hτ.isBoundedCutoff_comp hψ (C := max 1 δ) fun t =>
    ⟨(h2 t).trans (le_max_left _ _), (h1 t).trans (le_max_right _ _)⟩,
    fun z => ⟨h2 _, fun i => ?_⟩, fun z hz i => ?_⟩ <;>
    rw [hτ.frameDeriv_comp (hψ.differentiable (by simp))]
  · rw [abs_mul]
    exact mul_le_mul (h1 _) (hc z i) (abs_nonneg _) ((abs_nonneg _).trans (h1 0))
  · have h3 : IsLocalMin ψ (τ z) := .of_forall fun x => hz ▸ (h0 x).1
    rw [h3.deriv_eq_zero, zero_mul]

/-- A partition of unity for the pieces of the ends. -/
private theorem exists_cutoff (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∀ r R : ℝ, ∀ φ : ℝ → ℝ,
    ContDiff ℝ ∞ φ → (∀ x, φ x ∈ Icc (0 : ℝ) m) → (∀ x, |deriv φ x| ≤ ε) →
      ∃ ψ : ℕ → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i x, ψ i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ i x, |deriv (ψ i) x| ≤ c * ε) ∧ (∀ x, ∑ i ∈ Finset.range (m + 2), ψ i x = 1) ∧
        (∀ x ≤ r, ψ (m + 1) x = 1) ∧ (∀ x ≥ r + 1 / ε, ψ (m + 1) x = 0) ∧
        ∀ i ≤ m, ∀ x, ψ i x ≠ 0 → r < x ∧ |φ (x - R) - i| ≤ 1 := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  refine ⟨3 * D + 1, by positivity, fun ε hε r R φ hφ h0 h1 => ?_⟩
  let a (x : ℝ) : ℝ := stepCutoff 0 (ε * (x - r))
  let f (i : ℕ) (x : ℝ) : ℝ := stepCutoff (i - 1) (φ (x - R))
  have ha : ContDiff ℝ ∞ a := (contDiff_stepCutoff 0).comp (by fun_prop)
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) :=
    (contDiff_stepCutoff _).comp (hφ.comp (contDiff_id.sub contDiff_const))
  have hs (k : ℝ) {g : ℝ → ℝ} {x y : ℝ} (hg : HasDerivAt g y x) (hy : |y| ≤ ε) :
      |deriv (fun x => stepCutoff k (g x)) x| ≤ D * ε := by
    have h2 := ((contDiff_stepCutoff k).differentiable (by simp) (g x)).hasDerivAt.comp x hg
    rw [show deriv (fun x => stepCutoff k (g x)) x = _ from h2.deriv, abs_mul]
    exact mul_le_mul (hD k _) hy (abs_nonneg _) hD0
  have ha1 (x : ℝ) : |deriv a x| ≤ D * ε :=
    hs 0 (((hasDerivAt_id x).sub_const r).const_mul ε) (by rw [mul_one, abs_of_pos hε])
  have hf1 (i : ℕ) (x : ℝ) : |deriv (f i) x| ≤ D * ε :=
    hs _ (((hφ.differentiable (by simp) (x - R)).hasDerivAt).comp_sub_const x R) (h1 _)
  have hf2 (i : ℕ) (x : ℝ) : f (i + 1) x - f i x ∈ Icc (0 : ℝ) 1 := by
    have h2 : ((i + 1 : ℕ) : ℝ) - 1 = i := by simp
    have h3 : 0 ≤ f i x := stepCutoff_nonneg _ _
    have h4 : f (i + 1) x ≤ 1 := stepCutoff_le_one _ _
    refine ⟨?_, by linarith⟩
    obtain h5 | h5 := le_total (φ (x - R)) i
    · have h6 : f (i + 1) x = 1 := stepCutoff_eq_one (by rwa [h2])
      linarith [show f i x ≤ 1 from stepCutoff_le_one _ _]
    · have h6 : f i x = 0 := stepCutoff_eq_zero (by rwa [sub_add_cancel])
      linarith [show 0 ≤ f (i + 1) x from stepCutoff_nonneg _ _]
  have ha2 (x : ℝ) : a x ∈ Icc (0 : ℝ) 1 := ⟨stepCutoff_nonneg _ _, stepCutoff_le_one _ _⟩
  have ha3 {x : ℝ} (hx : x ≤ r) : a x = 1 :=
    stepCutoff_eq_one (mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 hx))
  let ψ (i : ℕ) (x : ℝ) : ℝ := if i = m + 1 then a x else (1 - a x) * (f (i + 1) x - f i x)
  have hψ1 : ψ (m + 1) = a := by simp [ψ]
  have hψ2 {i : ℕ} (hi : i ≠ m + 1) : ψ i = fun x => (1 - a x) * (f (i + 1) x - f i x) := by
    simp [ψ, hi]
  refine ⟨ψ, fun i => ?_, fun i x => ?_, fun i x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
    fun i hi x hx => ?_⟩
  · obtain rfl | hi := eq_or_ne i (m + 1)
    · rwa [hψ1]
    · rw [hψ2 hi]
      exact (contDiff_const.sub ha).mul ((hf _).sub (hf _))
  · obtain rfl | hi := eq_or_ne i (m + 1)
    · rw [hψ1]
      exact ha2 x
    · rw [hψ2 hi]
      have h2 := ha2 x
      have h3 := hf2 i x
      exact ⟨mul_nonneg (by linarith [h2.2]) h3.1,
        mul_le_one₀ (by linarith [h2.1]) h3.1 h3.2⟩
  · have h2 := ha1 x
    obtain rfl | hi := eq_or_ne i (m + 1)
    · rw [hψ1]
      have h3 := mul_nonneg hD0 hε.le
      linarith
    · have h3 (i : ℕ) := ((hf i).differentiable (by simp) x).hasDerivAt
      have h4 := (((ha.differentiable (by simp) x).hasDerivAt.const_sub 1)).mul
        ((h3 (i + 1)).sub (h3 i))
      rw [hψ2 hi, show deriv (fun x => (1 - a x) * (f (i + 1) x - f i x)) x = _ from h4.deriv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, Pi.sub_apply, abs_of_nonneg (hf2 i x).1,
        abs_of_nonneg (show 0 ≤ 1 - a x by linarith [(ha2 x).2])]
      have h5 := mul_le_mul h2 (hf2 i x).2 (hf2 i x).1 ((abs_nonneg _).trans h2)
      have h6 := mul_le_mul (show 1 - a x ≤ 1 by linarith [(ha2 x).1])
        ((abs_sub _ _).trans (add_le_add (hf1 (i + 1) x) (hf1 i x))) (abs_nonneg _) zero_le_one
      linarith
  · rw [Finset.sum_range_succ, hψ1, Finset.sum_congr rfl fun i hi => congrFun (hψ2
      (Finset.mem_range.1 hi).ne) x, ← Finset.mul_sum, Finset.sum_range_sub (fun i => f i x)]
    have h2 : f (m + 1) x = 1 := stepCutoff_eq_one (by simpa using (h0 (x - R)).2)
    have h3 : f 0 x = 0 := stepCutoff_eq_zero (by simpa using (h0 (x - R)).1)
    rw [h2, h3]
    ring
  · rw [hψ1, ha3 hx]
  · rw [hψ1]
    refine stepCutoff_eq_zero ?_
    rw [zero_add]
    have h2 := mul_le_mul_of_nonneg_left (show 1 / ε ≤ x - r by linarith) hε.le
    rwa [mul_one_div_cancel hε.ne'] at h2
  · rw [hψ2 (by omega)] at hx
    obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 hx
    refine ⟨not_le.1 fun h => h2 (sub_eq_zero.2 (ha3 h).symm), abs_le.2 ⟨?_, ?_⟩⟩ <;>
      refine not_lt.1 fun h => h3 (sub_eq_zero.2 ?_)
    · refine (stepCutoff_eq_one ?_).trans (stepCutoff_eq_one ?_).symm
      · push_cast
        linarith
      · linarith
    · refine (stepCutoff_eq_zero ?_).trans (stepCutoff_eq_zero ?_).symm
      · push_cast
        linarith
      · linarith

/-- **Linear equations that change slowly on the ends** have bounded solutions, if far out they are
near equations with loops that satisfy the estimate of the cylinder. -/
theorem exists_forall_hasTermBound_of_slow [CompactSpace v.Domain] [T2Space v.Domain]
    {H : v.Domain → ℝ} (hH : IsHeight v σ (fun p => (σ p : ℤ)) H) {θ : v.Domain → ℂ}
    (hθs : tsupport θ ⊆ v.interior) (hη : 0 < η) (m : ℕ) (hb : 0 ≤ b) {C : ℝ} (hC : 0 < C) :
    ∃ c > 0, ∃ C' > 0, ∀ (T : ℕ → v.Domain → ℂ →L[ℝ] ℂ) (A : ℕ → v.Domain → ℝ → ℂ →L[ℝ] ℂ),
      (∀ i ≤ m, IsSurfacePotential v σ l (T i) (A i) ∧ ∀ p ∈ v.punctures,
        HasCylinderBound (A i p) (4 * η) ∧ ∀ᶠ z in 𝓝[≠] p,
          endTurn v p (σ p) (l p) z • T i z = A i p (endCoordinate v p (σ p) z).im) →
      ∀ R₁ : ℝ, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x, φ x ∈ Icc (0 : ℝ) m) →
        (∀ x, |deriv φ x| ≤ c) → ∀ B D : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ, HasTermBound hY θ B C →
          ContinuousOn D v.interior → (∀ z ∈ v.interior, ‖D z‖ ≤ b) →
          (∀ z ∈ v.interior, H z ≤ R → D z = B z) →
          (∀ i ≤ m, ∃ j ≤ m, ∀ z ∈ v.interior, R₁ < H z → |φ (H z - R) - i| ≤ 1 →
            ∀ q, ‖D z q + T j z q.1‖ ≤ 3 * η * ‖q‖) → HasTermBound hY θ D C' := by
  have hτ := hH.isExhaustion hY
  obtain ⟨d, hd⟩ := hτ.exists_bound
  obtain ⟨k, hk, h1⟩ := exists_cutoff m
  let a := C + (m + 1) / η
  have ha : 0 < a := by positivity
  obtain ⟨c, hc, hc'⟩ : ∃ c > 0, a * ((2 + b) * (k * c * (|d| + 1))) ≤ 1 / 2 :=
    ⟨1 / (2 * a * (2 + b) * k * (|d| + 1)), by positivity, by field_simp; rfl⟩
  refine ⟨c, hc, 2 * a, by positivity, fun T A hTA R₁ => ?_⟩
  have h2 (i : ℕ) : ∃ R, i ≤ m → ∃ hT : IsSurfacePotential v σ l (T i) (A i),
      ∀ {φ : surface v → ℝ} (hφ : IsBoundedCutoff (surfaceMetric hY).frame φ),
      (∀ z : surface v, H z ≤ R → φ z = 0) → ∀ J,
        4 * η * ‖(MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hφ J‖ ≤
          ‖surfaceMap hY (hT.memLp hY)
            ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hφ J)‖ := by
    by_cases hi : i ≤ m
    · obtain ⟨hT, h⟩ := hTA i hi
      obtain ⟨R, hR⟩ := exists_mul_norm_jetSmul_le hY (c := 4 * η) (by positivity)
        (fun p hp => (h p hp).1) hT (fun p hp => (h p hp).2) hH
      exact ⟨R, fun _ => ⟨hT, hR⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose R₂ hR₂ using h2
  obtain ⟨R₃, hR₃⟩ := hH.exists_forall_lt (P := fun z => θ z = 0) fun p hp =>
    nhdsWithin_le_nhds (notMem_tsupport_iff_eventuallyEq.1 fun h => hθs h hp)
  obtain ⟨R₄, hR₄⟩ := ((Finset.range (m + 1)).image R₂).exists_le
  obtain ⟨r, hr1, hr3, hr4⟩ : ∃ r, R₁ ≤ r ∧ R₃ ≤ r ∧ R₄ ≤ r :=
    ⟨max R₁ (max R₃ R₄), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨r + 1 / c, fun R hR φ hφ hφm hφc B D hB hD hDb hDB hDT K g hK => ?_⟩
  obtain ⟨ψ, hψ, hψ1, hψ2, hψ3, hψ4, hψ5, hψ6⟩ := h1 c hc r R φ hφ hφm hφc
  have hχ (i : ℕ) := exists_isBoundedCutoff hτ (c := |d| + 1)
    (fun z i => (hd z i).trans ((le_abs_self d).trans (le_add_of_nonneg_right zero_le_one)))
    (hψ i) (hψ1 i) (hψ2 i)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = k * c * (|d| + 1) := ⟨_, rfl⟩
  rw [← hδ] at hc'
  simp only [← hδ] at hχ
  have hδ0 : 0 ≤ δ := hδ ▸ by positivity
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have h3 : ∑ i ∈ Finset.range (m + 2), F.jetSmul (hχ i).1 K = K :=
    sum_jetSmul (fun i => (hχ i).1) (fun z => hψ3 (H z)) K
  rw [Finset.sum_range_succ] at h3
  -- the ends
  have h4 (i : ℕ) (hi : i ≤ m) : ‖F.jetSmul (hχ i).1 K‖ ≤ (‖g‖ + (2 + b) * δ * ‖K‖) / η := by
    obtain ⟨j, hj, hjD⟩ := hDT i hi
    obtain ⟨hT, h5⟩ := hR₂ j hj
    have h6 : R₂ j ≤ r :=
      (hR₄ _ (Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 hj))).trans hr4
    rw [le_div_iff₀' hη]
    refine mul_norm_jetSmul_le hD hDb hb hδ0 (hχ i).1 (hχ i).2.1 hK (hT.memLp hY) hη.le
      (fun z => ?_) (h5 (hχ i).1 (fun z hz => ?_) K)
    · by_cases h7 : ψ i (H z) = 0
      · exact .inl ⟨h7, (hχ i).2.2 z h7⟩
      · obtain ⟨h8, h9⟩ := hψ6 i hi _ h7
        exact .inr (hjD z z.2 (hr1.trans_lt h8) h9)
    · by_contra h7
      exact absurd (hψ6 i hi _ h7).1 (not_lt.2 (hz.trans h6))
  -- the middle
  have h5 : ‖F.jetSmul (hχ (m + 1)).1 K‖ ≤ C * (‖g‖ + (2 + b) * δ * ‖K‖ +
      |∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume|) := by
    obtain ⟨G, hG, hG'⟩ := exists_jetSmul hD hDb hb hδ0 (hχ (m + 1)).1 (hχ (m + 1)).2.1 hK
    have h6 := ae_weakJet_jetSmul hY (hχ (m + 1)).1 K
    have h7 := hB (F.jetSmul (hχ (m + 1)).1 K) G (by
      filter_upwards [hG, h6] with z k1 k2
      dsimp only at k1
      rw [k1]
      obtain h7 | h7 := le_or_gt (H z) R
      · rw [hDB z z.2 h7]
      · have h8 := hψ5 (H z) (hR.le.trans h7.le)
        have h9 : weakJet hY (F.jetSmul (hχ (m + 1)).1 K) z = 0 := by
          rw [k2, h8, (hχ (m + 1)).2.2 z h8, (hχ (m + 1)).2.2 z h8]
          simp
        rw [h9, map_zero, map_zero])
    have h8 : ∫ z : surface v, (θ z * (weakJet hY (F.jetSmul (hχ (m + 1)).1 K) z).1).re
        ∂(surfaceMetric hY).volume =
          ∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume := by
      refine integral_congr_ae ?_
      filter_upwards [h6] with z k2
      obtain h8 | h8 := le_or_gt (H z) r
      · rw [k2, hψ4 _ h8]
        simp
      · rw [hR₃ z z.2 (hr3.trans_lt h8), zero_mul, zero_mul]
    rw [h8] at h7
    exact h7.trans (mul_le_mul_of_nonneg_left (add_le_add hG' le_rfl) hC.le)
  have h6 := norm_add_le (∑ i ∈ Finset.range (m + 1), F.jetSmul (hχ i).1 K)
    (F.jetSmul (hχ (m + 1)).1 K)
  have h7 := (norm_sum_le (Finset.range (m + 1)) fun i => F.jetSmul (hχ i).1 K).trans
    (Finset.sum_le_card_nsmul _ _ _ fun i hi => h4 i (Finset.mem_range_succ_iff.1 hi))
  rw [h3] at h6
  rw [Finset.card_range, nsmul_eq_mul] at h7
  obtain ⟨N, hN⟩ : ∃ N, N = |∫ z : surface v, (θ z * (weakJet hY K z).1).re
    ∂(surfaceMetric hY).volume| := ⟨_, rfl⟩
  rw [← hN] at h5 ⊢
  have h8 : 0 ≤ (m + 1) / η * N := mul_nonneg (by positivity) (hN ▸ abs_nonneg _)
  have h9 := mul_le_mul_of_nonneg_right hc' (norm_nonneg K)
  have h10 : ((m + 1 : ℕ) : ℝ) * ((‖g‖ + (2 + b) * δ * ‖K‖) / η) =
      (m + 1) / η * (‖g‖ + (2 + b) * δ * ‖K‖) := by
    push_cast
    ring
  rw [h10] at h7
  have h11 : a * (‖g‖ + (2 + b) * δ * ‖K‖ + N) = C * (‖g‖ + (2 + b) * δ * ‖K‖ + N) +
      (m + 1) / η * (‖g‖ + (2 + b) * δ * ‖K‖) + (m + 1) / η * N := by ring
  linarith

end EmbeddedContact
