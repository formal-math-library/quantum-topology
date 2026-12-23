/-
The index as the limit of the diagonal of an approximate heat kernel.
-/
import Canon.Lemmas.Analysis.HeatTrace.Duhamel
import Canon.Lemmas.Analysis.HeatTrace.McKeanSinger
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The index from approximate heat kernels

Let `φ i` be an orthonormal eigensystem with Parseval's identity whose members have, at each point
`x` of a finite measure space, the coordinates `c i x k` in an orthonormal basis of the fibre.  Let
`u x k` be approximate heat solutions issued from the delta distribution at `x` in direction `k`.
Duhamel's principle makes the diagonal `∑ i, exp (-(2 t eig i)) ∑ k, ‖c i x k‖ ^ 2` of the heat
kernel close to `∑ k, ‖u x k t‖ ^ 2`, so the heat sums converge, and by the cancellation of McKean
and Singer the difference of the dimensions of the two kernels is the integral of the limit of
the difference of these expressions.
-/

open Filter Finset MeasureTheory
open scoped Topology InnerProductSpace

noncomputable section

namespace HeatTrace

variable {ι ι' n n' X V W : Type*} [Fintype n] [Fintype n'] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The coordinates `c` of an eigensystem at the points of a measure space and approximate heat
solutions `u` issued from the points, with residuals `r`, bounded by `M` and `R` up to time `T`. -/
structure IsApproxKernel (μ : Measure X) (φ : ι → V) (eig : ι → ℝ) (c : ι → X → n → ℂ)
    (u r : X → n → ℝ → V) (T : ℝ) (M R : ℝ → ℝ) : Prop where
  /-- Parseval's identity. -/
  parseval : ∀ v, HasSum (fun i => ‖⟪φ i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2)
  /-- The eigenvalues are not negative. -/
  eig_nonneg : ∀ i, 0 ≤ eig i
  /-- The coordinates are measurable. -/
  measurable : ∀ i k, AEStronglyMeasurable (fun x => c i x k) μ
  /-- The members of the system have norm one. -/
  integral_eq_one : ∀ i, ∫ x, ∑ k, ‖c i x k‖ ^ 2 ∂μ = 1
  /-- The time span is positive. -/
  pos : 0 < T
  /-- The solutions start at the delta distributions. -/
  approx : ∀ x k, ∀ t ∈ Set.Ioc 0 T,
    IsApproxSolution φ eig (u x k) (r x k) (fun i => c i x k) t (R t)
  /-- The solutions are bounded. -/
  norm_le : ∀ x k, ∀ t ∈ Set.Ioc 0 T, ‖u x k t‖ ≤ M t

/-- The error of the diagonal tends to zero. -/
theorem tendsto_error {M R : ℝ → ℝ} (N : ℝ)
    (hMR : Tendsto (fun t => M t * (t * R t)) (𝓝[>] 0) (𝓝 0))
    (hR : Tendsto (fun t => t * R t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => N * (2 * M t * (t * R t) + (t * R t) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_assoc] using ((hMR.const_mul 2).add (hR.pow 2)).const_mul N

namespace IsApproxKernel

variable {φ : ι → V} {eig : ι → ℝ} {c : ι → X → n → ℂ} {u r : X → n → ℝ → V} {T : ℝ}
  {M R : ℝ → ℝ} (h : IsApproxKernel μ φ eig c u r T M R)
include h

/-- The diagonal of the heat kernel exists and is close to that of the approximate kernel. -/
theorem summable_and_abs_sub_le (x : X) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    Summable (fun i => Real.exp (-(2 * t * eig i)) * ∑ k, ‖c i x k‖ ^ 2) ∧
      |(∑' i, Real.exp (-(2 * t * eig i)) * ∑ k, ‖c i x k‖ ^ 2) - ∑ k, ‖u x k t‖ ^ 2| ≤
        Fintype.card n * (2 * M t * (t * R t) + (t * R t) ^ 2) := by
  have hk : ∀ k, Summable (fun i => Real.exp (-(2 * t * eig i)) * ‖c i x k‖ ^ 2) ∧
      |(∑' i, Real.exp (-(2 * t * eig i)) * ‖c i x k‖ ^ 2) - ‖u x k t‖ ^ 2| ≤
        2 * M t * (t * R t) + (t * R t) ^ 2 := fun k => by
    have hs := h.approx x k t ht
    have hR : 0 ≤ t * R t :=
      mul_nonneg ht.1.le ((norm_nonneg _).trans (hs.norm_le t ⟨ht.1, le_rfl⟩))
    obtain ⟨h1, h2⟩ := hs.summable_and_abs_tsum_sub_le ht.1 (h.parseval _)
    exact ⟨h1, h2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.norm_le x k t ht) two_pos.le) hR) le_rfl)⟩
  simp only [mul_sum]
  refine ⟨summable_sum fun k _ => (hk k).1, ?_⟩
  rw [Summable.tsum_finsetSum fun k _ => (hk k).1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (hk k).2).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The squared length of a member of the system is integrable. -/
theorem integrable_sum_sq (i : ι) : Integrable (fun x => ∑ k, ‖c i x k‖ ^ 2) μ := by
  by_contra hne
  exact zero_ne_one ((integral_undef hne).symm.trans (h.integral_eq_one i))

variable [IsFiniteMeasure μ]

/-- The heat sums converge. -/
theorem summable_exp {t : ℝ} (ht : 0 < t) :
    Summable fun i => Real.exp (-(t * eig i)) := by
  set a := min (t / 2) T
  have ha : a ∈ Set.Ioc 0 T := ⟨lt_min (half_pos ht) h.pos, min_le_right _ _⟩
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i => ?_)
    (summable_of_sum_le (f := fun i => Real.exp (-(2 * a * eig i)))
      (c := μ.real Set.univ * (Fintype.card n * M a ^ 2 +
        Fintype.card n * (2 * M a * (a * R a) + (a * R a) ^ 2)))
      (fun i => (Real.exp_pos _).le) fun S => ?_)
  · refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (h.eig_nonneg i)))
    linarith [min_le_left (t / 2) T]
  calc ∑ i ∈ S, Real.exp (-(2 * a * eig i))
      = ∫ x, ∑ i ∈ S, Real.exp (-(2 * a * eig i)) * ∑ k, ‖c i x k‖ ^ 2 ∂μ := by
        rw [integral_finsetSum _ fun i _ => (h.integrable_sum_sq i).const_mul _]
        exact sum_congr rfl fun i _ => by rw [integral_const_mul, h.integral_eq_one, mul_one]
    _ ≤ ∫ _, (Fintype.card n * M a ^ 2 +
          Fintype.card n * (2 * M a * (a * R a) + (a * R a) ^ 2)) ∂μ := by
        refine integral_mono (integrable_finsetSum _ fun i _ =>
          (h.integrable_sum_sq i).const_mul _) (integrable_const _) fun x => ?_
        obtain ⟨hs, hb⟩ := h.summable_and_abs_sub_le x ha
        refine (hs.sum_le_tsum S fun i _ =>
          mul_nonneg (Real.exp_pos _).le (sum_nonneg fun k _ => sq_nonneg _)).trans ?_
        have hu : ∑ k, ‖u x k a‖ ^ 2 ≤ Fintype.card n * M a ^ 2 := by
          refine (sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h.norm_le x k a ha) 2
            ).trans_eq ?_
          rw [sum_const, card_univ, nsmul_eq_mul]
        linarith [(abs_le.1 hb).2]
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- The system is an eigenbasis of each symmetric operator of which it consists of eigenvectors
with these eigenvalues. -/
theorem isEigenbasis (horth : Orthonormal ℂ φ) {H : V →ₗ[ℂ] V}
    (happly : ∀ i, H (φ i) = (eig i : ℂ) • φ i) (hsymm : ∀ v w, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ) :
    IsEigenbasis H φ eig :=
  ⟨horth, happly, hsymm, h.parseval, fun _ ht => h.summable_exp ht⟩

/-- A heat sum is the integral of the diagonal of the heat kernel. -/
theorem integrable_and_integral_eq {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    Integrable (fun x => ∑' i, Real.exp (-(2 * t * eig i)) * ∑ k, ‖c i x k‖ ^ 2) μ ∧
      ∫ x, ∑' i, Real.exp (-(2 * t * eig i)) * ∑ k, ‖c i x k‖ ^ 2 ∂μ =
        ∑' i, Real.exp (-(2 * t * eig i)) := by
  have hsum : Summable fun i => Real.exp (-(2 * t * eig i)) :=
    h.summable_exp (mul_pos two_pos ht.1)
  have : Countable ι := by
    have hc := hsum.countable_support
    rw [show (Function.support fun i => Real.exp (-(2 * t * eig i))) = Set.univ from
      Set.eq_univ_of_forall fun i => (Real.exp_pos _).ne'] at hc
    exact Set.countable_univ_iff.1 hc
  have hint : ∀ i, Integrable (fun x => Real.exp (-(2 * t * eig i)) * ∑ k, ‖c i x k‖ ^ 2) μ :=
    fun i => (h.integrable_sum_sq i).const_mul _
  have hval : ∀ i, ∫ x, Real.exp (-(2 * t * eig i)) * ∑ k, ‖c i x k‖ ^ 2 ∂μ =
      Real.exp (-(2 * t * eig i)) := fun i => by
    rw [integral_const_mul, h.integral_eq_one, mul_one]
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (integrable_const (Fintype.card n * M t ^ 2 +
      Fintype.card n * (2 * M t * (t * R t) + (t * R t) ^ 2))) ?_ (Eventually.of_forall fun x => ?_)
    · exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun S : Finset ι => (integrable_finsetSum S fun i _ => hint i).aestronglyMeasurable)
        (Eventually.of_forall fun x => (h.summable_and_abs_sub_le x ht).1.hasSum)
    · obtain ⟨-, hb⟩ := h.summable_and_abs_sub_le x ht
      have hu : ∑ k, ‖u x k t‖ ^ 2 ≤ Fintype.card n * M t ^ 2 := by
        refine (sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h.norm_le x k t ht) 2
          ).trans_eq ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun i =>
        mul_nonneg (Real.exp_pos _).le (sum_nonneg fun k _ => sq_nonneg _))]
      linarith [(abs_le.1 hb).2]
  · rw [← integral_tsum_of_summable_integral_norm hint ?_]
    · exact tsum_congr hval
    · refine hsum.congr fun i => ?_
      refine (hval i).symm.trans ?_
      exact integral_congr_ae (Eventually.of_forall fun x => (Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun k _ => sq_nonneg _))).symm)

end IsApproxKernel

/-- **The index as an integral.**  For adjoint operators `D`, `D'` with approximate heat kernels
for `D' D` and `D D'` whose diagonal difference is bounded and tends to `δ`, the kernels are
finite dimensional and the difference of their dimensions is the integral of `δ`. -/
theorem finrank_ker_sub_eq_integral [IsFiniteMeasure μ] {D : V →ₗ[ℂ] W} {D' : W →ₗ[ℂ] V}
    (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ) {φ : ι → V} {eig : ι → ℝ} {ψ : ι' → W}
    {eig' : ι' → ℝ} (hφ : Orthonormal ℂ φ) (hφe : ∀ i, D' (D (φ i)) = (eig i : ℂ) • φ i)
    (hψ : Orthonormal ℂ ψ) (hψe : ∀ i, D (D' (ψ i)) = (eig' i : ℂ) • ψ i)
    {c : ι → X → n → ℂ} {u r : X → n → ℝ → V} {T : ℝ} {M R : ℝ → ℝ}
    (h : IsApproxKernel μ φ eig c u r T M R)
    {c' : ι' → X → n' → ℂ} {u' r' : X → n' → ℝ → W} {T' : ℝ} {M' R' : ℝ → ℝ}
    (h' : IsApproxKernel μ ψ eig' c' u' r' T' M' R')
    (hMR : Tendsto (fun t => M t * (t * R t)) (𝓝[>] 0) (𝓝 0))
    (hR : Tendsto (fun t => t * R t) (𝓝[>] 0) (𝓝 0))
    (hMR' : Tendsto (fun t => M' t * (t * R' t)) (𝓝[>] 0) (𝓝 0))
    (hR' : Tendsto (fun t => t * R' t) (𝓝[>] 0) (𝓝 0)) {δ : X → ℝ} {K : ℝ}
    (hK : ∀ᶠ t in 𝓝[>] 0, ∀ x, |(∑ k, ‖u x k t‖ ^ 2) - ∑ k, ‖u' x k t‖ ^ 2| ≤ K)
    (hδ : ∀ x, Tendsto (fun t => (∑ k, ‖u x k t‖ ^ 2) - ∑ k, ‖u' x k t‖ ^ 2)
      (𝓝[>] 0) (𝓝 (δ x))) :
    Module.Finite ℂ (LinearMap.ker D) ∧ Module.Finite ℂ (LinearMap.ker D') ∧
      (Module.finrank ℂ (LinearMap.ker D) : ℝ) - Module.finrank ℂ (LinearMap.ker D') =
        ∫ x, δ x ∂μ := by
  have hadj' : ∀ w v, ⟪D' w, v⟫_ℂ = ⟪w, D v⟫_ℂ := fun w v => by
    rw [← inner_conj_symm, ← hadj, inner_conj_symm]
  have hb : IsEigenbasis (D' ∘ₗ D) φ eig := h.isEigenbasis hφ hφe fun v w => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hadj', hadj]
  have hb' : IsEigenbasis (D ∘ₗ D') ψ eig' := h'.isEigenbasis hψ hψe fun v w => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hadj, hadj']
  have hms := fun t ht => hb.mckean_singer hb' hadj (t := t) ht
  refine ⟨(hms 1 one_pos).1, (hms 1 one_pos).2.1, ?_⟩
  set G : ℝ → X → ℝ := fun t x => ∑' i, Real.exp (-(2 * t * eig i)) * ∑ k, ‖c i x k‖ ^ 2
  set G' : ℝ → X → ℝ := fun t x => ∑' i, Real.exp (-(2 * t * eig' i)) * ∑ k, ‖c' i x k‖ ^ 2
  set e : ℝ → ℝ := fun t => (Fintype.card n : ℝ) * (2 * M t * (t * R t) + (t * R t) ^ 2)
    + (Fintype.card n' : ℝ) * (2 * M' t * (t * R' t) + (t * R' t) ^ 2)
  have he : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_error (Fintype.card n : ℝ) hMR hR).add
      (tendsto_error (Fintype.card n' : ℝ) hMR' hR')
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 T ∧ t ∈ Set.Ioc 0 T' :=
    (Eventually.and (Ioc_mem_nhdsGT h.pos) (Ioc_mem_nhdsGT h'.pos))
  have hclose : ∀ t, t ∈ Set.Ioc 0 T ∧ t ∈ Set.Ioc 0 T' → ∀ x,
      |(G t x - G' t x) - ((∑ k, ‖u x k t‖ ^ 2) - ∑ k, ‖u' x k t‖ ^ 2)| ≤ e t := by
    intro t ht x
    obtain ⟨-, h1⟩ := h.summable_and_abs_sub_le x ht.1
    obtain ⟨-, h2⟩ := h'.summable_and_abs_sub_le x ht.2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hlim : Tendsto (fun t => ∫ x, (G t x - G' t x) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, δ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K + 1)
      (hev.mono fun t ht => ((h.integrable_and_integral_eq ht.1).1.sub
        (h'.integrable_and_integral_eq ht.2).1).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [hev, hK, he.eventually_le_const one_pos] with t ht hKt het
      refine Eventually.of_forall fun x => ?_
      have := hclose t ht x
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (G t x - G' t x)
        ((∑ k, ‖u x k t‖ ^ 2) - ∑ k, ‖u' x k t‖ ^ 2), hKt x]
    · refine Eventually.of_forall fun x => tendsto_of_tendsto_of_dist (hδ x) ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
      filter_upwards [hev] with t ht
      rw [dist_comm, Real.dist_eq]
      exact hclose t ht x
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [hev] with t ht
  rw [integral_sub (h.integrable_and_integral_eq ht.1).1 (h'.integrable_and_integral_eq ht.2).1,
    (h.integrable_and_integral_eq ht.1).2, (h'.integrable_and_integral_eq ht.2).2,
    ← (hms (2 * t) (mul_pos two_pos ht.1.1)).2.2]

end HeatTrace
