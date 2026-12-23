/-
Operators of first order with small coefficients, against a system of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Readings
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Perturbations of first order

An operator that is in every reading a system of first order with small coefficients is small
relative to a system of Dirac type. Coefficients that depend continuously on a parameter and on
the point stay uniformly close over compact sets.

## Main results

* `DiracSystem.Readings.exists_norm_apply_le`: the relative bound.
* `DiracSystem.eventually_forall_norm_sub_le`: uniform closeness over a compact set.
-/

open MeasureTheory Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Readings F S κ μ} {T : End ℝ S} {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
/-- The square of a value of first order with small coefficients. -/
theorem sq_norm_sum_add_le {η : ℝ} (α : ι → F →L[ℝ] F) (β : F →L[ℝ] F)
    (hα : ∀ i, ‖α i‖ ≤ η) (hβ : ‖β‖ ≤ η) (p : ι → F) (r : F) :
    ‖(∑ i, α i (p i)) + β r‖ ^ 2 ≤
      2 * η ^ 2 * (Fintype.card ι + 1) * ((∑ i, ‖p i‖ ^ 2) + ‖r‖ ^ 2) := by
  have h1 : ‖∑ i, α i (p i)‖ ≤ η * ∑ i, ‖p i‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      ((α i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hα i) (norm_nonneg _)))
  have h2 : ‖β r‖ ≤ η * ‖r‖ :=
    (β.le_opNorm _).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  have h3 : (∑ i, ‖p i‖) ^ 2 ≤ Fintype.card ι * ∑ i, ‖p i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h4 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h1 h2)) 2
  have h5 : 0 ≤ ∑ i, ‖p i‖ ^ 2 := by positivity
  nlinarith [sq_nonneg (η * ∑ i, ‖p i‖ - η * ‖r‖), mul_le_mul_of_nonneg_left h3 (sq_nonneg η),
    mul_nonneg (mul_nonneg (sq_nonneg η) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)))
      (sq_nonneg ‖r‖), mul_nonneg (sq_nonneg η) h5]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The integral over a compact set of the square of a function that agrees there with a test
function is at most that of the test function. -/
theorem setIntegral_sq_norm_le_integral {f g : E → F} {K : Set E} (hK : IsCompact K)
    (heq : ∀ x ∈ K, f x = g x) (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∫ x in K, ‖f x‖ ^ 2 ∂μ ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [setIntegral_congr_fun hK.measurableSet fun x hx =>
    show ‖f x‖ ^ 2 = ‖g x‖ ^ 2 by rw [heq x hx]]
  have hs : HasCompactSupport fun x => ‖g x‖ ^ 2 :=
    hgs.mono fun x hx => by contrapose! hx; simp [Function.notMem_support.1 hx]
  exact setIntegral_le_integral ((hg.norm.pow 2).integrable_of_hasCompactSupport hs)
    (ae_of_all _ fun _ => sq_nonneg _)

/-- The integrals over a core of the squares of a reading and of its derivatives are bounded by
the graph norm. -/
theorem Readings.exists_setIntegral_core_le {v : ι → E} (h : X.IsDirac v T a b) (c : κ) :
    ∃ C, 0 ≤ C ∧ ∀ p, (∑ i, ∫ x in X.core c, ‖fderiv ℝ (X.read c p) x (v i)‖ ^ 2 ∂μ) +
      ∫ x in X.core c, ‖X.read c p x‖ ^ 2 ∂μ ≤ C * (‖p‖ ^ 2 + ‖T p‖ ^ 2) := by
  obtain ⟨χ, hχ, hs, hsU, -, O, hO, hcO, hO1⟩ :=
    exists_cutoff (X.isCompact_core c) (X.isOpen_domain c) (X.core_subset c)
  obtain ⟨C, hC, hb⟩ := X.exists_bound_cutoff h c hχ hs hsU
  refine ⟨2 * C, by positivity, fun p => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : E → F, u = fun y => χ y • X.read c p y := ⟨_, rfl⟩
  have hus : ContDiff ℝ ∞ u :=
    hu ▸ contDiff_smul_of_contDiffOn (X.isOpen_domain c) hχ hsU (X.contDiffOn_read c p)
  have huc : HasCompactSupport u :=
    hu ▸ hs.mono fun y hy => by contrapose! hy; simp [Function.notMem_support.1 hy]
  have hdc : ∀ i, HasCompactSupport fun x => fderiv ℝ u x (v i) := fun i =>
    huc.fderiv_apply ℝ (v i)
  have heq : ∀ x ∈ X.core c, fderiv ℝ u x = fderiv ℝ (X.read c p) x ∧ u x = X.read c p x :=
    fun x hx => by
      have hev : u =ᶠ[𝓝 x] X.read c p := by
        filter_upwards [hO.mem_nhds (hcO hx)] with y hy
        rw [hu]
        simp [hO1 y hy]
      exact ⟨hev.fderiv_eq, hev.eq_of_nhds⟩
  have h1 : ∀ i, ∫ x in X.core c, ‖fderiv ℝ (X.read c p) x (v i)‖ ^ 2 ∂μ ≤
      ∫ x, ‖fderiv ℝ u x (v i)‖ ^ 2 ∂μ := fun i =>
    setIntegral_sq_norm_le_integral (X.isCompact_core c)
      (fun x hx => congrArg (fun L => L (v i)) (heq x hx).1.symm)
      ((hus.continuous_fderiv (by simp)).clm_apply continuous_const) (hdc i)
  have h2 : ∫ x in X.core c, ‖X.read c p x‖ ^ 2 ∂μ ≤ ∫ x, ‖u x‖ ^ 2 ∂μ :=
    setIntegral_sq_norm_le_integral (X.isCompact_core c) (fun x hx => (heq x hx).2.symm)
      hus.continuous huc
  obtain ⟨hb1, hb2⟩ := hb p
  rw [← hu] at hb2
  have hb1' : ∫ x, ‖u x‖ ^ 2 ∂μ ≤ C * ‖p‖ ^ 2 := by rw [hu]; exact hb1
  have h3 := (Finset.sum_le_sum fun i _ => h1 i).trans hb2
  nlinarith [mul_nonneg hC (sq_nonneg ‖T p‖)]

/-- **Perturbations of first order.** An operator read on the cores as a system of first order
with coefficients of size at most `η` is bounded by a multiple of `η` times the graph norm of a
system of Dirac type. -/
theorem Readings.exists_norm_apply_le {v : ι → E} (h : X.IsDirac v T a b) :
    ∃ C, 0 ≤ C ∧ ∀ (D : End ℝ S) (α : κ → ι → E → F →L[ℝ] F) (β : κ → E → F →L[ℝ] F) (η : ℝ),
      0 ≤ η → (∀ c, ∀ x ∈ X.core c, (∀ i, ‖α c i x‖ ≤ η) ∧ ‖β c x‖ ≤ η) →
      (∀ c p, ∀ x ∈ X.core c, X.read c (D p) x =
        (∑ i, α c i x (fderiv ℝ (X.read c p) x (v i))) + β c x (X.read c p x)) →
      ∀ p, ‖D p‖ ≤ C * η * (‖p‖ + ‖T p‖) := by
  choose C hC hcore using X.exists_setIntegral_core_le h
  obtain ⟨C₀, hC₀⟩ := X.norm_sq_le
  refine ⟨√(|C₀| * ∑ c, 2 * (Fintype.card ι + 1) * C c), Real.sqrt_nonneg _,
    fun D α β η hη hαβ hread p => ?_⟩
  have hc : ∀ c, ∫ x in X.core c, ‖X.read c (D p) x‖ ^ 2 ∂μ ≤
      η ^ 2 * (2 * (Fintype.card ι + 1) * C c) * (‖p‖ ^ 2 + ‖T p‖ ^ 2) := fun c => by
    have hK := X.isCompact_core c
    have hcd : ∀ r, ContinuousOn (X.read c r) (X.core c) := fun r =>
      (X.contDiffOn_read c r).continuousOn.mono (X.core_subset c)
    have hint : ∀ i, IntegrableOn (fun x => ‖fderiv ℝ (X.read c p) x (v i)‖ ^ 2) (X.core c) μ :=
      fun i => ((((X.contDiffOn_read c p).continuousOn_fderiv_of_isOpen (X.isOpen_domain c)
        (by simp)).mono (X.core_subset c)).clm_apply continuousOn_const).norm.pow 2
          |>.integrableOn_compact hK
    have hint0 : IntegrableOn (fun x => ‖X.read c p x‖ ^ 2) (X.core c) μ :=
      ((hcd p).norm.pow 2).integrableOn_compact hK
    have hsum : IntegrableOn (fun x => ∑ i, ‖fderiv ℝ (X.read c p) x (v i)‖ ^ 2) (X.core c) μ :=
      integrable_finsetSum _ fun i _ => hint i
    refine (setIntegral_mono_on (((hcd (D p)).norm.pow 2).integrableOn_compact hK)
      ((hsum.add hint0).const_mul (2 * η ^ 2 * (Fintype.card ι + 1))) hK.measurableSet
      fun x hx => ?_).trans ?_
    · change ‖X.read c (D p) x‖ ^ 2 ≤ 2 * η ^ 2 * (Fintype.card ι + 1) *
        ((∑ i, ‖fderiv ℝ (X.read c p) x (v i)‖ ^ 2) + ‖X.read c p x‖ ^ 2)
      rw [hread c p x hx]
      exact sq_norm_sum_add_le _ _ (hαβ c x hx).1 (hαβ c x hx).2 _ _
    · rw [integral_const_mul, integral_add' hsum hint0, integral_finsetSum _ fun i _ => hint i]
      calc _ ≤ 2 * η ^ 2 * (Fintype.card ι + 1) * (C c * (‖p‖ ^ 2 + ‖T p‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcore c p) (by positivity)
        _ = _ := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq : 0 ≤ |C₀| * ∑ c, 2 * (Fintype.card ι + 1) * C c :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun c _ => by have := hC c; positivity)
  calc ‖D p‖ ^ 2 ≤ |C₀| * ∑ c, ∫ x in X.core c, ‖X.read c (D p) x‖ ^ 2 ∂μ :=
        (hC₀ _).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Finset.sum_nonneg fun c _ => integral_nonneg fun _ => sq_nonneg _))
    _ ≤ |C₀| * ∑ c, η ^ 2 * (2 * (Fintype.card ι + 1) * C c) * (‖p‖ ^ 2 + ‖T p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hc c) (abs_nonneg _)
    _ = (|C₀| * ∑ c, 2 * (Fintype.card ι + 1) * C c) * η ^ 2 * (‖p‖ ^ 2 + ‖T p‖ ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ ≤ _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hsq]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [norm_nonneg p, norm_nonneg (T p)]) (mul_nonneg hsq (sq_nonneg η))

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A continuous function of a parameter in a compact space and of a point of a compact set
stays uniformly close to its value at a given parameter. -/
theorem eventually_forall_norm_sub_le {U : Type*} [PseudoMetricSpace U] [CompactSpace U]
    {V : Type*} [NormedAddCommGroup V] {K : Set E} (hK : IsCompact K) {f : U → E → V}
    (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ K)) (u₀ : U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝 u₀, ∀ x ∈ K, ‖f u x - f u₀ x‖ ≤ η := by
  have huc := (isCompact_univ.prod hK).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.mp huc η hη
  filter_upwards [Metric.closedBall_mem_nhds u₀ hδ] with u hu x hx
  rw [← dist_eq_norm]
  exact h (u, x) ⟨mem_univ _, hx⟩ (u₀, x) ⟨mem_univ _, hx⟩ (by
    rw [Prod.dist_eq]
    exact max_le (Metric.mem_closedBall.mp hu) (by simpa using hδ.le))

end DiracSystem

end
