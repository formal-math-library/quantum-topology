/-
Propagators whose equation holds in the strong sense.
-/
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The equation of a propagator in the strong sense

For a Hamiltonian `D t` on a Hilbert space the equation `U' = -i D U` of its propagator may be read
in the norm of operators, as in `Quantum.SpectralFlow.IsPropagator`, or in the strong sense, on
every vector.  In finite dimension the two are the same.  On `ℓ²` they are not: the diagonal
operators with the entries `sin ((n + 1) t)` are strongly continuous in `t` and have a propagator in
the strong sense, but none in norm.

* `Checks.Quantum.isStrongPropagator_iff`: finite dimension.
* `Checks.Quantum.isStrongPropagator_oscillation`: the propagator on `ℓ²` in the strong sense.
* `Checks.Quantum.not_isPropagator_oscillation`: there is none in norm.
-/

open Set Filter Topology Quantum.SpectralFlow

namespace Checks.Quantum

section Strong

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The path `U` is a unitary propagator of `D` from the time `s` of `[0, 1]` in the strong sense:
its equation `U' = -i D U` holds on every vector. -/
structure IsStrongPropagator (D : ℝ → H →L[ℂ] H) (s : ℝ) (U : ℝ → H →L[ℂ] H) : Prop where
  mem_Icc : s ∈ Icc (0 : ℝ) 1
  mem_unitary : ∀ t ∈ Icc (0 : ℝ) 1, U t ∈ unitary (H →L[ℂ] H)
  apply_self : U s = 1
  hasDerivWithinAt : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun r => U r x) (-(Complex.I • D t (U t x))) (Icc 0 1) t

/-- A propagator in norm is one in the strong sense. -/
theorem isStrongPropagator_of_isPropagator {D : ℝ → H →L[ℂ] H} {s : ℝ} {U : ℝ → H →L[ℂ] H}
    (h : IsPropagator D s U) : IsStrongPropagator D s U :=
  ⟨h.mem_Icc, h.mem_unitary, h.apply_self, fun x t ht =>
    (((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (h.hasDerivWithinAt t ht)).congr_deriv (by simp)⟩

/-- Self-adjoint operators have at most one propagator in the strong sense. -/
theorem IsStrongPropagator.eqOn {D : ℝ → H →L[ℂ] H} {s : ℝ} {U V : ℝ → H →L[ℂ] H}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D t)) (hU : IsStrongPropagator D s U)
    (hV : IsStrongPropagator D s V) : EqOn U V (Icc 0 1) := by
  have hd : ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => inner ℂ (U r x) (V r y)) 0 (Icc 0 1) t := fun x y t ht => by
    refine ((hU.hasDerivWithinAt x t ht).inner ℂ (hV.hasDerivWithinAt y t ht)).congr_deriv ?_
    rw [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, Complex.conj_I,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (hD t ht).star_eq]
    ring
  have hcon : ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, inner ℂ (U t x) (V t y) = inner ℂ (U 0 x) (V 0 y) :=
    fun x y => constant_of_has_deriv_right_zero (fun t ht => (hd x y t ht).continuousWithinAt)
      fun t ht => (hd x y t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
  intro t ht
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun z => ?_
  have h1 := hcon (star (U t) z) y t ht
  have hz : U t (star (U t) z) = z :=
    DFunLike.congr_fun (Unitary.mul_star_self_of_mem (hU.mem_unitary t ht)) z
  rw [← hcon _ _ s hU.mem_Icc, hU.apply_self, hV.apply_self, hz] at h1
  rw [h1]
  exact (ContinuousLinearMap.adjoint_inner_left (U t) y z).symm

omit [CompleteSpace H] in
/-- In finite dimension a path of operators is differentiable when it is so on every vector. -/
theorem hasDerivWithinAt_iff_apply [FiniteDimensional ℂ H] {U : ℝ → H →L[ℂ] H} {L : H →L[ℂ] H}
    {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt U L S t ↔ ∀ x, HasDerivWithinAt (fun r => U r x) (L x) S t := by
  refine ⟨fun h x => ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ
    ).hasFDerivAt.comp_hasDerivWithinAt t h, fun h => ?_⟩
  let e₁ := ContinuousLinearEquiv.ofFinrankEq
    (Module.finrank_fin_fun (n := Module.finrank ℂ H) ℂ).symm
  let e₂ := (e₁.arrowCongr (1 : H ≃L[ℂ] H)).trans (ContinuousLinearEquiv.piRing (Fin _))
  have h1 := (e₂.symm.toContinuousLinearMap.restrictScalars ℝ
    ).hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.2 fun i =>
      h (e₁.symm (Pi.single i 1)))
  exact (h1.congr_deriv (e₂.symm_apply_apply L)).congr
    (fun r _ => (e₂.symm_apply_apply (U r)).symm) (e₂.symm_apply_apply (U t)).symm

/-- In finite dimension the two senses of the equation agree. -/
theorem isStrongPropagator_iff [FiniteDimensional ℂ H] {D : ℝ → H →L[ℂ] H} {s : ℝ}
    {U : ℝ → H →L[ℂ] H} : IsStrongPropagator D s U ↔ IsPropagator D s U := by
  constructor
  · exact fun h => ⟨h.mem_Icc, h.mem_unitary, h.apply_self, fun t ht =>
      hasDerivWithinAt_iff_apply.2 fun x => (h.hasDerivWithinAt x t ht).congr_deriv (by simp)⟩
  · exact fun h => ⟨h.mem_Icc, h.mem_unitary, h.apply_self, fun x t ht =>
      (hasDerivWithinAt_iff_apply.1 (h.hasDerivWithinAt t ht) x).congr_deriv (by simp)⟩

end Strong

section Sequences

/-- The diagonal operator on `ℓ²` with the entries `d n` in the unit disc. -/
noncomputable def diagOp (d : ℕ → Metric.closedBall (0 : ℂ) 1) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  have hd : ∀ (x : lp (fun _ : ℕ => ℂ) 2) n, ‖(d n : ℂ) * x n‖ ≤ ‖x n‖ := fun x n => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 (d n).2)
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => d n * x n, (lp.memℓp x).mono' (hd x)⟩
      map_add' := fun x y => lp.ext (funext fun n => mul_add _ _ _)
      map_smul' := fun c x => lp.ext (funext fun n => mul_left_comm _ _ _) }
    1 fun x => (lp.norm_mono (by norm_num) (hd x)).trans_eq (one_mul _).symm

/-- The entries of the image of a diagonal operator. -/
theorem diagOp_apply (d : ℕ → Metric.closedBall (0 : ℂ) 1) (x : lp (fun _ : ℕ => ℂ) 2) (n : ℕ) :
    diagOp d x n = d n * x n := rfl

/-- Diagonal operators converge on every vector when their entries do. -/
theorem tendsto_diagOp {α : Type*} {l : Filter α} {d : α → ℕ → Metric.closedBall (0 : ℂ) 1}
    {e : ℕ → Metric.closedBall (0 : ℂ) 1} (h : ∀ n, Tendsto (fun a => (d a n : ℂ)) l (𝓝 (e n)))
    (x : lp (fun _ : ℕ => ℂ) 2) : Tendsto (fun a => diagOp (d a) x) l (𝓝 (diagOp e x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hterm : ∀ a n, ‖(diagOp (d a) x - diagOp e x : lp (fun _ : ℕ => ℂ) 2) n‖ =
      ‖(d a n : ℂ) - e n‖ * ‖x n‖ := fun a n => by
    rw [← norm_mul, sub_mul]
    rfl
  have hlim : Tendsto (fun a => ∑' n, (‖(d a n : ℂ) - e n‖ * ‖x n‖) ^ (2 : ENNReal).toReal) l
      (𝓝 (∑' n : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n => 2 ^ (2 : ENNReal).toReal * ‖x n‖ ^ (2 : ENNReal).toReal)
      (((lp.memℓp x).summable hp).mul_left _) (fun n => ?_) (Eventually.of_forall fun a n => ?_)
    · have h1 := (((tendsto_iff_norm_sub_tendsto_zero.1 (h n)).mul_const ‖x n‖).rpow_const
        (p := (2 : ENNReal).toReal) (.inr hp.le))
      rwa [zero_mul, Real.zero_rpow hp.ne'] at h1
    · rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow zero_le_two (norm_nonneg _)]
      refine Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hp.le
      calc ‖(d a n : ℂ) - e n‖ ≤ ‖(d a n : ℂ)‖ + ‖(e n : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.1 (d a n).2)
          (mem_closedBall_zero_iff.1 (e n).2)
        _ = 2 := one_add_one_eq_two
  simp only [tsum_zero, ← hterm, ← lp.norm_rpow_eq_tsum hp] at hlim
  have h2 := hlim.rpow_const (p := (2 : ENNReal).toReal⁻¹) (.inr (inv_nonneg.2 hp.le))
  rw [Real.zero_rpow (inv_ne_zero hp.ne')] at h2
  exact h2.congr fun a => Real.rpow_rpow_inv (norm_nonneg _) hp.ne'

/-- The adjoint of a diagonal operator. -/
theorem star_diagOp {d e : ℕ → Metric.closedBall (0 : ℂ) 1}
    (h : ∀ n, (e n : ℂ) = (starRingEnd ℂ) (d n)) : star (diagOp d) = diagOp e := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [diagOp_apply, diagOp_apply, RCLike.inner_apply, RCLike.inner_apply, h, map_mul,
    Complex.conj_conj]
  ring

/-- A diagonal operator with entries on the unit circle is unitary. -/
theorem diagOp_mem_unitary {d : ℕ → Metric.closedBall (0 : ℂ) 1} (h : ∀ n, ‖(d n : ℂ)‖ = 1) :
    diagOp d ∈ unitary (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) := by
  let e : ℕ → Metric.closedBall (0 : ℂ) 1 := fun n => ⟨(starRingEnd ℂ) (d n), by
    rw [mem_closedBall_zero_iff, RCLike.norm_conj, h]⟩
  have hed : ∀ n, (e n : ℂ) * d n = 1 := fun n => by
    show (starRingEnd ℂ) (d n : ℂ) * d n = 1
    rw [Complex.conj_mul', h, Complex.ofReal_one, one_pow]
  rw [Unitary.mem_iff, star_diagOp (e := e) fun n => rfl]
  constructor <;> refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
  · show (e n : ℂ) * (d n * x n) = x n
    rw [← mul_assoc, hed, one_mul]
  · show (d n : ℂ) * (e n * x n) = x n
    rw [← mul_assoc, mul_comm (d n : ℂ), hed, one_mul]

/-- The entry `sin ((n + 1) t)` of the Hamiltonian at the time `t`. -/
noncomputable def oscillationEntry (t : ℝ) (n : ℕ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(Real.sin ((n + 1) * t) : ℝ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real]
    exact Real.abs_sin_le_one _⟩

/-- The integral of the entry from `0`. -/
noncomputable def oscillationPhase (t : ℝ) (n : ℕ) : ℝ := (1 - Real.cos ((n + 1) * t)) / (n + 1)

/-- The derivative of the integral. -/
theorem hasDerivAt_oscillationPhase (t : ℝ) (n : ℕ) :
    HasDerivAt (fun t => oscillationPhase t n) (Real.sin ((n + 1) * t)) t := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have h := ((((hasDerivAt_id t).const_mul (n + 1 : ℝ)).cos).const_sub 1).div_const (n + 1 : ℝ)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

/-- The entry `exp (-i ∫ sin ((n + 1) r) dr)` of the propagator at the time `t`. -/
noncomputable def phaseEntry (t : ℝ) (n : ℕ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp ((-oscillationPhase t n : ℝ) * Complex.I), by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]⟩

/-- The equation of the entries. -/
theorem hasDerivAt_phaseEntry (t : ℝ) (n : ℕ) :
    HasDerivAt (fun t => (phaseEntry t n : ℂ))
      (-(Complex.I * (oscillationEntry t n * phaseEntry t n))) t := by
  have h := ((hasDerivAt_oscillationPhase t n).neg.ofReal_comp.mul_const Complex.I).cexp
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, phaseEntry, oscillationEntry]
  push_cast
  ring

/-- The entries move at most at speed one. -/
theorem norm_phaseEntry_sub_le (r t : ℝ) (n : ℕ) :
    ‖(phaseEntry r n : ℂ) - phaseEntry t n‖ ≤ |r - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := 1) (x := t)
    (y := r) (fun t _ => (hasDerivAt_phaseEntry t n).hasDerivWithinAt) (fun t _ => ?_) convex_univ
    (mem_univ t) (mem_univ r)
  · simpa using h
  · rw [norm_neg, norm_mul, Complex.norm_I, one_mul, norm_mul]
    exact mul_le_one₀ (mem_closedBall_zero_iff.1 (oscillationEntry t n).2) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (phaseEntry t n).2)

/-- **A propagator in the strong sense.** -/
theorem isStrongPropagator_oscillation :
    IsStrongPropagator (fun t => diagOp (oscillationEntry t)) 0 fun t => diagOp (phaseEntry t) := by
  refine ⟨⟨le_rfl, zero_le_one⟩, fun t _ => diagOp_mem_unitary fun n =>
    Complex.norm_exp_ofReal_mul_I _, ?_, fun x t _ => HasDerivAt.hasDerivWithinAt ?_⟩
  · refine ContinuousLinearMap.ext fun x => lp.ext (funext fun n => ?_)
    rw [diagOp_apply]
    simp [phaseEntry, oscillationPhase]
  · let e : ℕ → Metric.closedBall (0 : ℂ) 1 := fun n =>
      ⟨-(Complex.I * (oscillationEntry t n * phaseEntry t n)), by
        rw [mem_closedBall_zero_iff, norm_neg, norm_mul, Complex.norm_I, one_mul, norm_mul]
        exact mul_le_one₀ (mem_closedBall_zero_iff.1 (oscillationEntry t n).2) (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (phaseEntry t n).2)⟩
    let q : ℝ → ℕ → Metric.closedBall (0 : ℂ) 1 := fun r n =>
      ⟨slope (fun t => (phaseEntry t n : ℂ)) t r, by
        rw [mem_closedBall_zero_iff, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
        exact inv_mul_le_one_of_le₀ (norm_phaseEntry_sub_le r t n) (abs_nonneg _)⟩
    have h := tendsto_diagOp (l := 𝓝[≠] t) (d := q) (e := e)
      (fun n => hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_phaseEntry t n)) x
    rw [hasDerivAt_iff_tendsto_slope, show -(Complex.I • diagOp (oscillationEntry t)
      (diagOp (phaseEntry t) x)) = diagOp e x from lp.ext (funext fun n => by
        show -(Complex.I * (oscillationEntry t n * (phaseEntry t n * x n))) =
          -(Complex.I * (oscillationEntry t n * phaseEntry t n)) * x n
        ring)]
    refine h.congr fun r => lp.ext (funext fun n => ?_)
    rw [slope_def_module]
    show slope (fun t => (phaseEntry t n : ℂ)) t r * x n =
      (r - t)⁻¹ • ((phaseEntry r n : ℂ) * x n - phaseEntry t n * x n)
    rw [slope_def_module, smul_mul_assoc, sub_mul]

/-- The Hamiltonians are self-adjoint. -/
theorem isSelfAdjoint_oscillation (t : ℝ) : IsSelfAdjoint (diagOp (oscillationEntry t)) :=
  star_diagOp fun _ => (Complex.conj_ofReal _).symm

/-- The Hamiltonians are strongly continuous. -/
theorem continuous_oscillation (x : lp (fun _ : ℕ => ℂ) 2) :
    Continuous fun t => diagOp (oscillationEntry t) x :=
  continuous_iff_continuousAt.2 fun t => tendsto_diagOp (fun _ =>
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).tendsto t) x

/-- **No propagator in norm.** -/
theorem not_isPropagator_oscillation (V : ℝ → lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :
    ¬ IsPropagator (fun t => diagOp (oscillationEntry t)) 0 V := by
  intro h
  have heq := (isStrongPropagator_of_isPropagator h).eqOn (fun t _ => isSelfAdjoint_oscillation t)
    isStrongPropagator_oscillation
  have hd := h.hasDerivWithinAt 0 ⟨le_rfl, zero_le_one⟩
  have h0 : diagOp (oscillationEntry 0) = 0 :=
    ContinuousLinearMap.ext fun x => lp.ext (funext fun n => by
      rw [diagOp_apply]
      simp [oscillationEntry])
  rw [h0, zero_mul, smul_zero] at hd
  have hb := hd.isLittleO.bound (c := Real.pi⁻¹) (by positivity)
  -- at the time `π / (k + 1)` the entry `k` has moved too far
  have hlim : Tendsto (fun k : ℕ => Real.pi / ((k + 1 : ℕ) : ℝ)) atTop (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_div_atTop_nhds_zero_nat _).comp
      (tendsto_add_atTop_nat 1), (eventually_ge_atTop 3).mono fun k hk => ⟨by positivity, ?_⟩⟩
    rw [div_le_one (by positivity)]
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith [Real.pi_lt_d2]
  obtain ⟨k, ⟨hk, hmem⟩, hk1⟩ := (((hlim.eventually hb).and
    (hlim.eventually self_mem_nhdsWithin)).and (eventually_ge_atTop 1)).exists
  set t : ℝ := Real.pi / ((k + 1 : ℕ) : ℝ) with ht
  have hpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hkt : ((k : ℝ) + 1) * t = Real.pi := by
    rw [ht]; push_cast; field_simp
  rw [smul_zero, sub_zero, sub_zero, Real.norm_of_nonneg hmem.1, h.apply_self, heq hmem] at hk
  have h1 : ‖(phaseEntry t k : ℂ) - 1‖ ≤ ‖diagOp (phaseEntry t) - 1‖ := by
    set e : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 k (1 : ℂ)
    have he : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
    have hek : e k = 1 := lp.single_apply_self _ _ _
    calc ‖(phaseEntry t k : ℂ) - 1‖ = ‖((diagOp (phaseEntry t) - 1) e) k‖ := by
          show _ = ‖(phaseEntry t k : ℂ) * e k - e k‖
          rw [hek, mul_one]
      _ ≤ ‖(diagOp (phaseEntry t) - 1) e‖ := lp.norm_apply_le_norm (by norm_num) _ _
      _ ≤ ‖diagOp (phaseEntry t) - 1‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [he, mul_one]
  have h2 : 2 / Real.pi * (2 / ((k + 1 : ℕ) : ℝ)) ≤ ‖(phaseEntry t k : ℂ) - 1‖ := by
    have hφ : oscillationPhase t k = 2 / ((k + 1 : ℕ) : ℝ) := by
      rw [oscillationPhase, hkt, Real.cos_pi]
      push_cast
      norm_num
    have hk2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hle : 2 / ((k + 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hpos]
      push_cast
      nlinarith [Real.pi_gt_three]
    calc 2 / Real.pi * (2 / ((k + 1 : ℕ) : ℝ)) ≤ Real.sin (2 / ((k + 1 : ℕ) : ℝ)) :=
          Real.mul_le_sin (by positivity) hle
      _ ≤ |((phaseEntry t k : ℂ) - 1).im| := by
          rw [Complex.sub_im, Complex.one_im, sub_zero, phaseEntry, Complex.exp_ofReal_mul_I_im,
            Real.sin_neg, abs_neg, hφ]
          exact le_abs_self _
      _ ≤ _ := Complex.abs_im_le_norm _
  have h3 := (h2.trans h1).trans hk
  rw [ht, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hpos,
    inv_mul_cancel₀ Real.pi_ne_zero, div_mul_eq_mul_div, div_le_one Real.pi_pos] at h3
  linarith [Real.pi_lt_d2]

end Sequences

end Checks.Quantum
