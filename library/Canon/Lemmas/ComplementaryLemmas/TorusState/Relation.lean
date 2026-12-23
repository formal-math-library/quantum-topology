/-
The relation between the modes of the two cycles of the square torus.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusState.Cycles

/-!
# The relation between the modes of the two cycles of the square torus

On the torus `Σ = ℂ / (ℤ + iℤ)` a mode of the cycle `(0, 1)` is `i` times a mode of the cycle
`(1, 0)`, up to a function of `H⁰(Σ - Q)` and a multiple of the coordinate of the plane, the
primitive of the holomorphic form.

## Main results

* `ComplementaryLemmas.TorusState.iterate_derivative_mem_laurentSubspace`: the expansions of the derivatives
  of `ζ` are expansions of functions of `H⁰(Σ - Q)`.
* `ComplementaryLemmas.TorusState.exists_eq_smul_add`: the relation.
-/

open Complex EynardOrantin.Torus Filter Manifold Manifold.SquareTorus Set
open TopologicalRecursion TopologicalRecursion.SquareTorusCurve
open scoped ContDiff Real Topology

noncomputable section

namespace ComplementaryLemmas.TorusState

attribute [local instance] EynardOrantin.Torus.riemannSurface

variable {c : BoundaryCoordinates SquareTorus 1} {s : ℂ} {E : LaurentSeries ℂ}

/-- The derivatives of `ζ` are meromorphic. -/
theorem meromorphicAt_iterate_deriv (k : ℕ) (z : ℂ) :
    MeromorphicAt (deriv^[k] thetaLogDeriv) z := by
  induction k with
  | zero =>
    exact (FurtherNotions.OddTheta.differentiable_deriv.analyticAt z).meromorphicAt.div
      (FurtherNotions.OddTheta.differentiable_oddTheta.analyticAt z).meromorphicAt
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv

/-- The derivatives of `ζ` as functions on the torus. -/
theorem iterate_deriv_lift (k : ℕ) {z : ℂ} (hz : z ∉ periods.lattice) :
    deriv^[k + 1] thetaLogDeriv (lift (proj z)) = deriv^[k + 1] thetaLogDeriv z := by
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := z) (proj_lift (proj z)).symm
  rw [he]
  exact iterate_deriv_add (a := -(2 * π * I * b)) (fun w hw => by
    rw [thetaLogDeriv_add_int hw, sub_eq_add_neg]) k z hz

/-- They belong to `H⁰(Σ - Q)`. -/
theorem iterate_deriv_mem_functionsRegularAway (k : ℕ) (a : ℂ) :
    ((fun q => a * deriv^[k + 1] thetaLogDeriv (lift q) : SquareTorus → ℂ) :
      Germ (codiscrete SquareTorus) ℂ) ∈ RiemannSurface.functionsRegularAway 0 := by
  set f : SquareTorus → ℂ := fun q => a * deriv^[k + 1] thetaLogDeriv (lift q) with hf
  have h1 : ∀ z, f ∘ proj =ᶠ[𝓝[≠] z] fun z => a * deriv^[k + 1] thetaLogDeriv z := fun z => by
    filter_upwards [FloerAnalysis.PairFunction.eventually_notMem_lattice z] with w hw
    rw [Function.comp_apply, hf]
    exact congrArg (a * ·) (iterate_deriv_lift k hw)
  have h2 : ∀ z, MeromorphicAt (f ∘ proj) z := fun z =>
    ((MeromorphicAt.const a z).mul (meromorphicAt_iterate_deriv (k + 1) z)).congr (h1 z).symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 ≤ meromorphicOrderAt (f ∘ proj) 0 + (n : ℤ) := by
    cases meromorphicOrderAt (f ∘ proj) 0 with
    | top => exact ⟨0, by simp⟩
    | coe m =>
      have h : 0 ≤ m + ((-m).toNat : ℤ) := by omega
      exact ⟨(-m).toNat, by exact_mod_cast h⟩
  refine Submodule.mem_iSup_of_mem n ⟨f, rfl, fun P _ => ?_, fun P => ?_⟩
  · show MeromorphicAt (f ∘ (chartAt ℂ P).symm) (chartAt ℂ P P)
    rw [chartAt_symm]
    exact h2 _
  · rw [RiemannSurface.order, chartAt_symm]
    by_cases hP : P = 0
    · subst hP
      rw [chartAt_zero, Finsupp.single_eq_same]
      exact hn
    · have h3 : chartAt ℂ P P ∉ periods.lattice := fun h =>
        hP ((proj_chartAt_self P).symm.trans (mem_lattice_iff.1 h))
      have h4 : AnalyticAt ℂ (fun z => a * deriv^[k + 1] thetaLogDeriv z) (chartAt ℂ P P) :=
        analyticAt_const.mul (analyticAt_iterate_deriv h3 (k + 1))
      rw [Finsupp.single_eq_of_ne hP, meromorphicOrderAt_congr (h1 _)]
      simpa using h4.meromorphicOrderAt_nonneg

/-- **The expansions of the derivatives of `ζ`** are expansions of functions of `H⁰(Σ - Q)`. -/
theorem iterate_derivative_mem_laurentSubspace (hs : s ≠ 0) (h0 : c.point 0 = 0)
    (hc : ∀ w, (c.coord 0).symm w = proj (s * w))
    (hE : HasLaurentSeriesAt (fun w => thetaLogDeriv (s * w)) E 0) (k : ℕ) :
    (LaurentSeries.derivative ℂ)^[k + 1] E ∈ RiemannSurface.laurentSubspace c := by
  refine Submodule.subset_span ⟨fun q => s ^ (k + 1) * deriv^[k + 1] thetaLogDeriv (lift q),
    h0 ▸ iterate_deriv_mem_functionsRegularAway k _,
    Laurent.congr (Laurent.hasLaurentSeriesAt_iterate hE (k + 1)) ?_⟩
  filter_upwards [(tendsto_mul_nhdsNE hs).eventually
    (FloerAnalysis.PairFunction.eventually_notMem_lattice 0)] with w hw
  rw [iterate_deriv_comp_mul_left, Function.comp_apply, hc]
  exact congrArg (s ^ (k + 1) * ·) (iterate_deriv_lift k hw).symm

/-- So are the constants. -/
theorem single_zero_mem_laurentSubspace (d : ℂ) :
    HahnSeries.single 0 d ∈ RiemannSurface.laurentSubspace c := by
  refine Submodule.subset_span ⟨fun _ => d, Submodule.mem_iSup_of_mem 0 ⟨fun _ => d, rfl,
    fun P _ => MeromorphicAt.const d _, fun P => ?_⟩,
    Laurent.congr (Laurent.hasLaurentSeriesAt_single 0 d) ?_⟩
  · have h : 0 ≤ RiemannSurface.order (fun _ : SquareTorus => d) P :=
      (analyticAt_const (v := d)).meromorphicOrderAt_nonneg
    simpa using h
  · exact Eventually.of_forall fun w => by simp

/-- **The relation between the modes of the two cycles.** -/
theorem exists_eq_smul_add (hs : s ≠ 0) (h0 : c.point 0 = 0)
    (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) {F G : LaurentSeries ℂ}
    (hF : F ∈ RiemannSurface.integralCycleModes c intersection torusLoop (0, 1))
    (hG : G ∈ RiemannSurface.integralCycleModes c intersection torusLoop (1, 0)) :
    ∃ f ∈ RiemannSurface.laurentSubspace c, F = I • G + f + HahnSeries.single 1 s := by
  obtain ⟨E, hE, -⟩ := exists_hasLaurentSeriesAt_thetaLogDeriv hs
  obtain ⟨d, N, b, hb, rfl⟩ := isMode_of_mem_integralCycleModes hs h0 hc hE hF
  obtain ⟨d', N', b', hb', rfl⟩ := isMode_of_mem_integralCycleModes hs h0 hc hE hG
  have h1 : ∀ (N : ℕ) (b : ℕ → ℂ), ∃ f ∈ RiemannSurface.laurentSubspace c,
      ∑ k ∈ Finset.range (N + 1), b k • (LaurentSeries.derivative ℂ)^[k] E = b 0 • E + f :=
    fun N b => ⟨_, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (b (k + 1))
      (iterate_derivative_mem_laurentSubspace hs h0 hc hE k), by
        rw [Finset.sum_range_succ' _ N, add_comm]
        rfl⟩
  obtain ⟨f, hf, h2⟩ := h1 N b
  obtain ⟨f', hf', h3⟩ := h1 N' b'
  refine ⟨HahnSeries.single 0 (d - I * d') + f - I • f', sub_mem (add_mem
    (single_zero_mem_laurentSubspace _) hf) (Submodule.smul_mem _ _ hf'), ?_⟩
  have h4 : b 0 = I * b' 0 := by
    rw [hb, hb', period, period]
    push_cast
    ring
  have h5 : (HahnSeries.single 0 (d - I * d') : LaurentSeries ℂ) =
      HahnSeries.single 0 d - I • HahnSeries.single 0 d' := by
    ext n
    by_cases hn : n = 0 <;> simp [hn]
  rw [h2, h3, h4, h5]
  simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, map_zero, mul_smul]
  module

end ComplementaryLemmas.TorusState

end
