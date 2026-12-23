import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Sequences
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Thin tubes around closed curves

Let `Φ : ℝ × F → E` be a map that is `2π`-periodic in its first variable, to be thought of as a
parametrization of a neighbourhood of the closed curve `t ↦ Φ (t, 0)` by a bundle of discs.  This
file proves, by compactness of the circle, that such a map is injective (modulo the period) and
has invertible differential on a thin enough tube `ℝ × ball 0 ε`, as soon as this holds along the
curve itself, that two such tubes around disjoint closed curves are disjoint when thin enough, and
that a thin enough tube lies in a given neighbourhood of the curve.  A further
section records what is needed of the standard diffeomorphism of an inner product space onto a
ball in order to reparametrize such a thin tube by the whole of `ℝ × F`.

## A normal frame along a closed curve in `ℝ³`

The last part (namespace `NormalFrame`) provides the disc bundles to which this is applied.  For a
smooth curve `γ` in `ℝ³` there is a vector `v` that is parallel to no tangent vector of `γ`
(`NormalFrame.exists_forall_ne_smul_deriv`).  If moreover the velocity of `γ` vanishes nowhere,
the vectors `γ' t`, `v` and `γ' t × v` form a basis of `ℝ³` for every `t`
(`NormalFrame.eq_zero_of_combination_eq_zero`), so that `v` and `γ' × v` span a field of planes
transverse to the curve, and the disc bundle map
`NormalFrame.discMap γ v (t, z) = γ t + (re z) v + (im z) (γ' t × v)` has invertible differential
along the curve (`NormalFrame.exists_equiv_fderiv_discMap`).
-/

open Filter Topology

namespace ThinTube

/-- A map that is `2π`-periodic in its first variable is invariant under the translation of that
variable by any integer multiple of `2π`. -/
theorem apply_add_int_mul {X Y : Type*} {Φ : ℝ × X → Y}
    (hp : ∀ t x, Φ (t + 2 * Real.pi, x) = Φ (t, x))
    (t : ℝ) (m : ℤ) (x : X) : Φ (t + m * (2 * Real.pi), x) = Φ (t, x) := by
  have h : Function.Periodic (fun t => Φ (t, x)) (2 * Real.pi) := fun t => hp t x
  exact h.int_mul m t

/-- The differential of a map that is `2π`-periodic in its first variable is invariant under the
translation of that variable by any integer multiple of `2π`. -/
theorem fderiv_add_int_mul {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ × F → E}
    (hΦp : ∀ t x, Φ (t + 2 * Real.pi, x) = Φ (t, x)) (t : ℝ) (m : ℤ) (x : F) :
    fderiv ℝ Φ (t + m * (2 * Real.pi), x) = fderiv ℝ Φ (t, x) := by
  have h : (fun p : ℝ × F => Φ (p + (m * (2 * Real.pi), 0))) = Φ := by
    funext p
    have hp : p + ((m * (2 * Real.pi), 0) : ℝ × F) = (p.1 + m * (2 * Real.pi), p.2) := by
      ext <;> simp
    rw [hp]
    exact apply_add_int_mul hΦp p.1 m p.2
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (x := (t, x)) ((m * (2 * Real.pi), 0) : ℝ × F)
  rw [h] at h2
  simpa using h2.symm

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E]

/-- Every real number differs from a number in `[0, 2π)` by an integer multiple of `2π`. -/
theorem exists_mem_Ico_add_int_mul (s : ℝ) :
    ∃ s' ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ m : ℤ, s = s' + m * (2 * Real.pi) := by
  refine ⟨toIcoMod Real.two_pi_pos 0 s, ?_, toIcoDiv Real.two_pi_pos 0 s, ?_⟩
  · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 s
  · have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
    rw [zsmul_eq_mul] at h
    exact h.symm

/-- Compactness step: if for every `ε > 0` some pair of points `(s, x)`, `(t, y)` with
`s, t ∈ [0, 2π)` and `‖x‖, ‖y‖ < ε` satisfies a relation `R`, then some sequence of pairs
satisfying `R` converges to a pair of points `(s₀, 0)`, `(t₀, 0)`. -/
theorem exists_seq_tendsto (R : ℝ × F → ℝ × F → Prop)
    (h : ∀ ε > 0, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ x y : F, ‖x‖ < ε ∧ ‖y‖ < ε ∧ R (s, x) (t, y)) :
    ∃ s₀ t₀ : ℝ, ∃ u : ℕ → (ℝ × F) × (ℝ × F),
      Tendsto u atTop (𝓝 ((s₀, 0), (t₀, 0))) ∧ ∀ k, R (u k).1 (u k).2 := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose s hs t ht x y hx hy hR using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (hpos k)
  let K : Set (ℝ × F) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall (0 : F) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 1)
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hmem : ∀ k, ((s k, x k), (t k, y k)) ∈ K ×ˢ K := fun k =>
    ⟨⟨Set.Ico_subset_Icc_self (hs k), by
        simpa [Metric.mem_closedBall] using ((hx k).le.trans (hle k))⟩,
      ⟨Set.Ico_subset_Icc_self (ht k), by
        simpa [Metric.mem_closedBall] using ((hy k).le.trans (hle k))⟩⟩
  obtain ⟨⟨⟨s₀, x₀⟩, ⟨t₀, y₀⟩⟩, -, φ, hφ, hlim⟩ := (hK.prod hK).tendsto_subseq hmem
  have hzero : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hx₀ : x₀ = 0 := by
    have h1 : Tendsto (fun k => x (φ k)) atTop (𝓝 x₀) :=
      ((continuous_snd.comp continuous_fst).tendsto _).comp hlim
    have h2 : Tendsto (fun k => x (φ k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (hx (φ k)).le) hzero
    exact tendsto_nhds_unique h1 h2
  have hy₀ : y₀ = 0 := by
    have h1 : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
    have h2 : Tendsto (fun k => y (φ k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => (hy (φ k)).le) hzero
    exact tendsto_nhds_unique h1 h2
  subst hx₀ hy₀
  exact ⟨s₀, t₀, fun k => ((s (φ k), x (φ k)), (t (φ k), y (φ k))), hlim, fun k => hR (φ k)⟩

/-- Two tubes around disjoint closed curves are disjoint when thin enough: if `Φ` and `Ψ` are
continuous and `2π`-periodic in the first variable and the curves `Φ (·, 0)` and `Ψ (·, 0)` do not
meet, then `Φ (s, x) ≠ Ψ (t, y)` whenever `‖x‖, ‖y‖ < ε`, for some `ε > 0`. -/
theorem exists_pos_forall_ne {Φ Ψ : ℝ × F → E} (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (hΦp : ∀ t x, Φ (t + 2 * Real.pi, x) = Φ (t, x))
    (hΨp : ∀ t x, Ψ (t + 2 * Real.pi, x) = Ψ (t, x)) (h : ∀ s t, Φ (s, 0) ≠ Ψ (t, 0)) :
    ∃ ε > 0, ∀ s t x y, ‖x‖ < ε → ‖y‖ < ε → Φ (s, x) ≠ Ψ (t, y) := by
  by_contra hcon
  push Not at hcon
  have hbad : ∀ ε > 0, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ x y : F, ‖x‖ < ε ∧ ‖y‖ < ε ∧ Φ (s, x) = Ψ (t, y) := by
    intro ε hε
    obtain ⟨s, t, x, y, hx, hy, heq⟩ := hcon ε hε
    obtain ⟨s', hs', m, rfl⟩ := exists_mem_Ico_add_int_mul s
    obtain ⟨t', ht', m', rfl⟩ := exists_mem_Ico_add_int_mul t
    refine ⟨s', hs', t', ht', x, y, hx, hy, ?_⟩
    rw [← apply_add_int_mul hΦp s' m x, ← apply_add_int_mul hΨp t' m' y]
    exact heq
  obtain ⟨s₀, t₀, u, hu, hR⟩ := exists_seq_tendsto (fun p q => Φ p = Ψ q) hbad
  have h1 : Tendsto (fun k => Φ (u k).1) atTop (𝓝 (Φ (s₀, 0))) :=
    ((hΦ.comp continuous_fst).tendsto _).comp hu
  have h2 : Tendsto (fun k => Ψ (u k).2) atTop (𝓝 (Ψ (t₀, 0))) :=
    ((hΨ.comp continuous_snd).tendsto _).comp hu
  have h3 : (fun k => Φ (u k).1) = fun k => Ψ (u k).2 := funext hR
  rw [h3] at h1
  exact h s₀ t₀ (tendsto_nhds_unique h1 h2)

/-- A thin enough tube around a closed curve lies in a given neighbourhood of the curve: if `Φ`
is continuous and `2π`-periodic in the first variable and the curve `t ↦ Φ (t, 0)` lies in the
open set `U`, then for some `ε > 0` all the points `Φ (t, x)` with `‖x‖ < ε` lie in `U`. -/
theorem exists_pos_forall_mem {Φ : ℝ × F → E} (hΦ : Continuous Φ)
    (hΦp : ∀ t x, Φ (t + 2 * Real.pi, x) = Φ (t, x)) {U : Set E} (hU : IsOpen U)
    (h : ∀ t, Φ (t, 0) ∈ U) : ∃ ε > 0, ∀ t x, ‖x‖ < ε → Φ (t, x) ∈ U := by
  by_contra hcon
  push Not at hcon
  have hbad : ∀ ε > 0, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ x y : F, ‖x‖ < ε ∧ ‖y‖ < ε ∧ Φ (s, x) ∉ U := by
    intro ε hε
    obtain ⟨t, x, hx, hne⟩ := hcon ε hε
    obtain ⟨t', ht', m, rfl⟩ := exists_mem_Ico_add_int_mul t
    refine ⟨t', ht', t', ht', x, x, hx, hx, ?_⟩
    rw [← apply_add_int_mul hΦp t' m x]
    exact hne
  obtain ⟨s₀, t₀, u, hu, hR⟩ := exists_seq_tendsto (fun p _ => Φ p ∉ U) hbad
  have h1 : Tendsto (fun k => Φ (u k).1) atTop (𝓝 (Φ (s₀, 0))) :=
    ((hΦ.comp continuous_fst).tendsto _).comp hu
  obtain ⟨k, hk⟩ := (h1.eventually (hU.mem_nhds (h s₀))).exists
  exact hR k hk

variable [NormedSpace ℝ E]

/-- A thin tube around a closed curve is embedded: let `Φ` be continuously differentiable and
`2π`-periodic in the first variable, with invertible differential at the points `(t, 0)`, and
suppose the curve `t ↦ Φ (t, 0)` is injective modulo `2π`.  Then for some `ε > 0` the restriction
of `Φ` to the points `(t, x)` with `‖x‖ < ε` is injective modulo `2π` in the first variable. -/
theorem exists_pos_forall_eq_imp {Φ : ℝ × F → E} (hΦ : ContDiff ℝ 1 Φ)
    (hΦp : ∀ t x, Φ (t + 2 * Real.pi, x) = Φ (t, x))
    (hinv : ∀ t, ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ Φ (t, 0))
    (hcore : ∀ s t, Φ (s, 0) = Φ (t, 0) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ ε > 0, ∀ s t x y, ‖x‖ < ε → ‖y‖ < ε → Φ (s, x) = Φ (t, y) →
      x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  by_contra hcon
  push Not at hcon
  have hbad : ∀ ε > 0, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ x y : F, ‖x‖ < ε ∧ ‖y‖ < ε ∧ (Φ (s, x) = Φ (t, y) ∧
        ¬ (x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))) := by
    intro ε hε
    obtain ⟨s, t, x, y, hx, hy, heq, hne⟩ := hcon ε hε
    obtain ⟨s', hs', m, rfl⟩ := exists_mem_Ico_add_int_mul s
    obtain ⟨t', ht', m', rfl⟩ := exists_mem_Ico_add_int_mul t
    refine ⟨s', hs', t', ht', x, y, hx, hy, ?_, ?_⟩
    · rw [← apply_add_int_mul hΦp s' m x, ← apply_add_int_mul hΦp t' m' y]
      exact heq
    · rintro ⟨hxy, k, hk⟩
      refine hne hxy (k + m - m') ?_
      push_cast
      linarith
  obtain ⟨s₀, t₀, u, hu, hR⟩ := exists_seq_tendsto
    (fun p q => Φ p = Φ q ∧ ¬ (p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi))) hbad
  -- the limit points lie on the curve and have the same image
  have h1 : Tendsto (fun k => Φ (u k).1) atTop (𝓝 (Φ (s₀, 0))) :=
    ((hΦ.continuous.comp continuous_fst).tendsto _).comp hu
  have h2 : Tendsto (fun k => Φ (u k).2) atTop (𝓝 (Φ (t₀, 0))) :=
    ((hΦ.continuous.comp continuous_snd).tendsto _).comp hu
  have h3 : (fun k => Φ (u k).1) = fun k => Φ (u k).2 := funext fun k => (hR k).1
  rw [h3] at h1
  obtain ⟨m, hm⟩ := hcore s₀ t₀ (tendsto_nhds_unique h1 h2)
  -- local injectivity at `(s₀, 0)`
  obtain ⟨e, he⟩ := hinv s₀
  have hstrict : HasStrictFDerivAt Φ (e : ℝ × F →L[ℝ] E) (s₀, 0) := by
    rw [he]
    exact hΦ.hasStrictFDerivAt (by norm_num)
  have hU : (hstrict.toOpenPartialHomeomorph Φ).source ∈ 𝓝 ((s₀, (0 : F))) :=
    (hstrict.toOpenPartialHomeomorph Φ).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source
  have hinj : Set.InjOn Φ (hstrict.toOpenPartialHomeomorph Φ).source := by
    have := (hstrict.toOpenPartialHomeomorph Φ).injOn
    rwa [hstrict.toOpenPartialHomeomorph_coe] at this
  -- both sequences, the second one shifted by `m` periods, converge to `(s₀, 0)`
  have hu1 : Tendsto (fun k => (u k).1) atTop (𝓝 (s₀, 0)) := (continuous_fst.tendsto _).comp hu
  have hu2 : Tendsto (fun k => ((u k).2.1 + m * (2 * Real.pi), (u k).2.2)) atTop
      (𝓝 (s₀, (0 : F))) := by
    have hc : Continuous fun p : (ℝ × F) × (ℝ × F) => (p.2.1 + m * (2 * Real.pi), p.2.2) := by
      fun_prop
    have hlim := (hc.tendsto ((s₀, 0), (t₀, 0))).comp hu
    have hs₀ : t₀ + m * (2 * Real.pi) = s₀ := by linarith
    simp only [hs₀] at hlim
    exact hlim
  obtain ⟨k, hk1, hk2⟩ := ((hu1.eventually hU).and (hu2.eventually hU)).exists
  have heq : Φ (u k).1 = Φ ((u k).2.1 + m * (2 * Real.pi), (u k).2.2) := by
    rw [apply_add_int_mul hΦp]
    exact (hR k).1
  have hpt := hinj hk1 hk2 heq
  refine (hR k).2 ⟨?_, m, ?_⟩
  · have hsnd : (u k).1.2 = ((u k).2.1 + m * (2 * Real.pi), (u k).2.2).2 :=
      congrArg Prod.snd hpt
    exact hsnd
  · have hfst : (u k).1.1 = ((u k).2.1 + m * (2 * Real.pi), (u k).2.2).1 :=
      congrArg Prod.fst hpt
    have hfst' : (u k).1.1 = (u k).2.1 + m * (2 * Real.pi) := hfst
    linarith

/-- The differential of a thin tube around a closed curve is invertible: if `Φ` is continuously
differentiable and `2π`-periodic in the first variable, with invertible differential at the points
`(t, 0)`, then for some `ε > 0` the differential of `Φ` is invertible at all points `(t, x)` with
`‖x‖ < ε`. -/
theorem exists_pos_forall_fderiv_invertible {Φ : ℝ × F → E} (hΦ : ContDiff ℝ 1 Φ)
    (hΦp : ∀ t x, Φ (t + 2 * Real.pi, x) = Φ (t, x))
    (hinv : ∀ t, ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ Φ (t, 0)) :
    ∃ ε > 0, ∀ t x, ‖x‖ < ε → ∃ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) = fderiv ℝ Φ (t, x) := by
  by_contra hcon
  push Not at hcon
  have hbad : ∀ ε > 0, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ x y : F, ‖x‖ < ε ∧ ‖y‖ < ε ∧
        ∀ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) ≠ fderiv ℝ Φ (s, x) := by
    intro ε hε
    obtain ⟨t, x, hx, hne⟩ := hcon ε hε
    obtain ⟨t', ht', m, rfl⟩ := exists_mem_Ico_add_int_mul t
    refine ⟨t', ht', t', ht', x, x, hx, hx, ?_⟩
    rw [← fderiv_add_int_mul hΦp t' m x]
    exact hne
  obtain ⟨s₀, t₀, u, hu, hR⟩ := exists_seq_tendsto
    (fun p _ => ∀ e : (ℝ × F) ≃L[ℝ] E, (e : ℝ × F →L[ℝ] E) ≠ fderiv ℝ Φ p) hbad
  have hu1 : Tendsto (fun k => (u k).1) atTop (𝓝 (s₀, 0)) := (continuous_fst.tendsto _).comp hu
  have hcont : Continuous fun p : ℝ × F => fderiv ℝ Φ p := hΦ.continuous_fderiv (by norm_num)
  have hopen : IsOpen ((fun p : ℝ × F => fderiv ℝ Φ p) ⁻¹'
      Set.range ((↑) : ((ℝ × F) ≃L[ℝ] E) → (ℝ × F) →L[ℝ] E)) :=
    ContinuousLinearEquiv.isOpen.preimage hcont
  have hmem : ((s₀, (0 : F)) : ℝ × F) ∈ (fun p : ℝ × F => fderiv ℝ Φ p) ⁻¹'
      Set.range ((↑) : ((ℝ × F) ≃L[ℝ] E) → (ℝ × F) →L[ℝ] E) := hinv s₀
  obtain ⟨k, e, he⟩ := (hu1.eventually (hopen.mem_nhds hmem)).exists
  exact hR k e he

section UnivBall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : V} {r : ℝ}

/-- The standard diffeomorphism of an inner product space onto the ball of centre `c` and radius
`r > 0` takes its values in that ball. -/
theorem univBall_mem_ball (hr : 0 < r) (w : V) :
    OpenPartialHomeomorph.univBall c r w ∈ Metric.ball c r := by
  have h := (OpenPartialHomeomorph.univBall c r).map_source (x := w) (by simp)
  rwa [OpenPartialHomeomorph.univBall_target c hr] at h

/-- The standard diffeomorphism of an inner product space onto a ball is injective. -/
theorem injective_univBall : Function.Injective (OpenPartialHomeomorph.univBall c r) :=
  fun _ _ h => (OpenPartialHomeomorph.univBall c r).injOn (by simp) (by simp) h

/-- The differential of the standard diffeomorphism of an inner product space onto a ball of
positive radius is injective at every point. -/
theorem injective_fderiv_univBall (hr : 0 < r) (w : V) :
    Function.Injective (fderiv ℝ (OpenPartialHomeomorph.univBall c r) w) := by
  set ψ := OpenPartialHomeomorph.univBall c r with hψ
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ w) w :=
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by norm_num)
      w).hasFDerivAt
  have hφd : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (ψ w)) (ψ w) :=
    (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (univBall_mem_ball hr w))).differentiableAt
        (by norm_num)).hasFDerivAt
  have hcomp : HasFDerivAt (ψ.symm ∘ ψ) ((fderiv ℝ ψ.symm (ψ w)).comp (fderiv ℝ ψ w)) w :=
    hφd.comp w hψd
  have hid : ψ.symm ∘ ψ = id := funext fun x => ψ.left_inv (by simp [hψ])
  rw [hid] at hcomp
  have h1 : (fderiv ℝ ψ.symm (ψ w)).comp (fderiv ℝ ψ w) = ContinuousLinearMap.id ℝ V :=
    hcomp.unique (hasFDerivAt_id w)
  have h2 : ∀ x, fderiv ℝ ψ.symm (ψ w) (fderiv ℝ ψ w x) = x := fun x =>
    congrArg (fun f : V →L[ℝ] V => f x) h1
  intro a b hab
  rw [← h2 a, ← h2 b, hab]

end UnivBall

end ThinTube

open scoped ContDiff
open Module

namespace NormalFrame

/-- The continuous linear map `a ↦ a × v` of `ℝ³`, for a fixed vector `v`. -/
noncomputable def crossRight (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    ((LinearMap.toContinuousLinearMap
        (crossProduct.flip (EuclideanSpace.equiv (Fin 3) ℝ v))).comp
      (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)))

/-- In coordinates, `crossRight v a` is the cross product of `a` and `v`. -/
theorem equiv_crossRight (v a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.equiv (Fin 3) ℝ (crossRight v a) =
      crossProduct (EuclideanSpace.equiv (Fin 3) ℝ a) (EuclideanSpace.equiv (Fin 3) ℝ v) :=
  rfl

/-- If `a ≠ 0` and `v` is not a multiple of `a`, then `a`, `v` and `a × v` are linearly
independent. -/
theorem eq_zero_of_combination_eq_zero {a v : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0)
    (hav : ∀ r : ℝ, v ≠ r • a) {α x y : ℝ} (h : α • a + x • v + y • crossRight v a = 0) :
    α = 0 ∧ x = 0 ∧ y = 0 := by
  set e := EuclideanSpace.equiv (Fin 3) ℝ with he
  have hind : LinearIndependent ℝ ![e a, e v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : s • a + t • v = 0 := by
      apply e.injective
      simpa using hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, smul_eq_zero] at hst'
      exact ⟨hst'.resolve_right ha, rfl⟩
    · exfalso
      apply hav (-(s / t))
      have h1 : t • v = -(s • a) := eq_neg_of_add_eq_zero_right hst'
      have h2 : v = t⁻¹ • (t • v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [h2, h1, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  have hc : crossProduct (e a) (e v) ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.2 hind
  have h' : α • e a + x • e v + y • crossProduct (e a) (e v) = 0 := by
    have h1 := congrArg e h
    simp only [map_add, map_smul, map_zero] at h1
    rw [equiv_crossRight] at h1
    exact h1
  have hy : y = 0 := by
    have hdot := congrArg (fun w => dotProduct w (crossProduct (e a) (e v))) h'
    simp only [add_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self, mul_zero,
      zero_add, zero_dotProduct, smul_eq_mul] at hdot
    rcases mul_eq_zero.1 hdot with h0 | h0
    · exact h0
    · exact absurd (dotProduct_self_eq_zero.1 h0) hc
  subst hy
  have h'' : α • e a + x • e v = 0 := by simpa using h'
  have := (LinearIndependent.pair_iff.1 hind) α x h''
  exact ⟨this.1, this.2, rfl⟩

/-- A continuously differentiable path of vectors of `ℝ³` misses a direction: there is a vector
`m` which is not a multiple of any vector of the path. -/
theorem exists_forall_ne_smul {w : ℝ → EuclideanSpace ℝ (Fin 3)} (hw : ContDiff ℝ 1 w) :
    ∃ m : EuclideanSpace ℝ (Fin 3), ∀ r t : ℝ, m ≠ r • w t := by
  have hg : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • w p.2 :=
    ContDiff.smul contDiff_fst (hw.comp contDiff_snd)
  have hfin : finrank ℝ (ℝ × ℝ) < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  obtain ⟨m, hm⟩ := (hg.dense_compl_range_of_finrank_lt_finrank hfin).nonempty
  exact ⟨m, fun r t h => hm ⟨(r, t), h.symm⟩⟩

/-- A smooth curve in `ℝ³` has a direction parallel to no tangent vector: there is a vector `v`
which is not a multiple of any velocity vector of the curve. -/
theorem exists_forall_ne_smul_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ∀ r t : ℝ, v ≠ r • deriv γ t :=
  exists_forall_ne_smul ((contDiff_infty_iff_deriv.1 hγ).2.of_le (by norm_cast))

/-- The disc bundle map of a curve `γ` in `ℝ³` and a vector `v`: the point `(t, z)` goes to
`γ t + (re z) v + (im z) (γ' t × v)`.  When `v` is parallel to no tangent of `γ`, this
parametrizes a neighbourhood of the curve by the discs spanned by `v` and `γ' t × v`. -/
noncomputable def discMap (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))
    (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  γ p.1 + p.2.re • v + p.2.im • crossRight v (deriv γ p.1)

/-- The disc bundle map restricts to the curve on the zero section. -/
theorem discMap_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    discMap γ v (t, 0) = γ t := by
  simp [discMap]

/-- The disc bundle map of a smooth curve is smooth. -/
theorem contDiff_discMap {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (v : EuclideanSpace ℝ (Fin 3)) : ContDiff ℝ ∞ (discMap γ v) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact ((hγ.comp contDiff_fst).add (hre.smul contDiff_const)).add
    (him.smul ((crossRight v).contDiff.comp (hd.comp contDiff_fst)))

/-- The disc bundle map of a `2π`-periodic curve is `2π`-periodic in the first variable. -/
theorem discMap_add_two_pi {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : Function.Periodic γ (2 * Real.pi)) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (z : ℂ) :
    discMap γ v (t + 2 * Real.pi, z) = discMap γ v (t, z) := by
  have hd : deriv γ (t + 2 * Real.pi) = deriv γ t := by
    have h1 : (fun x => γ (x + 2 * Real.pi)) = γ := funext hper
    have h2 := deriv_comp_add_const γ (2 * Real.pi) t
    rw [h1] at h2
    exact h2.symm
  simp only [discMap, hd, hper t]

/-- The differential of the disc bundle map at a point `(t, 0)` of the zero section sends
`(α, ζ)` to `α γ' t + (re ζ) v + (im ζ) (γ' t × v)`. -/
theorem hasFDerivAt_discMap_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasFDerivAt (discMap γ v)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv γ t) +
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight v +
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
          (crossRight v (deriv γ t))) (t, 0) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hγt : HasFDerivAt γ (fderiv ℝ γ t) (((t, 0) : ℝ × ℂ).1) :=
    (hγ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (γ ∘ Prod.fst) ((fderiv ℝ γ t).comp (ContinuousLinearMap.fst ℝ ℝ ℂ))
      ((t, 0) : ℝ × ℂ) :=
    hγt.comp ((t, 0) : ℝ × ℂ) (hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℂ)))
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) (hasFDerivAt_snd (p := ((t, 0) : ℝ × ℂ)))
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) (hasFDerivAt_snd (p := ((t, 0) : ℝ × ℂ)))
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => p.2.re • v)
      ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight v) (t, 0) :=
    hre.smul_const v
  have hN : DifferentiableAt ℝ (fun p : ℝ × ℂ => crossRight v (deriv γ p.1)) (t, 0) :=
    (((crossRight v).contDiff.comp (hd.comp contDiff_fst)).differentiable
      (by simp)).differentiableAt
  have h3 := him.smul hN.hasFDerivAt
  have h4 : HasFDerivAt (discMap γ v) _ (t, 0) := (h1.add h2).add h3
  refine h4.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  simp [fderiv_eq_smul_deriv]

/-- If the velocity of `γ` at `t` is not zero and `v` is not parallel to it, the differential of
the disc bundle map at the point `(t, 0)` of the zero section is invertible. -/
theorem exists_equiv_fderiv_discMap {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h0 : deriv γ t ≠ 0)
    (hv : ∀ r : ℝ, v ≠ r • deriv γ t) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (discMap γ v) (t, 0) := by
  rw [(hasFDerivAt_discMap_zero hγ v t).fderiv]
  set D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv γ t) +
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight v +
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
        (crossRight v (deriv γ t)) with hD
  have hinj : Function.Injective (D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : p.1 • deriv γ t + p.2.re • v + p.2.im • crossRight v (deriv γ t) = 0 := by
      simpa [hD] using hp
    obtain ⟨h1, h2, h3⟩ := eq_zero_of_combination_eq_zero h0 hv hp'
    exact Prod.ext h1 (Complex.ext h2 h3)
  have hfin : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  exact ⟨(LinearMap.linearEquivOfInjective (D : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
    hfin).toContinuousLinearEquiv, ContinuousLinearMap.ext fun p => rfl⟩

end NormalFrame
