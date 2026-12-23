/-
Observables that no smaller ball carries, detected by cycles.
-/
import Canon.FieldTheory.BV.ObservablesAlgebra
import Canon.FieldTheory.TranslationAction
import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Canon.Lemmas.FieldTheory.BV.Euclidean.Estimate

/-!
# Observables that no smaller ball carries

Arrays of fields on which every exact observable vanishes give functions on the cohomology of the
observables. If a sequence of them fades on a ball while the values of a closed observable on a
larger ball stay above one, then that observable is not cohomologous to one on the smaller ball,
since an observable there is bounded by finitely many derivatives of its argument.

## Main definitions

* `BVTheory.LInfinityTheory.FadingCycles`: such arrays and such an observable.

## Main results

* `BVTheory.LInfinityTheory.FadingCycles.not_isLocallyConstantOnBalls`: the criterion.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace Set Filter Metric

noncomputable section

namespace BVTheory

variable {n : ℕ}

/-- A functional with compact support in an open set tends to zero on arrays that do so there with
all their derivatives. -/
theorem IsDistribution.tendsto_zero {k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
    {F : Functional E k} (hF : IsDistribution F) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hFU : HasCompactSupportIn F U) {W : ℕ → Kernel E k}
    (hW : ∀ j, IsSmoothKernel (W j))
    (h : ∀ L ⊆ univ.pi fun _ => U, IsCompact L → ∀ (i : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ j in atTop, ∀ x ∈ L, ‖iteratedFDeriv ℝ i (W j) x‖ ≤ ε) :
    Tendsto (fun j => F (W j)) atTop (𝓝 0) := by
  obtain ⟨C, hCU, hC, hFC⟩ := hFU
  have hc : IsCompact (distSupport F) :=
    (isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport _) hFC
  obtain ⟨L, hL, hLU, N, K, hK, hb⟩ := hF.exists_bound hc (isOpen_set_pi finite_univ fun _ _ => hU)
    (hFC.trans (pi_mono fun _ _ => hCU))
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hev : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (N + 1), ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (W j) x‖ ≤ ε / (K + 1) / 2 :=
    (eventually_all_finset _).2 fun i _ => h L hLU hL i _ (by positivity)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  refine ⟨j₀, fun j hj => ?_⟩
  have := hb (W j) (hW j) (ε / (K + 1) / 2) (by positivity) fun i hi x hx =>
    hj₀ j hj.le i (Finset.mem_range.2 (by omega)) x hx
  rw [dist_zero_right, Real.norm_eq_abs]
  refine this.trans_lt ?_
  rw [div_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

namespace LInfinityTheory

/-- **Fading cycles**: arrays of fields on which exact observables vanish and which fade on the unit
ball, and a closed observable on the ball of radius two that is at least one on them. -/
structure FadingCycles (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))) where
  /-- The degree of the observable. -/
  degree : ℤ
  /-- The number of arguments. -/
  arity : ℕ
  /-- The arrays of fields. -/
  array : ℕ → Kernel T.bundle arity
  /-- The observable. -/
  observable : Jet T.bundle
  isSmoothKernel : ∀ j, IsSmoothKernel (array j)
  ceDifferential_array : ∀ j B, IsClassicalObservable (ball 0 2) (degree - 1) B →
    T.ceDifferential B arity (array j) = 0
  fades : ∀ L ⊆ univ.pi fun _ => ball 0 1, IsCompact L → ∀ (i : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ j in atTop, ∀ x ∈ L, ‖iteratedFDeriv ℝ i (array j) x‖ ≤ ε
  isClassicalObservable : IsClassicalObservable (ball 0 2) degree observable
  ceDifferential_observable : T.ceDifferential observable = 0
  one_le : ∀ j, 1 ≤ observable arity (array j)

/-- **The observables of a theory with fading cycles are not locally constant**: no observable on
the unit ball is cohomologous to the given one. -/
theorem FadingCycles.not_isLocallyConstantOnBalls
    {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))} (c : T.FadingCycles)
    {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} (hF : T.IsObservablesAlgebra F e) :
    ¬F.IsLocallyConstantOnBalls := by
  intro h
  let p := c.degree
  have hle : (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) ≤
      ⟨ball 0 2, isOpen_ball⟩ := ball_subset_ball one_le_two
  have hq := h 0 0 1 2 one_pos two_pos hle
  rw [CochainComplex.quasiIso_iff_relativeBoundary] at hq
  obtain ⟨y, hy⟩ := (hF.range_eq ⟨_, isOpen_ball⟩ p).superset c.isClassicalObservable
  obtain ⟨x', y', -, h'⟩ := hq (p - 1) p (p + 1) (p + 1 + 1) (by omega) rfl rfl 0 y (map_zero _) (by
    rw [map_zero, zero_add]
    exact hF.injective _ _ (by rw [hF.map_d, hy, c.ceDifferential_observable, map_zero]))
  have hx' : IsClassicalObservable (ball 0 1) p (e _ p x') := (hF.range_eq _ p).subset ⟨x', rfl⟩
  have hy' : IsClassicalObservable (ball 0 2) (p - 1) (e _ _ y') :=
    (hF.range_eq _ _).subset ⟨y', rfl⟩
  have key : ∀ j, 1 ≤ e _ p x' c.arity (c.array j) := fun j => by
    have h1 := congrArg (e _ p) h'
    rw [map_add, hF.map_extend, hy] at h1
    have h2 : ∀ (q : ℤ) (hq : p - 1 + 1 = q),
        e _ q ((F.obj _).d (p - 1) q y') = T.ceDifferential (e _ _ y') := by
      rintro _ rfl
      exact hF.map_d _ _ _
    rw [h2 p (by omega)] at h1
    have h3 := c.one_le j
    rwa [← h1, Pi.add_apply, Pi.add_apply, c.ceDifferential_array j _ hy', add_zero] at h3
  exact zero_lt_one.not_ge (ge_of_tendsto' ((hx'.isDistribution _).tendsto_zero isOpen_ball
    (hx'.hasCompactSupportIn _) c.isSmoothKernel c.fades) key)

end LInfinityTheory

end BVTheory
