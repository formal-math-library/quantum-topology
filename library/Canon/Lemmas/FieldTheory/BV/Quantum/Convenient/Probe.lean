/-
Forms along sequences that detect supports of quantum observables.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Vanishing

/-!
# The values of quantum observables on probes

A probe is a sequence of parametrices and test kernels that leaves every place where an
observable on an open may be supported; probes are the forms that detect the bornology of the
observables.  When the coefficients of a set of series have their supports in compact subsets of an open for all
parametrices that are small over a compact set, the terms of each probe vanish from some index on,
uniformly on the set.  So the values are linear there, and probes with one term separate series.

## Main definitions and results

* `BVTheory.ObservableProbe`, `BVTheory.ObservableProbe.eval`: probes and their values.
* `BVTheory.HasSupportsOverCompacts.exists_forall_eq_zero`: the terms of a probe end as zero.
* `BVTheory.ObservableProbe.eval_add`, `BVTheory.ObservableProbe.eval_smul`: linearity.
* `BVTheory.ObservableProbe.single`: the probe with one term.
-/

open scoped Manifold ContDiff
open MeasureTheory Filter Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {U : Set M}
  {B B' : Set (QuantumSeries G)} {O O' : QuantumSeries G}

/-- An order and a degree, and a sequence of parametrices and test kernels which, where the
kernel is not zero, shrinks over every compact set and leaves the `k`-th power of every compact
subset of `U`. -/
structure ObservableProbe (G : GaugeFixing T) (U : Set M) where
  /-- The order in `ħ` and the polynomial degree. -/
  index : ℕ × ℕ
  /-- The parametrices. -/
  parametrix : ℕ → Parametrix G
  /-- The kernels. -/
  kernel : ℕ → Kernel T.bundle index.2
  /-- The kernels are test kernels. -/
  isTestKernel : ∀ j, IsTestKernel (kernel j)
  /-- The kernels end as zero or leave the supports allowed for small parametrices. -/
  eventually_leaves : ∀ (W : Set (Fin 2 → M)) (K C : Set M), IsDiagonalNhd W → IsCompact K →
    C ⊆ U → IsCompact C → ∀ᶠ j in atTop, kernel j = 0 ∨
      (distSupport (parametrix j).1 ∩ {x | x 0 ∈ K} ⊆ W ∧
        Disjoint (tsupport (kernel j)) (Set.univ.pi fun _ => C))

/-- The value of a probe on a series: the sum of the coefficients at the parametrices, evaluated
on the kernels, and zero where that sum is not finite. -/
def ObservableProbe.eval {U : Set M} (q : ObservableProbe G U) (O : QuantumSeries G) : ℝ :=
  ∑ᶠ j, O q.index (q.parametrix j) (q.kernel j)

/-- **The terms of a probe end as zero**, uniformly on a set with supports over compacts. -/
theorem HasSupportsOverCompacts.exists_forall_eq_zero (h : HasSupportsOverCompacts U B)
    (hB : ∀ O ∈ B, ∀ a Φ, IsDistribution (O a Φ)) (q : ObservableProbe G U) :
    ∃ N, ∀ O ∈ B, ∀ j ≥ N, O q.index (q.parametrix j) (q.kernel j) = 0 := by
  obtain ⟨C, hCU, hC, W, K, hW, hK, hs⟩ := h q.index
  obtain ⟨N, hN⟩ := eventually_atTop.1 (q.eventually_leaves W K C hW hK hCU hC)
  refine ⟨N, fun O hO j hj => ?_⟩
  rcases hN j hj with h0 | ⟨hsmall, hdisj⟩
  · rw [h0]
    exact (hB O hO _ _).map_zero
  · exact (hB O hO _ _).apply_eq_zero_of_disjoint (hdisj.mono_right (hs O hO _ hsmall))

namespace ObservableProbe

variable (q : ObservableProbe G U)

/-- The value is a finite sum when the terms end as zero. -/
theorem eval_eq_sum {N : ℕ} (h : ∀ j ≥ N, O q.index (q.parametrix j) (q.kernel j) = 0) :
    q.eval O = ∑ j ∈ Finset.range N, O q.index (q.parametrix j) (q.kernel j) :=
  finsum_eq_sum_of_support_subset _ fun j hj =>
    Finset.mem_coe.2 (Finset.mem_range.2 (lt_of_not_ge fun hN => hj (h j hN)))

/-- The values are additive. -/
theorem eval_add (hO : HasSupportsOverCompacts U ({O, O'} : Set (QuantumSeries G)))
    (hd : ∀ a Φ, IsDistribution (O a Φ)) (hd' : ∀ a Φ, IsDistribution (O' a Φ)) :
    q.eval (O + O') = q.eval O + q.eval O' := by
  obtain ⟨N, hN⟩ := hO.exists_forall_eq_zero
    (by rintro P (rfl | rfl); exacts [hd, hd']) q
  have h1 := hN O (mem_insert _ _)
  have h2 := hN O' (mem_insert_of_mem _ rfl)
  rw [q.eval_eq_sum h1, q.eval_eq_sum h2, q.eval_eq_sum (O := O + O') (N := N) fun j hj =>
    (show _ + _ = (0 : ℝ) by rw [h1 j hj, h2 j hj, add_zero]), ← Finset.sum_add_distrib]
  rfl

/-- The values commute with scalars. -/
theorem eval_smul (c : ℝ) (hO : HasSupportsOverCompacts U ({O} : Set (QuantumSeries G)))
    (hd : ∀ a Φ, IsDistribution (O a Φ)) : q.eval (c • O) = c * q.eval O := by
  obtain ⟨N, hN⟩ := hO.exists_forall_eq_zero (by rintro P rfl; exact hd) q
  rw [q.eval_eq_sum (hN O rfl), q.eval_eq_sum (O := c • O) (N := N) fun j hj =>
    (show c * _ = (0 : ℝ) by rw [hN O rfl j hj, mul_zero]), Finset.mul_sum]
  rfl

/-- The probe with the one term `w` at the parametrix `Φ`. -/
def single (U : Set M) (a : ℕ × ℕ) (Φ : Parametrix G) (w : Kernel T.bundle a.2)
    (hw : IsTestKernel w) : ObservableProbe G U where
  index := a
  parametrix _ := Φ
  kernel j := if j = 0 then w else 0
  isTestKernel j := by
    split_ifs
    exacts [hw, ⟨isSmoothKernel_zero, HasCompactSupport.zero⟩]
  eventually_leaves _ _ _ _ _ _ _ :=
    eventually_atTop.2 ⟨1, fun j hj => Or.inl (if_neg (by omega))⟩

/-- The value of the probe with one term. -/
theorem eval_single (a : ℕ × ℕ) (Φ : Parametrix G) {w : Kernel T.bundle a.2} (hw : IsTestKernel w)
    (hd : IsDistribution (O a Φ)) : (single U a Φ w hw).eval O = O a Φ w := by
  rw [eval_eq_sum (N := 1) (single U a Φ w hw) fun j hj => ?_]
  · simp [single]
  · show O a Φ (if j = 0 then w else 0) = 0
    rw [if_neg (by omega)]
    exact hd.map_zero

/-- **The values separate observables.** -/
theorem eq_zero_of_eval [T2Space M] [IsManifold (𝓡 n) ∞ M]
    (hd : ∀ a Φ, IsDistribution (O a Φ))
    (hc : ∀ a Φ, HasCompactSupportIn (O a Φ) Set.univ)
    (h : ∀ q : ObservableProbe G U, q.eval O = 0) : O = 0 :=
  funext fun a => funext fun Φ => (hd a Φ).ext_testKernel
    (G := (0 : Functional T.bundle a.2))
    ((observableTerms T.bundle a.2 (Set.univ : Set M) 0).zero_mem.1)
    (hc a Φ).isCompact_distSupport (by simp [distSupport_zero]) fun w hw => by
      rw [← eval_single (U := U) a Φ hw (hd a Φ), h]
      rfl

end ObservableProbe

end BVTheory
