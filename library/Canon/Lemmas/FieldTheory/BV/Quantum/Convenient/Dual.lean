/-
The bornological dual of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Observables

/-!
# The bornological dual of quantum observables

Probes are bounded linear forms and detect the bounded sets, so the bornological dual has the same
bounded sets as the probes.  A family of linear forms with the same bounded sets as one that makes
a space convenient makes it convenient too: a sequence that converges on the first but not on the
second would give, after scaling, a bounded set on which a form of the second is unbounded.

## Main results

* `IsConvenientOn.of_isScalarlyBounded_iff`: convenience depends on the bounded sets only.
* `BVTheory.QuantisationOf.isScalarlyBounded_observablesDual_iff`: the dual and the probes have the
  same bounded sets.
* `BVTheory.QuantisationOf.isConvenientOn_observablesDual`: the convenient vector space.
* `BVTheory.QuantisationOf.observableProbe_eval_mem_dual`: probes belong to the dual.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set TopologicalSpace

noncomputable section

universe u

/-- **Convenience depends on the bounded sets only**: linear forms with the same bounded sets as
forms making `S` convenient, and containing these, make it convenient. -/
theorem IsConvenientOn.of_isScalarlyBounded_iff {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]
    {φ : ι → V → ℝ} {ψ : κ → V → ℝ} {S : Set V} (h : IsConvenientOn φ S)
    (hadd : ∀ k, ∀ x ∈ S, ∀ y ∈ S, ψ k (x + y) = ψ k x + ψ k y)
    (hsmul : ∀ k (c : ℝ), ∀ x ∈ S, ψ k (c • x) = c * ψ k x)
    (hmem : ∀ i, ∃ k, ψ k = φ i)
    (hbdd : ∀ B ⊆ S, IsScalarlyBounded φ B → IsScalarlyBounded ψ B) : IsConvenientOn ψ S := by
  refine ⟨h.zero_mem, h.add_mem, h.smul_mem, hadd, hsmul,
    fun x hx h0 => h.eq_zero x hx fun i => ?_, fun x t B hx hB hBbd ht hxB => ?_⟩
  · obtain ⟨k, hk⟩ := hmem i
    rw [← hk, h0 k]
  have hBφ : IsScalarlyBounded φ B := fun i => by
    obtain ⟨k, hk⟩ := hmem i
    rw [← hk]
    exact hBbd k
  obtain ⟨a, ha, hlim⟩ := h.exists_tendsto x t B hx hB hBφ ht hxB
  refine ⟨a, ha, fun k => ?_⟩
  by_contra hk
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∀ N, ∃ j ≥ N, δ ≤ |ψ k (x j) - ψ k a| := by
    rw [Metric.tendsto_atTop] at hk
    push Not at hk
    simpa only [Real.dist_eq] using hk
  have hN : ∀ m : ℕ, ∃ N, ∀ j ≥ N, ∀ l ≥ N, |t j l| ≤ 1 / ((m : ℝ) + 1) ^ 2 := fun m => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (1 / ((m : ℝ) + 1) ^ 2) (by positivity)
    exact ⟨max N.1 N.2, fun j hj l hl => by
      simpa [Real.dist_eq] using
        (hN (j, l) ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hl⟩).le⟩
  choose N hN using hN
  choose j hj hjδ using fun m => hfreq (N m)
  -- the scaled differences
  let y : ℕ → V := fun m => ((m : ℝ) + 1) ^ 2 • (x (j m) + (-1 : ℝ) • a)
  have hy : ∀ m, y m ∈ S := fun m =>
    h.smul_mem _ _ (h.add_mem _ (hx _) _ (h.smul_mem _ _ ha))
  have hlin : ∀ (f : V → ℝ), (∀ u ∈ S, ∀ v ∈ S, f (u + v) = f u + f v) →
      (∀ (c : ℝ), ∀ u ∈ S, f (c • u) = c * f u) →
      ∀ m, f (y m) = ((m : ℝ) + 1) ^ 2 * (f (x (j m)) - f a) := fun f hf hf' m => by
    rw [hf' _ _ (h.add_mem _ (hx _) _ (h.smul_mem _ _ ha)),
      hf _ (hx _) _ (h.smul_mem _ _ ha), hf' _ _ ha]
    ring
  have hbd : IsScalarlyBounded φ (range y) := fun i => by
    obtain ⟨C, hC⟩ := hBφ i
    refine ⟨C, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [hlin (φ i) (h.map_add i) (h.map_smul i) m, abs_mul, abs_of_pos (by positivity)]
    have hle : |φ i (x (j m)) - φ i a| ≤ 1 / ((m : ℝ) + 1) ^ 2 * C := by
      refine le_of_tendsto (((tendsto_const_nhds (x := φ i (x (j m)))).sub (hlim i)).abs)
        (eventually_atTop.2 ⟨N m, fun l hl => ?_⟩)
      obtain ⟨b, hb, hxb⟩ := hxB (j m) l
      have hb' : φ i (x (j m)) = φ i (x l) + t (j m) l * φ i b := by
        rw [show x (j m) = x l + t (j m) l • b by rw [← hxb]; abel,
          h.map_add i _ (hx l) _ (h.smul_mem _ _ (hB hb)), h.map_smul i _ _ (hB hb)]
      rw [hb', add_sub_cancel_left, abs_mul]
      exact mul_le_mul (hN m _ (hj m) l hl) (hC b hb) (abs_nonneg _) (by positivity)
    calc ((m : ℝ) + 1) ^ 2 * |φ i (x (j m)) - φ i a|
        ≤ ((m : ℝ) + 1) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2 * C) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C := by field_simp
  obtain ⟨C, hC⟩ := hbdd _ (range_subset_iff.2 hy) hbd k
  obtain ⟨m, hm⟩ := exists_nat_gt (C / δ)
  refine absurd (hC _ ⟨m, rfl⟩) (not_le.2 ?_)
  rw [hlin (ψ k) (hadd k) (hsmul k) m, abs_mul, abs_of_pos (by positivity)]
  calc C < (m : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hm
    _ ≤ ((m : ℝ) + 1) ^ 2 * |ψ k (x (j m)) - ψ k a| :=
      mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (hjδ m) hδ.le (by positivity)

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  {U : Set M} {p : ℤ} (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)

include hP hwithin

/-- The probes detect the bounded sets. -/
theorem isScalarlyBounded_eval_iff_isBoundedObservables (hU : IsOpen U)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family}) :
    IsScalarlyBounded (fun q : ObservableProbe G U => q.eval) B ↔ IsBoundedObservables U B :=
  (I.isScalarlyBounded_iff_observables hP hwithin hU hB).trans and_comm

/-- **A probe is a bounded linear form on the observables.** -/
theorem observableProbe_eval_mem_dual (hU : IsOpen U) (q : ObservableProbe G U) :
    q.eval ∈ I.observablesDual U p :=
  have h := I.isConvenientOn_eval (p := p) hP hwithin hU
  ⟨h.map_add q, h.map_smul q, fun _ hB hbd =>
    (I.isScalarlyBounded_eval_iff_isBoundedObservables hP hwithin hU hB).2 hbd q⟩

/-- **The dual and the probes have the same bounded sets.** -/
theorem isScalarlyBounded_observablesDual_iff (hU : IsOpen U) {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U p O.family}) :
    IsScalarlyBounded (fun φ : I.observablesDual U p => φ.1) B ↔
      IsScalarlyBounded (fun q : ObservableProbe G U => q.eval) B :=
  ⟨fun h q => h ⟨q.eval, I.observableProbe_eval_mem_dual hP hwithin hU q⟩,
    fun h φ => φ.2.2.2 B hB
      ((I.isScalarlyBounded_eval_iff_isBoundedObservables hP hwithin hU hB).1 h)⟩

/-- The dual detects the bounded sets of observables. -/
theorem isScalarlyBounded_observablesDual_iff_isBoundedObservables (hU : IsOpen U)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family}) :
    IsScalarlyBounded (fun φ : I.observablesDual U p => φ.1) B ↔ IsBoundedObservables U B :=
  (I.isScalarlyBounded_observablesDual_iff hP hwithin hU hB).trans
    (I.isScalarlyBounded_eval_iff_isBoundedObservables hP hwithin hU hB)

/-- **With their bornological dual the observables form a convenient vector space.** -/
theorem isConvenientOn_observablesDual (hU : IsOpen U) :
    IsConvenientOn (fun φ : I.observablesDual U p => φ.1) {O | I.IsObservable U p O.family} :=
  (I.isConvenientOn_eval hP hwithin hU).of_isScalarlyBounded_iff (fun φ => φ.2.1)
    (fun φ => φ.2.2.1) (fun q => ⟨⟨q.eval, I.observableProbe_eval_mem_dual hP hwithin hU q⟩, rfl⟩)
    fun _ hB => (I.isScalarlyBounded_observablesDual_iff hP hwithin hU hB).2

end BVTheory.QuantisationOf

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G) {U : Set M}
  {p : ℤ}
  (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hP hwithin

/-- The probes detect the bounded sets. -/
theorem isScalarlyBounded_eval_iff_isBoundedObservables (hU : IsOpen U)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family}) :
    IsScalarlyBounded (fun q : ObservableProbe G U => q.eval) B ↔ IsBoundedObservables U B := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.isScalarlyBounded_eval_iff_isBoundedObservables hP hwithin hU hB

/-- **A probe is a bounded linear form on the observables.** -/
theorem observableProbe_eval_mem_dual (hU : IsOpen U) (q : ObservableProbe G U) :
    q.eval ∈ I.observablesDual U p := by
  rw [I.observablesDual_eq] at *
  exact I.toQuantisationOf.observableProbe_eval_mem_dual hP hwithin hU q

/-- **The dual and the probes have the same bounded sets.** -/
theorem isScalarlyBounded_observablesDual_iff (hU : IsOpen U) {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U p O.family}) :
    IsScalarlyBounded (fun φ : I.observablesDual U p => φ.1) B ↔
      IsScalarlyBounded (fun q : ObservableProbe G U => q.eval) B := by
  rw [I.observablesDual_eq, I.isObservable_eq] at *
  exact I.toQuantisationOf.isScalarlyBounded_observablesDual_iff hP hwithin hU hB

/-- The dual detects the bounded sets of observables. -/
theorem isScalarlyBounded_observablesDual_iff_isBoundedObservables (hU : IsOpen U)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family}) :
    IsScalarlyBounded (fun φ : I.observablesDual U p => φ.1) B ↔ IsBoundedObservables U B := by
  rw [I.observablesDual_eq, I.isObservable_eq] at *
  exact I.toQuantisationOf.isScalarlyBounded_observablesDual_iff_isBoundedObservables hP hwithin hU
    hB

/-- **With their bornological dual the observables form a convenient vector space.** -/
theorem isConvenientOn_observablesDual (hU : IsOpen U) :
    IsConvenientOn (fun φ : I.observablesDual U p => φ.1) {O | I.IsObservable U p O.family} := by
  rw [I.observablesDual_eq, I.isObservable_eq] at *
  exact I.toQuantisationOf.isConvenientOn_observablesDual hP hwithin hU

end BVTheory.Quantisation
