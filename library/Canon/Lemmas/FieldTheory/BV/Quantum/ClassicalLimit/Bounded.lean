/-
The classical limit is bounded.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Value
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.ClassicalAlgebra
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Limit
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Observables
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking

/-!
# The classical limit of bounded sets

A bounded set of observables has supports over compacts in common, so the classical limits of its
members have supports in one compact subset of the open.  If their values on a test kernel were
unbounded, suitable multiples of members would tend to zero at a fixed scale but not along
parametrices that tend to zero, against the existence of limits of sequences of observables.  So
the classical limit takes bounded sets to bounded sets.

## Main results

* `BVTheory.QuantisationOf.isScalarlyBoundedMap_limitOf`: boundedness.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open TopologicalSpace (Opens)

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
  {U : Set M} {p : ℤ}
  (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hwithin

/-- The limits of a family of observables with common supports and bounded values at each scale
are bounded on each test kernel. -/
theorem exists_bound_classicalLimit {B : Set (QuantumSeries G)}
    (hB : B ⊆ {O | I.IsObservable U p O.family})
    (hsupp : HasSupportsOverCompacts U B)
    (hbd : ∀ (a : ℕ × ℕ) (Φ : Parametrix G) (w : Kernel T.bundle a.2),
      IsTestKernel w → ∃ c : ℝ, ∀ O ∈ B, |O a Φ w| ≤ c) {o : QuantumSeries G → Jet T.bundle}
    (ho : ∀ O ∈ B, I.IsClassicalLimit O.family (o O)) (k : ℕ) {w : Kernel T.bundle k}
    (hw : IsTestKernel w) : ∃ c : ℝ, ∀ O ∈ B, |o O k w| ≤ c := by
  by_contra hne
  push Not at hne
  choose O hOB hbig using fun j : ℕ => hne (((j : ℝ) + 1) * j)
  have hsupp' : HasSupportsOverCompacts U (range fun j : ℕ => ((j : ℝ) + 1)⁻¹ • O j) := by
    intro a
    obtain ⟨C, hCU, hC, W, K, hW, hK, h⟩ := hsupp a
    refine ⟨C, hCU, hC, W, K, hW, hK, ?_⟩
    rintro _ ⟨j, rfl⟩ Φ hΦ
    intro x hx
    refine h (O j) (hOB j) Φ hΦ fun V hV hxV => ?_
    obtain ⟨s, hs, hsV, hne'⟩ := hx V hV hxV
    exact ⟨s, hs, hsV, fun h0 => hne' (by
      show ((j : ℝ) + 1)⁻¹ * O j a Φ s = 0
      rw [h0, mul_zero])⟩
  have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices G
  -- a scale for each member at which its value is near its limit
  have hnear : ∀ j : ℕ, ∃ N, j ≤ N ∧ |O j (0, k) (Φ N) w - o (O j) k w| < 1 := fun j => by
    obtain ⟨N, h1, h2⟩ := ((eventually_ge_atTop j).and
      (Metric.tendsto_nhds.1 (ho _ (hOB j) Φ hΦ hΦp k w hw) 1 one_pos)).exists
    exact ⟨N, h1, h2⟩
  choose N hN hNv using hnear
  obtain ⟨o', -, hlim⟩ := I.exists_tendsto_observables hwithin (U := U) (p := p)
    (O := fun j : ℕ => ((j : ℝ) + 1)⁻¹ • O j)
    (fun j => I.isObservable_smul (fun _ _ _ h => h.isContractionKernel) _ (hB (hOB j))) hsupp'
    (hΦ.comp (tendsto_atTop_mono hN tendsto_id))
    (hΦp.comp (tendsto_atTop_mono hN tendsto_id)) (Φ 0) fun l v hv => by
      obtain ⟨c, hc⟩ := hbd (0, l) (Φ 0) v hv
      refine ⟨0, squeeze_zero_norm (fun j => ?_) (by simpa using hinv.mul_const c)⟩
      show |((j : ℝ) + 1)⁻¹ * O j (0, l) (Φ 0) v| ≤ ((j : ℝ) + 1)⁻¹ * c
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((j : ℝ) + 1)⁻¹ by positivity)]
      exact mul_le_mul_of_nonneg_left (hc _ (hOB j)) (by positivity)
  obtain ⟨b, hb⟩ := (hlim k w hw).abs.bddAbove_range
  obtain ⟨j, hj⟩ := exists_nat_gt (b + 1)
  have h1 : |((j : ℝ) + 1)⁻¹ * O j (0, k) (Φ (N j)) w| ≤ b := hb ⟨j, rfl⟩
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos] at h1
  have h2 : |o (O j) k w| ≤ |O j (0, k) (Φ (N j)) w| + 1 := by
    have := abs_sub_abs_le_abs_sub (o (O j) k w) (O j (0, k) (Φ (N j)) w)
    rw [abs_sub_comm] at this
    linarith [hNv j]
  nlinarith [hbig j]

omit hwithin in
/-- The limits of a family of observables with common supports have common supports. -/
theorem exists_compact_classicalLimit {B : Set (QuantumSeries G)}
    (hsupp : HasSupportsOverCompacts U B) {o : QuantumSeries G → Jet T.bundle}
    (ho : ∀ O ∈ B, IsClassicalObservable U p (o O) ∧ I.IsClassicalLimit O.family (o O))
    (hB : B ⊆ {O | I.IsObservable U p O.family}) (k : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ ∀ O ∈ B, distSupport (o O k) ⊆ univ.pi fun _ => C := by
  obtain ⟨C, hCU, hC, W, K, hW, hK, h⟩ := hsupp (0, k)
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices G
  refine ⟨C, hCU, hC, fun O hO x hx => ?_⟩
  by_contra hxC
  refine notMem_distSupport (isCompact_univ_pi fun _ : Fin k => hC).isClosed.isOpen_compl hxC
    (fun w hw hws => ?_) hx
  refine tendsto_nhds_unique ((ho O hO).2 Φ hΦ hΦp k w hw) (tendsto_const_nhds.congr'
    ((hΦ W K hW hK).mono fun j hj => ?_))
  exact (((hB hO).isDistribution (Φ j) 0 k).apply_of_disjoint w (hw.isAdmissible _)
    (disjoint_left.2 fun y hy hy' => hws hy (h O hO _ hj hy'))).symm

/-- **The classical limit is bounded.** -/
theorem isScalarlyBoundedMap_limitOf (U : Opens M) (p : ℤ) :
    IsScalarlyBoundedMap (ObservableProbe.eval (G := G) (U := (U : Set M)))
      (observableValue (U : Set M)) {O | I.IsObservable U p O.family} I.limitOf := by
  intro B hB hbd a
  obtain ⟨hsupp, hval⟩ :=
    (I.isScalarlyBounded_iff_observables exists_isPropagatorDifference hwithin U.isOpen hB).1 hbd
  have ho : ∀ O ∈ B, IsClassicalObservable (U : Set M) p (I.limitOf O) ∧
      I.IsClassicalLimit O.family (I.limitOf O) := fun O hO => by
    obtain ⟨o, ho, hl⟩ := I.exists_isClassicalLimit hwithin U.isOpen (hB hO)
    rw [I.limitOf_eq ho hl]
    exact ⟨ho, hl⟩
  obtain ⟨C, hCU, hC, hCs⟩ := I.exists_compact_classicalLimit hsupp ho hB a.degree
  have hK : IsCompact (univ.pi fun _ : Fin a.degree => C) := isCompact_univ_pi fun _ => hC
  obtain ⟨t, ht, hrep⟩ := exists_representative U.isOpen a hK (pi_mono fun _ _ => hCU)
  obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n) hK isOpen_univ (subset_univ _)
  obtain ⟨c, hc⟩ := I.exists_bound_classicalLimit hwithin hB hsupp hval (fun O hO => (ho O hO).2)
    a.degree (ht.isTestKernel_mul_fun hχ hχc)
  refine ⟨c, ?_⟩
  rintro _ ⟨O, hO, rfl⟩
  have hd := (ho O hO).1.isDistribution a.degree
  rw [hrep _ hd (hCs O hO), ← hd.apply_mul_fun
    (hK.of_isClosed_subset (isClosed_distSupport _) (hCs O hO)) hχ (fun x hx => h1 x (hCs O hO hx))
    ht]
  exact hc O hO

end BVTheory.QuantisationOf
