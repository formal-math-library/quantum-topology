/-
The classical limit of quantum observables exists.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.ObservableFlow
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Stable
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Common

/-!
# The classical limit exists

Along parametrices that tend to zero the flows from a fixed scale are a convergent family.  So the
parts of order zero in `ħ` of observables with common supports converge along them as soon as they
converge at the fixed scale, and the limit is a classical observable on the same open.  Along two
sequences mixed into one this shows that the limit does not depend on the sequence.

## Main results

* `BVTheory.TendsToZero.exists_convergentFlowFamily`: the flows from a fixed scale.
* `BVTheory.QuantisationOf.exists_tendsto_observables`: limits of sequences of observables.
* `BVTheory.TendsToZero.comp`, `BVTheory.TendsToZero.interleave` and their analogues for
  `BVTheory.PropagatorsTendToZero`: reindexing and mixing.
* `BVTheory.QuantisationOf.exists_isClassicalLimit`,
  `BVTheory.QuantisationOf.IsClassicalLimit.apply_eq`: the limit of one observable, which is unique.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ Φ' : ℕ → Parametrix G}

/-- **The flows of an interaction from a fixed scale** to parametrices that tend to zero form a
convergent family. -/
theorem TendsToZero.exists_convergentFlowFamily (h : TendsToZero Φ)
    (hΦ : PropagatorsTendToZero Φ) {Φ₀ : Parametrix G} {A : Series T.bundle}
    {J : ℕ → Series T.bundle}
    (hJ : ∀ j P, IsPropagatorDifference Φ₀ (Φ j) P → IsRGFlow P A (J j)) :
    ∃ (S : Set (Fin 2 → M)) (P : ℕ → Kernel T.bundle 2) (γ : ℕ → ℝ → Series T.bundle),
      IsConvergentFlowFamily T.density A S P γ ∧
        (∀ j, IsPropagatorDifference Φ₀ (Φ j) (P j)) ∧ ∀ j, γ j 1 = J j := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨S, -, hSp, -, hS₀, hSj⟩ := h.exists_proper_support Φ₀
  choose P hP using fun j => exists_isPropagatorDifference Φ₀ (Φ j)
  choose γ hγ0 hγ1 hγ hdγ using fun j => hJ j (P j) (hP j)
  exact ⟨S, P, γ, ⟨hSp, fun j => (hP j).tsupport_subset.trans (union_subset hS₀ (hSj j)),
    fun j => (hP j).isContractionKernel, fun g hg hgc =>
      hΦ.exists_tendstoSmoothly_kernelOperator hP hg hgc, hγ0, hγ, hdγ⟩, hP, hγ1⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- A sequence that tends to zero does so along indices that tend to infinity. -/
theorem TendsToZero.comp (h : TendsToZero Φ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendsToZero fun j => Φ (φ j) :=
  fun W C hW hC => hφ.eventually (h W C hW hC)

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- Propagators that tend to zero do so along indices that tend to infinity. -/
theorem PropagatorsTendToZero.comp (h : PropagatorsTendToZero Φ) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : PropagatorsTendToZero fun j => Φ (φ j) := fun u hu huc =>
  let ⟨v, hv, hp, hl⟩ := h u hu huc
  ⟨fun j => v (φ j), fun _ => hv _, fun _ => hp _, fun r L hL C hC =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
      hφ.eventually (Metric.tendstoUniformlyOn_iff.1 (hl r L hL C hC) ε hε)⟩

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- **Two sequences that tend to zero mixed into one** tend to zero. -/
theorem TendsToZero.interleave (h : TendsToZero Φ) (h' : TendsToZero Φ') :
    TendsToZero fun j => if j % 2 = 0 then Φ (j / 2) else Φ' (j / 2) := by
  have hhalf : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩
  intro W K hW hK
  filter_upwards [hhalf.eventually (h W K hW hK), hhalf.eventually (h' W K hW hK)] with j h₁ h₂
  split_ifs
  exacts [h₁, h₂]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [BorelSpace M] in
/-- **Two sequences whose propagators tend to zero mixed into one** keep that property. -/
theorem PropagatorsTendToZero.interleave (h : PropagatorsTendToZero Φ)
    (h' : PropagatorsTendToZero Φ') :
    PropagatorsTendToZero fun j => if j % 2 = 0 then Φ (j / 2) else Φ' (j / 2) := by
  have hhalf : Tendsto (fun j : ℕ => j / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩
  intro u hu huc
  obtain ⟨v, hv, hp, hl⟩ := h u hu huc
  obtain ⟨v', hv', hp', hl'⟩ := h' u hu huc
  refine ⟨fun j => if j % 2 = 0 then v (j / 2) else v' (j / 2), fun j => ?_, fun j u' hu' hc' => ?_,
    fun r L hL C hC => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  · dsimp only
    split_ifs
    exacts [hv _, hv' _]
  · dsimp only
    split_ifs
    exacts [hp _ u' hu' hc', hp' _ u' hu' hc']
  · filter_upwards [hhalf.eventually (Metric.tendstoUniformlyOn_iff.1 (hl r L hL C hC) ε hε),
      hhalf.eventually (Metric.tendstoUniformlyOn_iff.1 (hl' r L hL C hC) ε hε)] with j h₁ h₂
    split_ifs
    exacts [h₁, h₂]

namespace QuantisationOf

variable {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

/-- **Limits of sequences of observables**: if observables with common supports have converging
parts of order zero at one scale, these parts converge along parametrices that tend to zero to a
classical observable. -/
theorem exists_tendsto_observables
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    {U : Set M} {p : ℤ} {O : ℕ → QuantumSeries G}
    (hO : ∀ j, I.IsObservable U p (O j).family) (hsupp : HasSupportsOverCompacts U (range O))
    (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ) (Φ₀ : Parametrix G)
    (hlim : ∀ k, ∀ w : Kernel T.bundle k, IsTestKernel w →
      ∃ a, Tendsto (fun j => O j (0, k) Φ₀ w) atTop (𝓝 a)) :
    ∃ o, IsClassicalObservable U p o ∧ ∀ k, ∀ w : Kernel T.bundle k, IsTestKernel w →
      Tendsto (fun j => O j (0, k) (Φ j) w) atTop (𝓝 (o k w)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
      tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1 := fun Φ Ψ =>
    let ⟨P, hP⟩ := exists_isPropagatorDifference Φ Ψ
    ⟨P, hP, hP.tsupport_subset⟩
  obtain ⟨S, P, γ, hfam, hPd, hγ1⟩ :=
    h.exists_convergentFlowFamily hp fun j => I.isRGFlow Φ₀ (Φ j)
  have hterm : ∀ j Ψ i m, O j (i, m) Ψ ∈ observableTerms T.bundle m univ p := fun j Ψ i m =>
    ⟨(hO j).isDistribution Ψ i m, (hO j).hasCompactSupportIn Ψ i m, (hO j).isSymmetric Ψ i m,
      (hO j).isOfDegree Ψ i m⟩
  choose η hη0 hη1 hη hdη using fun j =>
    ((hO j).isObservableFlow Φ₀ (Φ j) (P j) (hPd j)).exists_path (hfam.isContractionKernel j)
      (hfam.apply_zero j) (hfam.isInteraction j) (hfam.hasDerivAt j) (hterm j Φ₀)
  -- the limit in each degree
  have key : ∀ k, ∃ o, o ∈ observableTerms T.bundle k U p ∧
      ∀ w : Kernel T.bundle k, IsTestKernel w →
        Tendsto (fun j => O j (0, k) (Φ j) w) atTop (𝓝 (o w)) := by
    intro k
    obtain ⟨s, hs⟩ := exists_finset_weight_le k
    choose L hL hLs using fun b : s => I.exists_common_compact hP hwithin
      (range_subset_iff.2 hO) hsupp b.1 Φ₀
    obtain ⟨D, -, -, hD⟩ := hfam.exists_tendsto_observablePath
      (fun l => I.exists_firstDerivative Φ₀ 0 l) hη hdη (isCompact_iUnion hL) k
      (fun j b hb => by
        rw [hη0 j]
        exact (hLs ⟨b, hs b hb⟩ (O j) (mem_range_self j)).trans
          (pi_mono fun _ _ => subset_iUnion L _))
      (fun l _ w hw => by
        obtain ⟨a, ha⟩ := hlim l w hw
        exact ⟨a, ha.congr fun j => by rw [hη0 j]; rfl⟩) 1
    obtain ⟨C, hCU, hC, W, K, hW, hK, hCs⟩ := hsupp (0, k)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h W K hW hK)
    let F : ℕ → Functional T.bundle k := fun j => O (j + N) (0, k) (Φ (j + N))
    have hsub : ∀ j, distSupport (F j) ⊆ univ.pi fun _ => C := fun j =>
      hCs _ (mem_range_self _) _ (hN _ (Nat.le_add_left N j))
    obtain ⟨o, hod, hos, hot⟩ := exists_isDistribution_of_tendsto
      (fun j => (hterm (j + N) _ 0 k).1) (isCompact_univ_pi fun _ => hC) hsub fun w hw => by
        obtain ⟨a, ha⟩ := hD w hw
        exact ⟨a, ((tendsto_add_atTop_iff_nat N).2 ha).congr fun j => by rw [hη1 (j + N)]; rfl⟩
    refine ⟨o, ⟨hod, ⟨C, hCU, hC, hos⟩, fun π w hw => ?_, fun w hw h0 => ?_⟩, fun w hw =>
      (tendsto_add_atTop_iff_nat N).1 (hot w hw.1)⟩
    · exact tendsto_nhds_unique (hot _ (hw.1.reindex π)) ((hot w hw.1).congr fun j =>
        ((hterm (j + N) _ 0 k).2.2.1 π w hw).symm)
    · exact tendsto_nhds_unique (hot w hw.1) (tendsto_const_nhds.congr fun j =>
        ((hterm (j + N) _ 0 k).2.2.2 w hw h0).symm)
  choose o ho hot using key
  exact ⟨o, isClassicalObservable_of_coeff ho, hot⟩

variable {I} in
/-- **The classical limit is unique**: two classical limits of a family agree on test kernels. -/
theorem IsClassicalLimit.apply_eq {O : I.Family} {o o' : Jet T.bundle} (h : I.IsClassicalLimit O o)
    (h' : I.IsClassicalLimit O o') (k : ℕ) {w : Kernel T.bundle k} (hw : IsTestKernel w) :
    o k w = o' k w := by
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices G
  exact tendsto_nhds_unique (h Φ hΦ hΦp k w hw) (h' Φ hΦ hΦp k w hw)

/-- **Every observable has a classical limit**, a classical observable on the same open. -/
theorem exists_isClassicalLimit
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    {U : Set M} (hU : IsOpen U) {p : ℤ} {O : QuantumSeries G} (hO : I.IsObservable U p O.family) :
    ∃ o, IsClassicalObservable U p o ∧ I.IsClassicalLimit O.family o := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hsupp : HasSupportsOverCompacts U (range fun _ : ℕ => O) := by
    rw [range_const]
    exact I.hasSupportsOverCompacts_singleton (fun Φ Ψ =>
      let ⟨P, hP⟩ := exists_isPropagatorDifference Φ Ψ
      ⟨P, hP, hP.tsupport_subset⟩) hwithin hU hO
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices G
  obtain ⟨o, ho, hlim⟩ := I.exists_tendsto_observables hwithin (fun _ => hO) hsupp hΦ hΦp (Φ 0)
    fun k w _ => ⟨_, tendsto_const_nhds⟩
  refine ⟨o, ho, fun Φ' hΦ' hΦp' k w hw => ?_⟩
  obtain ⟨o', -, hlim'⟩ := I.exists_tendsto_observables hwithin (fun _ => hO) hsupp
    (hΦ.interleave hΦ') (hΦp.interleave hΦp') (Φ 0) fun k w _ => ⟨_, tendsto_const_nhds⟩
  have h₀ : Tendsto (fun i : ℕ => O (0, k) (Φ i) w) atTop (𝓝 (o' k w)) :=
    ((hlim' k w hw).comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))).congr fun i => by
      simp
  have h₁ : Tendsto (fun i : ℕ => O (0, k) (Φ' i) w) atTop (𝓝 (o' k w)) :=
    ((hlim' k w hw).comp (tendsto_atTop_mono (fun i => show i ≤ 2 * i + 1 by omega)
      tendsto_id)).congr fun i => by simp [Nat.mul_add_div]
  exact tendsto_nhds_unique h₀ (hlim k w hw) ▸ h₁

end QuantisationOf

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ Φ' : ℕ → Parametrix G}
variable (I : Quantisation G)

variable {I} in
/-- **The classical limit is unique**: two classical limits of a family agree on test kernels. -/
theorem IsClassicalLimit.apply_eq {O : I.Family} {o o' : Jet T.bundle} (h : I.IsClassicalLimit O o)
    (h' : I.IsClassicalLimit O o') (k : ℕ) {w : Kernel T.bundle k} (hw : IsTestKernel w) :
    o k w = o' k w :=
  QuantisationOf.IsClassicalLimit.apply_eq (I := I.toQuantisationOf) h h' k hw

/-- **Every observable has a classical limit**, a classical observable on the same open. -/
theorem exists_isClassicalLimit
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    {U : Set M} (hU : IsOpen U) {p : ℤ} {O : QuantumSeries G} (hO : I.IsObservable U p O.family) :
    ∃ o, IsClassicalObservable U p o ∧ I.IsClassicalLimit O.family o := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_isClassicalLimit hwithin hU hO

end BVTheory.Quantisation
