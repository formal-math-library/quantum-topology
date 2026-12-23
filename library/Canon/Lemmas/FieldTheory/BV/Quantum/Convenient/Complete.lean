/-
The quantum observables on an open form a convenient vector space.
-/
import Canon.Lemmas.FieldTheory.BV.Convenient.Limit
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Bounded

/-!
# The convenient space of quantum observables

A Mackey Cauchy sequence of observables has in each coefficient and at each parametrix its
supports in one compact set and converges on every smooth array, so it has a limit series; its
supports over compacts are those of the first term and of a bounded set.  Given that the flows
pass to such limits, the observables of one degree on an open form a convenient vector space.

## Main results

* `BVTheory.exists_tendsto_series`: the limit series of a pointwise Cauchy sequence.
* `BVTheory.QuantisationOf.isConvenientOn_observables`: the convenient vector space.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {U : Set M}

/-- Supports of a pointwise limit on test kernels stay in a common closed set. -/
theorem distSupport_subset_of_tendsto {k : ℕ} {F : Functional T.bundle k}
    {Fs : ℕ → Functional T.bundle k} {C : Set (Fin k → M)} (hC : IsClosed C)
    (hd : ∀ j, IsDistribution (Fs j)) (hs : ∀ j, distSupport (Fs j) ⊆ C)
    (hlim : ∀ w, IsTestKernel w → Tendsto (fun j => Fs j w) atTop (𝓝 (F w))) :
    distSupport F ⊆ C := fun x hx => by
  by_contra hxC
  refine notMem_distSupport hC.isOpen_compl hxC (fun w hw hwC => ?_) hx
  refine tendsto_nhds_unique (hlim w hw) (tendsto_const_nhds.congr fun j => ?_)
  exact ((hd j).apply_eq_zero_of_disjoint
    (disjoint_left.2 fun y hy hyF => hwC hy (hs j hyF))).symm

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The limit series** of a sequence of series that converges coefficientwise on test kernels,
with supports in one compact set for each coefficient and parametrix. -/
theorem exists_tendsto_series (x : ℕ → QuantumSeries G)
    (hd : ∀ j a Φ, IsDistribution (x j a Φ))
    (hsupp : ∀ a Φ, ∃ L : Set M, IsCompact L ∧
      ∀ j, distSupport (x j a Φ) ⊆ Set.univ.pi fun _ => L)
    (hcau : ∀ a Φ w, IsTestKernel w → CauchySeq fun j => x j a Φ w) :
    ∃ O : QuantumSeries G, ∀ a Φ, IsDistribution (O a Φ) ∧ HasCompactSupportIn (O a Φ) univ ∧
      ∀ s, IsSmoothKernel s → Tendsto (fun j => x j a Φ s) atTop (𝓝 (O a Φ s)) := by
  have h : ∀ a Φ, ∃ F : Functional T.bundle a.2, IsDistribution F ∧ HasCompactSupportIn F univ ∧
      ∀ s, IsSmoothKernel s → Tendsto (fun j => x j a Φ s) atTop (𝓝 (F s)) := by
    intro a Φ
    obtain ⟨L, hL, hsub⟩ := hsupp a Φ
    have hLk : IsCompact (Set.univ.pi fun _ : Fin a.2 => L) := isCompact_univ_pi fun _ => hL
    obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_pow_cutoff (n := n) hLk isOpen_univ (subset_univ _)
    obtain ⟨F, hF, hFs, hlim⟩ :=
      exists_isDistribution_of_tendsto (fun j => hd j a Φ) hLk hsub fun s hs => by
        refine cauchySeq_tendsto_of_complete ?_
        simp only [← fun j => (hd j a Φ).apply_mul_fun (hLk.of_isClosed_subset
          (isClosed_distSupport _) (hsub j)) hχ (fun y hy => hχ1 y (hsub j hy)) hs]
        exact hcau a Φ _ (hs.isTestKernel_mul_fun hχ hχc)
    exact ⟨F, hF, ⟨L, subset_univ _, hL, hFs⟩, hlim⟩
  choose O hO using h
  exact ⟨O, hO⟩

namespace QuantisationOf

variable {S₀ : Jet T.bundle} (I : QuantisationOf G S₀) {p : ℤ}

/-- An observable as a coefficient of observables at a parametrix. -/
theorem mem_observableTerms {O : QuantumSeries G} (hO : I.IsObservable U p O.family) {C : Set M}
    (hC : IsCompact C) {a : ℕ × ℕ} {Φ : Parametrix G}
    (hs : distSupport (O a Φ) ⊆ Set.univ.pi fun _ => C) :
    O a Φ ∈ observableTerms T.bundle a.2 C p :=
  ⟨hO.isDistribution Φ a.1 a.2, ⟨C, subset_rfl, hC, hs⟩, hO.isSymmetric Φ a.1 a.2,
    hO.isOfDegree Φ a.1 a.2⟩

variable [SecondCountableTopology M]

/-- **The observables of one degree on an open form a convenient vector space**, given that they
form a subspace, that each has supports over compacts, that bounded sets of them have at each
parametrix supports in one compact set and that the flows pass to limits. -/
theorem isConvenientOn_observables (hU : IsOpen U)
    (hzero : I.IsObservable U p (0 : QuantumSeries G).family)
    (hadd : ∀ O : QuantumSeries G, I.IsObservable U p O.family → ∀ O' : QuantumSeries G,
      I.IsObservable U p O'.family → I.IsObservable U p (O + O').family)
    (hsmul : ∀ (c : ℝ) (O : QuantumSeries G), I.IsObservable U p O.family →
      I.IsObservable U p (c • O).family)
    (hsupp : ∀ O : QuantumSeries G, I.IsObservable U p O.family →
      HasSupportsOverCompacts U ({O} : Set (QuantumSeries G)))
    (hscale : ∀ B ⊆ {O | I.IsObservable U p O.family}, HasSupportsOverCompacts U B → ∀ a Φ,
      ∃ L : Set M, IsCompact L ∧ ∀ O ∈ B, distSupport (O a Φ) ⊆ Set.univ.pi fun _ => L)
    (hflow : ∀ (x : ℕ → QuantumSeries G) (O : QuantumSeries G),
      (∀ j, I.IsObservable U p (x j).family) →
      (∀ a Φ, ∃ L : Set M, IsCompact L ∧ ∀ j, distSupport (x j a Φ) ⊆ Set.univ.pi fun _ => L) →
      (∀ a Φ, IsDistribution (O a Φ) ∧ IsSymmetric (O a Φ) ∧ HasCompactSupportIn (O a Φ) univ) →
      (∀ a Φ s, IsSmoothKernel s → Tendsto (fun j => x j a Φ s) atTop (𝓝 (O a Φ s))) →
      ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P →
        IsObservableFlow P (I.interaction Φ) (O.family Φ) (O.family Ψ)) :
    IsConvenientOn (ObservableProbe.eval (G := G) (U := U)) {O | I.IsObservable U p O.family} := by
  have hd : ∀ O : QuantumSeries G, I.IsObservable U p O.family → ∀ a Φ, IsDistribution (O a Φ) :=
    fun O hO a Φ => hO.isDistribution Φ a.1 a.2
  have hpair : ∀ O : QuantumSeries G, I.IsObservable U p O.family → ∀ O' : QuantumSeries G,
      I.IsObservable U p O'.family →
      HasSupportsOverCompacts U ({O, O'} : Set (QuantumSeries G)) := fun O hO O' hO' a => by
    obtain ⟨C, hCU, hC, W, K, hW, hK, hs⟩ := hsupp O hO a
    obtain ⟨C', hCU', hC', W', K', hW', hK', hs'⟩ := hsupp O' hO' a
    refine ⟨C ∪ C', union_subset hCU hCU', hC.union hC', W ∩ W', K ∪ K',
      ⟨hW.1.inter hW'.1, fun y => ⟨hW.2 y, hW'.2 y⟩⟩, hK.union hK', ?_⟩
    rintro P (rfl | rfl) Φ hΦ
    · exact (hs _ rfl Φ fun y hy => (hΦ ⟨hy.1, .inl hy.2⟩).1).trans
        (pi_mono fun _ _ => subset_union_left)
    · exact (hs' _ rfl Φ fun y hy => (hΦ ⟨hy.1, .inr hy.2⟩).2).trans
        (pi_mono fun _ _ => subset_union_right)
  refine ⟨hzero, hadd, hsmul,
    fun q O hO O' hO' => q.eval_add (hpair O hO O' hO') (hd O hO) (hd O' hO'),
    fun q c O hO => q.eval_smul c (hsupp O hO) (hd O hO),
    fun O hO h => ObservableProbe.eq_zero_of_eval (hd O hO)
      (fun a Φ => hO.hasCompactSupportIn Φ a.1 a.2) h, ?_⟩
  intro x t B hx hBS hbd ht hdiff
  have hBsupp : HasSupportsOverCompacts U B :=
    .of_isScalarlyBounded hU (fun O hO => hd O (hBS hO)) (fun O hO => hsupp O (hBS hO)) hbd
  -- one compact set for all terms at a coefficient and a parametrix
  have hterm : ∀ a Φ, ∀ C : Set M, IsCompact C →
      (∀ b ∈ B, distSupport (b a Φ) ⊆ Set.univ.pi fun _ => C) →
      distSupport (x 0 a Φ) ⊆ (Set.univ.pi fun _ => C) →
      ∀ j, distSupport (x j a Φ) ⊆ Set.univ.pi fun _ => C := fun a Φ C hC hb h0 j => by
    obtain ⟨b, hbB, he⟩ := hdiff j 0
    have hmem : x j a Φ ∈ observableTerms T.bundle a.2 C p := by
      rw [eq_add_of_sub_eq he]
      exact add_mem ((observableTerms _ _ _ _).smul_mem _
        (I.mem_observableTerms (hBS hbB) hC (hb b hbB))) (I.mem_observableTerms (hx 0) hC h0)
    exact hmem.2.1.distSupport_subset
  have hcompact : ∀ a Φ, ∃ L : Set M, IsCompact L ∧
      ∀ j, distSupport (x j a Φ) ⊆ Set.univ.pi fun _ => L := fun a Φ => by
    obtain ⟨L, hL, hsub⟩ := hscale B hBS hBsupp a Φ
    obtain ⟨L', -, hL', hsub'⟩ := (hx 0).hasCompactSupportIn Φ a.1 a.2
    exact ⟨L ∪ L', hL.union hL', hterm a Φ _ (hL.union hL')
      (fun b hb => (hsub b hb).trans (pi_mono fun _ _ => subset_union_left))
      (hsub'.trans (pi_mono fun _ _ => subset_union_right))⟩
  -- the coefficients are Cauchy on each test kernel
  have hcau : ∀ a Φ w, IsTestKernel w → CauchySeq fun j => x j a Φ w := fun a Φ w hw => by
    obtain ⟨c, hc⟩ := hbd (ObservableProbe.single U a Φ w hw)
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε / (|c| + 1)) (by positivity)
    refine ⟨max N.1 N.2, fun i hi j hj => ?_⟩
    have h1 := hN (i, j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩
    rw [Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at h1
    obtain ⟨b, hbB, he⟩ := hdiff i j
    have hb := hc b hbB
    rw [ObservableProbe.eval_single (U := U) a Φ hw (hd b (hBS hbB) a Φ)] at hb
    rw [Real.dist_eq, show x i a Φ w - x j a Φ w = (x i - x j) a Φ w from rfl, he,
      show (t i j • b) a Φ w = t i j * b a Φ w from rfl, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb.trans ((le_abs_self c).trans
      (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)) h1
  obtain ⟨O, hO⟩ := exists_tendsto_series x (fun j => hd _ (hx j)) hcompact hcau
  have hlim : ∀ a Φ w, IsTestKernel w → Tendsto (fun j => x j a Φ w) atTop (𝓝 (O a Φ w)) :=
    fun a Φ w hw => (hO a Φ).2.2 w hw.1
  -- supports over compacts of all terms and of the limit
  have hall : HasSupportsOverCompacts U (insert O (range x)) := fun a => by
    obtain ⟨C, hCU, hC, W, K, hW, hK, hs⟩ := hBsupp a
    obtain ⟨C', hCU', hC', W', K', hW', hK', hs'⟩ := hsupp (x 0) (hx 0) a
    have hCC : IsCompact (C ∪ C') := hC.union hC'
    refine ⟨C ∪ C', union_subset hCU hCU', hCC, W ∩ W', K ∪ K',
      ⟨hW.1.inter hW'.1, fun y => ⟨hW.2 y, hW'.2 y⟩⟩, hK.union hK', fun P hP Φ hΦ => ?_⟩
    have hj := hterm a Φ _ hCC
      (fun b hb => (hs b hb Φ fun y hy => (hΦ ⟨hy.1, .inl hy.2⟩).1).trans
        (pi_mono fun _ _ => subset_union_left))
      ((hs' _ rfl Φ fun y hy => (hΦ ⟨hy.1, .inr hy.2⟩).2).trans
        (pi_mono fun _ _ => subset_union_right))
    obtain rfl | ⟨j, rfl⟩ := hP
    · exact distSupport_subset_of_tendsto (isCompact_univ_pi fun _ => hCC).isClosed
        (fun j => hd _ (hx j) a Φ) hj (hlim a Φ)
    · exact hj j
  have hdist : ∀ P ∈ insert O (range x), ∀ a Φ, IsDistribution (P a Φ) := by
    rintro P (rfl | ⟨j, rfl⟩)
    exacts [fun a Φ => (hO a Φ).1, hd _ (hx j)]
  have hsymm : ∀ a Φ, IsSymmetric (O a Φ) := fun a Φ π s hs =>
    tendsto_nhds_unique ((hO a Φ).2.2 _ (hs.1.reindex π))
      ((hlim a Φ s hs).congr fun j => ((hx j).isSymmetric Φ a.1 a.2 π s hs).symm)
  refine ⟨O, ?_, fun q => ?_⟩
  · refine ⟨hU, fun Φ i k => (hO (i, k) Φ).1, fun Φ i k => hsymm (i, k) Φ,
      fun Φ i k s hs h0 => ?_, fun Φ i k => (hO (i, k) Φ).2.1, fun Φ Ψ P hP => hflow x O hx hcompact
        (fun a Φ => ⟨(hO a Φ).1, hsymm a Φ, (hO a Φ).2.1⟩) (fun a Φ => (hO a Φ).2.2) Φ Ψ P hP,
      fun i k => ?_⟩
    · exact tendsto_nhds_unique (hlim (i, k) Φ s hs)
        (tendsto_const_nhds.congr fun j => ((hx j).isOfDegree Φ i k s hs h0).symm)
    · obtain ⟨C, hCU, hC, W, K, hW, -, hs⟩ := hall (i, k)
      exact ⟨C, hCU, hC, W, hW, fun Φ hΦ =>
        hs O (mem_insert _ _) Φ (inter_subset_left.trans hΦ)⟩
  · obtain ⟨N, hN⟩ := hall.exists_forall_eq_zero hdist q
    rw [q.eval_eq_sum (hN O (mem_insert _ _))]
    refine (tendsto_finsetSum _ fun l _ => hlim _ _ _ (q.isTestKernel l)).congr fun j => ?_
    rw [q.eval_eq_sum (hN (x j) (mem_insert_of_mem _ (mem_range_self j)))]

end QuantisationOf

end BVTheory
