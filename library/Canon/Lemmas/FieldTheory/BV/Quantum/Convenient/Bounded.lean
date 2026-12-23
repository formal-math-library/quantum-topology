/-
Bounded sets of quantum observables.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.Lemmas.FieldTheory.BV.Convenient.CommonSupport
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Probe
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Bounded sets of quantum observables

A set of series, each with supports over compacts, is bounded on all probes exactly when it has
its supports over compacts in common and is bounded coefficient by coefficient on every test
kernel: otherwise multiples of test kernels that leave the supports allowed so far would make a
probe with unbounded values.

## Main results

* `BVTheory.exists_dist_subset_diagonalNhd`: a diagonal neighbourhood is uniform over a compact.
* `BVTheory.HasSupportsOverCompacts.of_isScalarlyBounded`: common supports of a bounded set.
* `BVTheory.isScalarlyBounded_eval_iff`: the description of bounded sets.
-/

open scoped Manifold ContDiff
open MeasureTheory Filter Set TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {U : Set M}
  {B : Set (QuantumSeries G)}

/-- Over a compact set a neighbourhood of the diagonal contains the pairs of points closer than
some positive distance. -/
theorem exists_dist_subset_diagonalNhd {X : Type*} [MetricSpace X] {W : Set (Fin 2 → X)}
    (hW : IsDiagonalNhd W) {K : Set X} (hK : IsCompact K) :
    ∃ δ > 0, ∀ x : Fin 2 → X, x 0 ∈ K → dist (x 0) (x 1) < δ → x ∈ W := by
  have hpair : Continuous fun p : X × X => (![p.1, p.2] : Fin 2 → X) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [continuous_fst, continuous_snd]
  have hV : IsOpen ((fun p : X × X => (![p.1, p.2] : Fin 2 → X)) ⁻¹' W) := hW.1.preimage hpair
  obtain ⟨δ, hδ, hsub⟩ := (hK.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open
    hV (by
      rintro _ ⟨x, -, rfl⟩
      show (![x, x] : Fin 2 → X) ∈ W
      rw [show (![x, x] : Fin 2 → X) = fun _ => x by funext i; fin_cases i <;> rfl]
      exact hW.2 x)
  refine ⟨δ, hδ, fun x hx hd => ?_⟩
  have h := hsub (Metric.mem_thickening_iff.2 ⟨(x 0, x 0), mem_image_of_mem _ hx,
    (show dist (x 0, x 1) (x 0, x 0) < δ by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]; exact hd)⟩)
  rw [show x = ![x 0, x 1] by funext i; fin_cases i <;> rfl]
  exact h

variable [T2Space M] [SecondCountableTopology M]

/-- **A bounded set has its supports over compacts in common.** -/
theorem HasSupportsOverCompacts.of_isScalarlyBounded (hU : IsOpen U)
    (hd : ∀ O ∈ B, ∀ a Φ, IsDistribution (O a Φ))
    (hsupp : ∀ O ∈ B, HasSupportsOverCompacts U ({O} : Set (QuantumSeries G)))
    (hbd : IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) B) :
    HasSupportsOverCompacts U B := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let := metrizableSpaceMetric M
  intro a
  by_contra hn
  push Not at hn
  obtain ⟨C, hC, hCU⟩ := exists_exhaustion n hU
  obtain ⟨L, hL, hLM⟩ := exists_exhaustion n (M := M) isOpen_univ
  have hCmono : Monotone C :=
    monotone_nat_of_le_succ fun j => (hC j).2.2.trans interior_subset
  have hLmono : Monotone L :=
    monotone_nat_of_le_succ fun j => (hL j).2.2.trans interior_subset
  let W : ℕ → Set (Fin 2 → M) := fun m => {x | dist (x 0) (x 1) < 1 / (m + 1 : ℝ)}
  have hW : ∀ m, IsDiagonalNhd (W m) := fun m =>
    ⟨isOpen_lt (Continuous.dist (continuous_apply 0) (continuous_apply 1)) continuous_const,
      fun x => by
        show dist x x < _
        rw [dist_self]
        positivity⟩
  have hm : ∀ m, ∃ O ∈ B, ∃ (Φ : Parametrix G) (s : Kernel T.bundle a.2),
      distSupport Φ.1 ∩ {x | x 0 ∈ L m} ⊆ W m ∧ IsTestKernel s ∧
        tsupport s ⊆ (Set.univ.pi fun _ => C m)ᶜ ∧ O a Φ s ≠ 0 := fun m => by
    obtain ⟨O, hO, Φ, hΦ, hsub⟩ := hn (C m) (hC m).2.1 (hC m).1 (W m) (L m) (hW m) (hL m).1
    obtain ⟨x, hx, hxP⟩ := not_subset.1 hsub
    obtain ⟨s, hs, hsW, hne⟩ :=
      hx _ (isCompact_univ_pi fun _ => (hC m).1).isClosed.isOpen_compl hxP
    exact ⟨O, hO, Φ, s, hΦ, hs, hsW, hne⟩
  choose O hOB Φ s hsmall hs hsC hne using hm
  -- the probe of all the terms, on which each series ends as zero
  have hleave : ∀ (V : Set (Fin 2 → M)) (K D : Set M), IsDiagonalNhd V → IsCompact K → D ⊆ U →
      IsCompact D → ∀ᶠ m in atTop, distSupport (Φ m).1 ∩ {x | x 0 ∈ K} ⊆ V ∧
        Disjoint (tsupport (s m)) (Set.univ.pi fun _ => D) := by
    intro V K D hV hK hDU hD
    obtain ⟨δ, hδ, hδV⟩ := exists_dist_subset_diagonalNhd hV hK
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N₂, hN₂⟩ := hLM K (subset_univ K) hK
    obtain ⟨N₃, hN₃⟩ := hCU D hDU hD
    refine eventually_atTop.2 ⟨max N₁ (max N₂ N₃), fun m hm => ?_⟩
    simp only [max_le_iff] at hm
    refine ⟨fun x hx => hδV x hx.2 ?_, ?_⟩
    · refine (hsmall m ⟨hx.1, hLmono hm.2.1 (hN₂ hx.2)⟩ : x ∈ W m).trans_le ?_
      refine le_trans ?_ hN₁.le
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm.1)
    · exact disjoint_left.2 fun x hx hxD => hsC m hx fun i hi =>
        hCmono hm.2.2 (hN₃ (hxD i hi))
  let q₀ : ObservableProbe G U := ⟨a, Φ, s, hs, fun V K D hV hK hDU hD =>
    (hleave V K D hV hK hDU hD).mono fun _ h => Or.inr h⟩
  choose N hN using fun m =>
    (hsupp (O m) (hOB m)).exists_forall_eq_zero (by rintro P rfl; exact hd _ (hOB m)) q₀
  -- a subsequence and its coefficients
  let μ : ℕ → ℕ := fun l => (fun m => max (N m) (m + 1))^[l] 0
  have hμs : ∀ l, μ (l + 1) = max (N (μ l)) (μ l + 1) := fun l =>
    Function.iterate_succ_apply' _ l 0
  have hμ : StrictMono μ := strictMono_nat_of_lt_succ fun l => by
    rw [hμs]; exact lt_max_of_lt_right (Nat.lt_succ_self _)
  let v : ℕ → ℕ → ℝ := fun i l => O (μ i) a (Φ (μ l)) (s (μ l))
  let S : ℕ → ℕ → ℝ := fun l => Nat.rec (fun _ => 0)
    (fun l S i => S i + (l + 1 - S l) / v l l * v i l) l
  have hS : ∀ l i, S (l + 1) i = S l i + (l + 1 - S l l) / v l l * v i l := fun _ _ => rfl
  let c : ℕ → ℝ := fun l => (l + 1 - S l l) / v l l
  let q : ObservableProbe G U := {
    index := a
    parametrix := fun l => Φ (μ l)
    kernel := fun l => c l • s (μ l)
    isTestKernel := fun l => ⟨(hs _).1.const_smul _,
      (hs _).2.mono (Function.support_const_smul_subset _ _)⟩
    eventually_leaves := fun V K D hV hK hDU hD =>
      (hμ.tendsto_atTop.eventually (hleave V K D hV hK hDU hD)).mono fun l h =>
        Or.inr ⟨h.1, h.2.mono_left (closure_mono (Function.support_const_smul_subset _ _))⟩ }
  have hterm : ∀ i l, O (μ i) a (Φ (μ l)) (c l • s (μ l)) = c l * v i l := fun i l =>
    (hd _ (hOB _) _ _).map_smul _ _ ((hs _).isAdmissible _)
  have hval : ∀ i, q.eval (O (μ i)) = (i : ℝ) + 1 := fun i => by
    rw [q.eval_eq_sum (N := i + 1) fun l hl => ?_]
    · have hsum : ∀ l, ∑ j ∈ Finset.range l, c j * v i j = S l i := fun l => by
        induction l with
        | zero => rfl
        | succ l ih => rw [Finset.sum_range_succ, ih, hS]
      show ∑ l ∈ Finset.range (i + 1), O (μ i) a (Φ (μ l)) (c l • s (μ l)) = _
      simp only [hterm]
      rw [hsum, hS, div_mul_cancel₀ _ (hne (μ i) : v i i ≠ 0)]
      ring
    · show O (μ i) a (Φ (μ l)) (c l • s (μ l)) = 0
      rw [hterm]
      refine mul_eq_zero_of_right _ (hN (μ i) (O (μ i)) rfl (μ l) ?_)
      calc N (μ i) ≤ μ (i + 1) := hμs i ▸ le_max_left _ _
        _ ≤ μ l := hμ.monotone hl
  obtain ⟨b, hb⟩ := hbd q
  obtain ⟨i, hi⟩ := exists_nat_gt b
  have h := hb _ (hOB (μ i))
  rw [hval, abs_of_nonneg (by positivity)] at h
  linarith

/-- **Bounded sets** of series with supports over compacts are those with supports over compacts in
common whose coefficients are bounded on each test kernel. -/
theorem isScalarlyBounded_eval_iff (hU : IsOpen U)
    (hd : ∀ O ∈ B, ∀ a Φ, IsDistribution (O a Φ))
    (hsupp : ∀ O ∈ B, HasSupportsOverCompacts U ({O} : Set (QuantumSeries G))) :
    IsScalarlyBounded (ObservableProbe.eval (G := G) (U := U)) B ↔
      HasSupportsOverCompacts U B ∧ ∀ (a : ℕ × ℕ) (Φ : Parametrix G) (w : Kernel T.bundle a.2),
        IsTestKernel w → ∃ c : ℝ, ∀ O ∈ B, |O a Φ w| ≤ c := by
  refine ⟨fun hbd => ⟨.of_isScalarlyBounded hU hd hsupp hbd, fun a Φ w hw => ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := hbd (ObservableProbe.single U a Φ w hw)
    exact ⟨c, fun O hO => ObservableProbe.eval_single (U := U) a Φ hw (hd O hO a Φ) ▸ hc O hO⟩
  · rintro ⟨hs, hb⟩ q
    obtain ⟨N, hN⟩ := hs.exists_forall_eq_zero hd q
    choose c hc using fun j => hb q.index (q.parametrix j) (q.kernel j) (q.isTestKernel j)
    refine ⟨∑ j ∈ Finset.range N, c j, fun O hO => ?_⟩
    rw [q.eval_eq_sum (hN O hO)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hc j O hO)

end BVTheory
