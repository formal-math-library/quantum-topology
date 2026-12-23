/-
Classical observables have lifts that are finite index by index.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.ClassicalAlgebra
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Descent
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Probe
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking

/-!
# Lifts of classical observables that are finite index by index

As the lowest coefficient of an observable does not flow, a classical observable in the single
degree `k` lifts to a quantum one without coefficients of rank below that of `(0, k)`.  So lifts
can be chosen such that each coefficient depends on finitely many degrees.

## Main results

* `BVTheory.QuantisationOf.exists_lift_single`: lifts of a single degree.
* `BVTheory.QuantisationOf.exists_local_lifts`: lifts finite index by index.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory TopologicalSpace PowerSeries Filter

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

variable [SecondCountableTopology M] [BorelSpace M]
  (hlim : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
  ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o)
include hlim

/-- A coefficient of order zero that does not flow is the classical limit. -/
theorem coeff_eq_limitOf {U : Opens M} {p : ℤ} {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family)
    {k : ℕ} (hc : ∀ Φ Ψ, O (0, k) Φ = O (0, k) Ψ) (Φ : Parametrix G) :
    O (0, k) Φ = I.limitOf O k := by
  obtain ⟨ho, h⟩ := I.limitOf_spec hlim hO
  obtain ⟨Φs, hΦs, hΦsp⟩ := exists_tendsToZero_parametrices G
  refine (hO.isDistribution Φ 0 k).ext_testKernel (ho.isDistribution k)
    (hO.hasCompactSupportIn Φ 0 k).isCompact_distSupport
    (ho.hasCompactSupportIn k).isCompact_distSupport fun w hw => ?_
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun j => congrFun (hc Φ (Φs j)) w)
    (h Φs hΦs hΦsp k w hw)

variable (hP : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
    IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
  (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
  (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
  (hsurj : ∀ (U : Opens M) p o, IsClassicalObservable (U : Set M) p o →
    ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧ I.IsClassicalLimit O.family o)
include hP hex hwithin hsurj

/-- **A classical observable in a single degree `k` lifts** to an observable without coefficients
of rank below that of `(0, k)`. -/
theorem exists_lift_single (k : ℕ) : ∀ {U : Opens M} {p : ℤ} {c : Functional T.bundle k},
    c ∈ observableTerms T.bundle k (U : Set M) p → ∃ O : QuantumSeries G,
        I.IsObservable U p O.family ∧
      I.limitOf O = Pi.single k c ∧ ∀ b, seriesRank b < seriesRank (0, k) → O b = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U p c hc
    have hsingle : IsClassicalObservable (U : Set M) p (Pi.single k c : Jet T.bundle) :=
      isClassicalObservable_of_coeff fun j => by
        rcases eq_or_ne j k with rfl | hj
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hj]
          exact Submodule.zero_mem _
    suffices ∀ N ≤ seriesRank (0, k), ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧
        I.limitOf O = Pi.single k c ∧ ∀ b, seriesRank b < N → O b = 0 from this _ le_rfl
    intro N
    induction N with
    | zero =>
      obtain ⟨O, hO, h⟩ := hsurj U p _ hsingle
      exact fun _ => ⟨O, hO, I.limitOf_eq hsingle h, fun b hb => absurd hb (Nat.not_lt_zero _)⟩
    | succ N ihN =>
      intro hN
      obtain ⟨O, hO, hlimO, hzero⟩ := ihN (Nat.le_of_succ_le hN)
      by_cases hb : ∃ b, seriesRank b = N
      swap
      · exact ⟨O, hO, hlimO, fun b hbN => hzero b
          (lt_of_le_of_ne (Nat.lt_succ_iff.1 hbN) fun h => hb ⟨b, h⟩)⟩
      obtain ⟨⟨i, l⟩, rfl⟩ := hb
      have hlk : 2 * i + l < k := by
        simpa using seriesRank_lt_iff.1 (Nat.lt_of_succ_le hN)
      have hconst : ∀ Φ Ψ, O (i, l) Φ = O (i, l) Ψ := fun Φ Ψ =>
        (hex Φ Ψ).elim fun P hPd => I.coeff_eq_of_forall_lt hO hzero hPd
      have hrest : ∀ {O' : QuantumSeries G}, (∀ b, seriesRank b < seriesRank (i, l) → O' b = 0) →
          O' (i, l) = 0 → ∀ b, seriesRank b < seriesRank (i, l) + 1 → O' b = 0 :=
        fun h1 h2 b hbN => (Nat.lt_succ_iff.1 hbN).lt_or_eq.elim (h1 b) fun h =>
          (seriesRank_injective h) ▸ h2
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · refine ⟨O, hO, hlimO, hrest hzero (funext fun Φ => ?_)⟩
        rw [I.coeff_eq_limitOf hlim hO hconst, hlimO, Pi.single_eq_of_ne (by omega : l ≠ k)]
        rfl
      obtain ⟨C, hCU, hC, W, hW, hs⟩ := hO.support i l
      obtain ⟨Φ₀, hΦ₀⟩ := hwithin W hW
      obtain ⟨Q, hQ, hlimQ, hQzero⟩ := ih l (by omega) (U := U) (p := p) (c := O (i, l) Φ₀)
        ⟨hO.isDistribution Φ₀ i l, ⟨C, hCU, hC, hs Φ₀ hΦ₀⟩, hO.isSymmetric Φ₀ i l,
          hO.isOfDegree Φ₀ i l⟩
      have hQl : ∀ Φ, Q (0, l) Φ = O (i, l) Φ₀ := fun Φ => by
        rw [I.coeff_eq_limitOf hlim hQ (fun Φ Ψ => (hex Φ Ψ).elim fun P hPd =>
          I.coeff_eq_of_forall_lt hQ hQzero hPd) Φ, hlimQ, Pi.single_eq_same]
      have hR := I.isObservable_powerSeries_smul hP (-(X : PowerSeries ℝ) ^ i) hQ
      refine ⟨O + (-(X : PowerSeries ℝ) ^ i) • Q, I.isObservable_add hP hO hR, ?_,
        hrest (fun b hb => ?_) ?_⟩
      · rw [I.limitOf_add hlim hO hR, I.limitOf_smul hlim _ hQ, hlimO, map_neg, map_pow,
          constantCoeff_X, zero_pow hi.ne', neg_zero, zero_smul, add_zero]
      · show O b + ((-(X : PowerSeries ℝ) ^ i) • Q) b = 0
        rw [hzero b hb, zero_add, neg_smul]
        show -(((X : PowerSeries ℝ) ^ i • Q) b) = 0
        obtain ⟨a, m⟩ := b
        rcases lt_or_ge a i with ha | ha
        · rw [QuantumSeries.X_pow_smul_of_lt _ ha, neg_zero]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
          rw [QuantumSeries.X_pow_smul_add, hQzero (j, m) (seriesRank_lt_iff.2 ?_), neg_zero]
          rcases seriesRank_lt_iff.1 hb with h | h <;> simp only at h ⊢ <;> omega
      · show O (i, l) + ((-(X : PowerSeries ℝ) ^ i) • Q) (i, l) = 0
        rw [neg_smul]
        show O (i, l) - ((X : PowerSeries ℝ) ^ i • Q) (i, l) = 0
        rw [show (i, l) = (i + 0, l) from rfl, QuantumSeries.X_pow_smul_add, sub_eq_zero]
        exact funext fun Φ => (hconst Φ Φ₀).trans (hQl Φ).symm

/-- **Lifts finite index by index**: a classical observable has a lift whose coefficient at `a`
vanishes when the observable does in the degrees up to the weight of `a`. -/
theorem exists_lift_finite {U : Opens M} {p : ℤ} {o : Jet T.bundle}
    (ho : IsClassicalObservable (U : Set M) p o) :
    ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧ I.limitOf O = o ∧
      ∀ a, (∀ k ∈ Finset.range (2 * a.1 + a.2 + 1), o k = 0) → O a = 0 := by
  classical
  choose L hL hlimL hLzero using fun k => I.exists_lift_single hlim hP hex hwithin hsurj k
    (ho.coeff k)
  let x : ℕ → QuantumSeries G := fun k => if o k = 0 then 0 else L k
  have hx : ∀ k, I.IsObservable U p (x k).family := fun k => by
    dsimp only [x]
    split_ifs
    exacts [I.isObservable_zero hP U.isOpen, hL k]
  have hxlim : ∀ k, I.limitOf (x k) = Pi.single k (o k) := fun k => by
    dsimp only [x]
    split_ifs with h
    · rw [h, Pi.single_zero]
      exact funext fun j =>
        I.limitOf_apply_eq_zero hlim (p := p) (I.isObservable_zero hP U.isOpen) rfl
    · exact hlimL k
  have hsupp : ∀ a k, x k a ≠ 0 → k ∈ Finset.range (2 * a.1 + a.2 + 1) ∧ o k ≠ 0 := fun a k h => by
    dsimp only [x] at h
    split_ifs at h with hk
    · exact absurd rfl h
    · refine ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 fun hlt => ?_)), hk⟩
      exact h (hLzero k a (seriesRank_lt_of_weight_lt (by simpa using hlt)))
  have hfin : ∀ a, {k | x k a ≠ 0}.Finite := fun a =>
    (Finset.range (2 * a.1 + a.2 + 1)).finite_toSet.subset fun k hk => (hsupp a k hk).1
  refine ⟨(fun a => ∑ᶠ k, x k a : QuantumSeries G), I.isObservable_finsum hP U.isOpen hx hfin,
    funext fun m => ?_, fun a ha => ?_⟩
  · refine (SeriesDescent.map_finsum_apply
      (T := {O : QuantumSeries G | I.IsObservable U p O.family})
      (Q := fun k => Functional T.bundle k) (dep := fun k => {(0, k)})
      (I.isObservable_zero hP U.isOpen)
      (fun _ ha _ hb => I.isObservable_add hP ha hb)
      (fun _ hy hf => I.isObservable_finsum hP U.isOpen hy hf)
      (fun _ ha _ hb => I.limitOf_add hlim ha hb)
      (fun _ hy k h => I.limitOf_apply_eq_zero hlim hy (h _ (Finset.mem_singleton_self _)))
      hx hfin m).trans ?_
    rw [finsum_congr fun k => congrFun (hxlim k) m, finsum_eq_single _ m fun k hk =>
      Pi.single_eq_of_ne hk.symm _, Pi.single_eq_same]
  · exact finsum_eq_zero_of_forall_eq_zero fun k => by_contra fun h =>
      (hsupp a k h).2 (ha k (hsupp a k h).1)

end BVTheory.QuantisationOf

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

/-- **Lifts are local**: surjectivity with bounded lifts gives lifts in which each coefficient
depends on finitely many degrees. -/
theorem exists_local_lifts (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hlim : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o)
    (hlim_lift : ∀ (U : Opens M) p, ∀ B ⊆ {O | IsClassicalObservable (U : Set M) p O},
      IsScalarlyBounded (observableValue (U : Set M)) B → ∃ A ⊆ {O | I.IsObservable U p O.family},
        IsScalarlyBounded (ObservableProbe.eval (G := G) (U := (U : Set M))) A ∧
          I.limitOf '' A = B) :
    ∃ depLift : ℕ × ℕ → Finset ℕ, ∀ (U : Opens M) p o,
      IsClassicalObservable (U : Set M) p o → ∃ O : QuantumSeries G, I.IsObservable U p O.family ∧
          I.limitOf O = o ∧
        ∀ a, (∀ k ∈ depLift a, o k = 0) → O a = 0 := by
  refine ⟨fun a => Finset.range (2 * a.1 + a.2 + 1), fun U p o ho => I.exists_lift_finite hlim
    (fun _ _ _ h => h.isContractionKernel) exists_isPropagatorDifference hwithin
    (fun U p o ho => ?_) ho⟩
  obtain ⟨A, hA, -, hAo⟩ := hlim_lift U p {o} (fun x hx => hx ▸ ho)
    fun i => ⟨|observableValue (U : Set M) i o|, fun x hx => le_of_eq (by rw [hx])⟩
  obtain ⟨O, hO, rfl⟩ := hAo.ge rfl
  exact ⟨O, hA hO, (I.limitOf_spec hlim (hA hO)).2⟩

end BVTheory.QuantisationOf
