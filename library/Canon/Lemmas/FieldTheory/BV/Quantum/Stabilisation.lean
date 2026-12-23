/-
The first coefficient of a quantum observable and limits in the filtration by rank.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Compare

/-!
# Observables and the filtration by rank

The linearised flow is triangular for the rank, so the lowest coefficient of an observable is the
same at every scale, and a series whose coefficients are those of observables stabilising rank by
rank is an observable.

## Main results

* `BVTheory.QuantisationOf.coeff_eq_of_forall_lt`: the lowest coefficient does not flow.
* `BVTheory.QuantisationOf.isObservable_of_stabilises`: limits.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {S₀ : Jet T.bundle} (I : QuantisationOf G S₀) {U : Set M} {p : ℤ}

/-- **The lowest coefficient does not flow.** -/
theorem coeff_eq_of_forall_lt {O : QuantumSeries G} (hO : I.IsObservable U p O.family) {a : ℕ × ℕ}
    (h : ∀ b, seriesRank b < seriesRank a → O b = 0) {Φ Ψ : Parametrix G}
    {P : Kernel T.bundle 2} (hP : IsPropagatorDifference Φ Ψ P) : O a Φ = O a Ψ := by
  have hflow := hO.isObservableFlow Φ Ψ P hP
  refine (hO.isDistribution Φ a.1 a.2).ext_testKernel (hO.isDistribution Ψ a.1 a.2)
    (hO.hasCompactSupportIn Φ a.1 a.2).isCompact_distSupport
    (hO.hasCompactSupportIn Ψ a.1 a.2).isCompact_distSupport fun w hw => ?_
  have := hflow.coeff_sub_eq hflow.zero
    (fun j l hj w _ => congrFun (congrFun (h (j, l) hj) Φ) w) hw
  simp only [Pi.zero_apply, sub_zero] at this
  exact this.symm

/-- **Limits of observables that stabilise in each coefficient** are observables. -/
theorem isObservable_of_stabilises {O : QuantumSeries G} {Os : ℕ → QuantumSeries G}
    (hOs : ∀ N, I.IsObservable U p (Os N).family) (h : ∀ a N, seriesRank a < N → O a = Os N a) :
    I.IsObservable U p O.family := by
  have heq : ∀ i k Φ, O.family Φ i k = (Os (seriesRank (i, k) + 1)).family Φ i k := fun i k Φ =>
    congrFun (h (i, k) _ (Nat.lt_succ_self _)) Φ
  refine ⟨(hOs 0).isOpen, fun Φ i k => heq i k Φ ▸ (hOs _).isDistribution Φ i k,
    fun Φ i k => heq i k Φ ▸ (hOs _).isSymmetric Φ i k,
    fun Φ i k => heq i k Φ ▸ (hOs _).isOfDegree Φ i k,
    fun Φ i k => heq i k Φ ▸ (hOs _).hasCompactSupportIn Φ i k, fun Φ Ψ P hP => ?_, fun i k => ?_⟩
  · choose γ η hγ0 hγ hη0 hη1 hηd hdγ hdη using fun N => (hOs N).isObservableFlow Φ Ψ P hP
    have hγeq : ∀ N t, γ N t = γ 0 t := fun N =>
      interactionPath_unique (hγ N) (hγ 0) (hdγ N) (hdγ 0) ((hγ0 N).trans (hγ0 0).symm)
    refine ⟨γ 0, fun t i k => η (seriesRank (i, k) + 1) t i k, hγ0 0, hγ 0,
      fun i k w hw => (hη0 _ i k w hw).trans (by rw [heq]),
      funext fun i => funext fun k => (congrFun (congrFun (hη1 _) i) k).trans (heq i k Ψ).symm,
      fun t i k => hηd _ t i k, hdγ 0, fun i m w hw t => ?_⟩
    have hagree : ∀ j l, seriesRank (j, l) < seriesRank (i, m) →
        η (seriesRank (j, l) + 1) t j l = η (seriesRank (i, m) + 1) t j l := fun j l hj =>
      observablePath_unique (N := seriesRank (j, l) + 1) (hγ 0)
        (fun s a b => ⟨(hηd _ s a b).1, (hηd _ s a b).2.2⟩)
        (fun s a b => ⟨(hηd _ s a b).1, (hηd _ s a b).2.2⟩)
        (fun a b v hv s => by simpa only [hγeq] using hdη (seriesRank (j, l) + 1) a b v hv s)
        (fun a b v hv s => by simpa only [hγeq] using hdη (seriesRank (i, m) + 1) a b v hv s)
        (fun a b hab v hv => by
          rw [hη0 _ a b v hv, hη0 _ a b v hv]
          exact congrFun (congrFun ((h (a, b) _ hab).symm.trans (h (a, b) _
            (lt_trans hab (Nat.succ_lt_succ hj)))) Φ) v)
        (Nat.lt_succ_self _) t
    have hd := hdη (seriesRank (i, m) + 1) i m w hw t
    rw [hγeq] at hd
    rwa [hbarShift_congr (B := η (seriesRank (i, m) + 1) t) hagree,
      seriesCross_congr (hγ 0 t) (B' := η (seriesRank (i, m) + 1) t) fun j l hj =>
        hagree j l (seriesRank_lt_of_weight_lt hj)]
  · obtain ⟨C, hC, hCc, W, hW, hs⟩ := (hOs (seriesRank (i, k) + 1)).support i k
    exact ⟨C, hC, hCc, W, hW, fun Φ hΦ => heq i k Φ ▸ hs Φ hΦ⟩

end BVTheory.QuantisationOf
