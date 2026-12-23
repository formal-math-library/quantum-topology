/-
Smooth families of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Dual
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.SmoothFamilies

/-!
# Smooth families of quantum observables

The quantum observables on an open set form a convenient vector space.  A family of observables
over `ℝᵐ` is smooth there if each of its coefficients is smooth on each test kernel and, over
compact sets of parameters and for small parametrices, the supports lie in one compact subset of the
open set.

## Main results

* `BVTheory.Quantisation.contDiff_observablesDual_iff`: smooth families of observables.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

universe u

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [SecondCountableTopology M] [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}
  (I : Quantisation G) {U : Set M} {p : ℤ}

/-- **Smooth families of observables**: a family over `ℝᵐ` is smooth under all bounded linear forms
exactly when each coefficient is smooth on each test kernel and the family is bounded over each
compact set of parameters. -/
theorem contDiff_observablesDual_iff (hU : IsOpen U) {m : ℕ}
    {O : EuclideanSpace ℝ (Fin m) → QuantumSeries G} (hO : ∀ t, I.IsObservable U p (O t).family) :
    (∀ φ ∈ I.observablesDual U p, ContDiff ℝ ∞ fun t => φ (O t)) ↔
      (∀ (a : ℕ × ℕ) (Φ : Parametrix G) (w : Kernel T.bundle a.2), IsTestKernel w →
        ContDiff ℝ ∞ fun t => O t a Φ w) ∧
      ∀ K, IsCompact K → IsBoundedObservables U (O '' K) := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  have hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P := exists_isPropagatorDifference
  have hW : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W :=
    fun _ => G.exists_isWithin
  have hs {K : Set (EuclideanSpace ℝ (Fin m))} : O '' K ⊆ {O | I.IsObservable U p O.family} :=
    image_subset_iff.2 fun t _ => hO t
  have hS := I.isConvenientOn_eval (p := p) hP hW hU
  refine ⟨fun h => ⟨fun a Φ w hw => ?_, fun K hK => ?_⟩, fun h φ hφ => ?_⟩
  · have h1 := h _ (I.observableProbe_eval_mem_dual (p := p) hP hW hU
      (ObservableProbe.single U a Φ w hw))
    simpa only [ObservableProbe.eval_single a Φ hw ((hO _).isDistribution Φ a.1 a.2)] using h1
  · refine (I.isScalarlyBounded_observablesDual_iff_isBoundedObservables hP hW hU hs).1 fun φ => ?_
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h φ.1 φ.2).continuous.continuousOn
    exact ⟨C, forall_mem_image.2 hC⟩
  · refine (ConvenientCurves.isScalarlyBoundedMap_iff_contDiff hS (ζ := fun _ : Unit => φ)
      (f := id) fun _ r x hx y hy => ?_).1 (fun B hB hb _ => ?_) m O hO (fun q => ?_) ()
    · exact (hφ.1 _ (hS.smul_mem r x hx) y hy).trans (congrArg (· + φ y) (hφ.2.1 r x hx))
    · rw [image_id]
      exact hφ.2.2 B hB
        ((I.isScalarlyBounded_eval_iff_isBoundedObservables (p := p) hP hW hU hB).1 hb)
    · refine contDiff_iff_contDiffAt.2 fun t => ?_
      obtain ⟨N, hN⟩ := (h.2 _ (isCompact_closedBall t 1)).2.exists_forall_eq_zero
        (forall_mem_image.2 fun s _ a Φ => (hO s).isDistribution Φ a.1 a.2) q
      refine (ContDiff.sum (s := Finset.range N) fun j _ => h.1 q.index (q.parametrix j) _
        (q.isTestKernel j)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds t one_pos] with s hs
      exact q.eval_eq_sum (hN _ (mem_image_of_mem O hs))

end BVTheory.Quantisation
