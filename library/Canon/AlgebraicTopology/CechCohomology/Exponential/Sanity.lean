/-
Tests of the connecting map of the exponential sequence.
-/
import Canon.AlgebraicTopology.CechCohomology.Exponential
import Canon.AlgebraicTopology.CechCohomology.Sanity

/-!
# Tests of the connecting map of the exponential sequence

The map takes a function to zero exactly when it has a continuous logarithm, and it is bijective in
positive degrees.
-/

namespace CechCohomology

open Set Filter TopologicalSpace Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {n : ℕ}

theorem isExpConnected_expConnecting (w : CechCohomology X (Additive ℂˣ) n) :
    IsExpConnected w (expConnecting X n w) :=
  (exists_isExpConnected w).choose_spec

theorem expConnecting_eq {w : CechCohomology X (Additive ℂˣ) n} {v : CechCohomology X ℤ (n + 1)}
    (h : IsExpConnected w v) : expConnecting X n w = v :=
  (isExpConnected_expConnecting w).unique h

/-- The connecting map is an isomorphism in positive degrees. -/
theorem bijective_expConnecting : Function.Bijective (expConnecting X (n + 1)) :=
  ⟨(injective_iff_map_eq_zero _).2 fun w h =>
    IsExpConnected.eq_zero (Eq.subst (motive := IsExpConnected w) h
      (isExpConnected_expConnecting w)),
    fun v => (exists_isExpConnected_left v).imp fun _ => expConnecting_eq⟩

/-- A function goes to zero exactly if it has a continuous logarithm. -/
theorem expConnecting_eq_zero_iff (f : C(X, Additive ℂˣ)) :
    expConnecting X 0 (QuotientAddGroup.mk ⟨_, const_mem_cocycles f⟩) = 0 ↔
      ∃ g : C(X, ℂ), ∀ x, Complex.exp (g x) = (f x).toMul :=
  Iff.trans ⟨fun h => Eq.subst (motive := IsExpConnected _) h (isExpConnected_expConnecting _),
    expConnecting_eq⟩ (isExpConnected_zero_iff f)

end CechCohomology
