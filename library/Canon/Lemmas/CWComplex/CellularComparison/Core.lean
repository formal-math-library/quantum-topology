/-
Cellular homology and singular homology of a finite-dimensional CW complex and of its coverings.
-/
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.Torsion.Bridge.Basic
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# When two cycles have the same homology class

* `AlgebraicTopology.cycleClass_eq_zero_iff`: a cycle of a chain complex of modules has homology
  class zero exactly when it is a boundary.
* `AlgebraicTopology.cycleClass_eq_cycleClass_iff`: two cycles of a chain complex of modules have
  the same homology class exactly when they differ by a boundary.
-/

open CategoryTheory Limits Set Metric AlgebraicTopology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- A cycle of a chain complex of modules has homology class zero exactly when it is a
boundary. -/
theorem cycleClass_eq_zero_iff {K : ChainComplex (ModuleCat.{max u v} R) ℕ} (n : ℕ) (x : K.X n)
    (hx : IsCycle R K n x) :
    cycleClass R K n x = 0 ↔ ∃ w : K.X (n + 1), (K.d (n + 1) n).hom w = x := by
  rw [cycleClass_of_isCycle R n x hx]
  have h := Torsion.homologyπ_eq_zero_iff K n ((K.sc n).moduleCatCyclesIso.inv.hom ⟨x, hx⟩)
  have h3 : (K.iCycles n).hom ((K.sc n).moduleCatCyclesIso.inv.hom ⟨x, hx⟩) = x :=
    iCycles_moduleCatCyclesIso_inv R n x hx
  constructor
  · intro h0
    obtain ⟨w, hw⟩ := h.1 h0
    exact ⟨w, hw.trans h3⟩
  · rintro ⟨w, hw⟩
    exact h.2 ⟨w, hw.trans h3.symm⟩

/-- Two cycles of a chain complex of modules have the same homology class exactly when they
differ by a boundary. -/
theorem cycleClass_eq_cycleClass_iff {K : ChainComplex (ModuleCat.{max u v} R) ℕ} (n : ℕ)
    (x y : K.X n) (hx : IsCycle R K n x) (hy : IsCycle R K n y) :
    cycleClass R K n x = cycleClass R K n y ↔
      ∃ w : K.X (n + 1), (K.d (n + 1) n).hom w = x - y := by
  rw [← cycleClass_eq_zero_iff R n (x - y) (hx.sub R n hy), cycleClass_sub R n x y hx hy,
    sub_eq_zero]

end AlgebraicTopology
