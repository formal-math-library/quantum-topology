/-
Statement: zero-linking bottom tangle invariants lie in the core subalgebra.
-/
import Canon.Hadic.Core
import Canon.QuantumGroup.UhCore
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhSqrtInvariant
import Mathlib.Data.Complex.Basic

/-!
# Bottom tangles with zero linking matrix and the core subalgebra
-/

namespace Export

open QuantumGroup PowerSeries

/-- Let `C` be the Cartan datum of a finite-dimensional simple Lie algebra and `w` a longest
reduced word.  The submodule `X_h` of Habiro and Lê in the quantum group `U_√h` is a topological
Hopf subalgebra `B`, stable under the adjoint action, and does not depend on `w`: their core
subalgebra.  For every `n`-component bottom tangle with zero linking matrix, drawn by a sliced
word `d`, the universal invariant `J_T` lies in the image of `B^{⊗̂ n}` in `U_√h^{⊗̂ n}`.

Catalogue: qt-thm-w-export-rootuniversalinvariant-mem-coretensorpower
Convention: scalars are extended from `ℂ⟦h⟧` to `ℂ⟦√h⟧`, where Habiro and Lê define the core subalgebra; a tangle is given by a sliced diagram, framed by the blackboard. -/
theorem bottomTangleInvariant_mem_coreTensorPower {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (w : List I) (hw : C.IsLongestWord w) :
    let t : ℂ⟦X⟧ := (2⁻¹ : ℚ) • (X : ℂ⟦X⟧)
    ∃ B : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C),
      Subalgebra.toSubmodule B = UhSqrt.coreSubmodule ℂ C w ∧
      (∀ w' : List I, C.IsLongestWord w' →
        UhSqrt.coreSubmodule ℂ C w' = UhSqrt.coreSubmodule ℂ C w) ∧
      Hadic.IsTopologicalHopfSubalgebra ℂ (A := UhSqrt ℂ C)
        (UhB.comul ℂ C t) (UhB.antipode ℂ C t) B ∧
      (∀ a : UhSqrt ℂ C, ∀ x ∈ B,
        Hadic.adjoint ℂ (A := UhSqrt ℂ C) (UhB.comul ℂ C t)
          (UhB.antipode ℂ C t) a x ∈ B) ∧
      ∀ (n : ℕ) (d : List (List Diagram.Elementary)),
        Diagram.Sliced.IsBottomTangle d n → Diagram.Sliced.bottomLinkingMatrix d n = 0 →
          UhSqrt.universalInvariant ℂ C hC.1 ⟨w, hw⟩ d n ∈
            LinearMap.range (Hadic.completedPowerMap ℂ n B.val.toLinearMap) :=
  sorry

end Export
