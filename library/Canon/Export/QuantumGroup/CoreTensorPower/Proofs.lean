/-
Proof: zero-linking bottom tangle invariants lie in the core subalgebra.
-/
import Canon.Export.QuantumGroup.CoreTensorPower.Statements
import Canon.Bridge.Proofs.QuantumGroup.Formal.TangleInvariant
import Canon.Bridge.Proofs.QuantumGroup.Formal.Twist

/-!
# Proof that zero-linking bottom tangle invariants lie in the core subalgebra
-/

noncomputable section

namespace Export

open QuantumGroup QuantumGroup.UhSqrt PowerSeries Bridge.UhFormal Canon.FormalQuantumGroup

/-- The submodule `X_h` is a core subalgebra `B` of the quantum group over `ℂ⟦√h⟧`, the same
for every longest reduced word, and the universal invariant of a bottom tangle with zero linking
matrix lies in `B^{⊗̂ n}`.

Route: as in the part on the core subalgebra and on bottom tangles of the library's
`exists_isCoreSubalgebra_and_twistForm_invariant_proved`, from the same lemmas: core axioms `Bridge.UhFormal.isCoreSubalgebra`,
independence of the word `Bridge.UhFormal.coreSubmodule_word_eq`, bottom tangles
`Bridge.UhFormal.bottomTangleInvariant_mem_range`. Departures: those of these lemmas. -/
theorem bottomTangleInvariant_mem_coreTensorPower_proved {I : Type} [Fintype I] [DecidableEq I]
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
            LinearMap.range (Hadic.completedPowerMap ℂ n B.val.toLinearMap) := by
  intro t
  have h := isStandardData_toOther (k := ℂ) hC hw
  have hR := (square_rMatrixOp hC.1 h).trans (coe_rootRMatrix h)
  exact ⟨coreSubalgebra h, (coreSubmodule_eq h).symm,
    fun w' hw' => coreSubmodule_word_eq h (isStandardData_toOther hC hw'),
    (isCoreSubalgebra h hC.1).toIsTopologicalHopfSubalgebra,
    (isCoreSubalgebra h hC.1).adjoint_mem,
    fun n d hd h0 => bottomTangleInvariant_mem_range h hR hw hd h0⟩

end Export

end
