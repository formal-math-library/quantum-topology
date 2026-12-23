/-
The invariant of bottom tangles with zero linking matrix in the completed powers of the core
subalgebra of the quantum group over series in a square root.
-/
import Canon.Bridge.Proofs.Diagram.SlicedColours
import Canon.Bridge.Proofs.QuantumGroup.Formal.Core
import Canon.Bridge.Proofs.QuantumGroup.Formal.UniversalInvariant
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.LegCore
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TwistForm
import Canon.QuantumGroup.UhHopf

/-!
# Bottom tangles with zero linking matrix and the core subalgebra

The antipode and the balanced element `K_(-2ρ)` of `U_√h` are the classes of the series that the
other part of the library decorates diagrams with.  So, once the R-matrices correspond, the universal
invariant of a bottom tangle word is that of the diagram of the word, and for zero linking matrix
it comes from the completed power of the core subalgebra.

## Main statements

* `Bridge.UhFormal.antipode_formalClass`, `Bridge.UhFormal.rootK_neg_twoRho`: the antipode and
  the balanced element.
* `Bridge.UhFormal.bottomTangleInvariant_mem_range`: the invariant lies in the completed power of
  the core subalgebra.
* `Bridge.UhFormal.isTwistTensorValue_completedPowerForm`: products of twist forms.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {w : List I} (h : IsStandardData C.toOther (scaling k C) w)

include h in
/-- The antipode of the class of a series is the class of its antipode. -/
theorem antipode_formalClass (u : PowerSeries (Free I k)) :
    UhB.antipode k C (UhSqrt.parameter k) (formalClass C u) =
      formalClass C (antipodeLinear (scaling k C) u) := by
  refine (single k C).injective ?_
  rw [single_antipode h, single_ofFormal, rootAntipode_rootLeg, h.unop_antipode_mk, single_ofFormal]
  rfl

omit [DecidableEq I] in
/-- The balanced element `K_(-2ρ)` is the class of the balanced series of a longest word. -/
theorem rootK_neg_twoRho [DecidableEq I] (hw : C.IsLongestWord w) :
    ((UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : (U k C)ˣ) : U k C) =
      formalClass C (balancedSeries C.toOther (scaling k C) w 1) := by
  rw [rootK_eq_ofFormal, formalClass, balancedSeries, Canon.FormalQuantumGroup.K]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C.sum_wordRoot_eq_twoRho hw]
  simp [wordRoot_toOther]

variable {n : ℕ} {R : Hadic.completedTensor k (U k C) (U k C)}
  (hR : square k C R = rootMk C.toOther.a (scaling k C) 2
    (Canon.HAdic.squareParameter (k := k) (rMatrixSeries C.toOther (scaling k C) w h)))
  {d : List (List Diagram.Elementary)}

include hR in
/-- The universal invariant of a word is that of its diagram. -/
theorem power_bottomTangleInvariant_rootK (hw : C.IsLongestWord w)
    (hd : Diagram.Sliced.IsBottomTangle d n) :
    power k C n (Hadic.bottomTangleInvariant k (UhB.antipode k C (UhSqrt.parameter k)) R
        (UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : U k C) d n) =
      rootUniversalInvariant C.toOther (scaling k C) w h hd.toDiagram :=
  power_bottomTangleInvariant h (antipode_formalClass h) hR (rootK_neg_twoRho hw) hd

include hR in
/-- The universal invariant of a word with zero linking matrix lies in the completed power of the
core subalgebra. -/
theorem bottomTangleInvariant_mem_range (hw : C.IsLongestWord w)
    (hd : Diagram.Sliced.IsBottomTangle d n)
    (h0 : Diagram.Sliced.bottomLinkingMatrix d n = 0) :
    Hadic.bottomTangleInvariant k (UhB.antipode k C (UhSqrt.parameter k)) R
        (UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : U k C) d n ∈
      LinearMap.range (Hadic.completedPowerMap k n (coreSubalgebra h).val.toLinearMap) := by
  obtain ⟨z, hz⟩ := exists_corePowerIncl_eq h
    (IsStandardData.rootUniversalInvariant_mem_coreTensorPower h hd.toDiagram
      (hd.hasZeroLinkingMatrix_toDiagram h0))
  exact ⟨z, (power k C n).injective (hz.trans (power_bottomTangleInvariant_rootK h hR hw hd).symm)⟩

include hR in
/-- A tensor product of twist forms takes at the invariant of a word the values that the other
part of the library assigns to the diagram of the word. -/
theorem isTwistTensorValue_completedPowerForm (hw : C.IsLongestWord w)
    (hd : Diagram.Sliced.IsBottomTangle d n) (ε : Fin n → ℤˣ)
    (T : Fin n → coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧)
    (hT : ∀ i J, IsTwistFormValue C.toOther (scaling k C) w (ε i)
      (coreTensorBasis C.toOther (scaling k C) w h fun _ => J) (T i (coreElt h J)))
    (z : Hadic.completedPower k (coreSubalgebra h) n)
    (hz : Hadic.completedPowerMap k n (coreSubalgebra h).val.toLinearMap z =
      Hadic.bottomTangleInvariant k (UhB.antipode k C (UhSqrt.parameter k)) R
        (UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : U k C) d n) :
    IsTwistTensorValue C.toOther (scaling k C) w ε
      (rootUniversalInvariant C.toOther (scaling k C) w h hd.toDiagram)
      (Hadic.completedPowerForm k T z) := by
  obtain ⟨c, hc, hs, hform⟩ := hasSum_corePowerIncl h z
  rw [corePowerIncl_apply, hz, power_bottomTangleInvariant_rootK h hR hw hd] at hs
  exact ⟨h, c, fun i J => T i (coreElt h J), hc, hs, hT, hform T⟩

end Bridge.UhFormal

end
