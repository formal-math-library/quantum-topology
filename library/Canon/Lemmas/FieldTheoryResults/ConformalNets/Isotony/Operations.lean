/-
Defects that are isotonic on all intervals form a part of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Basic
import Canon.FieldTheoryResults.ConformalNets.Operations
import Canon.FieldTheoryResults.ConformalNets.TensorProducts

/-!
# Fully isotonic defects form a part of the 3-category

A defect is asked to be injective on genuinely bicoloured intervals. Those that are injective on the
white and the black intervals too are closed under all operations on 1-morphisms of the 3-category
of conformal nets. So the 3-category restricts to them.

## Main results

* `FieldTheoryResults.ConformalNets.fullyIsotonic_defects_closed`: closure under the operations.
-/

open ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- **The 3-category of conformal nets restricts to the defects with all maps injective**, also
those of white and of black intervals: they contain the identity defects and are closed under
fusion, under tensor products, under isomorphisms and under equivalence by invertible sectors. -/
theorem fullyIsotonic_defects_closed (O : Operations) (T : SpatialTensor) :
    (∀ A : FiniteNet, (Defect.identity A).net.IsFullyIsotonic) ∧
    (∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C), D.net.IsFullyIsotonic →
      E.net.IsFullyIsotonic → (O.comp D E).net.IsFullyIsotonic) ∧
    (∀ X Y : DefectObj, X.defect.net.IsFullyIsotonic → Y.defect.net.IsFullyIsotonic →
      (T.defect X Y).net.IsFullyIsotonic) ∧
    (∀ {X Y : DefectObj}, (X ⟶ Y) → X.defect.net.IsFullyIsotonic →
      Y.defect.net.IsFullyIsotonic) ∧
    ∀ {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E), H.sector.IsInvertible →
      (D.net.IsFullyIsotonic ↔ E.net.IsFullyIsotonic) :=
  ⟨fun A => BicolouredNet.isFullyIsotonic_identity A.net,
    fun {_ B _} D E hD hE => (O.fusion D E).isFullyIsotonic B.isConformal.toSatisfiesAxioms hD hE,
    fun X Y => (T.product₁ X Y).isFullyIsotonic, fun f h => h.of_defectIsoOver f.iso,
    fun {A B} _ _ _ h => BicolouredNet.isFullyIsotonic_iff_of_isInvertible
      A.isConformal.toSatisfiesAxioms B.isConformal.toSatisfiesAxioms h⟩

end FieldTheoryResults.ConformalNets
