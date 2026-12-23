/-
The orbifold of a Reshetikhin–Turaev theory exists.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Assembly
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Main

/-!
# The orbifold of a Reshetikhin–Turaev theory exists

The maps that a special orbifold datum in a modular category gives to the triangulations of a
bordism and the foams dual to them depend only on the bordism and the triangulations of its two
ends.  So every special orbifold datum has an orbifold theory.

## Main results

* `DefectTQFT.OrbifoldRTTheory.exists_forStateSums_eq`: all state sums of a bordism between two
  triangulations are one map.
* `DefectTQFT.OrbifoldRTTheory.nonempty`: the orbifold exists.
-/

open CategoryTheory MonoidalCategory FieldTheoryResults.Orbifold

noncomputable section

universe v u

namespace DefectTQFT.OrbifoldRTTheory

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The state sum does not depend on the triangulation**: between given triangulations of its ends
all triangulations of a bordism and all foams dual to them, without their discs, give one map. -/
theorem exists_forStateSums_eq (hC : TensorCat.IsModular k θ) {r : k}
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (D : SpecialOrbifoldDatum k θ)
    (Z : RTTheory k θ r) {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface) :
    ∃ Ψ, ForStateSums Z.map D W τ τ' (· = Ψ) := by
  obtain ⟨V, hV, -⟩ := exists_values_of_inputs (D := D) hC hr Z (Rigidity.hasFigures Z hC hr)
  exact ⟨V W τ τ', hV.exists_foam W.toBordismB τ τ', hV.map_foam W τ τ'⟩

/-- **The orbifold exists** for every special orbifold datum and every theory of a modular category
over an algebraically closed field. -/
theorem nonempty (hC : TensorCat.IsModular k θ) {r : k}
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (D : SpecialOrbifoldDatum k θ)
    (Z : RTTheory k θ r) : Nonempty (OrbifoldRTTheory D Z) :=
  nonempty_orbifoldRTTheory_of_weightedBalls hC hr D Z
    (fun _ _ _ t _ => Dual.exists_isDualGraph D t) (Rigidity.hasFigures Z hC hr)
    (hasWeightedPillow D hC.1.2) (hasWeightedBall_zeroOne D hC.1.2)
    (hasWeightedBall_oneFour D hC.1.2) (hasWeightedBall_threeFour D hC.1.2)

end DefectTQFT.OrbifoldRTTheory

end
