import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectInvariance
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectSquares
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainStacks
import Canon.Lemmas.IntegralTransform.Surface.Proofs.PieceCover

/-!
# The mapping stacks of chains of simplices of bordisms are perfect

For perfect stacks `X` and `S` all the values of the diagrams of mapping stacks over `S` of a
chain of simplices of bordisms are perfect (Ben-Zvi, Francis and Nadler, Corollary 6.8).

## Main results

* `DerivedGeometry.Prestack.isPerfectQC_chainStacks`
-/

universe u w

open CategoryTheory Opposite InfinityCat IntegralTransform.Surface

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **The mapping stacks of a chain are perfect stacks.** -/
theorem isPerfectQC_chainStacks {X S : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
    (hS : IsPerfectQC S) {n N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}} (C : BordChain n V)
    (x : (ChainEntry V)ᵒᵖ) : IsPerfectQC ((chainStacks f C).obj x).left := by
  rw [← op_unop x, chainStacks_obj]
  exact prop_surfaceStacks f (P := IsPerfectQC)
    (fun e he => IsPerfectQC.iff_of_isEquivalenceOver
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
      (ObjectProperty.homMk e) he)
    (fun a b hY hZ hW => isPerfectQC_fibreProduct hY hW hZ a b) hX hS _ _ _

end DerivedGeometry.Prestack
