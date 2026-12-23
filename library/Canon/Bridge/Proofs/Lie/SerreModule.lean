import Canon.Bridge.Proofs.Lie.Serre

/-!
# Modules of a simple Lie algebra as modules of Serre's Lie algebra

A finite-dimensional module of a simple Lie algebra is, on the standard space of its dimension, a
module of Serre's Lie algebra of its Cartan datum through `Bridge.SimpleLie.serreHom`.

## Main definitions

* `Bridge.SimpleLie.serreAction`: the action.
-/

noncomputable section

open LieAlgebra QuantumGroup

namespace Bridge.SimpleLie

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H} {C : CartanDatum ι} {I : Type}
  [DecidableEq I] (e : I ≃ ι) (hA : ∀ i j, C.cartan i j = b.A j i)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Serre's Lie algebra acting on the coordinates of a module in a basis. -/
def serreAction :
    (datum C e).lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin (Module.finrank ℂ V) → ℂ) :=
  (Module.finBasis ℂ V).equivFun.lieConj.toLieHom.comp
    ((LieModule.toEnd ℂ g V).comp (serreHom e hA))

/-- The action on coordinates is the action of the module through the homomorphism. -/
theorem serreAction_equivFun (x : (datum C e).lieAlgebra ℂ) (v : V) :
    serreAction e hA V x ((Module.finBasis ℂ V).equivFun v) =
      (Module.finBasis ℂ V).equivFun ⁅serreHom e hA x, v⁆ := by
  simp [serreAction, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply]

end Bridge.SimpleLie

end
