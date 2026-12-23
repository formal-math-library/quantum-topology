import Canon.Jacobi.Connected
import Mathlib.GroupTheory.Perm.Sign

/-!
# Vogel's `Λ`

The rational vector space `Λ` of the antisymmetric elements of the connected part of the space of
diagrams on three fixed points. Its product is defined in `Canon.Jacobi.VogelRing`.
-/

noncomputable section

namespace Jacobi

/-- The module `Λ` of Vogel: the submodule of those elements `u` of `A(3 points)conn`, the
connected part of the space of diagrams whose univalent vertices are three fixed points, that
satisfy `σ(u) = sgn(σ) · u` for every permutation `σ` of the three points. With the product
`Jacobi.Lambda.commRing`, the insertion of one element at a trivalent vertex of the other, it is
Vogel's algebra.

See more: ohtsuki-problems-invariants p.148
Convention: the module Λ, as a submodule of the space of all diagrams on the three points modulo AS and IHX, with its structure of rational vector space; the three fixed points are 0, 1, 2, and the connected part is taken inside that space. -/
def Lambda : Submodule ℚ (Space ℚ (Fin 3)) where
  carrier := {u | u ∈ connSubmodule ℚ (Fin 3) ∧
    ∀ σ : Equiv.Perm (Fin 3), Space.relabelLegs ℚ σ u = Equiv.Perm.sign σ • u}
  add_mem' := fun ha hb =>
    ⟨Submodule.add_mem _ ha.1 hb.1, fun σ => by rw [map_add, ha.2, hb.2, smul_add]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun σ => by rw [map_zero, smul_zero]⟩
  smul_mem' := fun c _ h =>
    ⟨Submodule.smul_mem _ c h.1, fun σ => by rw [map_smul, h.2, smul_comm]⟩

namespace Lambda

/-- The inclusion of `Λ` in the space of diagrams with three legs, as a linear map. -/
def val : Lambda →ₗ[ℚ] Space ℚ (Fin 3) := Lambda.subtype

theorem val_injective : Function.Injective val := Subtype.val_injective

theorem val_mem_conn (u : Lambda) : val u ∈ connSubmodule ℚ (Fin 3) :=
  (show val u ∈ Lambda from u.2).1

theorem relabelLegs_val (u : Lambda) (σ : Equiv.Perm (Fin 3)) :
    Space.relabelLegs ℚ σ (val u) = Equiv.Perm.sign σ • val u :=
  (show val u ∈ Lambda from u.2).2 σ

end Lambda

end Jacobi
