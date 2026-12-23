import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.Representation.Weight
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Examples for the representation of a character

The line of a character `χ` has weight `χ` and no other, has dimension one, and its differential
is evaluation of point derivations at `χ`.
-/

noncomputable section

namespace FDComod.CharacterSanity

open scoped TensorProduct

universe u v

variable (k : Type u) [Field k]

/-- The representation of a character has that weight. -/
theorem weightSpace_character {X : Type v} [AddCommMonoid X] (χ : X) :
    FDComod.weightSpace (BialgHom.id k _) (FDComod.character k χ) χ = ⊤ :=
  eq_top_iff.2 fun v _ => FDComod.mem_weightSpace.2 (by
    rw [show (BialgHom.id k (AddMonoidAlgebra k X)).toCoalgHom.toLinearMap = LinearMap.id from rfl,
      LinearMap.lTensor_id]
    rfl)

/-- The representation of a character has no other weight. -/
theorem weightSpace_character_ne {X : Type v} [AddCommMonoid X] {χ ψ : X} (h : ψ ≠ χ) :
    FDComod.weightSpace (BialgHom.id k _) (FDComod.character k χ) ψ = ⊥ :=
  eq_bot_iff.2 fun (v : k) hv => by
    have hw := FDComod.mem_weightSpace.1 hv
    rw [show (BialgHom.id k (AddMonoidAlgebra k X)).toCoalgHom.toLinearMap = LinearMap.id from rfl,
      LinearMap.lTensor_id] at hw
    have := congrArg (fun z => (TensorProduct.lid k (AddMonoidAlgebra k X) z).coeff ψ) hw
    change (v • AddMonoidAlgebra.single χ (1 : k)).coeff ψ =
      (v • AddMonoidAlgebra.single ψ (1 : k)).coeff ψ at this
    simp [Finsupp.single_eq_of_ne h] at this
    exact this.symm

/-- The representation of a character is a line. -/
theorem finrank_character {X : Type v} [AddCommMonoid X] (χ : X) :
    Module.finrank k (FDComod.character k χ) = 1 :=
  Module.finrank_self k

/-- The differential of a character is the evaluation of tangent vectors at it. -/
theorem differential_character {X : Type v} [AddCommGroup X] (χ : X)
    (ξ : HopfAlgebra.PointDerivation k (AddMonoidAlgebra k X)) (v : k) :
    HopfAlgebra.PointDerivation.differential (FDComod.character k χ) ξ v =
      (v * HopfAlgebra.PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single χ 1) : k) := by
  refine (HopfAlgebra.PointDerivation.differential_apply (FDComod.character k χ) ξ v).trans ?_
  show (HopfAlgebra.PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single χ 1)) • v = _
  exact mul_comm (HopfAlgebra.PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single χ 1)) v

end FDComod.CharacterSanity

end
