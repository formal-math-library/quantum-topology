import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.Lemmas.Lie.PresentationLift

/-!
# Operators with the Virasoro relations

Operators `ℓ m` that satisfy the Virasoro relations with a number for the central element form a
representation of the Virasoro algebra. Two such families that commute form one of two copies.

## Main definitions

* `ComplementaryLemmas.SpinField.VirasoroRelations`: the relations.
* `ComplementaryLemmas.SpinField.pairRep`: the representation of two copies.
-/

open VirasoroAlgebra FreeLieAlgebra

noncomputable section

namespace ComplementaryLemmas.SpinField

variable {H K : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]

/-- The operators `ℓ m` satisfy the relations of the Virasoro algebra, with `c` for the central
element. -/
def VirasoroRelations (c : ℂ) (ℓ : ℤ → Module.End ℂ H) : Prop :=
  ∀ m n : ℤ, ℓ m * ℓ n - ℓ n * ℓ m =
    ((m : ℂ) - n) • ℓ (m + n) + (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 * c else 0) • 1

namespace VirasoroRelations

variable {c c' : ℂ} {ℓ ℓ' : ℤ → Module.End ℂ H}

/-- The relations on a stable subspace. -/
theorem restrict (h : VirasoroRelations c ℓ) {U : Submodule ℂ H} (hU : ∀ m, ∀ x ∈ U, ℓ m x ∈ U) :
    VirasoroRelations c fun m => (ℓ m).restrict (hU m) := fun m n =>
  LinearMap.ext fun x => Subtype.ext (congrArg (fun T => T x.1) (h m n))

/-- The relations on a product. -/
theorem prodMap (h : VirasoroRelations c ℓ) {κ : ℤ → Module.End ℂ K} (h' : VirasoroRelations c κ) :
    VirasoroRelations c fun m => (ℓ m).prodMap (κ m) := fun m n =>
  LinearMap.ext fun x => Prod.ext (congrArg (fun T => T x.1) (h m n))
    (congrArg (fun T => T x.2) (h' m n))

/-- The relations after a homomorphism of algebras. -/
theorem map (h : VirasoroRelations c ℓ) (f : Module.End ℂ H →ₐ[ℂ] Module.End ℂ K) :
    VirasoroRelations c fun m => f (ℓ m) := fun m n => by
  have := congrArg f (h m n)
  simpa only [map_sub, map_mul, map_add, map_smul, map_one] using this

/-- The relations on the first factor of a tensor product. -/
theorem rTensor (h : VirasoroRelations c ℓ) : VirasoroRelations c fun m => (ℓ m).rTensor K :=
  h.map (Module.End.rTensorAlgHom ℂ H K)

/-- The relations on the second factor of a tensor product. -/
theorem lTensor (h : VirasoroRelations c ℓ) : VirasoroRelations c fun m => (ℓ m).lTensor K :=
  h.map (Module.End.lTensorAlgHom ℂ H K)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The operators, with `c` for the central element, kill the relators of the Virasoro algebra. -/
theorem lift_eq_zero (h : VirasoroRelations c ℓ) (r : FreeLieAlgebra ℂ (Option ℤ))
    (hr : r ∈ relations) :
    FreeLieAlgebra.lift ℂ (fun o : Option ℤ => o.elim (c • (1 : Module.End ℂ H)) ℓ) r = 0 := by
  rcases hr with ⟨p, rfl⟩ | ⟨n, rfl⟩
  · simp only [map_sub, map_smul, LieHom.map_lie, lift_of_apply, Option.elim_some,
      Option.elim_none]
    rw [show ⁅ℓ p.1, ℓ p.2⁆ = ℓ p.1 * ℓ p.2 - ℓ p.2 * ℓ p.1 from rfl, h]
    split_ifs <;> push_cast <;> module
  · simp only [LieHom.map_lie, lift_of_apply, Option.elim_some, Option.elim_none]
    rw [show ⁅c • (1 : Module.End ℂ H), ℓ n⁆ = (c • 1) * ℓ n - ℓ n * (c • 1) from rfl]
    simp

/-- The representation of the Virasoro algebra by the operators. -/
def rep (h : VirasoroRelations c ℓ) : VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ H :=
  liftQuot relations (fun o : Option ℤ => o.elim (c • 1) ℓ) h.lift_eq_zero

variable (h : VirasoroRelations c ℓ) (h' : VirasoroRelations c' ℓ')
  (hc : ∀ m n, ℓ m * ℓ' n = ℓ' n * ℓ m)

include hc in
/-- The two families commute. -/
theorem lie_rep_rep (x y : VirasoroAlgebra) : ⁅h.rep x, h'.rep y⁆ = 0 := by
  induction x using Quotient.inductionOn' with | _ a => ?_
  induction y using Quotient.inductionOn' with | _ b => ?_
  refine lie_lift_lift_eq_zero _ _ (fun i j => ?_) a b
  refine sub_eq_zero.2 (?_ : _ * _ = _ * _)
  cases i <;> cases j <;> simp [hc, smul_smul, mul_comm]

/-- The representation of two copies of the Virasoro algebra by two commuting families. -/
def pairRep : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ H :=
  LieHom.coprodOfLieEqZero h.rep h'.rep (h.lie_rep_rep h' hc)

/-- The first copy acts by the first family. -/
theorem pairRep_L_zero (m : ℤ) : h.pairRep h' hc (L m, 0) = ℓ m := by
  rw [pairRep, LieHom.coprodOfLieEqZero_apply, map_zero, add_zero]
  exact liftQuot_mk_of _ _ _ _

/-- The second copy acts by the second family. -/
theorem pairRep_zero_L (m : ℤ) : h.pairRep h' hc (0, L m) = ℓ' m := by
  rw [pairRep, LieHom.coprodOfLieEqZero_apply, map_zero, zero_add]
  exact liftQuot_mk_of _ _ _ _

/-- The first central element acts by its number. -/
theorem pairRep_C_zero : h.pairRep h' hc (C, 0) = c • 1 := by
  rw [pairRep, LieHom.coprodOfLieEqZero_apply, map_zero, add_zero]
  exact liftQuot_mk_of _ _ _ _

/-- The second central element acts by its number. -/
theorem pairRep_zero_C : h.pairRep h' hc (0, C) = c' • 1 := by
  rw [pairRep, LieHom.coprodOfLieEqZero_apply, map_zero, zero_add]
  exact liftQuot_mk_of _ _ _ _

end VirasoroRelations

end ComplementaryLemmas.SpinField
