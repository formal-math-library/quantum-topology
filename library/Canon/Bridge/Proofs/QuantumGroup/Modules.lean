/-
Modules and weight spaces of the quantum group at a value of the parameter in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Other.Proofs.QuantumGroup.SpecialisationModule
import Canon.QuantumGroup.RestrictedWeight

/-!
# Modules and weight spaces in the two parts of the library

A module of the Lusztig quantum group of the other part of the library is a representation of the restricted
quantum group of this one through `QuantumGroup.RestrictedUq.otherEquiv`.  Weight spaces and the
modules of type 1 are the same on the two sides.

## Main definitions

* `QuantumGroup.RestrictedUq.otherRep`: the representation of a module of the other part of the library.
* `QuantumGroup.RestrictedUq.otherModule`: the module of a representation, in the other part of the library.
-/

noncomputable section

namespace QuantumGroup

/-- The Gaussian binomial coefficients with integer upper argument agree. -/
theorem otherQChoose_eq {R : Type*} [CommRing R] (v : Rˣ) (m : ℤ) (t : ℕ) :
    Canon.qChoose v m t = qBinomialInt v m t := by
  rw [Canon.qChoose, qBinomialInt]
  split
  · rw [otherQBinom_eq]
  · rename_i hm
    rw [otherQBinom_eq, show ((t : ℤ) - m - 1).toNat = (-m).toNat + t - 1 by omega]

namespace RestrictedUq

open Canon (LusztigSpecialisation)

variable {I : Type} (C : CartanDatum I) {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)
  (V : Type*) [AddCommGroup V] [Module k V]

section OfModule

variable [Module (LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (LusztigSpecialisation C.toOther ζ) V]

/-- A module of the other part of the library as a representation of the restricted quantum group. -/
def otherRep : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V :=
  (Algebra.lsmul k k V).comp (otherEquiv C k ζ).toAlgHom

/-- An element acts as its image in the other part of the library. -/
theorem otherRep_apply (u : RestrictedUq (RootDatum.rootLattice C) k ζ) (v : V) :
    otherRep C ζ V u v = otherEquiv C k ζ u • v :=
  rfl

/-- The weight spaces agree. -/
theorem weightSpace_otherRep (x : I → ℤ) :
    weightSpace (otherRep C ζ V) x =
      Canon.LusztigSpecialisation.weightSpace C.toOther ζ V x := by
  ext v
  rw [Canon.LusztigSpecialisation.mem_weightSpace]
  simp only [weightSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, otherRep_apply, otherEquiv_K, otherEquiv_kBinomial, otherQChoose_eq,
    CartanDatum.toOther_d, forall_and,
    show ∀ i, (RootDatum.rootLattice C).root i = Finsupp.single i 1 from fun _ => rfl]

/-- The weights agree. -/
theorem weightSpace_otherRep_ne_bot_iff (x : I → ℤ) :
    weightSpace (otherRep C ζ V) x ≠ ⊥ ↔
      Canon.LusztigSpecialisation.weightSpace C.toOther ζ V x ≠ ⊥ := by
  rw [weightSpace_otherRep]

/-- The modules of type 1 agree. -/
theorem isTypeOne_otherRep :
    IsTypeOne (otherRep C ζ V) ↔ Canon.LusztigSpecialisation.IsTypeOne C.toOther ζ V := by
  simp only [IsTypeOne, Canon.LusztigSpecialisation.IsTypeOne, weightSpace_otherRep]

end OfModule

section OfRep

variable {V} (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- A representation of the restricted quantum group as a module of the other part of the library. -/
@[reducible]
def otherModule : Module (LusztigSpecialisation C.toOther ζ) V :=
  Module.compHom V (ρ.comp (otherEquiv C k ζ).symm.toAlgHom).toRingHom

/-- The module of a representation is compatible with the scalars. -/
theorem isScalarTower_otherModule :
    letI := otherModule C ζ ρ
    IsScalarTower k (LusztigSpecialisation C.toOther ζ) V :=
  letI := otherModule C ζ ρ
  ⟨fun c u v => by
    change (ρ.comp (otherEquiv C k ζ).symm.toAlgHom) (c • u) v =
      c • (ρ.comp (otherEquiv C k ζ).symm.toAlgHom) u v
    rw [map_smul, LinearMap.smul_apply]⟩

/-- The representation of the module of a representation is the representation. -/
theorem otherRep_otherModule :
    letI := otherModule C ζ ρ
    haveI := isScalarTower_otherModule C ζ ρ
    otherRep C ζ V = ρ := by
  let _ := otherModule C ζ ρ
  have := isScalarTower_otherModule C ζ ρ
  refine AlgHom.ext fun u => LinearMap.ext fun v => ?_
  change ρ ((otherEquiv C k ζ).symm (otherEquiv C k ζ u)) v = ρ u v
  rw [AlgEquiv.symm_apply_apply]

end OfRep

end RestrictedUq

end QuantumGroup
