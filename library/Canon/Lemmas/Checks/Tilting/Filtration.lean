/-
Weyl filtrations and the extensions by duals of Weyl modules, for every Cartan datum of finite type.
-/
import Canon.Lemmas.Tilting.General.Donkin

/-!
# Weyl filtrations and extensions

Let `U` be the restricted quantum group of a Cartan datum of finite type, at a unit `ζ` of a field
of characteristic zero, roots of unity included.

* `Checks.TiltingFiltration.hasWeylFiltration_iff`: a finite-dimensional `U`-module of type 1 has a
  Weyl filtration exactly when all its extensions by duals of Weyl modules of dominant highest
  weights split.
* `Checks.TiltingFiltration.nonempty_linearEquiv_prod`: the middle term of an extension of a module
  with a Weyl filtration by a module with a dual Weyl filtration is their direct sum.
-/

universe u

namespace Checks.TiltingFiltration

open Tilting QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A finite-dimensional module `M` of type 1 has a Weyl filtration exactly when, for every
dominant weight `x` and every exact sequence `0 → W → B → M → 0` in which `W` is the dual of the
Weyl module of highest weight `x` and `B` is finite-dimensional of type 1, the map `B → M` has a
section. -/
theorem hasWeylFiltration_iff (hC : C.IsFiniteType) {M : Type u} [AddCommGroup M] [Module k M]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) M] [Module.Finite k M]
    (hM : RestrictedUq.IsTypeOne (Algebra.lsmul k k M :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k M)) :
    HasWeylFiltration C k ζ M ↔ ∀ x : I → ℤ, C.IsDominant x →
      ∀ (B : Type u) [AddCommGroup B] [Module k B]
        [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
        [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B],
        RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B) →
        ∀ (i : DualWeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
          (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] M),
          Function.Injective i → Function.Surjective p → Function.Exact i p →
          ∃ s : M →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B, p ∘ₗ s = LinearMap.id :=
  ⟨fun h _ hx => ExtensionsSplit.of_hasFiltration_left
      (W := fun y : {y : I → ℤ // C.IsDominant y} => WeylModule C k ζ y.1) h
      fun y => extensionsSplit_weylModule_dualWeylModule_of_isFiniteType C ζ hC y.2 hx,
    hasWeylFiltration_of_forall_extensionsSplit C ζ hC hM⟩

/-- Let `0 → S → B → Q → 0` be an exact sequence in which `S` has a dual Weyl filtration, `Q` has a
Weyl filtration and `B` is finite-dimensional of type 1.  Then `B` is isomorphic to the direct sum
of `S` and `Q`. -/
theorem nonempty_linearEquiv_prod (hC : C.IsFiniteType) {S Q B : Type*} [AddCommGroup S]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
    [AddCommGroup Q] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q]
    [AddCommGroup B] [Module k B] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B]
    (hB : RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B))
    (hS : HasDualWeylFiltration C k ζ S) (hQ : HasWeylFiltration C k ζ Q)
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p) :
    Nonempty (B ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S × Q) := by
  obtain ⟨e, -⟩ := ((hip.split_tfae hi hp).out 0 2 rfl rfl).1
    (exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration_of_isFiniteType C ζ hC hB hQ hS
      i p hi hp hip)
  exact ⟨e⟩

end Checks.TiltingFiltration
