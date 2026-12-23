/-
Tilting modules of the restricted quantum group of finite type over any commutative ring.
-/
import Canon.Export.QuantumGroup.RestrictedHopf
import Canon.Tilting.Basic

/-!
# Tilting modules in any characteristic

`Tilting.IsTilting` takes the dual of a Weyl module with the Hopf structure that the restricted
quantum group has over an algebra over the rational numbers.  For a Cartan datum of finite type
that structure exists over every commutative ring, and this file defines dual Weyl filtrations
and tilting modules with it.  Over an algebra over the rational numbers nothing changes.

## Main definitions

* `Export.HasDualWeylFiltrationOfIsFiniteType`: having a dual Weyl filtration.
* `Export.IsTiltingOfIsFiniteType`: being a tilting module.
-/

namespace Export

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType) (B : Type*)
  [CommRing B] (ζ : Bˣ)

/-- A module `V` over the restricted quantum group `U` of a Cartan datum of finite type, at a
unit `ζ` of a commutative ring `B`, has a *dual Weyl filtration* when it has a finite chain of
submodules, from `0` to `V`, in which each quotient of neighbours is isomorphic as a `U`-module
to the dual of the Weyl module `W` of some dominant highest weight: the functionals on `W`, on
which `u` sends `φ` to `w ↦ φ (S u • w)` with `S` the antipode.

See more: sawin-roots-of-unity p.15
Convention: any commutative ring and unit are allowed, the Hopf structure being `Export.restrictedHopfAlgebra`; the dual is made a left module with the antipode, not its inverse; over an algebra over the rational numbers this is `Tilting.HasDualWeylFiltration`. -/
def HasDualWeylFiltrationOfIsFiniteType (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] : Prop :=
  letI := restrictedHopfAlgebra (RootDatum.rootLattice C) B ζ hC
  ∃ (n : ℕ) (F : Fin (n + 1) → Submodule (RestrictedUq (RootDatum.rootLattice C) B ζ) V),
    F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ (∀ j : Fin n, F j.castSucc ≤ F j.succ) ∧
      ∀ j : Fin n, ∃ x : {x : I → ℤ // C.IsDominant x},
        ∃ e : (F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ)) ≃+
            Module.Dual B (Tilting.WeylModule C B ζ x.1),
          ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ) q,
            e (u • q) = Hopf.dualRep (Tilting.WeylModule.action C B ζ x.1) u (e q)

/-- A module over the restricted quantum group of a Cartan datum of finite type, at a unit of a
commutative ring, is a *tilting module* when it has a Weyl filtration and a dual Weyl filtration.

See more: sawin-roots-of-unity p.16
Convention: any commutative ring and unit are allowed; over an algebra over the rational numbers this is `Tilting.IsTilting`. -/
def IsTiltingOfIsFiniteType (V : Type*) [AddCommGroup V]
    [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V] : Prop :=
  Tilting.HasWeylFiltration C B ζ V ∧ HasDualWeylFiltrationOfIsFiniteType C hC B ζ V

end Export
