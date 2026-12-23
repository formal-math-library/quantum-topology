/-
Maximal vectors of tilting modules and of Weyl modules, for every Cartan datum of finite type.
-/
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.Tilting.General.HighestWeightDominant
import Canon.Lemmas.Tilting.General.HighestWeightIso
import Canon.Lemmas.Tilting.General.WeylNontrivial

/-!
# Maximal vectors of tilting modules

Let `U` be the restricted quantum group of a Cartan datum of finite type, at a unit `ζ` of a field
of characteristic zero.  A weight `x` of a `U`-module is maximal when no weight of the module lies
strictly above `x`, which means that no other weight is `x` plus a sum of simple roots.

* `Checks.TiltingHighestWeight.existsUnique_linearMap_weylModule`: a nonzero vector of maximal
  weight `x` is the image of the generator of the Weyl module of highest weight `x` under exactly
  one homomorphism.
* `Checks.TiltingHighestWeight.exists_section_of_surjective_weylModule`: a surjection of a module
  onto the Weyl module of highest weight `x` splits when no weight of the module is above `x`.
* `Checks.TiltingHighestWeight.isIndecomposableTilting_iff`: the indecomposable tilting modules of
  highest weight `x` are the indecomposable tilting modules with a vector of maximal weight `x`.
* `Checks.TiltingHighestWeight.exists_isIndecomposableTilting_iff` and
  `Checks.TiltingHighestWeight.nonempty_iso_iff`: they exist exactly for the dominant weights `x`,
  and two indecomposable tilting modules are isomorphic exactly when their highest weights agree.
* `Checks.TiltingHighestWeight.existsUnique_isIndecomposableTilting`: every indecomposable tilting
  module has exactly one highest weight.
-/

universe u

namespace Checks.TiltingHighestWeight

open Tilting QuantumGroup CategoryTheory

section WeylModule

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ)
  {X : Type*} [AddCommGroup X] [Module k X] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X] [Module.Finite k X]

/-- Let `v` be a nonzero vector of weight `x` of a finite-dimensional module none of whose weights
is strictly above `x`.  Then `x` is dominant, and exactly one homomorphism from the Weyl module of
highest weight `x` to the module sends the generator of the Weyl module to `v`. -/
theorem existsUnique_linearMap_weylModule (hC : C.IsFiniteType) {x : I → ℤ} {v : X}
    (hv : v ∈ RestrictedUq.weightSpace (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) x)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (hv0 : v ≠ 0) :
    C.IsDominant x ∧ ∃! f : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
      f (WeylModule.highestWeightVector C k ζ x) = v := by
  obtain ⟨hx, f, hf⟩ := exists_linearMap_weylModule_of_maximal_of_isFiniteType C ζ hC hv hmax hv0
  refine ⟨hx, f, hf, fun g hg => LinearMap.ext_on (WeylModule.span_highestWeightVector C k ζ x) ?_⟩
  rintro _ rfl
  exact hg.trans hf.symm

/-- Let `x` be a dominant weight and let `g` be a surjective homomorphism from a finite-dimensional
module of type 1 onto the Weyl module of highest weight `x`.  If no weight of the module is
strictly above `x`, then `g` has a section. -/
theorem exists_section_of_surjective_weylModule (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x)
    (hX : RestrictedUq.IsTypeOne (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X))
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace (Algebra.lsmul k k X :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X) z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (g : X →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ x)
    (hg : Function.Surjective g) :
    ∃ s : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] X,
      g ∘ₗ s = LinearMap.id := by
  have hrep : Hopf.IsRepHom (Algebra.lsmul k k X :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
      (WeylModule.action C k ζ x) (g.restrictScalars k) :=
    fun a => LinearMap.ext fun w => g.map_smul a w
  obtain ⟨v, hv, hgv⟩ := exists_mem_weightSpace_of_mem_range hrep hX
    (WeylModule.highestWeightVector_mem_weightSpace C k ζ x)
    (hg (WeylModule.highestWeightVector C k ζ x))
  have hgv' : g v = WeylModule.highestWeightVector C k ζ x := hgv
  have hv0 : v ≠ 0 := fun h0 => WeylModule.highestWeightVector_ne_zero_of_isDominant C ζ hC hx (by
    rw [← hgv', h0, map_zero])
  obtain ⟨-, s, hs, -⟩ := existsUnique_linearMap_weylModule C ζ hC hv hmax hv0
  refine ⟨s, LinearMap.ext_on (WeylModule.span_highestWeightVector C k ζ x) ?_⟩
  rintro _ rfl
  rw [LinearMap.comp_apply, hs, hgv', LinearMap.id_apply]

end WeylModule

section Indecomposable

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A finite-dimensional representation is an indecomposable tilting module of highest weight `x`
exactly when it is an indecomposable tilting module with a nonzero vector of maximal weight `x`:
`x` is a weight, and no other weight is `x` plus a sum of simple roots. -/
theorem isIndecomposableTilting_iff (hC : C.IsFiniteType) {x : I → ℤ}
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    IsIndecomposableTilting C ζ x M ↔
      isTilting C ζ M ∧ (Nontrivial M.V ∧ ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) ∧
        RestrictedUq.weightSpace M.ρ x ≠ ⊥ ∧
        ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
          y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, fun y hy hyx =>
    CartanDatum.IsFiniteType.eq_of_sub_mem_closure hC hyx (h.2.2.2 y hy)⟩,
    fun ⟨hT, hind, hx, hmax⟩ => ?_⟩
  obtain ⟨y, hy, -, -⟩ := exists_isIndecomposableTilting_of_isFiniteType C ζ hC hT hind.1 hind.2
  obtain rfl := hmax y hy.2.2.1 (hy.2.2.2 x hx)
  exact hy

/-- There is an indecomposable tilting module of highest weight `x` exactly when `x` is
dominant. -/
theorem exists_isIndecomposableTilting_iff (hC : C.IsFiniteType) (x : I → ℤ) :
    (∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      IsIndecomposableTilting C ζ x M) ↔ C.IsDominant x :=
  ⟨fun ⟨_, h⟩ => isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC h,
    exists_isIndecomposableTilting_of_isDominant_of_isFiniteType C ζ hC⟩

/-- Every indecomposable tilting module has exactly one highest weight. -/
theorem existsUnique_isIndecomposableTilting (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M)
    (hnt : Nontrivial M.V) (hind : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) :
    ∃! x : I → ℤ, IsIndecomposableTilting C ζ x M := by
  obtain ⟨x, hx, -, -⟩ := exists_isIndecomposableTilting_of_isFiniteType C ζ hC hM hnt hind
  have : Fact C.IsFiniteType := ⟨hC⟩
  exact ⟨x, hx, fun y hy => eq_of_isIndecomposableTilting_of_iso C ζ hy hx (Iso.refl M)⟩

/-- Indecomposable tilting modules are isomorphic exactly when their highest weights agree. -/
theorem nonempty_iso_iff (hC : C.IsFiniteType) {x y : I → ℤ}
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : IsIndecomposableTilting C ζ x M) (hN : IsIndecomposableTilting C ζ y N) :
    Nonempty (M ≅ N) ↔ x = y := by
  have : Fact C.IsFiniteType := ⟨hC⟩
  refine ⟨fun ⟨e⟩ => eq_of_isIndecomposableTilting_of_iso C ζ hM hN e, ?_⟩
  rintro rfl
  exact nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC hM hN

end Indecomposable

end Checks.TiltingHighestWeight
