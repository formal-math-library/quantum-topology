/-
Filtered quasi-isomorphisms between filtered chain complexes over a polynomial ring with
coefficients in the field with two elements.
-/
import Canon.Grid.Filtered
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Filtered quasi-isomorphisms over `F₂[U₁, …, Uₙ]`

The complexes of combinatorial link Floer homology with coefficients modulo two are compared by
filtered quasi-isomorphisms: maps of filtered chain complexes over the polynomial ring
`F₂[U₁, …, Uₙ]` that induce isomorphisms on the homology of every level of the filtration.  Two
filtered chain complexes are quasi-isomorphic when a third one maps to both of them by filtered
quasi-isomorphisms.

## Main definitions

* `Grid.LevelHomology L d`: the homology of a submodule `L` of a module with an endomorphism `d`,
  the cycles of `L` modulo the boundaries of the elements of `L`.
* `Grid.LevelHomology.map`: the map induced on these homologies by a chain map carrying one
  submodule into another.
* `Grid.IsFilteredQuasiIsoModTwo`: a linear map is a filtered quasi-isomorphism.
* `Grid.QuasiIsomorphicModTwo`: two graded and filtered modules with endomorphisms are
  quasi-isomorphic, through a filtered chain complex.

The filtered chain complexes themselves are those of `Grid.IsFilteredComplex`.
-/

universe u v w w'

namespace Grid

/-- The homology of a submodule `L` of a module `M` with an endomorphism `d`: the quotient of the
cycles of `L`, the elements of `L` that `d` sends to zero, by the boundaries `d m` of the elements
`m` of `L`. -/
abbrev LevelHomology {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (L : Submodule R M) (d : M →ₗ[R] M) : Type v :=
  ↥(LinearMap.ker d ⊓ L) ⧸ (L.map d).comap (LinearMap.ker d ⊓ L).subtype

/-- The map from the homology of the submodule `LA` to the homology of the submodule `LB` induced
by a linear map `φ` that carries `LA` into `LB` and commutes with the endomorphisms: the class of
a cycle goes to the class of its image. -/
def LevelHomology.map {R : Type u} [CommRing R] {A B : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {LA : Submodule R A} {LB : Submodule R B} {dA : A →ₗ[R] A}
    {dB : B →ₗ[R] B} (φ : A →ₗ[R] B) (hl : ∀ a ∈ LA, φ a ∈ LB)
    (hc : ∀ a, φ (dA a) = dB (φ a)) : LevelHomology LA dA →ₗ[R] LevelHomology LB dB :=
  Submodule.mapQ _ _
    ((φ.domRestrict (LinearMap.ker dA ⊓ LA)).codRestrict (LinearMap.ker dB ⊓ LB) fun a =>
      Submodule.mem_inf.2 ⟨by
        have h := LinearMap.mem_ker.1 (Submodule.mem_inf.1 a.2).1
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ← hc, h, map_zero],
        hl _ (Submodule.mem_inf.1 a.2).2⟩)
    (by
      rintro ⟨a, ha⟩ ⟨a', ha', h⟩
      refine ⟨φ a', hl a' ha', ?_⟩
      rw [← hc, h]
      rfl)

/-- A filtered quasi-isomorphism from the data `(gradeA, levelA, dA)` on a module `A` to the data
`(gradeB, levelB, dB)` on a module `B`, both modules over the polynomial ring `F₂[U_i : i ∈ σ]`
with coefficients in the field with two elements.  The data are the pieces of each integer
degree, the levels of a filtration indexed by the families `s : ι → ℚ`, and the differential.

It is a map `φ : A → B`, linear over the polynomial ring, that

* preserves the degree;
* is filtered: it carries every level of `A` into the level of `B` with the same index;
* is a chain map: it commutes with the differentials;
* induces, for every index `s`, a bijection from the homology of the level `s` of `A` to the
  homology of the level `s` of `B`, the homology of a level being its cycles modulo the
  boundaries of its elements.

See more: most-combinatorial-link-floer p.5
See more: most-combinatorial-link-floer p.5
Convention: the variables are indexed by any type `σ` and the coordinates of the filtration by any type `ι`, the source taking `σ = {1, …, n}` and `ι = {1, …, ℓ}`; the condition is stated for any graded and filtered modules with endomorphisms, the source taking filtered chain complexes (`Grid.IsFilteredComplex`). -/
structure IsFilteredQuasiIsoModTwo {σ : Type w} {ι : Type w'} {A B : Type v} [AddCommGroup A]
    [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B]
    (gradeA : ℤ → AddSubgroup A) (levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A)
    (dA : A →ₗ[MvPolynomial σ (ZMod 2)] A) (gradeB : ℤ → AddSubgroup B)
    (levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B)
    (dB : B →ₗ[MvPolynomial σ (ZMod 2)] B) (φ : A →ₗ[MvPolynomial σ (ZMod 2)] B) : Prop where
  /-- The map preserves the degree. -/
  map_grade : ∀ (e : ℤ) (a : A), a ∈ gradeA e → φ a ∈ gradeB e
  /-- The map carries every level into the level with the same index. -/
  map_level : ∀ (s : ι → ℚ) (a : A), a ∈ levelA s → φ a ∈ levelB s
  /-- The map commutes with the differentials. -/
  map_d : ∀ a : A, φ (dA a) = dB (φ a)
  /-- The map induces a bijection on the homology of every level. -/
  bijective : ∀ s : ι → ℚ, Function.Bijective (LevelHomology.map φ (map_level s) map_d)

/-- Two graded and filtered modules with endomorphisms over the polynomial ring
`F₂[U_i : i ∈ σ]`, given by data `(gradeA, levelA, dA)` on `A` and `(gradeB, levelB, dB)` on `B`,
are quasi-isomorphic: there are a filtered chain complex `C` over the same ring, for the grading
of the ring in which the variable `U_i` has the degree `g i`, and filtered quasi-isomorphisms
from `C` to `A` and from `C` to `B`.

See more: most-combinatorial-link-floer p.5
See more: most-combinatorial-link-floer p.5
Convention: the variables are indexed by any type `σ` and the coordinates of the filtration by any type `ι`, the source taking `σ = {1, …, n}` and `ι = {1, …, ℓ}`; the source takes `A` and `B` filtered chain complexes (`Grid.IsFilteredComplex`), the relation is stated for any data; no complex is asked to be finitely generated. -/
def QuasiIsomorphicModTwo {σ : Type w} {ι : Type w'} (g : σ → ι → ℚ) {A B : Type v}
    [AddCommGroup A] [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B]
    [Module (MvPolynomial σ (ZMod 2)) B] (gradeA : ℤ → AddSubgroup A)
    (levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A)
    (dA : A →ₗ[MvPolynomial σ (ZMod 2)] A) (gradeB : ℤ → AddSubgroup B)
    (levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B)
    (dB : B →ₗ[MvPolynomial σ (ZMod 2)] B) : Prop :=
  ∃ (C : Type v) (_ : AddCommGroup C) (_ : Module (MvPolynomial σ (ZMod 2)) C)
    (gradeC : ℤ → AddSubgroup C) (levelC : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) C)
    (dC : C →ₗ[MvPolynomial σ (ZMod 2)] C),
    IsFilteredComplex g gradeC levelC dC ∧
    (∃ φ : C →ₗ[MvPolynomial σ (ZMod 2)] A,
      IsFilteredQuasiIsoModTwo gradeC levelC dC gradeA levelA dA φ) ∧
    ∃ ψ : C →ₗ[MvPolynomial σ (ZMod 2)] B,
      IsFilteredQuasiIsoModTwo gradeC levelC dC gradeB levelB dB ψ

end Grid
