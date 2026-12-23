/-
Multi-filtered graded chain complexes over a polynomial ring, and quasi-isomorphism between them.
-/
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Filtered chain complexes over a polynomial ring

The objects of Section 2.1 of Manolescu, Ozsváth, Szabó and Thurston, *On combinatorial link Floer
homology*: modules over a polynomial ring `k[U_i : i ∈ σ]` with a grading by the integers, a
filtration by graded submodules indexed by the partially ordered set of families of rational
numbers `ι → ℚ`, and an endomorphism of square zero that respects the filtration and lowers the
grading by one.

The data are not bundled: a complex is given by a module `M` over `MvPolynomial σ k`, the family
of its graded pieces, the family of its filtration levels and its differential.

## Main definitions

* `Grid.IsFilteredComplex`: the laws making such data a filtered chain complex.
* `Grid.IsFilteredQuasiIso`: a map of such data is a filtered quasi-isomorphism.
* `Grid.FilteredQuasiIsomorphic`: two such data are quasi-isomorphic, through a third filtered
  chain complex.
-/

universe u v w w'

namespace Grid

/-- The laws of a filtered chain complex over the polynomial ring `k[U_i : i ∈ σ]`, for the
grading of this ring in which the variable `U_i` has the degree `g i`, a family of non-negative
rational numbers indexed by `ι`.  The data are a module `M` over the polynomial ring, the family
`grade` of its pieces of each integer degree, the family `level` of its filtration levels, indexed
by the families `s : ι → ℚ` with the coordinatewise order, and the differential `d`.

* `M` is the direct sum of the subgroups `grade e`, which are stable under the constants of the
  polynomial ring; every variable lowers the degree by two.
* The levels are submodules, each of them the sum of its homogeneous parts, which are its
  intersections with the subgroups `grade e`; they increase with `s`, the variable `U_i` carries
  the level `s` into the level `s - g i`, and the level `s` is all of `M` for all sufficiently
  large `s`.
* The differential `d` is linear over the polynomial ring, carries every level into itself, lowers
  the degree by one, and `d ∘ d = 0`.

See more: most-combinatorial-link-floer p.5
Convention: `k` is any commutative ring (the source takes the field with two elements); `graded` is read for the grading of the polynomial ring with constants in degree `0` and every variable in degree `-2`, as for the grid complex; the levels are graded submodules, as the source's `H_∗(F_s(A))` presumes. -/
structure IsFilteredComplex {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {M : Type v}
    [AddCommGroup M] [Module (MvPolynomial σ k) M] (g : σ → ι → ℚ) (grade : ℤ → AddSubgroup M)
    (level : (ι → ℚ) → Submodule (MvPolynomial σ k) M)
    (d : M →ₗ[MvPolynomial σ k] M) : Prop where
  /-- The degrees of the variables are non-negative. -/
  weight_nonneg : ∀ i, 0 ≤ g i
  /-- The module is the direct sum of its graded pieces. -/
  grade_isInternal : DirectSum.IsInternal grade
  /-- The constants preserve the degree. -/
  C_smul_mem_grade : ∀ (a : k) (e : ℤ) (m : M), m ∈ grade e →
    (MvPolynomial.C a : MvPolynomial σ k) • m ∈ grade e
  /-- Every variable lowers the degree by two. -/
  X_smul_mem_grade : ∀ (i : σ) (e : ℤ) (m : M), m ∈ grade e →
    (MvPolynomial.X i : MvPolynomial σ k) • m ∈ grade (e - 2)
  /-- The filtration is increasing. -/
  level_mono : ∀ s t : ι → ℚ, s ≤ t → level s ≤ level t
  /-- The variable `U_i` carries the level `s` into the level `s - g i`. -/
  X_smul_mem_level : ∀ (i : σ) (s : ι → ℚ) (m : M), m ∈ level s →
    (MvPolynomial.X i : MvPolynomial σ k) • m ∈ level (s - g i)
  /-- The filtration is exhaustive: all sufficiently large levels are the whole module. -/
  exists_level_eq_top : ∃ s₀ : ι → ℚ, ∀ s, s₀ ≤ s → level s = ⊤
  /-- Every level is the sum of its homogeneous parts. -/
  level_le_iSup_inf_grade : ∀ s : ι → ℚ,
    (level s).toAddSubgroup ≤ ⨆ e : ℤ, (level s).toAddSubgroup ⊓ grade e
  /-- The differential respects the filtration. -/
  d_mem_level : ∀ (s : ι → ℚ) (m : M), m ∈ level s → d m ∈ level s
  /-- The differential lowers the degree by one. -/
  d_mem_grade : ∀ (e : ℤ) (m : M), m ∈ grade e → d m ∈ grade (e - 1)
  /-- The differential squares to zero. -/
  d_comp_d : d ∘ₗ d = 0

/-- A filtered quasi-isomorphism between the data `(gradeA, levelA, dA)` on a module `A` over a
ring `R` and the data `(gradeB, levelB, dB)` on a module `B` over a ring `R'`, along a ring
homomorphism `ρ : R → R'`: a map `φ : A → B` that is semilinear along `ρ`, preserves the degree,
carries every level of `A` into the level of `B` with the same index, commutes with the
differentials, and induces a bijection from the homology of every level of `A` to the homology of
the level of `B` with the same index.  Here the homology of a level is its cycles modulo the
boundaries of its elements, so the last condition says that a cycle of the level `s` of `A` whose
image bounds in the level `s` of `B` bounds in the level `s` of `A`, and that every cycle of the
level `s` of `B` differs from the image of a cycle of the level `s` of `A` by the boundary of an
element of the level `s` of `B`.  For `ρ` the identity this is a filtered quasi-isomorphism of
complexes over one ring. -/
def IsFilteredQuasiIso {R : Type u} {R' : Type u} [CommRing R] [CommRing R'] {ρ : R →+* R'}
    {ι : Type w'} {A : Type v} {B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R' B] (gradeA : ℤ → AddSubgroup A) (levelA : (ι → ℚ) → Submodule R A)
    (dA : A →ₗ[R] A) (gradeB : ℤ → AddSubgroup B) (levelB : (ι → ℚ) → Submodule R' B)
    (dB : B →ₗ[R'] B) (φ : A →ₛₗ[ρ] B) : Prop :=
  (∀ (e : ℤ) (a : A), a ∈ gradeA e → φ a ∈ gradeB e) ∧
  (∀ (s : ι → ℚ) (a : A), a ∈ levelA s → φ a ∈ levelB s) ∧
  (∀ a : A, φ (dA a) = dB (φ a)) ∧
  ∀ s : ι → ℚ,
    (∀ a ∈ levelA s, dA a = 0 → (∃ b ∈ levelB s, dB b = φ a) → ∃ a' ∈ levelA s, dA a' = a) ∧
    (∀ b ∈ levelB s, dB b = 0 → ∃ a ∈ levelA s, dA a = 0 ∧ ∃ b' ∈ levelB s, dB b' = φ a - b)

/-- Two filtered chain complexes `A` and `B` over the polynomial ring `k[U_i : i ∈ σ]` are
quasi-isomorphic: there are a third filtered chain complex `C` over the same ring, for the same
degrees `g` of its variables, and filtered quasi-isomorphisms, linear over that ring, from `C` to
`A` and from `C` to `B`.

See more: most-combinatorial-link-floer p.5
Convention: `k` is any commutative ring, as for `Grid.IsFilteredComplex`; quasi-isomorphisms are filtered chain maps, so preserve the grading; the data of `A` and `B` need not be filtered complexes, and no complex is asked to be finitely generated. -/
def FilteredQuasiIsomorphic {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'}
    (g : σ → ι → ℚ) {A B : Type v} [AddCommGroup A] [Module (MvPolynomial σ k) A] [AddCommGroup B]
    [Module (MvPolynomial σ k) B]
    (gradeA : ℤ → AddSubgroup A) (levelA : (ι → ℚ) → Submodule (MvPolynomial σ k) A)
    (dA : A →ₗ[MvPolynomial σ k] A) (gradeB : ℤ → AddSubgroup B)
    (levelB : (ι → ℚ) → Submodule (MvPolynomial σ k) B) (dB : B →ₗ[MvPolynomial σ k] B) :
    Prop :=
  ∃ (C : Type v) (_ : AddCommGroup C) (_ : Module (MvPolynomial σ k) C)
    (gradeC : ℤ → AddSubgroup C) (levelC : (ι → ℚ) → Submodule (MvPolynomial σ k) C)
    (dC : C →ₗ[MvPolynomial σ k] C),
    IsFilteredComplex g gradeC levelC dC ∧
    (∃ φ : C →ₗ[MvPolynomial σ k] A,
      IsFilteredQuasiIso gradeC levelC dC gradeA levelA dA φ) ∧
    ∃ ψ : C →ₗ[MvPolynomial σ k] B,
      IsFilteredQuasiIso gradeC levelC dC gradeB levelB dB ψ

end Grid
