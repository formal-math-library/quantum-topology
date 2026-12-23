import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

/-- An algebraic group `A` over a field `k` (a group scheme of finite type over `k`) is
anti-affine when its only global functions are the constants, i.e. the structure morphism
`A ⟶ Spec k` induces an isomorphism `k = Γ(Spec k, 𝒪) ⟶ Γ(A, 𝒪)` on global sections.
The finite type hypothesis is recorded as `LocallyOfFiniteType` and `QuasiCompact` of the
structure morphism.
Original citation: Poonen (2017), Rational points on varieties, §5.9.3.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 3.3.1.
Catalogue: nt-def-anti-affine-algebraic-group. -/
def IsAntiAffine (A : Over (Spec (.of k))) [GrpObj A] : Prop :=
  IsIso A.hom.appTop ∧ LocallyOfFiniteType A.hom ∧ QuasiCompact A.hom

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Global sections `s_i ∈ Γ(X, L)` (`i ∈ ι`) of an `𝒪_X`-module `L`, for instance a line
bundle, generate `L`: the morphism `⊕_{i ∈ ι} 𝒪_X ⟶ L` sending the `i`-th basis section to
`s_i` is an epimorphism, i.e. at every point `P` the germs of the `s_i` generate the stalk `L_P`.
For a line bundle this says that at every `P` the values of the `s_i` in the one-dimensional
`k(P)`-vector space `L_P / 𝔪_P L_P` do not all vanish.
Original citation: Poonen (2017), Rational points on varieties, §2.3.5.
See more: Hoskins, Moduli problems and geometric invariant theory; First, Highly versal torsors,
arXiv:2301.09426, Example 7.8.
Catalogue: nt-def-globally-generated-line-bundle. -/
def IsGeneratedBy (L : X.Modules) {ι : Type u}
    (s : ι → SheafOfModules.sections (R := X.ringCatSheaf) L) : Prop :=
  Epi ((SheafOfModules.freeHomEquiv (R := X.ringCatSheaf) L).symm s)

/-- An `𝒪_X`-module `L`, for instance a line bundle, is globally generated (base-point-free):
some family of global sections of `L` generates `L` (`IsGeneratedBy`).
Original citation: Poonen (2017), Rational points on varieties, §2.3.5.
See more: Hoskins, Moduli problems and geometric invariant theory; First, Highly versal torsors,
arXiv:2301.09426, Example 7.8.
Catalogue: nt-def-globally-generated-line-bundle. -/
def IsGloballyGenerated (L : X.Modules) : Prop :=
  ∃ (ι : Type u) (s : ι → SheafOfModules.sections (R := X.ringCatSheaf) L), IsGeneratedBy L s

end AlgebraicGeometry.Scheme.Modules
