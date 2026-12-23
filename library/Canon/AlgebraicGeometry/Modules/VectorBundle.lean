import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf
/-!
# Vector bundles on schemes

Locally free sheaves of finite rank on a scheme, the category of them, and its strict morphisms,
those whose cokernel is locally free of finite rank.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- A sheaf of `O_X`-modules `M` is a vector bundle (a locally free sheaf of finite rank) if there
are an open cover `X = ⋃ U_i` and, on each `U_i`, finitely many sections of `M|_{U_i}` forming a
basis, so that `M|_{U_i}` is free of finite rank `n_i`. The ranks `n_i` may differ from one member
of the cover to another, and may be `0`. Equivalently each point has an open neighbourhood on which
the module is isomorphic to a finite power of the structure sheaf
(`AlgebraicGeometry.Scheme.Modules.isVectorBundle_iff_exists_restrict_iso`).

Original citation: Hartshorne, Algebraic Geometry.
See more: standard notion (Stacks Project, Tag 01C6, locally free sheaf of finite rank; Brenner, Vector bundles
and ideal closure operations, Definition 2.2; Montessinos, Algebraic algorithms for vector bundles
over curves, arXiv:2403.09449, Definition 3.0.1)
See more: simpson-moduli-ii, §9, unnumbered (p. 48).
Catalogue: rt-def-category-vector-bundles-x. -/
def Modules.IsVectorBundle (M : X.Modules) : Prop :=
  ∃ q : SheafOfModules.LocalGeneratorsData.{u} M, q.IsLocallyFreeData ∧ q.IsFiniteType

variable (X) in
/-- The category `Vect(X)` of vector bundles on a scheme `X`: the full subcategory of the category
of sheaves of `O_X`-modules on the locally free sheaves of finite rank. A morphism `E ⟶ F` in
`Vect(X)` is an `O_X`-linear morphism of sheaves, `u.hom : E.obj ⟶ F.obj` in `X.Modules`.
See more: simpson-moduli-ii, §9, unnumbered (p. 48).
Catalogue: rt-def-category-vector-bundles-x. -/
abbrev VectorBundles : Type (u + 1) :=
  ObjectProperty.FullSubcategory (Modules.IsVectorBundle (X := X))

/-- A morphism `u : E ⟶ F` of vector bundles is strict if its cokernel `coker(u)`, computed in the
abelian category of `O_X`-modules, is again a vector bundle (locally free of finite rank). Every
surjection is strict, its cokernel being `0`; multiplication by 2 on the structure sheaf of Spec ℤ
is not.
See more: simpson-moduli-ii, §9, unnumbered (p. 48).
Catalogue: rt-def-strict-morphism-vector-bundles. -/
def VectorBundles.IsStrict {E F : X.VectorBundles} (u : E ⟶ F) : Prop :=
  Modules.IsVectorBundle (cokernel u.hom)

/-- Unfolding: a morphism of vector bundles is strict if and only if the cokernel of the
underlying morphism of `O_X`-modules is a vector bundle.
See more: simpson-moduli-ii, §9, unnumbered (p. 48).
Catalogue: rt-def-strict-morphism-vector-bundles. -/
@[simp]
lemma VectorBundles.isStrict_iff {E F : X.VectorBundles} (u : E ⟶ F) :
    VectorBundles.IsStrict u ↔ Modules.IsVectorBundle (cokernel u.hom) :=
  Iff.rfl

end AlgebraicGeometry.Scheme
