import Canon.GradedModule.Restriction
import Canon.KLR.TensorProductGrading
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Finite-dimensional modules over a tensor product algebra and their derived category

Let `k` be a field and let `T^λ_ν = KLR.TensorProductAlgebra Q lam ν` be a block of Webster's
tensor product algebra, graded by `KLR.TensorProductAlgebra.grading c d Q lam ν`.

## Main definitions

* `KLR.TensorProductAlgebra.finiteModules c d Q lam ν`: the graded modules over `T^λ_ν` that
  have finite dimension over `k`.
* `KLR.TensorProductAlgebra.FMod c d Q lam ν`: the category `V^λ_α` of the finite-dimensional
  graded modules over `T^λ_ν`, with the homomorphisms that preserve the degree.
* `KLR.TensorProductAlgebra.upperComplexes c d Q lam ν`: the complexes of objects of `V^λ_α`
  that lie in `C↑`.
* `KLR.TensorProductAlgebra.upperQuasiIso c d Q lam ν`: the quasi-isomorphisms between them.
* `KLR.TensorProductAlgebra.UpperDerivedCategory c d Q lam ν`: the derived category `𝒱^λ_α`,
  the localization of the category of these complexes at the quasi-isomorphisms.
-/

universe u v

open CategoryTheory

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)
  [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)]

/-- The graded modules over the block `T^λ_ν = KLR.TensorProductAlgebra Q lam ν` of the tensor
product algebra over a field `k` that are the objects of `V^λ_α`: those that have finite
dimension over `k`. The block is graded by `KLR.TensorProductAlgebra.grading c d Q lam ν`. -/
abbrev finiteModules : ObjectProperty (GradedModuleCatB (grading c d Q lam ν)) :=
  GradedModuleCatB.isFiniteDimensional k (grading c d Q lam ν)

/-- The category `V^λ_α` of Webster, for the block `T^λ_ν = KLR.TensorProductAlgebra Q lam ν`
of the tensor product algebra over a field `k`: its objects are the graded modules over
`T^λ_ν` that have finite dimension over `k`, and its morphisms are the homomorphisms of
modules that preserve the degree. The block is graded by
`KLR.TensorProductAlgebra.grading c d Q lam ν`. An object `M` is the graded module `M.obj`
together with the fact that it is finite-dimensional, and a morphism `f` from `M` to `N` is the
linear map `f.hom.1` from `M.obj` to `N.obj`, together with the fact that it preserves the
degree.

See more: webster-knot-invariants-higher-rep p.32
Convention: the weight α is given by the multiset ν of the black labels, α = λ − Σ_{i ∈ ν} α_i; modules are graded left modules with degree-preserving maps, as the complexes of the derived category need; Q homogeneous for c and c i i = 2 * d i make the block graded, and hold for a Cartan datum. -/
abbrev FMod : Type (max u v + 1) :=
  (finiteModules c d Q lam ν).FullSubcategory

/-- The functor from `V^λ_α` to the modules over `T^λ_ν` that forgets the grading: it sends an
object to its underlying module and a morphism to its linear map. -/
noncomputable def FMod.forget :
    FMod c d Q lam ν ⥤ ModuleCat.{max u v} (TensorProductAlgebra Q lam ν) where
  obj M := ModuleCat.of _ M.obj
  map f := ModuleCat.ofHom f.hom.1

/-- The functor that forgets the grading sends the zero morphisms to the zero morphisms. -/
instance FMod.instPreservesZeroMorphismsForget :
    (FMod.forget c d Q lam ν).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The complexes of `C↑` with terms in `V^λ_α`: a complex `C` of objects of `V^λ_α`, with
differentials from `C^i` to `C^{i+1}`, has this property when there are integers `M` and `N`
such that the homogeneous component of degree `j` of the term `C^i` is zero whenever `i ≥ N`
or `i + j ≤ M`. -/
def upperComplexes : ObjectProperty (CochainComplex (FMod c d Q lam ν) ℤ) := fun C =>
  ∃ M N : ℤ, ∀ i j : ℤ, N ≤ i ∨ i + j ≤ M → (C.X i).obj.deg j = ⊥

/-- The quasi-isomorphisms between the complexes of `C↑` with terms in `V^λ_α`: the morphisms
of complexes that induce isomorphisms between the cohomology modules, in every degree, of the
underlying complexes of modules over `T^λ_ν`. -/
noncomputable def upperQuasiIso :
    MorphismProperty (upperComplexes c d Q lam ν).FullSubcategory := fun _ _ f =>
  QuasiIso (((FMod.forget c d Q lam ν).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)

/-- The derived category `𝒱^λ_α` of Webster, for the block `T^λ_ν` of the tensor product
algebra over a field `k`: the localization, at the quasi-isomorphisms, of the category of the
complexes `⋯ → C^i → C^{i+1} → ⋯` of objects of `V^λ_α = KLR.TensorProductAlgebra.FMod c d Q lam ν`
that lie in `C↑`, that is, such that for some integers `M` and `N` the homogeneous component
of degree `j` of `C^i` is zero whenever `i ≥ N` or `i + j ≤ M`. The morphisms of the category
that is localized are the morphisms of complexes, and such a morphism is a quasi-isomorphism
when it induces isomorphisms between the cohomology modules of the underlying complexes of
modules. The functor from the complexes to the derived category is
`(KLR.TensorProductAlgebra.upperQuasiIso c d Q lam ν).Q`.

See more: webster-knot-invariants-higher-rep p.32
See more: webster-knot-invariants-higher-rep p.33
Convention: cochain complexes indexed by ℤ, differentials raising the homological degree i; the derived category is the localization of these complexes at the quasi-isomorphisms, as a category, without a triangulated structure; α is given by ν, and Q, c, d are as for V^λ_α, a Cartan datum included. -/
abbrev UpperDerivedCategory : Type (max u v + 1) :=
  (upperQuasiIso c d Q lam ν).Localization

end TensorProductAlgebra

end KLR
