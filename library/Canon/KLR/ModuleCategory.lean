import Canon.GradedModule.Restriction
import Canon.KLR.Grading
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Categories of graded modules over a Khovanov–Lauda–Rouquier algebra

Let `k` be a field and let `R(ν) = KLRAlgebra Q ν` be the Khovanov–Lauda–Rouquier algebra of
`ν ∈ ℕ[I]` with coefficients in `k`, graded by `KLRAlgebra.grading c Q ν`: the scalars and the
idempotents `1_i` have degree `0`, a dot on a strand coloured `i` has degree `i · i`, and a
crossing of strands coloured `i` and `j` has degree `-(i · j)`, where `c i j = i · j`.

## Main definitions

* `KLRAlgebra.Mod c Q ν`: the category `R(ν)-mod` of finitely generated graded left
  `R(ν)`-modules; its morphisms are the homomorphisms of modules that preserve the degree.
* `KLRAlgebra.FMod c Q ν`: the category `R(ν)-fmod`, the full subcategory of `R(ν)-mod` of the
  modules of finite dimension over `k`.
* `KLRAlgebra.PMod c Q ν`: the category `R(ν)-pmod`, the full subcategory of `R(ν)-mod` of
  the projective objects of `R(ν)-mod`.
-/

universe u v

open CategoryTheory

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (ν : Multiset I)

/-- The property of a graded left module over `R(ν)` of being finitely generated as a module
over `R(ν)`. -/
def isFinitelyGenerated : ObjectProperty (GradedModuleCatB (grading c Q ν)) :=
  fun M => Module.Finite (KLRAlgebra Q ν) M

/-- The category `R(ν)-mod` of the Khovanov–Lauda–Rouquier algebra `R(ν) = KLRAlgebra Q ν` over
a field `k`. Its objects are the finitely generated graded left `R(ν)`-modules, and its
morphisms are the homomorphisms of `R(ν)`-modules that preserve the degree: they send the
component of degree `d` into the component of degree `d`, for every integer `d`. The algebra
`R(ν)` is graded by `KLRAlgebra.grading c Q ν`, so that the scalars of `k` and the idempotents
`1_i` have degree `0`, a dot on a strand coloured `i` has degree `i · i = c i i`, and a
crossing of strands coloured `i` and `j` has degree `-(i · j) = -c i j`. An object `M` is the
graded module `M.obj`, with the components `M.obj.deg d`, together with the fact that it is
finitely generated; a morphism `f` from `M` to `N` is the linear map `f.hom.1` from `M.obj` to
`N.obj`, together with the fact that it preserves the degree.

See more: khovanov-lauda-i p.25
See more: khovanov-lauda-i p.25
Convention: `c` holds the values `i · j` of the form of the Cartan datum on `I`, and `Q` may be any matrix of polynomials that is homogeneous for `c` (`KLRAlgebra.IsHomogeneous`), which is what makes `R(ν)` a graded algebra; for a graph `G`, the choice `c = graphForm G`, `Q = graphDatum G` gives the algebra and the grading of Khovanov and Lauda, with dots of degree `2`. -/
abbrev Mod : Type (max u v + 1) :=
  (isFinitelyGenerated c Q ν).FullSubcategory

/-- The property of an object of `R(ν)-mod` of having finite dimension as a vector space over
the field `k`, where a scalar of `k` acts through its image in `R(ν)`. -/
def Mod.isFiniteDimensional : ObjectProperty (Mod c Q ν) :=
  fun M => GradedModuleCatB.isFiniteDimensional k (grading c Q ν) M.obj

/-- The category `R(ν)-fmod` of the Khovanov–Lauda–Rouquier algebra `R(ν) = KLRAlgebra Q ν` over
a field `k`: the full subcategory of `R(ν)-mod` formed by the graded modules that are
finite-dimensional as vector spaces over `k`. Its morphisms are those of `R(ν)-mod`, the
homomorphisms of `R(ν)`-modules that preserve the degree. An object `M` is the object `M.obj`
of `R(ν)-mod` together with the fact that it is finite-dimensional.

See more: khovanov-lauda-i p.25
See more: khovanov-lauda-i p.25
Convention: the form `c` and the matrix `Q` are as general as for `KLRAlgebra.Mod`; a scalar of `k` acts on a module through its image in `R(ν)`. -/
abbrev FMod : Type (max u v + 1) :=
  (Mod.isFiniteDimensional c Q ν).FullSubcategory

/-- The property of an object of `R(ν)-mod` of being a projective object of the category
`R(ν)-mod`: every morphism from it to the target of an epimorphism of `R(ν)-mod` factors
through this epimorphism. -/
def Mod.isProjective : ObjectProperty (Mod c Q ν) :=
  fun P => Projective P

/-- The category `R(ν)-pmod` of the Khovanov–Lauda–Rouquier algebra `R(ν) = KLRAlgebra Q ν` over
a field `k`: the full subcategory of `R(ν)-mod` whose objects are the projective objects of
the category `R(ν)-mod`. Its morphisms are those of `R(ν)-mod`, the homomorphisms of
`R(ν)`-modules that preserve the degree. An object `P` is the object `P.obj` of `R(ν)-mod`
together with the fact that it is projective there.

See more: khovanov-lauda-i p.25
See more: khovanov-lauda-i p.25
Convention: the form `c` and the matrix `Q` are as general as for `KLRAlgebra.Mod`; projective is meant inside `R(ν)-mod`, by lifting along its epimorphisms, which are the surjective morphisms, and it amounts to being projective as a module over `R(ν)` (`GradedModuleCatB.isFGProjective`). -/
abbrev PMod : Type (max u v + 1) :=
  (Mod.isProjective c Q ν).FullSubcategory

end KLRAlgebra
