import Canon.AlgebraicTopology.TQFT.Invertible.Classification
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

open CategoryTheory

universe u

namespace KV2Vect

variable {k : Type u} [Field k]

/-- The additive structure of the hom-category `X ⟶ Y` of the Kapranov–Voevodsky 2-category:
2-morphisms (natural transformations between additive `k`-linear functors
`Mod_fd(kᵐ) ⥤ Mod_fd(kⁿ)`, i.e. matrices of linear maps) are added componentwise, and
composition of 2-morphisms is bilinear. For `Y = 1` this is `KV2Vect.preadditiveDual`.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.1,
  p. 12, prose.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
instance homPreadditive (X Y : KV2Vect k) : Preadditive (X ⟶ Y) where
  homGroup F G := inferInstanceAs (AddCommGroup (F.functor ⟶ G.functor))
  add_comp P Q R f f' g := Preadditive.add_comp P.functor Q.functor R.functor f f' g
  comp_add P Q R f g g' := Preadditive.comp_add P.functor Q.functor R.functor f g g'

/-- The `k`-linear structure of the hom-category `X ⟶ Y` of the Kapranov–Voevodsky 2-category:
2-morphisms are scaled componentwise by elements of `k`, and composition of 2-morphisms is
`k`-bilinear. For `Y = 1` this is `KV2Vect.linearDual`.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.1,
  p. 12, prose.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
instance homLinear (X Y : KV2Vect k) : Linear k (X ⟶ Y) where
  homModule F G := inferInstanceAs (Module k (F.functor ⟶ G.functor))
  smul_comp P Q R r f g := Linear.smul_comp P.functor Q.functor R.functor r f g
  comp_smul P Q R f r g := Linear.comp_smul P.functor Q.functor R.functor f r g

end KV2Vect
