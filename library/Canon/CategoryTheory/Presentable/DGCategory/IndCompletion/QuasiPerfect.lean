import Canon.CategoryTheory.Presentable.DGCategory.IndCompletion
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

universe t' v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Triangulated.TStructure

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- An object `X` of a pretriangulated category `D` with a t-structure `t` is *quasi-perfect* if
it is bounded above (`X ∈ D^-`: `t.IsLE X n` for some `n`) and, for every `i`, the functor
`Y ↦ Hom_D(X, Y[i])` on the heart of `t` commutes with direct sums: it preserves the colimits of
every discrete diagram (indexed by a type in the free universe `t'`) in the heart.
Direct sums are not assumed to exist: where the heart lacks them the clause is vacuous. Sums are
taken in the heart; for the derived category `D(C)` of an abelian category `C` with its canonical
t-structure the heart is `C` and this is the narrow `DerivedCategory.IsQuasiPerfect`, the source's
special case on p. 120. The source's DG datum (a DG category with a
cohomological functor to an abelian category) is not rendered: `D` stands for the localised
`D(C)`, not `Ho(C)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.9, prose.
Catalogue: rt-def-quasi-perfect-object-d. -/
def IsQuasiPerfect (t : TStructure D) (X : D) : Prop :=
  (∃ n : ℤ, t.IsLE X n) ∧ ∀ (i : ℤ) (J : Type t'), PreservesColimitsOfShape (Discrete J)
    (t.heart.ι ⋙ shiftFunctor D i ⋙ preadditiveCoyoneda.obj (op X))

end CategoryTheory.Triangulated.TStructure
