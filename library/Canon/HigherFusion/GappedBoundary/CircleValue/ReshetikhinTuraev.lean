/-
Reshetikhin–Turaev theories: field theories of dimensions one to three.
-/
import Canon.HigherCat.SymmMonoidalFunctor
import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.HigherFusion.GappedBoundary.Truncation

/-!
# Reshetikhin–Turaev theories

A Reshetikhin–Turaev theory is a 3-dimensional field theory extended once: it assigns a linear
category to a closed 1-manifold, a functor to a bordism between two of them, and a natural
transformation to a 3-dimensional bordism between two of those. Nothing is assigned to a point.

The value of such a theory at the bounding circle, with the object that the disc gives, is read by
`HigherFusion.CatCPresentation.IsPointedCircleValue`.

## Main definitions

* `FurtherNotions.OnceExtendedTheory K`: the theories of framed 1-, 2- and 3-manifolds with values in
  a symmetric monoidal 2-category `K`, and `FurtherNotions.OnceExtendedTheory.value`, their values.
* `FurtherNotions.ReshetikhinTuraevTheory`: those with values in `Cat_ℂ`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace FurtherNotions

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}

variable (K) in
/-- The symmetric monoidal functors from the 3-framed bordisms of dimensions one, two and three to
`K`. -/
def OnceExtendedTheory : Type 1 :=
  SymmMonoidalFunctor framedBordLoop.{1} K

/-- The value of a theory at a bordism `p`, a cell of `K` of the same multi-index. -/
def OnceExtendedTheory.value (Z : OnceExtendedTheory K) (k : (Fin 2 → SimplexCategory)ᵒᵖ)
    (p : (((framedBordLoop.{1}).obj (1 : ℕ)).obj k) _⦋0⦌) : ((K.obj (1 : ℕ)).obj k) _⦋0⦌ :=
  (symmMonoidalFun.evalAt K k p).app (op ⦋0⦌) Z

/-- A *Reshetikhin–Turaev theory*: a symmetric monoidal functor from the 2-category of 3-framed
bordisms of dimensions one, two and three to the 2-category `Cat_ℂ` of finitely cocomplete complex
linear categories, with the Deligne–Kelly product.

See more: freed-teleman-gapped-boundary-3d p.3
Convention: the target may be any model of `Cat_ℂ`, of which any two are equivalent. The theory is the functor (1.1) itself, and that its value at the bounding circle is a modular fusion category is a further property: the truncation of a Turaev–Viro theory, which by p.4 is a Reshetikhin–Turaev theory, has it only when the fusion category of that theory is indecomposable; as `Cat_ℂ` is only determined up to equivalence, a theory comes with the symmetric monoidal 2-category that is its target and the labels that make this `Cat_ℂ`. -/
structure ReshetikhinTuraevTheory where
  /-- The target of the theory. -/
  target : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2
  /-- The target is `Cat_ℂ`. -/
  catC : CatCPresentation target
  /-- The symmetric monoidal functor. -/
  functor : OnceExtendedTheory target

end FurtherNotions

end
