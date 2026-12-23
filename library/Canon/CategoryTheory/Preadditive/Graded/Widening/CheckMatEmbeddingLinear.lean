import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.CategoryTheory.Linear.LinearFunctor

universe w v u

open CategoryTheory

namespace CategoryTheory.PreadditiveGradedWidening

/-- The embedding of an `R`-linear category `C` into its additive closure `Mat_ C`, with the
entrywise `R`-linear structure `Mat_.instLinear`, is an `R`-linear functor: it sends `r • f` to
`r • f` on the one entry. -/
theorem mat_embedding_linear (R : Type w) [CommRing R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] : (Mat_.embedding C).Linear R :=
  ⟨fun _ _ => rfl⟩

end CategoryTheory.PreadditiveGradedWidening
