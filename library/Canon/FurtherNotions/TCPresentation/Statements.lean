/-
The 3-category of finite tensor categories has a presentation.
-/
import Canon.TensorCat.TC.Presentation
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# The 3-category of finite tensor categories has a presentation

Over a perfect field, the algebras of finite tensor categories and the bimodules of finite bimodule
categories form a symmetric monoidal 3-category inside the Morita category of finitely cocomplete
linear categories.  Its cells are labelled by these categories, by the functors between bimodule
categories and by their transformations, and the labels of composites are relative Deligne tensor
products.
-/

universe w

open HigherCat CategoryTheory

namespace ComparisonTheorems.TCPresentation

/-- Over a perfect field `k`, the symmetric monoidal 3-category `TC` exists: the part of the Morita
category `Alg₁(Rex_k)` whose objects come from finite tensor categories and whose 1-morphisms come
from finite bimodule categories.  And every functor from Segal's category `Γ` to 3-uple simplicial
spaces that is this 3-category has a presentation, a labelling of its cells by finite tensor
categories, finite bimodule categories, the functors between these and the transformations
between such functors.

Catalogue: qt-thm-w-std-bridge-1-19-tcpresentation
First proved or stated (we believe): This library. -/
theorem exists_isTC_and_nonempty_presentation (k : Type w) [Field k] [PerfectField k] :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3, IsTC k A) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3, IsTC k A →
        Nonempty (TensorCat.TCPresentation k A) :=
  sorry

end ComparisonTheorems.TCPresentation
