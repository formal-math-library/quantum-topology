/-
Homotopy categories of the values of a symmetric monoidal complete Segal space.
-/
import Canon.Lemmas.HigherCat.CompleteSegalDiagram

/-!
# The diagram of homotopy categories of a symmetric monoidal complete n-fold Segal space

The Segal functors of the homotopy categories of a symmetric monoidal complete n-fold Segal space
are equivalences, in every dimension.  So the homotopy category of its underlying space is monoidal
by the fold calculus.

* `FusionFieldTheory.segalDiagram_hoDiagram`
-/

universe u

open CategoryTheory HigherCat

namespace FusionFieldTheory

variable {n : ℕ}

/-- The homotopy categories of the values of a symmetric monoidal complete n-fold Segal space
have invertible Segal functors. -/
theorem segalDiagram_hoDiagram {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hA : IsSymmetricMonoidalComplete A) : SegalDiagram (hoDiagram A) :=
  hA.segalDiagram_hoDiagram

end FusionFieldTheory
