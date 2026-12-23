import Canon.Bordism.Higher.Framed
import Canon.CobordismGeneral.Rotation
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated

/-!
# Rotating the framed point is seen by a field theory

In every dimension at least two some symmetric monoidal functor out of the framed bordisms sends
the full turn of the framing of the point to a loop that cannot be contracted.
-/

namespace CobordismGeneral

open CategoryTheory HigherCat HigherBord

/-- **Rotating the framed point is seen by a field theory.** For every dimension `n + 2`, that is
every dimension at least two, there are a symmetric monoidal `(∞, n + 2)`-category `C` and a
symmetric monoidal functor `Z` from the `(n + 2)`-framed bordisms to `C` such that the loop that
`Z` makes, in the space of objects of `C`, of the full turn of the standard framing of the point
in the plane of the first two coordinates is not homotopic relative to its base point to the
constant loop, in the sense of `SSet.Truncated.HomotopicL`.

Catalogue: qt-thm-w-rotating-the-framed-point-is-seen-by-a-field-theory

See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: the setting of the library's framed statement: C is a small symmetric monoidal complete Segal space with n + 2 directions, functors are homotopy coherent maps of Γ-objects out of the uncompleted bordisms; the space of objects of C being a Kan complex, homotopy of loops relative to the base point is given by 2-simplices. -/
theorem exists_field_theory_valueOnObjects_fullTurnLoop (n : ℕ) :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2), IsSymmetricMonoidalComplete C ∧
      ∃ Z : (symmMonoidalFun (PBordFrGamma (n + 2) (n + 2)) C).Obj,
        ¬ SSet.Truncated.HomotopicL ((fullTurnLoop n).map (valueOnObjects Z)).toTruncated
          (SSet.Edge.id ((valueOnObjects Z).app _ (PBordFrGamma.point (n + 2)))).toTruncated :=
  sorry

end CobordismGeneral
