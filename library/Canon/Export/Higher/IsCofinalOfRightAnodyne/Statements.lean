import Canon.Export.Higher.LiftSpace
import Canon.Export.Higher.RightAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Right anodyne maps are cofinal
-/

universe u

open CategoryTheory Limits

namespace Export

/-- A right anodyne map `f : A ⟶ K` is cofinal; the pullback along `f` of a right fibration
over `K` is a right fibration over `A`, the spaces of sections over `K` and of lifts of `f` are
Kan complexes, and the latter is the space of sections of the pullback, by composing with the
projection to the total space.

Catalogue: qt-thm-w-export-iscofinal-of-rightanodyne -/
theorem isCofinal_of_rightAnodyne {A K : SSet.{u}} (f : A ⟶ K) (hf : rightAnodyne f) :
    InfinityCat.IsCofinal f ∧
      ∀ (X : SSet.{u}) (q : X ⟶ K), InfinityCat.IsRightFibration q →
        InfinityCat.IsRightFibration (pullback.snd q f) ∧
          SSet.KanComplex (liftSpace (𝟙 K) q) ∧ SSet.KanComplex (liftSpace f q) ∧
          ∃ e : liftSpace (𝟙 A) (pullback.snd q f) ≅ liftSpace f q,
            ∀ n s, (e.hom.app n s).1 = s.1 ≫ pullback.fst q f :=
  sorry

end Export
