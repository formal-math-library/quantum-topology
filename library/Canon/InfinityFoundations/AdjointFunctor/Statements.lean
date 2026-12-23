import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.PreservesLimits
import Canon.InfinityCat.Representable
import Canon.InfinityFoundations.AdjointFunctor.Opposite

/-!
# The adjoint functor theorem for presentable infinity-categories
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityFoundations

/-- The adjoint functor theorem.  A functor between presentable infinity-categories has a right
adjoint exactly when it preserves small colimits, and a left adjoint exactly when it preserves
small limits and is accessible.  A functor from the opposite of a presentable infinity-category to
small spaces is representable exactly when it carries small colimits to limits, that is, when it
preserves the small limits of the opposite.

Catalogue: qt-thm-w-gl-adjoint-functor-theorem
First proved or stated (we believe): Lurie (2009), Higher Topos Theory; for ordinary categories, Freyd (1964), Abelian Categories.
See more: lurie-htt p.484 ; lurie-htt p.481
Convention: small means w-small. In the first part the universe u of C and D is arbitrary. In the last part C lies in any universe max (w + 1) u, where the infinity-category of w-small spaces exists; that infinity-category is lifted to the universe of C, so functors from C^op to it are maps of simplicial sets. -/
theorem adjointFunctorTheorem :
    (∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory],
      InfinityCat.IsPresentable.{w} C → InfinityCat.IsPresentable.{w} D → ∀ F : C ⟶ D,
        ((∃ G : D ⟶ C, InfinityCat.IsLeftAdjoint F G) ↔ SSet.PreservesSmallColimits.{w} F) ∧
        ((∃ L : D ⟶ C, InfinityCat.IsLeftAdjoint L F) ↔
          InfinityCat.PreservesSmallLimits.{w} F ∧ InfinityCat.IsAccessibleFunctor.{w} F)) ∧
    ∀ (C : SSet.{max (w + 1) u}) [C.Quasicategory], InfinityCat.IsPresentable.{w} C →
      ∀ F : RefinedNotions.oppositeInfinityCategory C ⟶
          SSet.uliftFunctor.{u, w + 1}.obj SSet.infinityCategoryOfSpaces.{w},
        InfinityCat.IsRepresentable.{w, u} F ↔ InfinityCat.PreservesSmallLimits.{w} F :=
  sorry

end InfinityFoundations
