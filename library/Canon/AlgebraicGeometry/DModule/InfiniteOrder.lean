import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.LeftExact

noncomputable section

open CategoryTheory

universe u

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {𝒟 𝒮 : Sheaf J RingCat.{u}}

/-- The base change `N ↦ 𝒮 ⊗_𝒟 N` of sheaves of modules along a morphism `φ : 𝒟 ⟶ 𝒮` of sheaves
of rings (for `φ` the inclusion `𝒟_X ⊆ 𝒟_X^∞`: `M ↦ 𝒟_X^∞ ⊗_{𝒟_X} M`): the sheafification of
the presheaf pullback, which is left adjoint to restriction of scalars along `φ` and sectionwise
`U ↦ 𝒮(U) ⊗_{𝒟(U)} N(U)`. Over an object `X` of the site it is applied to the restriction
`(J.overPullback RingCat X).map φ : 𝒟|_X ⟶ 𝒮|_X`.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.1, unnumbered.
Catalogue: rt-def-differential-system-infinite-order. -/
abbrev baseChange (φ : 𝒟 ⟶ 𝒮) : SheafOfModules.{u} 𝒟 ⥤ SheafOfModules.{u} 𝒮 :=
  forget 𝒟 ⋙ PresheafOfModules.pullback.{u} (F := 𝟭 C) (S := 𝒟.obj) (R := 𝒮.obj) φ.hom ⋙
    PresheafOfModules.sheafification (𝟙 𝒮.obj)

/-- A differential system of infinite order: a (left) `𝒮`-module `M` such that, locally on the
site (on each member `X i` of a family covering it), there are a coherent, i.e. finitely
presented, `𝒟|_{X i}`-module `N` and an isomorphism `𝒮|_{X i} ⊗_{𝒟|_{X i}} N ≅ M|_{X i}` of
`𝒮|_{X i}`-modules. For `φ : 𝒟_X ⟶ 𝒟_X^∞` on a complex manifold this is Mebkhout's notion.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.1, unnumbered.
Catalogue: rt-def-differential-system-infinite-order. -/
def IsInfiniteOrderSystem (φ : 𝒟 ⟶ 𝒮) (M : SheafOfModules.{u} 𝒮) : Prop :=
  ∃ (I : Type u) (X : I → C), J.CoversTop X ∧ ∀ i, ∃ N : SheafOfModules.{u} (𝒟.over (X i)),
    N.IsFinitePresentation ∧
      Nonempty ((baseChange ((J.overPullback RingCat.{u} (X i)).map φ)).obj N ≅ M.over (X i))

/-- A holonomic differential system of infinite order: an `𝒮`-module `M` such that, locally on
the site (on each member `X i` of a covering family), there are a holonomic `𝒟|_{X i}`-module
`N` (coherent, i.e. finitely presented, and in the class `hol (X i)` of holonomic modules) and an
isomorphism `𝒮|_{X i} ⊗_{𝒟|_{X i}} N ≅ M|_{X i}`. For `φ : 𝒟_X ⟶ 𝒟_X^∞` and `hol` the
holonomic `𝒟`-modules this is Mebkhout's notion.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.1, unnumbered.
Catalogue: rt-def-holonomic-differential-system. -/
def IsHolonomicSystem (φ : 𝒟 ⟶ 𝒮) (hol : ∀ X : C, ObjectProperty (SheafOfModules.{u} (𝒟.over X)))
    (M : SheafOfModules.{u} 𝒮) : Prop :=
  ∃ (I : Type u) (X : I → C), J.CoversTop X ∧ ∀ i, ∃ N : SheafOfModules.{u} (𝒟.over (X i)),
    N.IsFinitePresentation ∧ hol (X i) N ∧
      Nonempty ((baseChange ((J.overPullback RingCat.{u} (X i)).map φ)).obj N ≅ M.over (X i))

/-- A holonomic `𝒮_X`-module (`𝒮_X = 𝒟_X^∞`): an `𝒮`-module `M` for which there is a holonomic
`𝒟`-module `N` on the whole site (coherent, i.e. finitely presented, with every restriction
`N|_X` in the class `hol X` of holonomic modules) and an isomorphism `𝒮 ⊗_𝒟 N ≅ M` of
`𝒮`-modules. Unlike `IsHolonomicSystem`, `N` is global. For `φ : 𝒟_X ⟶ 𝒟_X^∞` on a complex
manifold this is Kashiwara's notion.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §5.5, unnumbered.
Catalogue: rt-def-holonomic-module-sheaf-infinite-order-differential-operators. -/
def IsHolonomicInfiniteOrder (φ : 𝒟 ⟶ 𝒮)
    (hol : ∀ X : C, ObjectProperty (SheafOfModules.{u} (𝒟.over X)))
    (M : SheafOfModules.{u} 𝒮) : Prop :=
  ∃ N : SheafOfModules.{u} 𝒟, N.IsFinitePresentation ∧ (∀ X : C, hol X (N.over X)) ∧
    Nonempty ((baseChange φ).obj N ≅ M)

end SheafOfModules
