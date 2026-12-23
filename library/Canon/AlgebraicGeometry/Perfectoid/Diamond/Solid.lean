import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor
import Canon.AlgebraicGeometry.Perfectoid.ProEtale
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Filtered.Basic

noncomputable section
open CategoryTheory Opposite Limits
universe w t u u₁ v u₂ v₂

namespace SheafOfModules
variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v})
  [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- `Λ[U]`, the free sheaf of `Λ`-modules on `U` (`j_!Λ` for the slice `j : U → X`): the
sheafification of the free presheaf of modules on `yoneda U`, so `Hom(Λ[U], F) = F(U)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.1, unnumbered
(construction preceding Definition VII.1.1).
Catalogue: nt-con-the-pro-tale-sheaf-j-attached-to-a-quasi-pro-tale-map. -/
def freeYoneda : C ⥤ SheafOfModules.{v} R :=
  yoneda ⋙ PresheafOfModules.free R.obj ⋙ PresheafOfModules.sheafification (𝟙 R.obj)

variable {I : Type v} [SmallCategory I]

/-- `j_♮Λ = lim_i Λ[Uᵢ]` for a pro-system `D : I ⥤ C` (for `j = lim jᵢ` with `jᵢ : Uᵢ → X` qcqs
étale, `Λ[Uᵢ] = j_{i!}Λ`); for `X = Spa C` this is `Ẑ[U]^■` of Clausen–Scholze.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.1, unnumbered
(construction preceding Definition VII.1.1).
Catalogue: nt-con-the-pro-tale-sheaf-j-attached-to-a-quasi-pro-tale-map. -/
def jSharp (D : I ⥤ C) : SheafOfModules.{v} R :=
  limit (D ⋙ freeYoneda R)

/-- The natural map `Λ[U] → lim_i Λ[Uᵢ] = j_♮Λ` induced by a cone `U → Uᵢ` (equivalently, the
tautological section of `j_♮Λ` over `U`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VII.1, unnumbered
(construction preceding Definition VII.1.1).
Catalogue: nt-con-the-pro-tale-sheaf-j-attached-to-a-quasi-pro-tale-map. -/
def toJSharp {D : I ⥤ C} (c : Cone D) : (freeYoneda R).obj c.pt ⟶ jSharp R D :=
  limit.lift _ ((freeYoneda R).mapCone c)

end SheafOfModules
