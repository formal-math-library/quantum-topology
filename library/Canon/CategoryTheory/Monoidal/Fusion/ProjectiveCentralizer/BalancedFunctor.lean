import Canon.CategoryTheory.Monoidal.Ribbon.Balanced

noncomputable section

universe w v u v₁ u₁

namespace CategoryTheory

open MonoidalCategory Limits

namespace Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  [BalancedCategory D]

/-- A braided monoidal functor `F` between balanced monoidal categories is *balanced* if it is
compatible with the twists, `F(θ_A) = θ_{F A}` for every object `A`.
See more: Selinger, A survey of graphical languages for monoidal categories, §3.4, unnumbered, prose.
Catalogue: qt-def-balanced-monoidal-functor. -/
class IsBalanced (F : C ⥤ D) [F.Braided] : Prop where
  /-- `F(θ_A) = θ_{F A}`. -/
  map_twist (A : C) : F.map (BalancedCategory.twist A).hom = (BalancedCategory.twist (F.obj A)).hom

end Functor

end CategoryTheory
