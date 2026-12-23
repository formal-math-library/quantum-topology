import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Exact
import Canon.CategoryTheory.Monoidal.Fusion.ModularCategory
import Canon.CategoryTheory.Monoidal.Center.Unitary

noncomputable section

universe w v v' u u'

namespace CategoryTheory

open MonoidalCategory Limits

/-- A *quasi-Frobenius category*: a finite abelian `k`-linear category in which every projective
object is injective and every injective object is projective.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 6.1.4, p. 120, prose.
Catalogue: qt-def-quasi-frobenius-category. -/
class IsQuasiFrobenius (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] : Prop extends IsFiniteAbelian k C where
  /-- Every projective object is injective. -/
  injective_of_projective (P : C) [Projective P] : Injective P
  /-- Every injective object is projective. -/
  projective_of_injective (J : C) [Injective J] : Projective J

namespace RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The dimension `dim K = ∑_{X ∈ K} d_X²` of the full subcategory `K` of a ribbon category given
by an object property, taken up to isomorphism: the sum over the isomorphism classes of simple
objects of `C` meeting `K` (a class counts when some member lies in `K`, i.e. its chosen
representative lies in the isomorphism closure `K.isoClosure`) of the squared quantum dimension.
For `K = Z₂(C)` it is Müger's `dim Z₂(C)`.
See more: Müger, On the structure of modular categories, Conjecture 5.2, unnumbered definition
within.
Catalogue: qt-def-minimal-modular-extension-2. -/
def subcategoryGlobalDim (K : ObjectProperty C) : ℂ :=
  ∑ᶠ (i : SimpleClass C) (_ : K.isoClosure i.1.out), qdim ℂ i.1.out ^ 2

end RibbonCategory

end CategoryTheory
