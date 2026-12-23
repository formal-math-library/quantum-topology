/-
Kerler–Lyubashenko functors on the category of 4-dimensional 2-handlebodies.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd
import Canon.Kirby.HandlebodyGenerators

/-!
# Kerler–Lyubashenko functors

A Kerler–Lyubashenko functor of a ribbon category `C` belongs to a two-sided integral and a
two-sided cointegral of the end `E` with value one on each other.  It is a braided monoidal functor
from `Kirby.HandlebodyCat` to `C` that sends the object `1` to `E` and the structure morphisms of
`1` to those of `E`, the integral form and element to the chosen pair.

## Main definitions

* `Kirby.IsKerlerLyubashenko J E l L`: `J` is such a functor for the end `E`, the integral `l` and
  the cointegral `L`.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Kirby

open HandlebodyCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- A braided monoidal functor `J` from 2-handlebodies to `C` is a Kerler–Lyubashenko functor for
the end `E`, the integral `l` and the cointegral `L` when `l` and `L` are a two-sided integral and
a two-sided cointegral of `E` with `l ∘ L = 1` and an isomorphism of `J 1` with `E` carries the
images of the structure morphisms of `1` to those of `E`, of the integral form to `l` and of the
integral element to `L`.

See more: bbrp-algebraic-presentation-4 p.8
See more: bbrp-algebraic-presentation-4 p.44
Convention: the value at `1` is identified with the end by an isomorphism, the end being determined only up to a unique one. -/
def IsKerlerLyubashenko (J : HandlebodyCat ⥤ C) [J.Braided]
    (E : RibbonCategory.LyubashenkoEnd C) (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj) : Prop :=
  E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
  ∃ e : J.obj one ≅ E.obj,
    μ J one one ≫ J.map mulHandle ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ E.mul ∧
    Functor.LaxMonoidal.ε J ≫ J.map unitHandle ≫ e.hom = E.one ∧
    J.map comulHandle ≫ δ J one one ≫ (e.hom ⊗ₘ e.hom) = e.hom ≫ E.comul ∧
    J.map counitHandle ≫ Functor.OplaxMonoidal.η J = e.hom ≫ E.counit ∧
    J.map antipodeHandle ≫ e.hom = e.hom ≫ E.antipode ∧
    J.map ribbonHandle ≫ e.hom = e.hom ≫ E.ribbon.hom ∧
    J.map integralHandle ≫ Functor.OplaxMonoidal.η J = e.hom ≫ l ∧
    Functor.LaxMonoidal.ε J ≫ J.map cointegralHandle ≫ e.hom = L

end Kirby
