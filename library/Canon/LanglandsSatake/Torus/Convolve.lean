import Canon.LanglandsSatake.Torus.FamilyConvolution

/-!
# The convolution of two objects of the Satake category of a torus

The convolution of two objects of the Satake category of a torus is the object whose family of
stalks is the push-forward along the convolution map of their twisted exterior product.

## Main definitions

* `LanglandsSatake.Torus.convolve`: convolution of objects.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.Torus

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

variable (k M) in
/-- The functor taking the stalks of an object of the Satake category of a torus. -/
abbrev stalks : TorusSatakeCat k M ⥤ Stalks k M :=
  TorusSatakeCat.stalks.{u} (k := k) (M := M)

/-- Taking stalks is fully faithful. -/
def stalksFullyFaithful : (stalks k M).FullyFaithful :=
  (familyEquivalence k M).fullyFaithfulInverse.comp
    (IsTorusSatakeFamily (k := k) (M := M)).fullyFaithfulι

/-- A convolution of families of stalks of objects satisfies the conditions on the fibres. -/
theorem isTorusSatakeFamily_convolution (A B : TorusSatakeCat k M) :
    IsTorusSatakeFamily
      (convolution ((stalks k M).obj A) ((stalks k M).obj B)) :=
  IsTorusSatakeFamily.of_iso.{u}
    (convolutionIso.{u} ((stalks k M).obj A) ((stalks k M).obj B)).symm
    (IsTorusSatakeFamily.tensor.{u} ((familyEquivalence k M).inverse.obj A).property
      ((familyEquivalence k M).inverse.obj B).property)

/-- The convolution `A ⋆ B`: the D-module whose stalks are the push-forward along the convolution
map `LT ×^{L⁺T} Gr_T → Gr_T` of the twisted exterior product.

See more: zhu-intro-affine-grassmannians p.58
Convention: a D-module with finite support is given by its stalks, and equivariance is no further datum, as for the objects of this category. -/
def convolve (A B : TorusSatakeCat k M) : TorusSatakeCat k M :=
  (familyEquivalence k M).functor.obj ⟨_, isTorusSatakeFamily_convolution A B⟩

end LanglandsSatake.Torus

end
