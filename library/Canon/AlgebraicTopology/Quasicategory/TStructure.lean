import Canon.AlgebraicTopology.Quasicategory.Comma
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# t-structures and recollements

The t-structure that a family of objects generates, right t-exact functors and recollements of a
triangulated category; objects that are compact and projective in an enriched category; and the
simplicial set glued along a map.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Opposite

namespace CategoryTheory

namespace Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The smallest class of objects that contains the objects `X i` and is closed under isomorphisms,
coproducts, cones and extensions. -/
def connectiveClosure {ι : Type w} (X : ι → C) : ObjectProperty C := fun Y =>
  ∀ P : ObjectProperty C, (∀ i, P (X i)) → P.IsClosedUnderIsomorphisms →
    (∀ J : Type v, P.IsClosedUnderColimitsOfShape (Discrete J)) →
    P.IsTriangulatedClosed₃ → P.IsTriangulatedClosed₂ → P Y

/-- The objects `X i` generate the t-structure `t`: its part `t.le 0` is the smallest class that
contains them and is closed under isomorphisms, coproducts, cones and extensions. -/
def TStructure.IsGeneratedBy (t : TStructure C) {ι : Type w} (X : ι → C) : Prop :=
  t.le 0 = connectiveClosure X

/-- A recollement of the triangulated category `C`: two triangulated subcategories `C₀` and `C₁`.
The inclusion of `C₀` has both adjoints, the inclusion of `C₁` has a left adjoint `j^*`, which has a
left adjoint itself.  The functor `j^*` is zero on `C₀`, and a morphism that the left adjoints of
both inclusions make invertible is an isomorphism. -/
structure StableRecollement where
  /-- The first subcategory. -/
  C₀ : ObjectProperty C
  /-- The second subcategory. -/
  C₁ : ObjectProperty C
  isClosedUnderIsomorphisms₀ : C₀.IsClosedUnderIsomorphisms
  isClosedUnderIsomorphisms₁ : C₁.IsClosedUnderIsomorphisms
  isTriangulated₀ : C₀.IsTriangulated
  isTriangulated₁ : C₁.IsTriangulated
  /-- The left adjoint of the inclusion of `C₀`. -/
  iUpperStar : C ⥤ C₀.FullSubcategory
  /-- The adjunction of `i^*` and the inclusion of `C₀`. -/
  adjI : iUpperStar ⊣ C₀.ι
  /-- The right adjoint of the inclusion of `C₀`. -/
  iUpperShriek : C ⥤ C₀.FullSubcategory
  /-- The adjunction of the inclusion of `C₀` and `i^!`. -/
  adjIShriek : C₀.ι ⊣ iUpperShriek
  /-- The left adjoint of the inclusion of `C₁`. -/
  jUpperStar : C ⥤ C₁.FullSubcategory
  /-- The adjunction of `j^*` and the inclusion of `C₁`. -/
  adjJ : jUpperStar ⊣ C₁.ι
  /-- The left adjoint of `j^*`. -/
  jLowerShriek : C₁.FullSubcategory ⥤ C
  /-- The adjunction of `j_!` and `j^*`. -/
  adjJShriek : jLowerShriek ⊣ jUpperStar
  isZero_jUpperStar (X : C₀.FullSubcategory) : IsZero (jUpperStar.obj (C₀.ι.obj X))
  isIso_of_isIso {X Y : C} (f : X ⟶ Y) :
    IsIso (iUpperStar.map f) → IsIso (jUpperStar.map f) → IsIso f

/-- The inclusion of `C₀`. -/
abbrev StableRecollement.iLowerStar (R : StableRecollement (C := C)) :
    R.C₀.FullSubcategory ⥤ C :=
  R.C₀.ι

/-- The inclusion of `C₁`. -/
abbrev StableRecollement.jLowerStar (R : StableRecollement (C := C)) :
    R.C₁.FullSubcategory ⥤ C :=
  R.C₁.ι

end Triangulated

open Triangulated in
/-- The triangulated functor `F` is right t-exact: it sends `t₁.le 0` to `t₂.le 0`. -/
structure Functor.IsRightTExact {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] (t₁ : TStructure C) (t₂ : TStructure D) : Prop
    extends F.IsTriangulated where
  le_zero (X : C) : t₁.le 0 X → t₂.le 0 (F.obj X)

section CompactProjective

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
  {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory V C]

/-- The object `x` is compact and projective: the functor of morphisms out of `x`, with values in
`V`, preserves colimits. -/
def IsEnrichedCompactProjective (x : C) : Prop :=
  PreservesColimits ((eHomFunctor V C).obj (op x))

variable (C) in
/-- The full subcategory of the compact projective objects. -/
abbrev CompactProjectives : Type u :=
  ObjectProperty.FullSubcategory (IsEnrichedCompactProjective V : ObjectProperty C)

instance : EnrichedOrdinaryCategory V (CompactProjectives V C) where
  Hom x y := x.obj ⟶[V] y.obj
  id x := eId V x.obj
  comp x y z := eComp V x.obj y.obj z.obj
  id_comp x y := e_id_comp V x.obj y.obj
  comp_id x y := e_comp_id V x.obj y.obj
  assoc w x y z := e_assoc V w.obj x.obj y.obj z.obj
  homEquiv := InducedCategory.homEquiv.trans (eHomEquiv V)
  homEquiv_id x := eHomEquiv_id V x.obj
  homEquiv_comp f g := eHomEquiv_comp V f.hom g.hom

end CompactProjective

end CategoryTheory

namespace SSet

/-- The simplicial set of the arrows `y ⟶ F u` of `Y`, for `y` in `Y` and `u` in `U`. -/
noncomputable def gluing {U Y : SSet.{u}} (F : U ⟶ Y) : SSet.{u} :=
  comma (𝟙 Y) F

end SSet
