import Canon.ChainFactorization.DGModule
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Field theories and their homotopy categories

Let `C` be a dg symmetric monoidal category.  By a field theory on `C` we mean a symmetric monoidal
dg functor from `C` to complexes whose comparison maps split it up to homology; its value at a unit
object is left unconstrained.  Formally inverting the quasi-isomorphisms between field theories
produces their homotopy category, and restricting along a functor induces a functor between
homotopy categories.  Among the theories that extend a given one, the homotopy universal extension
is the one that is initial at the level of homotopy categories.

## Main definitions

* `ChainFactorization.FieldTheory` and `ChainFactorization.theoryQuasiIso`: field theories, and the
  class of quasi-isomorphisms between them.
* `ChainFactorization.homotopyRestrict`: the restriction functor between homotopy categories.
* `ChainFactorization.IsHomotopyInitial`: the universal property of a homotopy universal extension.
* `ChainFactorization.valueComplex`: the chain complex that a module assigns to an object.
-/

universe w v₁ v₂ v₃ u₁ u₂

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory ChainDGCategory

variable {S : Type w} [CommRing S]

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear S C] [ChainDGCategory S C]
  [DGSymmetricMonoidalCategory S C]

variable (S C) in
/-- Field theories on `C`, as a category: its objects are the h-split symmetric monoidal dg functors
from `C` to complexes, and its morphisms are all monoidal natural transformations between them.

See more: costello-tcft-calabi-yau p.27
See more: costello-tcft-calabi-yau p.21
Convention: as on p.21 nothing is asked at a unit object, so the functor with all values zero is a theory; the theories are those on one fixed category, without maps of the branes. -/
abbrev FieldTheory :=
  ObjectProperty.FullSubcategory
    (fun M : LeftModule.{w, v₁, u₁, v₃} S C => IsHSplit M)

/-- The symmetric monoidal dg functor underlying a field theory. -/
abbrev FieldTheory.functor
    (T : FieldTheory.{w, v₁, v₃, u₁} S C) : LeftModule.{w, v₁, u₁, v₃} S C :=
  T.obj

variable (S C) in
/-- The *quasi-isomorphisms* of field theories: those morphisms which, at every object, are
quasi-isomorphisms of complexes.

See more: costello-tcft-calabi-yau p.22 -/
def theoryQuasiIso :
    MorphismProperty (FieldTheory.{w, v₁, v₃, u₁} S C) := fun _ _ t => quasiIso t.hom

variable (S C) in
/-- The homotopy category of field theories, obtained by localising at the quasi-isomorphisms.

See more: costello-tcft-calabi-yau p.8
Convention: the source says only that the homotopy category of theories is an appropriate one; it is the localisation at the quasi-isomorphisms. -/
abbrev HomotopyCategory :=
  MorphismProperty.Localization (theoryQuasiIso.{w, v₁, v₃, u₁} S C)

/-- The homotopy category as a category: its morphisms are those of the localisation. -/
abbrev HomotopyCategory.category (R : Type w) [CommRing R] (A : Type u₁) [Category.{v₁} A]
    [Preadditive A] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] :
    Category (HomotopyCategory.{w, v₁, v₃, u₁} R A) :=
  inferInstance

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [Linear S D] [ChainDGCategory S D]
  [DGSymmetricMonoidalCategory S D]

/-- Pulling back along an h-split functor `F` sends a field theory on `D` to one on `C`.  This is
*restriction* of theories, and on underlying modules it is restriction of modules.

See more: costello-tcft-calabi-yau p.28
Convention: the functor is h-split, as the inclusions of p.28 are; a functor whose comparison maps are no quasi-isomorphisms need not carry theories to theories. -/
def restrictTheory (F : DGSymmetricMonoidalFunctor S C D) (hF : F.IsHSplit) :
    FieldTheory.{w, v₂, v₃, u₂} S D ⥤
      FieldTheory.{w, v₁, v₃, u₁} S C :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ restrict F)
    (fun T => IsHSplit.restrict hF T.property)

/-- A quasi-isomorphism of theories on `D` becomes invertible once it is restricted to `C` and
viewed in the homotopy category there. -/
theorem isInvertedBy_restrictTheory (F : DGSymmetricMonoidalFunctor S C D) (hF : F.IsHSplit) :
    MorphismProperty.IsInvertedBy (theoryQuasiIso.{w, v₂, v₃, u₂} S D)
      (restrictTheory F hF ⋙ (theoryQuasiIso.{w, v₁, v₃, u₁} S C).Q) := by
  intro _ _ t ht
  refine Localization.inverts (theoryQuasiIso.{w, v₁, v₃, u₁} S C).Q
    (theoryQuasiIso.{w, v₁, v₃, u₁} S C) ((restrictTheory F hF).map t) ?_
  exact quasiIso_restrict_map F ht

/-- The functor that pulling back along `F` (the `f` of the convention below) induces between
homotopy categories of field theories, called *restriction on homotopy categories*.

See more: costello-tcft-calabi-yau p.8
See more: costello-tcft-calabi-yau p.28
Convention: the functor `f` is h-split, as the inclusion of the open part is, so that restriction is defined on theories. -/
def homotopyRestrict (F : DGSymmetricMonoidalFunctor S C D) (hF : F.IsHSplit) :
    HomotopyCategory.{w, v₂, v₃, u₂} S D ⥤
      HomotopyCategory.{w, v₁, v₃, u₁} S C :=
  Localization.Construction.lift _ <| isInvertedBy_restrictTheory F hF

/-- Let `i : X ⟶ f^* Y` be a morphism in the homotopy category.  It exhibits `Y` as the *homotopy
universal* theory under `X` if, for each theory `Z`, restricting a morphism `Y ⟶ Z` and
precomposing with `i` gives a bijection onto the morphisms `X ⟶ f^* Z`, all morphisms being taken
in the homotopy categories.

See more: costello-tcft-calabi-yau p.8
Convention: the source asks a map from the extension for each map into a restriction; this is made precise as a bijection in the homotopy categories. -/
def IsHomotopyInitial
    {f : DGSymmetricMonoidalFunctor S C D} {hf : f.IsHSplit}
    {X : HomotopyCategory.{w, v₁, v₃, u₁} S C} {Y : HomotopyCategory.{w, v₂, v₃, u₂} S D}
    (i : X ⟶ (homotopyRestrict f hf).obj Y) :
    Prop :=
  ∀ Z : HomotopyCategory.{w, v₂, v₃, u₂} S D,
    Function.Bijective (fun g : Y ⟶ Z => i ≫ (homotopyRestrict f hf).map g)

/-- The chain complex which a module `N` assigns to the object `c`.  Its term in degree `n` is the
submodule of elements of degree `n`, and its differential is that of `N`, restricted.

See more: costello-tcft-calabi-yau p.21 -/
def valueComplex
    (N : LeftModule.{w, v₁, u₁, v₃} S C) (c : C) :
    ChainComplex (ModuleCat.{v₃} S) ℤ :=
  ChainComplex.of
    (fun n => ModuleCat.of S (N.deg c n))
    (fun n => ModuleCat.ofHom ((N.d c).restrict fun z hz => by
      have mem := N.d_mem hz
      rwa [add_sub_cancel_right] at mem))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (N.d_d z.1)))

end ChainFactorization
