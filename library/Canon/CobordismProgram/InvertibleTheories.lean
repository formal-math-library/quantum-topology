import Canon.HigherCat.GammaComplete
import Canon.Lemmas.CobordismProgram.Invertible.Postcomp
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The space of invertible theories and the Picard part of a target

The invertible theories with values in a symmetric monoidal `(∞, n)`-category `C` form, with the
symmetric monoidal natural equivalences between them, an `∞`-groupoid: the part of the space of
objects of `symmMonoidalFun A C` on the invertible theories.  The maximal sub-`∞`-groupoid
`pic C` of the invertible objects and morphisms of `C`, with the inherited tensor product, is a
Γ-space: the spaces of objects of the values of the maximal Picard subgroupoid.  Both are
functorial in the target, a symmetric monoidal functor acting by composition.

## Main definitions

* `CobordismProgram.RelativeCategory`: a category with a class of weak equivalences, containing
  the identities and closed under composition.
* `CobordismProgram.Target n`: the relative category of symmetric monoidal complete n-fold Segal
  spaces, with their strict maps and the levelwise weak equivalences.
* `CobordismProgram.invertibleTheories A C`: the space of invertible theories from `A` to `C`.
* `CobordismProgram.invertibleTheoriesFunctor A`: the same, as a functor of the target.
* `CobordismProgram.picardGammaSpace n`: the Γ-space `pic C`, as a functor of `C`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace

namespace CobordismProgram

variable {n : ℕ}

set_option linter.checkUnivs false in
/-- A **relative category**: a category with a class of its maps, the weak equivalences, that
contains the identities and is closed under composition.  It stands for the ∞-category in which
these maps are inverted.

See more: barwick-k-theory-higher-categories p.10
Convention: a subcategory with all identities is a multiplicative class of maps; the universes of objects and of maps are parameters. -/
structure RelativeCategory.{w, v} : Type (max w v + 1) where
  /-- The objects. -/
  carrier : Type w
  /-- The category structure. -/
  [category : Category.{v} carrier]
  /-- The weak equivalences. -/
  weakEquivalences : MorphismProperty carrier
  /-- They contain the identities and are closed under composition. -/
  isMultiplicative : weakEquivalences.IsMultiplicative

universe w v

instance (R : RelativeCategory.{w, v}) : Category.{v} R.carrier :=
  R.category

instance : CoeSort RelativeCategory.{w, v} (Type w) :=
  ⟨RelativeCategory.carrier⟩

/-- The **(∞,1)-category of targets** of field theories, the symmetric monoidal (∞,n)-categories
with their symmetric monoidal functors, as a relative category.  The objects are the symmetric
monoidal complete n-fold Segal spaces of Definition 3.3, and the maps are all natural
transformations of Γ-diagrams between them; the weak equivalences are the maps that are weak
homotopy equivalences at every `⟨k⟩` in every multidegree.  It presents the (∞,1)-category got
by inverting them, in whose morphisms Definition 3.6 takes the symmetric monoidal functors.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
See more: calaque-scheimbauer-infinity-n-cobordisms p.21
Convention: an (∞,1)-category is presented by a relative category, as the source presents that of (∞,n)-categories by the complete n-fold Segal spaces with levelwise equivalences; the universe is a parameter. -/
abbrev Target (n : ℕ) : RelativeCategory.{u + 1, u} where
  carrier := ObjectProperty.FullSubcategory (IsSymmetricMonoidalComplete.{u} (n := n))
  weakEquivalences := fun (C C' :
      ObjectProperty.FullSubcategory (IsSymmetricMonoidalComplete.{u} (n := n))) (G : C ⟶ C') =>
    ∀ k m, IsWeakEquivalence ((G.hom.app k).app m)
  isMultiplicative :=
    { id_mem := fun C k m => isWeakEquivalence_id ((C.obj.obj k).obj m)
      comp_mem := fun _ _ h h' k m => (h k m).comp (h' k m) }

/-- The functor out of `Γ` underlying a target. -/
abbrev Target.toGamma (C : Target.{u} n) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  C.obj

/-- The **∞-groupoid of invertible theories** from `A` to `C`: the part of the space of objects
of `symmMonoidalFun A C` consisting of the simplices all of whose vertices are invertible
theories.  For a complete target `C` that space is the ∞-groupoid of symmetric monoidal functors
and their natural equivalences, and this is its full sub-∞-groupoid on the invertible ones.

See more: schommer-pries-tori-detect-invertibility p.5
See more: schommer-pries-tori-detect-invertibility p.6
See more: schommer-pries-invertible-tft p.7
Convention: defined for all functors `A`, `C` from `Γ` to n-uple simplicial spaces; spaces are simplicial sets, the natural equivalences being the paths in the space of objects. -/
def invertibleTheories (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun A C).core.Subcomplex where
  obj q := {Z | ∀ v : ⦋0⦌ ⟶ q.unop,
    symmMonoidalFun.IsInvertibleTheory ((symmMonoidalFun A C).core.map v.op Z)}
  map {q q'} f Z hZ v := by
    refine (congrArg symmMonoidalFun.IsInvertibleTheory ?_).mp (hZ (v ≫ f.unop))
    rw [op_comp, Functor.map_comp]
    rfl

/-- Composition with a map of targets keeps the invertible theories. -/
theorem range_invertibleTheories_le (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (G : C ⟶ C') :
    SSet.Subcomplex.range ((invertibleTheories A C).ι ≫
      (coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun A C).core ⟶ (symmMonoidalFun A C').core)) ≤
      invertibleTheories A C' := by
  rintro q _ ⟨Z, rfl⟩ v
  refine (congrArg symmMonoidalFun.IsInvertibleTheory ?_).mp
    (isInvertibleTheory_postcomp G (Z.2 v))
  exact NatTrans.naturality_apply (coherentNat.postcomp _ (Functor.uncurry.map G) :
    (symmMonoidalFun A C).core ⟶ (symmMonoidalFun A C').core) v.op Z.1

/-- The ∞-groupoid of invertible theories out of `A`, **as a functor of the target**: a
symmetric monoidal functor of targets acts by composition.

See more: schommer-pries-tori-detect-invertibility p.5
See more: schommer-pries-tori-detect-invertibility p.6
Convention: the category of targets has strict natural transformations as morphisms. -/
def invertibleTheoriesFunctor (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    Target.{u} n ⥤ SSet.{u} where
  obj C := (invertibleTheories A (Target.toGamma C) : SSet.{u})
  map G := SSet.Subcomplex.lift _ (range_invertibleTheories_le A G.hom)
  map_id C := by
    ext q Z
    apply Subtype.ext
    exact congrArg (fun t => t.app q Z.1)
      ((congrArg (fun β => coherentNat.postcomp _ β) (Functor.uncurry.map_id C.obj)).trans
        (coherentNat.postcomp_id _ _))
  map_comp {C C' C''} G G' := by
    ext q Z
    apply Subtype.ext
    exact congrArg (fun t => t.app q Z.1)
      ((congrArg (fun β => coherentNat.postcomp _ β) (Functor.uncurry.map_comp G.hom G'.hom)).trans
        (coherentNat.postcomp_comp _ _ _))

/-- Natural transformations keep the kept simplices of the maximal Picard subgroupoid. -/
theorem range_picardLevel_le {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (G : C ⟶ C')
    (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((picardSubgroupoid.level C k m).ι ≫ (G.app k).app m) ≤
      picardSubgroupoid.level C' k m := by
  rintro q _ ⟨s, rfl⟩
  exact app_mem_picardLevel G s.2

/-- The **Γ-space `pic C`** of a target, functorially: at `⟨k⟩` the space of objects of the
maximal Picard subgroupoid of `C`, the maximal sub-∞-groupoid of `C⟨k⟩` on invertible objects and
invertible morphisms, with the maps of `Γ` of `C`, which carry the inherited tensor product.

See more: freed-hopkins-reflection-positivity-invertible-phases p.34
See more: schommer-pries-tori-detect-invertibility p.5
See more: schommer-pries-tori-detect-invertibility p.6
Convention: an `E∞`-space is a Γ-space; the ∞-groupoid underlying a complete n-fold Segal space is its space of objects. -/
def picardGammaSpace (n : ℕ) : Target.{u} n ⥤ SegalGamma ⥤ SSet.{u} where
  obj C := picardSubgroupoid (Target.toGamma C) ⋙
    (evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj (op (zeroIndex n))
  map G :=
    { app := fun k => SSet.Subcomplex.lift _ (range_picardLevel_le G.hom k (op (zeroIndex n)))
      naturality := fun k l ψ => by
        ext q s
        apply Subtype.ext
        exact congrArg (fun α => (α.app (op (zeroIndex n))).app q s.1) (G.hom.naturality ψ) }
  map_id C := by
    ext k q s
    rfl
  map_comp G G' := by
    ext k q s
    rfl

end CobordismProgram
