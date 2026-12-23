/-
Strings of 1-morphisms read in a bicategory.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StrictPart
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer

/-!
# Strings read in a bicategory

The strings of length one of a simplicial category are read as the 1-morphisms of a bicategory when
the strings between two points are equivalent to the 1-morphisms between their images and triangles
go to composites, naturally. Nothing is asked of the associators. The strings of 1-morphisms between
the objects of a 2-uple simplicial space are such a simplicial category.

## Main definitions

* `FurtherProofs.CatC.StringReading C p`: the strings of `C` as 1-morphisms of a bicategory.
* `FurtherProofs.CatC.stringColumn X`, `stringPoint X`: the strings between the objects of `X`.
-/

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.BrTensModel.Universe

universe w v u' u

noncomputable section

namespace FurtherProofs.CatC

/-- The strings of length one between points, as the 1-morphisms between their images in a
bicategory, with triangles as composites. -/
structure StringReading (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) {B : Type u'} [Bicategory.{w, v} B]
    (p : C.obj (op ⦋0⦌) → B) where
  /-- The 1-morphism of a string. -/
  functor : ∀ x y, Strings ![x, y] ⥤ (p x ⟶ p y)
  isEquivalence : ∀ x y, (functor x y).IsEquivalence
  /-- The long side of a triangle is the composite of the short sides. -/
  compIso : ∀ {x y z} (t : Strings ![x, y, z]),
    (functor x y).obj ((firstEdge x y z).obj t) ≫ (functor y z).obj ((secondEdge x y z).obj t) ≅
      (functor x z).obj ((longEdge x y z).obj t)
  natural : ∀ {x y z} {t t' : Strings ![x, y, z]} (s : t ⟶ t'),
    ((functor x y).map ((firstEdge x y z).map s) ▷ (functor y z).obj ((secondEdge x y z).obj t) ≫
        (functor x y).obj ((firstEdge x y z).obj t') ◁
          (functor y z).map ((secondEdge x y z).map s)) ≫ (compIso t').hom =
      (compIso t).hom ≫ (functor x z).map ((longEdge x y z).map s)

/-- The categories of strings of 1-morphisms between the objects of a 2-uple simplicial space. -/
abbrev stringColumn (X : NUpleSimplicialSpace.{u} 2) : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} :=
  (strictPart.obj X).curry ⋙ hoCatFunctor 0

theorem curry_stringCats (L : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) (m : SegalGamma) :
    (Functor.curry.obj (stringCats L)).obj m = stringColumn (L.obj m) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ φ =>
    (congrArg (hoCatFunctor 0).map (stringRows_map_id (L := L) m φ)).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

variable {X : NUpleSimplicialSpace.{u} 2}

variable (X) in
/-- An object as a string of length zero. -/
def stringPoint (x : X.Obj) : (stringColumn X).obj (op ⦋0⦌) :=
  hoCat.mk (⟨constSimplex X _ _ x, fun _ => ⟨x, map_constSimplex _ _ _ x⟩⟩ :
    ((strictPart.obj X).curry.obj (op ⦋0⦌)).Obj)

theorem bijective_stringPoint : Function.Bijective (stringPoint X) := by
  refine hoCat.mk_bijective.comp ⟨fun x y h => ?_, fun s => ?_⟩
  · exact constSimplex_injective _ _ (congrArg Subtype.val h)
  · obtain ⟨x, hx⟩ := exists_eq_constSimplex s
    exact ⟨x, Subtype.ext hx.symm⟩

end FurtherProofs.CatC
