import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.InfinityCat.FinPointed

/-!
# The operator category of semifree modules over one algebra

Finite tuples of semifree modules over a commutative dg algebra, with multilinear chain maps along
pointed maps.  For an algebra in degree zero these are the cofibrant complexes of modules with
their multilinear chain maps, and inverting the quasi-isomorphisms gives the derived
infinity-category with the derived tensor product.

## Main definitions

* `DerivedGeometry.SemifreeOperators R`: the category;
* `DerivedGeometry.SemifreeOperators.toFinPtd`: its functor to pointed finite sets;
* `DerivedGeometry.SemifreeOperators.quasiIsos`: the edges of its nerve inverted.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The operator category of semifree modules over a commutative dg algebra `R`: finite tuples of
semifree modules; a map is a pointed map of the positions and multilinear maps over the identity
of `R`.

See more: standard textbooks
Convention: multilinear chain maps carry Koszul signs; a map out of a tuple represents one out of the tensor product over `R` of semifree modules, which computes the derived tensor product. -/
structure SemifreeOperators (R : CommDGAlgCat.{u} k) where
  /-- The positions. -/
  index : FinPtd.{u}
  /-- The modules. -/
  obj : Fin index.card → SemifreeModule R.obj

namespace SemifreeOperators

variable {R : CommDGAlgCat.{u} k}

/-- The underlying tuple of dg modules. -/
noncomputable def toModuleTuple (X : SemifreeOperators R) : ModuleTuple.{u} k where
  alg := R
  index := X.index
  obj a := (X.obj a).toDGModule

/-- The category structure. -/
noncomputable instance category : Category.{u} (SemifreeOperators R) where
  Hom X Y := {F : X.toModuleTuple ⟶ Y.toModuleTuple // F.algHom = 𝟙 R}
  id _ := ⟨𝟙 _, rfl⟩
  comp F G := ⟨F.1 ≫ G.1, by
    show F.1.algHom ≫ G.1.algHom = 𝟙 R
    rw [F.2, G.2]
    exact Category.id_comp _⟩
  id_comp F := Subtype.ext (Category.id_comp F.1)
  comp_id F := Subtype.ext (Category.comp_id F.1)
  assoc F G H := Subtype.ext (Category.assoc F.1 G.1 H.1)

/-- The functor to pointed finite sets. -/
noncomputable def toFinPtd (R : CommDGAlgCat.{u} k) : SemifreeOperators R ⥤ FinPtd.{u + 1} where
  obj X := FinPtd.of X.index.card
  map F := F.1.indexHom

/-- The map from the nerve to the nerve of pointed finite sets.

See more: standard textbooks -/
noncomputable def toNFin (R : CommDGAlgCat.{u} k) :
    nerve (SemifreeOperators R) ⟶ NFin.{u + 1} where
  app d := ↾fun X => X ⋙ toFinPtd R
  naturality _ _ _ := rfl

/-- The quasi-isomorphisms, as edges of the nerve.

See more: standard textbooks -/
def quasiIsos (R : CommDGAlgCat.{u} k) : Set ((nerve (SemifreeOperators R)) _⦋1⦌) :=
  {e | ModuleTuple.IsQuasiIso ((show ComposableArrows (SemifreeOperators R) 1 from e).hom).1}

end SemifreeOperators

end DerivedGeometry
