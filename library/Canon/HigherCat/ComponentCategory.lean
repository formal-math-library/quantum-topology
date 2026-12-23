import Canon.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Objects and path components of arrows of an n-uple simplicial space

For an (n+1)-uple simplicial space `W` the homotopy category of the simplicial space
`j ↦ W_{j, 0, …, 0}` is taken with the objects of `W` as its objects. When that simplicial
space is a Segal space the morphisms from `f` to `g` are the path components of the homotopy
fibre of `W_{1, 0, …, 0}` over `(f, g)`; no equivalence between parallel arrows other than a
path is imposed, unlike in `hoCat W`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.ComponentCat W`: the category.
* `HigherCat.NUpleSimplicialSpace.componentMap φ`: the functor given by a map.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- The objects of an (n+1)-uple simplicial space `W`, the vertices of `W_{0, …, 0}`, as the
objects of the category `componentCategory W`. -/
def ComponentCat (W : NUpleSimplicialSpace.{u} (n + 1)) : Type u :=
  W.Obj

/-- The category with the objects of an (n+1)-uple simplicial space `W` as objects and, as
morphisms from `f` to `g`, the morphisms between their images in the homotopy category of the
simplicial space `j ↦ W_{j, 0, …, 0}`: when that is a Segal space, the path components of the
homotopy fibre of `W_{1, 0, …, 0}` over `(f, g)`, composed through the Segal condition. For the
space of arrows from `x` to `y` of an n-fold Segal space this is the category of 1-morphisms
from `x` to `y` of its homotopy 2-category.

See more: calaque-scheimbauer-infinity-n-cobordisms p.5
See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: defined for every (n+1)-uple simplicial space; parallel arrows are identified only along paths, which for spaces of arrows are the invertible higher morphisms of the source. -/
noncomputable instance componentCategory (W : NUpleSimplicialSpace.{u} (n + 1)) :
    Category.{u} (ComponentCat W) :=
  inferInstanceAs (Category (InducedCategory (hoCat (ofSimplicial.obj W.zeroSlice))
    fun f : W.Obj => hoCat.mk (X := ofSimplicial.obj W.zeroSlice) (W.objZero f)))

variable {W V U : NUpleSimplicialSpace.{u} (n + 1)}

/-- A map of (n+1)-uple simplicial spaces on the levels `(j, 0, …, 0)`. -/
noncomputable def zeroSliceHom (φ : W ⟶ V) : W.zeroSlice ⟶ V.zeroSlice :=
  Functor.whiskerRight (curryMap φ) ((evaluation _ _).obj (op (zeroIndex n)))

/-- The images of objects as points of the level `(0, 0, …, 0)` are natural. -/
theorem zeroSliceHom_objZero (φ : W ⟶ V) (x : W.Obj) :
    ((zeroSliceHom φ).app (op ⦋0⦌)).app (op ⦋0⦌) (W.objZero x) = V.objZero (objMap φ x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (φ.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)

/-- The image under the induced functor of the object given by `x`. -/
theorem hoCat_map_zeroSliceHom_obj (φ : W ⟶ V) (x : W.Obj) :
    (hoCat.map (ofSimplicial.map (zeroSliceHom φ))).obj
        (hoCat.mk (X := ofSimplicial.obj W.zeroSlice) (W.objZero x)) =
      hoCat.mk (X := ofSimplicial.obj V.zeroSlice) (V.objZero (objMap φ x)) :=
  congrArg hoCat.mk (zeroSliceHom_objZero φ x)

/-- The functor induced by a map: objects and arrows go to their images. -/
noncomputable def componentMap (φ : W ⟶ V) : ComponentCat W ⥤ ComponentCat V where
  obj x := objMap φ x
  map {x y} a := InducedCategory.homMk (eqToHom (hoCat_map_zeroSliceHom_obj φ x).symm ≫
    (hoCat.map (ofSimplicial.map (zeroSliceHom φ))).map a.hom ≫
      eqToHom (hoCat_map_zeroSliceHom_obj φ y))
  map_id x := by
    apply InducedCategory.hom_ext
    change eqToHom _ ≫ (hoCat.map (ofSimplicial.map (zeroSliceHom φ))).map (𝟙 _) ≫ eqToHom _ = 𝟙 _
    simp
  map_comp a b := by
    apply InducedCategory.hom_ext
    change eqToHom _ ≫ (hoCat.map (ofSimplicial.map (zeroSliceHom φ))).map (a.hom ≫ b.hom) ≫
      eqToHom _ = (_ ≫ _ ≫ _) ≫ (_ ≫ _ ≫ _)
    simp

/-- The identity map induces the identity functor. -/
theorem componentMap_id (W : NUpleSimplicialSpace.{u} (n + 1)) :
    componentMap (𝟙 W) = 𝟭 (ComponentCat W) := by
  refine CategoryTheory.Functor.hext (fun x => rfl) fun x y a =>
    heq_of_eq (InducedCategory.hom_ext ?_)
  have e : ofSimplicial.map (zeroSliceHom (𝟙 W)) = 𝟙 (ofSimplicial.obj W.zeroSlice) := by
    rw [zeroSliceHom, curryMap_id, Functor.whiskerRight_id']
    exact ofSimplicial.map_id _
  have h := Functor.congr_hom ((congrArg hoCat.map e).trans (hoCat.map_id _)) a.hom
  simp [componentMap, h]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The functor of a composite is the composite of the functors. -/
theorem componentMap_comp (φ : W ⟶ V) (ψ : V ⟶ U) :
    componentMap (φ ≫ ψ) = componentMap φ ⋙ componentMap ψ := by
  refine CategoryTheory.Functor.hext (fun x => rfl) fun x y a =>
    heq_of_eq (InducedCategory.hom_ext ?_)
  have e : ofSimplicial.map (zeroSliceHom (φ ≫ ψ)) =
      ofSimplicial.map (zeroSliceHom φ) ≫ ofSimplicial.map (zeroSliceHom ψ) := by
    rw [zeroSliceHom, curryMap_comp, Functor.whiskerRight_comp]
    exact ofSimplicial.map_comp _ _
  have h := Functor.congr_hom ((congrArg hoCat.map e).trans (hoCat.map_comp _ _)) a.hom
  simp [componentMap, h, eqToHom_map]
  rfl

end NUpleSimplicialSpace

end HigherCat
