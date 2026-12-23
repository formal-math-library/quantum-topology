import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Images of modules under lax symmetric monoidal functors

A map of operads `F`, such as a lax symmetric monoidal functor, sends a commutative algebra `B` to a
commutative algebra `A`, and a module over `B` to a module over `A`: its values at the semi-inert
maps go to their images.

## Main definitions and results

* `FurtherNotions.moduleImage`: the functor from the modules over `B` to the modules over `A`.
* `FurtherNotions.moduleImage_moduleForget`: the underlying object of the image is the image of the
  underlying object.
* `FurtherNotions.moduleImage_regularModule`: the image of `B` as a module over itself is `A`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherNotions

variable {C D : SSet.{u}} {q : C ⟶ NFin.{u}} {p : D ⟶ NFin.{u}} {F : C ⟶ D}
  (hF : IsOperadMap q p F) {B : (commutativeAlgebras q) _⦋0⦌} {A : (commutativeAlgebras p) _⦋0⦌}
  (hA : algebraSection q B ≫ F = algebraSection p A)

/-- The image of a simplex of modules: its values are the images of the values. -/
noncomputable def moduleImageSimplex {n : SimplexCategoryᵒᵖ}
    (x : (commutativeModulesOver q B : SSet.{u}).obj n) : CommutativeModuleSimplex p n.unop where
  chain := CommutativeModuleSimplex.chain x.1
  algebra := SSet.const A
  map := CommutativeModuleSimplex.map x.1 ≫ F
  map_proj := by
    rw [Category.assoc, hF.1]
    exact CommutativeModuleSimplex.map_proj x.1
  map_null Δ y hy := by
    have h : CommutativeModuleSimplex.algebra x.1 = SSet.const B :=
      yonedaEquiv.injective (ConcreteCategory.congr_hom
        (NatTrans.congr_app (fibre_ι_comp (commutativeModules.toAlgebras q) B) n) x)
    refine (congrArg (F.app Δ) (CommutativeModuleSimplex.map_null x.1 Δ y hy)).trans ?_
    rw [h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hA Δ) (semiInertArrows.target.app Δ y.1.2)
  map_inert v y hv hy := by
    refine (hF.2 _ ⟨?_, CommutativeModuleSimplex.map_inert x.1 v y hv hy⟩).2
    exact (congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom
      (NatTrans.congr_app (CommutativeModuleSimplex.map_proj x.1) _) y)).mpr hy

/-- **The image of a module** over `B` under a map of operads `F` is a module over the image `A` of
`B`: the values at the semi-inert maps go to their images. -/
noncomputable def moduleImage : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
    underlying (commutativeModulesOver.proj p A) :=
  underlyingMap
    (Subcomplex.lift
      { app := fun _ => TypeCat.ofHom (moduleImageSimplex hF hA)
        naturality := fun _ _ _ => rfl }
      (commutativeModulesOver.range_le p A _ (by ext n x; rfl)))
    rfl

/-- The underlying object of the image is the image of the underlying object. -/
theorem moduleImage_moduleForget :
    moduleImage hF hA ≫ moduleForget p A = moduleForget q B ≫ underlyingMap F hF.1 :=
  rfl

/-- So when all objects are modules over `B`, by `M`, their images have the images under `F` as
underlying objects. -/
theorem comp_moduleImage_ι
    {M : (underlying q : SSet.{u}) ⟶ underlying (commutativeModulesOver.proj q B)}
    (hM : M ≫ moduleForget q B = 𝟙 _) :
    (M ≫ moduleImage hF hA) ≫ moduleForget p A ≫ (underlying p).ι = (underlying q).ι ≫ F := by
  rw [Category.assoc, ← Category.assoc (moduleImage hF hA), moduleImage_moduleForget,
    Category.assoc, underlyingMap_ι, ← Category.assoc, hM, Category.id_comp]

/-- The image of `B` as a module over itself is `A` as a module over itself. -/
theorem moduleImage_regularModule :
    (moduleImage hF hA).app _ (regularModule q B) = regularModule p A := by
  refine Subtype.ext (Subtype.ext (CommutativeModuleSimplex.ext rfl rfl fun Δ y y' h => ?_))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hA Δ)
    (semiInertArrows.target.app Δ y.1.2)).trans ?_
  exact congrArg (fun z => (algebraSection p A).app Δ (semiInertArrows.target.app Δ z.2)) h

end FurtherNotions
