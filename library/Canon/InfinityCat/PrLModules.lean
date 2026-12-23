import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.ModuleForget
import Canon.InfinityCat.PrLAlgebra

/-!
# Modules over an algebra among presentable infinity-categories

A module over a commutative algebra `A` among presentable infinity-categories has an underlying
infinity-category, and a map of modules a functor of these.  An endomorphism of a module that is
equivalent to `A` itself moves the objects of `A`.

## Main definitions

* `InfinityCat.PrLTensor.algebraFunctor h`: the functor underlying a map of algebras.
* `InfinityCat.PrLTensor.regularComparison A c`: the category of the algebra, compared with a
  fibration classified by its diagram.
* `InfinityCat.PrLTensor.moduleCategory A m`: the infinity-category underlying the module `m`.
* `InfinityCat.PrLTensor.ActsAs A e x y`: the endomorphism `e` carries `x` to `y`, read in `A`.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.PrLTensor

variable (A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌)

/-- The modules over `A`, sent to their underlying infinity-categories. -/
noncomputable abbrev forgetModule :
    (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) ⟶ CatInfty.{u} :=
  moduleForget proj.{w, u} A ≫ underlyingCategory

/-- The infinity-category underlying a module `m` over the algebra `A` of presentable
infinity-categories: the image of `m` under the forgetful functor to presentable
infinity-categories.

See more: lurie-ha p.424 ; lurie-ha p.712 ; lurie-ha p.399
Convention: a module is an object of the fibre of Mod_A over ⟨1⟩; its category is that of its underlying object, so the regular module has that of A on the nose. -/
noncomputable def moduleCategory
    (m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌) :
    SSet.{u} :=
  (CatInfty.obj ((forgetModule A).app _ m)).obj

/-- For a map `c` out of the elements of the diagram of `A`, the map on the category of `A` as a
module over itself: an object of `A` is an element over `⟨1⟩`.  For `c` a classifying equivalence
it identifies this category with the fibre over `⟨1⟩`.

See more: lurie-ha p.712 ; lurie-htt p.228
Convention: defined for any map out of the elements, the case in use being a classifying equivalence. -/
noncomputable def regularComparison {Y : SSet.{u}}
    (c : catElements (algebraDiagram A) ⟶ Y) :
    moduleCategory A (regularModule proj.{w, u} A) ⟶ Y :=
  catElements.inclusion (algebraDiagram A) (NFin.pt 1) ≫ c

/-- The algebras, sent to their underlying infinity-categories. -/
noncomputable abbrev forgetAlgebra :
    (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) ⟶ CatInfty.{u} :=
  (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}).ι ≫
    evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1) ≫ inclusion ≫ CatInftyTimes.product

/-- The category of an algebra is that of the algebra as a module over itself. -/
theorem obj_forgetAlgebra :
    (CatInfty.obj (forgetAlgebra.app _ A)).obj =
      moduleCategory A (regularModule proj.{w, u} A) := by
  have h : (evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1)).app (op ⦋0⦌) A.1 =
      (algebraSection proj.{w, u} A).app _ (NFin.pt 1) :=
    (congrArg _ (Equiv.apply_symm_apply _ A.1).symm).trans (evalVertex_homVertexEquiv _ _)
  exact congrArg (fun v => (CatInfty.obj ((inclusion ≫ CatInftyTimes.product).app _ v)).obj) h

variable {A}

/-- The functor underlying a map `h` of commutative algebras among presentable
infinity-categories, between their categories: the image of `h` under evaluation at `⟨1⟩`.

See more: lurie-ha p.712 ; lurie-ha p.315 ; lurie-ha p.316
Convention: the category of an algebra is read as that of the algebra as a module over itself, with which it agrees on the nose. -/
noncomputable def algebraFunctor
    {A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌} (h : Edge A A') :
    moduleCategory A (regularModule proj.{w, u} A) ⟶
      moduleCategory A' (regularModule proj.{w, u} A') :=
  eqToHom (obj_forgetAlgebra A).symm ≫ (CatInfty.functor (h.map forgetAlgebra)).hom ≫
    eqToHom (obj_forgetAlgebra A')

/-- The functor underlying a map of modules. -/
noncomputable def moduleFunctor
    {m m' : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge m m') : moduleCategory A m ⟶ moduleCategory A m' :=
  (CatInfty.functor (e.map (forgetModule A))).hom

variable (A) in
/-- The endomorphism `e` of a module *carries `x` to `y`* as an endomorphism of `A`: some
equivalence of `A`, as a module over itself, with the module turns `e` into a functor that sends
the object `x` of `A` to one equivalent to `y`.  For a unit `x` this says that `e` is tensoring
with `y`.

See more: lurie-ha p.438 ; ben-zvi-francis-nadler-integral-transforms p.43
Convention: an identification with the regular module is asked to exist, as endomorphisms of the unit are read up to one, and which one is immaterial; it is false for a module that is not equivalent to the regular one, and x need not be a unit. -/
def ActsAs {m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge m m) (x y : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌) : Prop :=
  ∃ i : Edge (regularModule proj.{w, u} A) m, IsInvertibleEdge i ∧
    SSet.VertexIso (moduleCategory A m)
      ((moduleFunctor e).app _ ((moduleFunctor i).app _ x)) ((moduleFunctor i).app _ y)

end InfinityCat.PrLTensor
