import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.DerivedGeometry.RanContractible.Resolution

/-!
# Algebras with a module

The category of commutative algebras with a module, with maps semilinear along maps of algebras.
The split extensions `T ⊕ N[j]` and the squares of their square-zero ideals are functors on it.

## Main definitions

* `DerivedGeometry.AlgebraModule k`: the category.
* `DerivedGeometry.AlgebraModule.shifts`: the split extensions.
* `DerivedGeometry.AlgebraModule.cones`: the squares.
* `DerivedGeometry.AlgebraModule.IsElementwiseColimit`: cocones that are colimits on elements.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- A commutative algebra with a module. -/
structure AlgebraModule : Type (u + 1) where
  /-- The algebra. -/
  algebra : Type u
  /-- The module. -/
  module : Type u
  [commRing : CommRing algebra]
  [algebraGround : Algebra k algebra]
  [addCommGroup : AddCommGroup module]
  [moduleGround : Module k module]
  [moduleAlgebra : Module algebra module]
  [moduleOpposite : Module algebraᵐᵒᵖ module]
  [isCentralScalar : IsCentralScalar algebra module]
  [isScalarTower : IsScalarTower k algebra module]

namespace AlgebraModule

variable {k}

instance (X : AlgebraModule.{u} k) : CommRing X.algebra := X.commRing

instance (X : AlgebraModule.{u} k) : Algebra k X.algebra := X.algebraGround

instance (X : AlgebraModule.{u} k) : AddCommGroup X.module := X.addCommGroup

instance (X : AlgebraModule.{u} k) : Module k X.module := X.moduleGround

instance (X : AlgebraModule.{u} k) : Module X.algebra X.module := X.moduleAlgebra

instance (X : AlgebraModule.{u} k) : Module X.algebraᵐᵒᵖ X.module := X.moduleOpposite

instance (X : AlgebraModule.{u} k) : IsCentralScalar X.algebra X.module := X.isCentralScalar

instance (X : AlgebraModule.{u} k) : IsScalarTower k X.algebra X.module := X.isScalarTower

/-- A map of algebras and a semilinear map of modules. -/
@[ext]
structure Hom (X Y : AlgebraModule.{u} k) : Type u where
  /-- The map of algebras. -/
  algebraMap : X.algebra →ₐ[k] Y.algebra
  /-- The map of modules. -/
  moduleMap : X.module →+ Y.module
  /-- The map of modules is semilinear. -/
  moduleMap_smul : ∀ (t : X.algebra) (n : X.module), moduleMap (t • n) = algebraMap t • moduleMap n

instance : Category.{u} (AlgebraModule.{u} k) where
  Hom := Hom
  id X := ⟨AlgHom.id k X.algebra, AddMonoidHom.id X.module, fun _ _ => rfl⟩
  comp f g := ⟨g.algebraMap.comp f.algebraMap, g.moduleMap.comp f.moduleMap, fun t n =>
    (congrArg g.moduleMap (f.moduleMap_smul t n)).trans (g.moduleMap_smul _ _)⟩

/-- The algebra, forgetting the module. -/
def algebras : AlgebraModule.{u} k ⥤ CommAlgCat.{u} k where
  obj X := CommAlgCat.of k X.algebra
  map f := CommAlgCat.ofHom f.algebraMap

/-- The split extensions. -/
def shifts (j : ℤ) : AlgebraModule.{u} k ⥤ CommDGAlgCat.{u} k where
  obj X := squareZeroShift k X.algebra X.module j
  map f := shiftNat f.algebraMap f.moduleMap f.moduleMap_smul j
  map_id X := hom_ext_apply fun x => by
    show extensionMap (AlgHom.id k X.algebra) (AddMonoidHom.id X.module)
      (𝟙 X : X ⟶ X).moduleMap_smul x = x
    exact TrivSqZeroExt.ext
      (fst_extensionMap (AlgHom.id k X.algebra) (AddMonoidHom.id X.module)
        (𝟙 X : X ⟶ X).moduleMap_smul x)
      (snd_extensionMap (AlgHom.id k X.algebra) (AddMonoidHom.id X.module)
        (𝟙 X : X ⟶ X).moduleMap_smul x)
  map_comp {X Y Z} f g := hom_ext_apply fun x => by
    show extensionMap (g.algebraMap.comp f.algebraMap) (g.moduleMap.comp f.moduleMap)
        (f ≫ g).moduleMap_smul x =
      extensionMap g.algebraMap g.moduleMap g.moduleMap_smul
        (extensionMap f.algebraMap f.moduleMap f.moduleMap_smul x)
    exact TrivSqZeroExt.ext
      ((fst_extensionMap _ _ _ x).trans ((congrArg g.algebraMap
        (fst_extensionMap f.algebraMap f.moduleMap f.moduleMap_smul x).symm).trans
          (fst_extensionMap _ _ _ _).symm))
      ((snd_extensionMap _ _ _ x).trans ((congrArg g.moduleMap
        (snd_extensionMap f.algebraMap f.moduleMap f.moduleMap_smul x).symm).trans
          (snd_extensionMap _ _ _ _).symm))

open DGQuotient SquareZeroIdeals in
/-- The squares of the split extensions. -/
def cones (j : ℤ) : AlgebraModule.{u} k ⥤ WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k where
  obj X := coneFunctor (splitSquareZero k X.algebra X.module j).squareCone
  map f := splitConeNat f.algebraMap f.moduleMap f.moduleMap_smul j
  map_id X := by
    have h : shiftNat (AlgHom.id k X.algebra) (AddMonoidHom.id X.module)
        (𝟙 X : X ⟶ X).moduleMap_smul j = 𝟙 _ :=
      (shifts j).map_id X
    refine NatTrans.ext (funext fun x => ?_)
    match x with
    | WithInitial.star => exact h
    | WithInitial.of WalkingCospan.left =>
      exact hom_ext_apply fun z => by
        refine (splitSquareZero k _ _ j).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _
    | WithInitial.of WalkingCospan.right =>
      exact DGQuotient.hom_ext (hom_ext_apply fun z =>
        congrArg (commQuotientMap _).hom.toAlgHom (apply_eq_of_eq h z))
    | WithInitial.of WalkingCospan.one =>
      refine DGQuotient.hom_ext (hom_ext_apply fun z => congrArg
        (splitSquareZero k _ _ j).toBase.hom.toAlgHom ?_)
      refine (splitSquareZero k _ _ j).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _
  map_comp f g := by
    have h : shiftNat (f ≫ g).algebraMap (f ≫ g).moduleMap (f ≫ g).moduleMap_smul j =
        shiftNat f.algebraMap f.moduleMap f.moduleMap_smul j ≫
          shiftNat g.algebraMap g.moduleMap g.moduleMap_smul j :=
      (shifts j).map_comp f g
    refine NatTrans.ext (funext fun x => ?_)
    match x with
    | WithInitial.star => exact h
    | WithInitial.of WalkingCospan.left =>
      exact hom_ext_apply fun z => by
        refine (splitSquareZero k _ _ j).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _
    | WithInitial.of WalkingCospan.right =>
      exact DGQuotient.hom_ext (hom_ext_apply fun z =>
        congrArg (commQuotientMap _).hom.toAlgHom (apply_eq_of_eq h z))
    | WithInitial.of WalkingCospan.one =>
      refine DGQuotient.hom_ext (hom_ext_apply fun z => congrArg
        (splitSquareZero k _ _ j).toBase.hom.toAlgHom ?_)
      refine (splitSquareZero k _ _ j).cover_ext ?_ ?_ <;> exact apply_eq_of_eq h _

/-- A cocone of algebras with modules that is a filtered colimit on the elements of the algebras
and of the modules. -/
structure IsElementwiseColimit {J : Type*} [Category J] {F : J ⥤ AlgebraModule.{u} k}
    (c : Cocone F) : Prop where
  /-- Every element of the algebra comes from a stage. -/
  exists_algebra : ∀ t : c.pt.algebra, ∃ (i : J) (s : (F.obj i).algebra),
    (c.ι.app i).algebraMap s = t
  /-- Elements with equal images agree at a later stage. -/
  exists_algebra_eq : ∀ {i : J} (s s' : (F.obj i).algebra),
    (c.ι.app i).algebraMap s = (c.ι.app i).algebraMap s' →
      ∃ (l : J) (f : i ⟶ l), (F.map f).algebraMap s = (F.map f).algebraMap s'
  /-- Every element of the module comes from a stage. -/
  exists_module : ∀ n : c.pt.module, ∃ (i : J) (y : (F.obj i).module),
    (c.ι.app i).moduleMap y = n
  /-- Elements of the modules with equal images agree at a later stage. -/
  exists_module_eq : ∀ {i : J} (y y' : (F.obj i).module),
    (c.ι.app i).moduleMap y = (c.ι.app i).moduleMap y' →
      ∃ (l : J) (f : i ⟶ l), (F.map f).moduleMap y = (F.map f).moduleMap y'

end AlgebraModule

end DerivedGeometry

end
