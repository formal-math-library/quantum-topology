import Canon.DerivedGeometry.Representation.Tuple
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Translation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwistedMap
import Mathlib.CategoryTheory.Products.Basic

/-!
# Complexes of representations as families of modules over the trivial torsors

For `G = Spec H` a trivial torsor over an algebra `R` and a tuple of complexes of comodules give
the tuple of extensions of scalars to `R`.  A map of algebras with a point `g` of the group and a
map of tuples act by the map followed by `g`.  This is a functor to the operator category of dg
modules, so the extension of scalars of representations is monoidal and natural in the torsor.

## Main definitions

* `DerivedGeometry.TrivialTorsors.pointHom`: the algebra map of the point of a map of torsors.
* `DerivedGeometry.ComoduleTuple.twistedBaseChange`: the functor.
-/

universe u

open CategoryTheory DerivedGeometry.ComoduleComplex

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace TrivialTorsors

/-- The point of a map of trivial torsors, as a map of algebras out of `H`. -/
def pointHom {a b : TrivialTorsors k H} (h : a ⟶ b) : H →ₐ[k] b.base :=
  (Units.val (h.elem : HopfAlgebra.Points k H b.base)).ofConv

theorem pointHom_id (a : TrivialTorsors k H) :
    pointHom (𝟙 a) = (Algebra.ofId k a.base).comp (Bialgebra.counitAlgHom k H) :=
  rfl

theorem pointHom_comp {a b c : TrivialTorsors k H} (h : a ⟶ b) (h' : b ⟶ c) :
    pointHom (h ≫ h') = WithConv.ofConv
      (WithConv.toConv (pointHom h') * WithConv.toConv (h'.base.hom.comp (pointHom h))) :=
  rfl

end TrivialTorsors

namespace ComoduleTuple

open TrivialTorsors

/-- The extensions of scalars of a tuple of complexes to the algebra of a trivial torsor. -/
abbrev extensionObj (a : TrivialTorsors k H) (X : ComoduleTuple k H) : ModuleTuple.{u} k where
  alg := CommDGAlgCat.ofAlgebra k a.base
  index := X.index
  obj i := (X.obj i).extension a.base

/-- The map of extensions of scalars of a map of torsors and a map of tuples. -/
def extensionMap {a b : TrivialTorsors k H} {X Y : ComoduleTuple k H} (h : a ⟶ b) (μ : X ⟶ Y) :
    extensionObj a X ⟶ extensionObj b Y where
  algHom := CommDGAlgCat.ofAlgebraMap h.base.hom
  indexHom := μ.1.indexHom
  maps j := twistMap h.base (pointHom h) (μ.1.maps j)

variable (k H) in
/-- Extension of scalars of complexes of comodules, twisted by the points of the group: a functor
from trivial torsors and tuples of complexes to tuples of dg modules. -/
def twistedBaseChange : TrivialTorsors k H × ComoduleTuple k H ⥤ ModuleTuple.{u} k where
  obj c := extensionObj c.1 c.2
  map f := extensionMap f.1 f.2
  map_id c := by
    refine ModuleTuple.Hom.ext rfl rfl fun j x => ?_
    refine congrArg (fun G => G.toFun x) (eq_extend (G := MultilinearMap.proj
      (extensionObj c.1 c.2).obj j _ (ModuleTuple.fibre_id j)) fun y => ?_).symm
    exact ((c.2.obj j).twist_counit (y j).val).symm
  map_comp {c c' c''} f g := by
    refine ModuleTuple.Hom.ext rfl rfl fun l x => ?_
    refine congrArg (fun G => G.toFun x) (eq_extend (G := MultilinearMap.comp
      (fun j => twistMap f.1.base (pointHom f.1) (f.2.1.maps j))
      (twistMap g.1.base (pointHom g.1) (g.2.1.maps l))
      (Koszul.isPreimage_fibre f.2.1.indexHom g.2.1.indexHom l)) fun y => ?_).symm
    rw [MultilinearMap.comp_toFun]
    have hv : MultilinearMap.values (fun j => twistMap f.1.base (pointHom f.1) (f.2.1.maps j))
          (extensionTuple c.1.base y) =
        twistTuple (pointHom f.1) (MultilinearMap.values f.2.1.maps y) :=
      funext fun j => DGModule.Homog.ext rfl (twistMap_apply _ _ _ y)
    rw [hv, twistMap_twistTuple _ _ _ _ (g.2.2 l)]
    exact (map_zsmul ((c''.2.obj l).twist (R := c''.1.base) _) _ _).symm

end ComoduleTuple

end DerivedGeometry
