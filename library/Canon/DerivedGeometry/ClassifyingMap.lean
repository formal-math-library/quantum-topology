import Canon.DerivedGeometry.ClassifyingStack
import Canon.InfinityCat.EquivalentOver

/-!
# Classifying prestacks along homomorphisms

A homomorphism of affine group schemes `G' = Spec H' ⟶ G = Spec H`, given on functions, sends the
trivial torsor to the trivial torsor and acts on its automorphisms, the points of the groups.  This
is the map of classifying prestacks `pt/G' ⟶ pt/G`, which extends to their classifying stacks.

## Main definitions

* `DerivedGeometry.classifyingPointsMap π`: the map of classifying prestacks;
* `DerivedGeometry.IsInducedClassifyingMap π η' η f`: `f` extends it to classifying stacks.
-/

universe u

open CategoryTheory WithConv

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H']

/-- The map on `R`-points of a homomorphism of affine group schemes given on functions. -/
def pointsPrecomp (π : H →ₐc[k] H') (R : CommAlgCat.{u} k) :
    HopfAlgebra.Points k H' R →* HopfAlgebra.Points k H R :=
  Units.map
    { toFun := fun s => toConv (s.ofConv.comp (π : H →ₐ[k] H'))
      map_one' := ofConv_injective (AlgHom.ext fun a => by simp [AlgHom.convOne_apply])
      map_mul' := fun s t => ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib s t π) }

/-- The functor on points of the classifying prestacks. -/
def classifyingFunctor (π : H →ₐc[k] H') :
    (ClassicalPrestack.classifying (affineGroupFunctor k H')).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.classifying (affineGroupFunctor k H)).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map {_ b} f := ⟨f.base, pointsPrecomp π b.base f.elem, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (pointsPrecomp π a.base))
  map_comp {_ _ c} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    (map_mul (pointsPrecomp π c.base) g.elem _)
  w := rfl

/-- The map `pt/G' ⟶ pt/G` of classifying prestacks of a homomorphism `G' ⟶ G`: the trivial torsor
goes to the trivial torsor, and an automorphism to its image in `G`.

See more: standard textbooks
Convention: the homomorphism is given on functions, as a map of Hopf algebras from those of G to those of G'. -/
def classifyingPointsMap (π : H →ₐc[k] H') : classifyingPoints k H' ⟶ classifyingPoints k H :=
  ClassicalPrestack.animatedPointsMap (classifyingFunctor π)

/-- A map `f : Z' ⟶ Z` *is induced by the homomorphism* `π` for classifying maps `η'` and `η`
to `Z'` and `Z`: on the classifying prestacks it is naturally equivalent over algebras to the map
of classifying prestacks followed by `η`.

See more: standard textbooks
Convention: as η' is universal among maps to derived stacks such an f exists and is unique up to homotopy, so the choice does not matter. -/
def IsInducedClassifyingMap (π : H →ₐc[k] H') {Z' Z : Prestack k}
    (η' : classifyingPoints k H' ⟶ Z'.obj) (η : classifyingPoints k H ⟶ Z.obj) (f : Z' ⟶ Z) :
    Prop :=
  InfinityCat.AreNaturallyEquivalentOver Z.proj (η'.left ≫ f.hom.left)
    ((classifyingPointsMap π).left ≫ η.left)

end DerivedGeometry

end
