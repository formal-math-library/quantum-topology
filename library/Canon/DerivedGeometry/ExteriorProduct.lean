import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCoh
import Canon.DerivedGeometry.SheafModule

/-!
# The exterior product of quasi-coherent sheaves over the point

For the product `Z` of prestacks `X` and `Y` with projections `p` and `q`, the exterior product
sends sheaves `F` on `X` and `G` on `Y` to `p^* F ⊗ q^* G`.  It is bilinear over the complexes,
which are the sheaves on the point.

## Main definitions

* `DerivedGeometry.Prestack.IsProduct p q`: `p` and `q` exhibit a product of prestacks.
* `DerivedGeometry.Prestack.SpecHom A B`: the space of maps from `Spec A` to `Spec B`.
* `DerivedGeometry.Prestack.IsModulesAtIdentity R Y`: the sheaves on `Y` are the modules over `R`.
* `DerivedGeometry.Prestack.IsVectAtGround k C`: `C` is the symmetric monoidal `Vect`.
* `DerivedGeometry.Prestack.IsExteriorProduct p q P`: `P` is the exterior product of sheaves.
* `DerivedGeometry.Prestack.IsTensorProductOverVect P`: the exterior product `P` is the
  tensor product over `Vect`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- Maps `p : Z ⟶ X` and `q : Z ⟶ Y` exhibit `Z` as the product of `X` and `Y` if the map of
left fibrations from `Z` to their fibre product over animated algebras is an equivalence.
Equivalently, for every prestack `W` composition with `p` and `q` makes the space of maps `W ⟶ Z`
the product of those of maps `W ⟶ X` and `W ⟶ Y` (`FurtherNotions.isProduct_iff_forall_sHom`).

See more: standard textbooks
Convention: products of functors to spaces are taken pointwise, as strict fibre products of left fibrations. -/
def IsProduct (p : Z ⟶ X) (q : Z ⟶ Y) : Prop :=
  IsEquivalence (Limits.pullback.lift (Hom.points p) (Hom.points q)
    ((Hom.points_proj p).trans (Hom.points_proj q).symm))

/-- Simplicial sets, as spaces of maps. -/
def MapSpace : Type (u + 1) :=
  SSet.{u}

/-- A space of maps, used as a type, stands for its vertices. -/
instance : CoeSort MapSpace.{u} (Type u) :=
  ⟨fun K : SSet.{u} => K _⦋0⦌⟩

/-- The space of maps `Spec A ⟶ Spec B` of affine prestacks: the mapping space of the simplicial
category of prestacks, with the maps themselves as vertices.  By Yoneda's lemma it amounts to the
space of maps of animated algebras from `B` to `A`.

See more: gaitsgory-rozenblyum-vol1 p.137
Convention: a map of functors to spaces is a map of left fibrations over animated algebras. -/
noncomputable def SpecHom (A B : (animatedAlgebras k) _⦋0⦌) : MapSpace.{u + 1} :=
  (SimplicialCategory.sHom (Spec A) (Spec B)).copyObj
    (fun n => match n with
      | .op (.mk 0) => Spec A ⟶ Spec B
      | n => (SimplicialCategory.sHom (Spec A) (Spec B)).obj n)
    (fun n => match n with
      | .op (.mk 0) => (SimplicialCategory.homEquiv' _ _).symm.toIso
      | .op (.mk (_ + 1)) => Iso.refl _)

variable (k) in
/-- The ground ring, as a dg point of the point. -/
noncomputable def groundPoint : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
    rfl⟩

variable [Algebra ℚ k]

/-- The sets with a marked point, under the sheaves on a prestack as a module over complexes. -/
noncomputable abbrev sheafBase (X : Prestack k) : sheafModule X ⟶ NMarked.{u + 1} Unit :=
  functorModule.toBase (qcohProj X) (pullback (toPoint X))

/-- The complexes, under the sheaves on a prestack as a module over them. -/
noncomputable abbrev sheafScalars (X : Prestack k) :
    sheafModule X ⟶ (QCohTensor (point k) : SSet.{u + 1}) :=
  functorModule.toAlgebra (qcohProj X) (pullback (toPoint X))

/-- The quasi-coherent sheaves on a prestack `Y`, by default the affine scheme `Spec R`, are the DG
category of modules over `R`.  For `Spec R` this holds by the value of a sheaf at the identity,
which takes the tensor product of sheaves to that of modules and the pullback of complexes to their
base change: `FurtherNotions.isModulesAtIdentity_and_isSymMonFunctor_evaluation`.  A complex acts on a
sheaf by the tensor product with its pullback along the map of `Y` to the point.  The ground ring is
any commutative ring that contains `ℚ`, in the source a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: that the sheaves on `Spec R` are the modules over `R`, in the source by definition, is the case of `Spec R` itself; any equivalence of DG categories will do: it need not be the value of a sheaf at the identity of `Spec R`, and the tensor product of sheaves is not compared with that of modules. -/
def IsModulesAtIdentity (R : (DGAlgebra k) _⦋0⦌)
    (Y : Prestack k := Spec ((toAnimated k).app _ R)) : Prop :=
  IsDGCategoryByBaseChange R
    (.mk (lift (sheafBase Y) (sheafScalars Y ≫ evaluation (point k) (groundPoint k))))

variable (k) in
/-- A symmetric monoidal infinity-category `C`, by default that of the quasi-coherent sheaves on the
point, *is `Vect`*: it is equivalent to the complexes over the ground ring with their tensor
product.  Any symmetric monoidal equivalence will do, for the sheaves on the point as well: it need
not be their value at the ground ring.  For the sheaves on the point their value at the ground ring
is one (`DerivedGeometry.Prestack.isVectAtGround`, `FurtherNotions.isVectAtGround_point`).

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: a symmetric monoidal infinity-category is given by its map to pointed finite sets; that the sheaves on the point are the complexes, in the source by definition, is the case of the point itself; the ground ring is any commutative ring that contains `ℚ`, in the source a field of characteristic zero. -/
def IsVectAtGround (C : Over NFin.{u + 1} := .mk (qcohProj (point k))) : Prop :=
  ∃ F : C.left ⟶ Vect k, IsSymMonFunctor C.hom (vectProj k) F ∧ IsEquivalence F

/-- Let `p : Z ⟶ X` and `q : Z ⟶ Y` be the projections of a product of prestacks.  A functor
`P : QCoh(X) × QCoh(Y) ⟶ QCoh(Z)` is the *exterior product*, or external tensor product,
`(F, G) ↦ F ⊠ G` if it is `(F, G) ↦ p^* F ⊗ q^* G`, with its structure of a functor bilinear over
complexes.  For the projections of every product there is one
(`DerivedGeometry.Prestack.IsProduct.exists_forall_isExteriorProduct_iff`), unique up to natural
equivalence, and its values are the sheaves `p^* F ⊗ q^* G`
(`DerivedGeometry.Prestack.IsExteriorProduct.areNaturallyEquivalent_tensor`).

See more: ben-zvi-francis-nadler-integral-transforms p.31 ; gaitsgory-rozenblyum-vol1 p.53
Convention: the complexes are the sheaves on the point, equivalent to `Vect` by evaluation at the ground ring; the source's canonical functor, determined up to equivalence, is a condition on `P`; a functor out of the tensor product of `QCoh(X)` and `QCoh(Y)` is given as the bilinear functor on pairs of sheaves to which it corresponds; the product is any prestack with two maps that exhibit it as the product. -/
def IsExteriorProduct (p : Z ⟶ X) (q : Z ⟶ Y) (P : sheafPairs X Y ⟶ sheafModule Z) : Prop :=
  IsProduct p q ∧
    IsExternalTensorProduct (qcohProj X) (qcohProj Y) (qcohProj Z) (pullback (toPoint X))
      (pullback (toPoint Y)) (pullback (toPoint Z)) (pullback p) (pullback q) P

/-- A functor `P : QCoh(X) × QCoh(Y) ⟶ QCoh(Z)` exhibits `QCoh(Z)` as the *tensor product over
`Vect`* if it is their tensor product as modules over complexes, in presentable infinity-categories,
and for every such module `E` precomposition with it is an equivalence from the colimit-preserving
linear functors `QCoh(Z) ⟶ E` to the bilinear functors `QCoh(X) × QCoh(Y) ⟶ E` that preserve
colimits in each variable.  The exterior product of affine prestacks is one, by
`DerivedGeometry.dgCategories_modules_over_vect`.

See more: gaitsgory-rozenblyum-vol1 p.53 ; lurie-ha p.734
Convention: given by the universal property, tested on all presentable modules over the sheaves on the point, of which the DG categories are the stable ones, and among the balanced functors to every infinity-category with small colimits; k is any commutative ring that contains ℚ, in the source a field. -/
def IsTensorProductOverVect (P : sheafPairs X Y ⟶ sheafModule Z) : Prop :=
  IsModuleTensorProduct.{u} (qcohProj (point k)) (sheafBase X) (sheafScalars X) (sheafBase Y)
      (sheafScalars Y) (sheafBase Z) (sheafScalars Z) P ∧
    ∀ (E : SSet.{u + 1}) (sE : E ⟶ NMarked.{u + 1} Unit) (rE : E ⟶ QCohTensor (point k)),
      IsPresentableCommutativeModule.{u} (qcohProj (point k)) sE rE →
        ∃ R : (cocontinuousModuleFunctors.{u} (sheafBase Z) (sheafScalars Z) sE rE :
              SSet.{u + 1}) ⟶
            modulePairs.bilinearFunctors.{u} (sheafBase X) (sheafScalars X) (sheafBase Y)
              (sheafScalars Y) sE rE,
          R ≫ (modulePairs.bilinearFunctors.{u} (sheafBase X) (sheafScalars X) (sheafBase Y)
                (sheafScalars Y) sE rE).ι =
              (cocontinuousModuleFunctors.{u} (sheafBase Z) (sheafScalars Z) sE rE).ι ≫
                (MonoidalClosed.pre P).app E ∧
            IsEquivalence R

end DerivedGeometry.Prestack
