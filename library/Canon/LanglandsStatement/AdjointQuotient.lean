import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The adjoint quotient of the Lie algebra of an affine group scheme

For an affine group scheme `G = Spec H` over `k` the Lie algebra is the functor
`R ↦ 𝔤(R) = ker (G(R[ε]) → G(R))`, on which `G(R)` acts by conjugation.  Its quotient prestack
`[𝔤/G]` receives the classifying prestack of `G` by the origin.

## Main definitions

* `LanglandsStatement.lieAlgebraFunctor`: the functor of points of the Lie algebra.
* `LanglandsStatement.adjointQuotient`: the quotient prestack of the Lie algebra by the adjoint
  action.
* `LanglandsStatement.adjointQuotientZero`: the origin, from the classifying prestack.
-/

universe u

open CategoryTheory DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- The map of dual numbers induced by a map of algebras, coefficient by coefficient. -/
def dualNumberMap {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) : DualNumber R →ₐ[k] DualNumber S where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) <| by
    change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
    simp
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  commutes' r := TrivSqZeroExt.ext (f.commutes r) (map_zero f)

variable (k) (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- Reduction of a point of `G` over the dual numbers of `R` to a point over `R`. -/
noncomputable def pointReduction (R : CommAlgCat.{u} k) :
    HopfAlgebra.Points k H (DualNumber R) →* HopfAlgebra.Points k H R :=
  HopfAlgebra.pointsMap k H (TrivSqZeroExt.fstHom k (R : Type u) (R : Type u))

/-- The constant point over the dual numbers of `R` of a point over `R`. -/
noncomputable def constantPoint (R : CommAlgCat.{u} k) :
    HopfAlgebra.Points k H R →* HopfAlgebra.Points k H (DualNumber R) :=
  HopfAlgebra.pointsMap k H (TrivSqZeroExt.inlAlgHom k (R : Type u) (R : Type u))

theorem pointsMap_comp_apply {R S T : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] [CommRing T] [Algebra k T] (g : S →ₐ[k] T) (f : R →ₐ[k] S)
    (p : HopfAlgebra.Points k H R) :
    HopfAlgebra.pointsMap k H (g.comp f) p =
      HopfAlgebra.pointsMap k H g (HopfAlgebra.pointsMap k H f p) :=
  rfl

theorem pointReduction_natural {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : HopfAlgebra.Points k H (DualNumber R)) :
    pointReduction k H S (HopfAlgebra.pointsMap k H (dualNumberMap f.hom) x) =
      HopfAlgebra.pointsMap k H f.hom (pointReduction k H R x) :=
  rfl

theorem constantPoint_natural {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : HopfAlgebra.Points k H R) :
    HopfAlgebra.pointsMap k H (dualNumberMap f.hom) (constantPoint k H R g) =
      constantPoint k H S (HopfAlgebra.pointsMap k H f.hom g) := by
  rw [constantPoint, constantPoint, ← pointsMap_comp_apply, ← pointsMap_comp_apply]
  have h : (dualNumberMap f.hom).comp (TrivSqZeroExt.inlAlgHom k (R : Type u) (R : Type u)) =
      (TrivSqZeroExt.inlAlgHom k (S : Type u) (S : Type u)).comp f.hom :=
    AlgHom.ext fun x => TrivSqZeroExt.ext rfl (map_zero f.hom)
  rw [h]

/-- The functor of points of the Lie algebra of `G = Spec H`: an algebra `R` goes to the kernel
of the reduction `G(R[ε]) → G(R)`.

See more: standard textbooks -/
noncomputable def lieAlgebraFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := (pointReduction k H R).ker
  map {R S} f := TypeCat.ofHom fun x =>
    ⟨HopfAlgebra.pointsMap k H (dualNumberMap f.hom) x.1, by
      rw [MonoidHom.mem_ker, pointReduction_natural, MonoidHom.mem_ker.1 x.2, map_one]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Conjugation by constant points in the kernel of the reduction. -/
noncomputable def conjugateByConstant (R : CommAlgCat.{u} k) (g : HopfAlgebra.Points k H R)
    (x : (pointReduction k H R).ker) : (pointReduction k H R).ker :=
  ⟨constantPoint k H R g * x.1 * (constantPoint k H R g)⁻¹,
    (MonoidHom.normal_ker _).conj_mem x.1 x.2 _⟩

theorem conjugateByConstant_one (R : CommAlgCat.{u} k) (x : (pointReduction k H R).ker) :
    conjugateByConstant k H R 1 x = x :=
  Subtype.ext <| by simp [conjugateByConstant]

theorem conjugateByConstant_mul (R : CommAlgCat.{u} k) (g h : HopfAlgebra.Points k H R)
    (x : (pointReduction k H R).ker) :
    conjugateByConstant k H R (g * h) x =
      conjugateByConstant k H R g (conjugateByConstant k H R h x) :=
  Subtype.ext <| by simp [conjugateByConstant, mul_assoc]

theorem map_conjugateByConstant {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : HopfAlgebra.Points k H R) (x : (pointReduction k H R).ker) :
    HopfAlgebra.pointsMap k H (dualNumberMap f.hom) (conjugateByConstant k H R g x).1 =
      constantPoint k H S (HopfAlgebra.pointsMap k H f.hom g) *
        HopfAlgebra.pointsMap k H (dualNumberMap f.hom) x.1 *
          (constantPoint k H S (HopfAlgebra.pointsMap k H f.hom g))⁻¹ := by
  simp [conjugateByConstant, constantPoint_natural]

/-- The adjoint action of the points of `G` on the Lie algebra: conjugation in `G(R[ε])` by
constant points.

See more: standard textbooks -/
noncomputable def adjointActedFunctor : ActedFunctor (affineGroupFunctor k H) where
  space := lieAlgebraFunctor k H
  act R :=
    { toFun := fun g => conjugateByConstant k H R g
      map_one' := funext (conjugateByConstant_one k H R)
      map_mul' := fun g h => funext (conjugateByConstant_mul k H R g h) }
  natural f g x := Subtype.ext (map_conjugateByConstant k H f g x)

/-- The quotient prestack `[𝔤/G]` of the Lie algebra of `G = Spec H` by the adjoint action.

See more: standard textbooks -/
noncomputable abbrev adjointQuotient : ClassicalPrestack k :=
  ClassicalPrestack.quotient (adjointActedFunctor k H)

/-- The origin of the Lie algebra is equivariant. -/
noncomputable def zeroSection :
    (ActedFunctor.point (affineGroupFunctor k H)).Hom (adjointActedFunctor k H) where
  toNatTrans :=
    { app := fun R => TypeCat.ofHom fun _ => (1 : (pointReduction k H R).ker)
      naturality := fun R S f => by
        ext x
        exact Subtype.ext (map_one (HopfAlgebra.pointsMap k H (dualNumberMap f.hom))).symm }
  equivariant R g x := Subtype.ext <| by
    change (1 : HopfAlgebra.Points k H (DualNumber R)) =
      constantPoint k H R g * 1 * (constantPoint k H R g)⁻¹
    rw [mul_one, mul_inv_cancel]

/-- The origin as a morphism of prestacks from the classifying prestack of `G` to the adjoint
quotient.

See more: standard textbooks -/
noncomputable def adjointQuotientZero :
    (ClassicalPrestack.classifying (affineGroupFunctor k H)).toBasedCategory ⥤ᵇ
      (adjointQuotient k H).toBasedCategory :=
  ClassicalPrestack.quotientMap (zeroSection k H)

end LanglandsStatement
