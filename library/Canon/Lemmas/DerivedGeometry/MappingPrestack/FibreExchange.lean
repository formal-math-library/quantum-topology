import Canon.Lemmas.DerivedGeometry.MappingPrestack.ProductExtension
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver

/-!
# Fibres of mapping objects along a universal map

The fibre at a point `a` of the mapping object of `Q` and `W` is the space of maps into `W` out of
the pairs of a point of `Q` and an arrow out of `a` to its image.  So if maps into the mapping
object of the arrows out of `a` and `W` restrict by a weak equivalence along `e : T ⟶ Q`, and the
pairs of `T` compute maps out of its triples, restriction along `e` is a weak equivalence on the
fibres at `a`, also when `T` is not a left fibration.

## Main results

* `InfinityCat.mappingFibration.isWeakEquivalence_fibre_precomp_of_slice`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

open LeftLocalization

variable {S : SSet.{u}} {T Q W : Over S}

/-- The pairs of a point and an arrow out of `a` are the triples of the point `a`. -/
def pairsSliceIso (a : S _⦋0⦌) {Z : SSet.{u}} (z : Z ⟶ S) :
    pullback z (sliceEnd a) ≅ arrowTriples (SSet.const a : Δ[0] ⟶ S) z :=
  pullbackSymmetry _ _

/-- This identification lies over the base. -/
theorem pairsSliceIso_hom_hom (a : S _⦋0⦌) {Z : SSet.{u}} (z : Z ⟶ S) :
    (pairsSliceIso a z).hom ≫ arrowTriples.hom _ z = pullback.snd z (sliceEnd a) ≫ sliceEnd a :=
  (pullbackSymmetry_hom_comp_snd_assoc _ _ _).trans pullback.condition

/-- This identification is natural in the points. -/
theorem pairsSliceIso_hom_naturality (a : S _⦋0⦌) {Z Z' : SSet.{u}} (j : Z' ⟶ Z) {z' : Z' ⟶ S}
    {z : Z ⟶ S} (hj : j ≫ z = z') :
    pairsMap j hj (sliceEnd a) ≫ (pairsSliceIso a z).hom =
      (pairsSliceIso a z').hom ≫ endMap (SSet.const a : Δ[0] ⟶ S) j hj := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc]
    refine ((congrArg (pairsMap j hj (sliceEnd a) ≫ ·) (pullbackSymmetry_hom_comp_fst _ _)).trans
      (pullback.lift_snd _ _ _)).trans ?_
    refine Eq.trans (pullbackSymmetry_hom_comp_fst _ _).symm (congrArg (_ ≫ ·) ?_)
    refine pullback.hom_ext ?_ ?_
    · exact ((Category.assoc _ _ _).trans (endMap_point _ j hj)).symm
    · exact ((Category.assoc _ _ _).trans (endMap_arrow _ j hj)).symm
  · rw [Category.assoc, Category.assoc]
    refine ((congrArg (pairsMap j hj (sliceEnd a) ≫ ·) (pullbackSymmetry_hom_comp_snd _ _)).trans
      (pullback.lift_fst _ _ _)).trans ?_
    exact ((congrArg (· ≫ j) (pullbackSymmetry_hom_comp_snd _ _).symm).trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) (endMap_end _ j hj).symm)

/-- **Fibres along a universal map.** If restriction along `e` is a weak equivalence on maps into
the mapping object of the arrows out of `a` and `W`, the pairs of `T` compute the maps out of its
triples into `W` and `Q` is a left fibration, restriction along `e` is a weak equivalence on the
fibres at `a` of the mapping objects into `W`. -/
theorem isWeakEquivalence_fibre_precomp_of_slice (e : T ⟶ Q) (hQ : SSet.leftFibrations Q.hom)
    (a : S _⦋0⦌)
    (hloc : HigherCat.IsWeakEquivalence (mapOver.precomp e.left (Over.w e)
      (mappingFibration (Over.mk (sliceEnd a)) W).hom))
    (hC : HigherCat.IsWeakEquivalence (mapOver.precomp (constTriple T.hom (sliceEnd a))
      (constTriple_hom _ _) W.hom)) :
    HigherCat.IsWeakEquivalence
      (pullback.map (mappingFibration Q W).hom (SSet.const (X := Δ[0]) a)
        (mappingFibration T W).hom (SSet.const a) (precomp e W).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w (precomp e W)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let Y : Over S := Over.mk (sliceEnd a)
  let D : Over S := Over.mk (SSet.const a : Δ[0] ⟶ S)
  have htriples : HigherCat.IsWeakEquivalence (mapOver.precomp
      (arrowTriplesMap e.left (Over.w e) Y.hom) (arrowTriplesMap_hom e.left (Over.w e) Y.hom)
      W.hom) := by
    refine (HigherCat.isWeakEquivalence_of_isIso (curriedMap Q Y W)).of_comp_left ?_
    rw [← curriedMap_precomp e Y W]
    exact hloc.comp (HigherCat.isWeakEquivalence_of_isIso _)
  have hpairs : HigherCat.IsWeakEquivalence (mapOver.precomp
      (pairsMap e.left (Over.w e) Y.hom) (pairsMap_hom e.left (Over.w e) Y.hom) W.hom) := by
    refine (isWeakEquivalence_precomp_constTriple Q.hom hQ Y.hom W.hom).of_comp_left ?_
    have key : mapOver.precomp (arrowTriplesMap e.left (Over.w e) Y.hom)
          (arrowTriplesMap_hom e.left (Over.w e) Y.hom) W.hom ≫
        mapOver.precomp (constTriple T.hom Y.hom) (constTriple_hom T.hom Y.hom) W.hom =
        mapOver.precomp (constTriple Q.hom Y.hom) (constTriple_hom Q.hom Y.hom) W.hom ≫
          mapOver.precomp (pairsMap e.left (Over.w e) Y.hom)
            (pairsMap_hom e.left (Over.w e) Y.hom) W.hom := by
      rw [precomp_comp, precomp_comp]
      congr 1
      exact constTriple_naturality e.left (Over.w e) Y.hom
    rw [← key]
    exact htriples.comp hC
  have hswap : ∀ Z : Over S, IsIso (mapOver.precomp (pairsSliceIso a Z.hom).hom
      (pairsSliceIso_hom_hom a Z.hom) W.hom) := fun Z ↦
    ⟨mapOver.precomp (pairsSliceIso a Z.hom).inv
      ((Iso.inv_comp_eq _).2 (pairsSliceIso_hom_hom a Z.hom).symm) W.hom,
      by rw [precomp_comp]; exact precomp_id W.hom _ _ (pairsSliceIso a Z.hom).inv_hom_id,
      by rw [precomp_comp]; exact precomp_id W.hom _ _ (pairsSliceIso a Z.hom).hom_inv_id⟩
  have hend : HigherCat.IsWeakEquivalence (mapOver.precomp (endMap D.hom e.left (Over.w e))
      (endMap_hom D.hom e.left (Over.w e)) W.hom) := by
    have := hswap T
    have := hswap Q
    refine (HigherCat.isWeakEquivalence_of_isIso (mapOver.precomp (pairsSliceIso a T.hom).hom
      (pairsSliceIso_hom_hom a T.hom) W.hom)).of_comp_right ?_
    have key : mapOver.precomp (endMap D.hom e.left (Over.w e))
          (endMap_hom D.hom e.left (Over.w e)) W.hom ≫
        mapOver.precomp (pairsSliceIso a T.hom).hom (pairsSliceIso_hom_hom a T.hom) W.hom =
        mapOver.precomp (pairsSliceIso a Q.hom).hom (pairsSliceIso_hom_hom a Q.hom) W.hom ≫
          mapOver.precomp (pairsMap e.left (Over.w e) Y.hom)
            (pairsMap_hom e.left (Over.w e) Y.hom) W.hom := by
      rw [precomp_comp, precomp_comp]
      congr 1
      exact (pairsSliceIso_hom_naturality a e.left (Over.w e)).symm
    rw [key]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp hpairs
  have hmaps : HigherCat.IsWeakEquivalence
      (mapOver.postcomp D.hom (precomp e W).left (Over.w (precomp e W))) := by
    refine (HigherCat.isWeakEquivalence_of_isIso (curriedMap D T W)).of_comp_right ?_
    rw [postcomp_curriedMap]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp hend
  refine (HigherCat.isWeakEquivalence_of_isIso
    (mapOver.pointIso (mappingFibration Q W).hom a).hom).of_comp_left ?_
  rw [← mapOver.pointIso_hom_naturality]
  exact hmaps.comp (HigherCat.isWeakEquivalence_of_isIso _)

end InfinityCat.mappingFibration
