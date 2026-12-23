import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CurryingNatural
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Extending maps out of a product

Let `D` be a left fibration that is the extension of its restriction `D₀`, in that every left
fibration is local along `D₀ ⟶ D`, and let `e : T ⟶ Q` be a map over the base.  If restriction
along `e` of maps into `W` is a weak equivalence of mapping objects over the points met by `D₀`,
then restriction along the product of `e` with `D` is a weak equivalence on maps into `W`.

## Main results

* `InfinityCat.mappingFibration.postcomp_curriedMap`: currying is natural in the ends.
* `InfinityCat.mappingFibration.isWeakEquivalence_precomp_product`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace SSet.ArrowRetraction

variable {B T Z Z' : SSet.{u}} (q : T ⟶ B) (j : Z' ⟶ Z) {z' : Z' ⟶ B} {z : Z ⟶ B}
  (hj : j ≫ z = z')

/-- The cylinder of triples is natural in the ends. -/
theorem cylinderTriple_endMap (A : SSet.{u}) :
    InfinityCat.mappingFibration.cylinderTriple q z' A ≫ endMap (fst T A ≫ q) j hj =
      (endMap q j hj ▷ A) ≫ InfinityCat.mappingFibration.cylinderTriple q z A := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, endMap_point, InfinityCat.mappingFibration.cylinderTriple_point,
      Category.assoc, InfinityCat.mappingFibration.cylinderTriple_point]
    apply CartesianMonoidalCategory.hom_ext <;> simp [endMap_point]
  · rw [Category.assoc, endMap_arrow, InfinityCat.mappingFibration.cylinderTriple_arrow,
      Category.assoc, InfinityCat.mappingFibration.cylinderTriple_arrow, whiskerRight_fst_assoc,
      endMap_arrow]
  · rw [Category.assoc, endMap_end, ← Category.assoc,
      InfinityCat.mappingFibration.cylinderTriple_end, Category.assoc, Category.assoc,
      InfinityCat.mappingFibration.cylinderTriple_end, whiskerRight_fst_assoc, endMap_end]

end SSet.ArrowRetraction

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {T Q D D₀ W : Over S}

/-- **Currying is natural in the ends.** -/
theorem postcomp_curriedMap (e : T ⟶ Q) :
    mapOver.postcomp D.hom (precomp e W).left (Over.w (precomp e W)) ≫ curriedMap D T W =
      curriedMap D Q W ≫ mapOver.precomp (endMap D.hom e.left (Over.w e))
        (endMap_hom D.hom e.left (Over.w e)) W.hom :=
  SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext <| by
    let f := cylinderHom h
    change cylinderAdjunct (f ≫ precomp e W) = (endMap D.hom e.left (Over.w e) ▷ _) ≫
      cylinderAdjunct f
    rw [cylinderAdjunct, cylinderAdjunct, adjunctMap_precomp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ adjunctMap f) (cylinderTriple_endMap D.hom e.left (Over.w e) _)

/-- **Extending maps out of a product.** If the left fibration `D` is extended from `D₀` and
restriction along `e` is a weak equivalence of mapping objects into `W` over the points met by
`D₀`, restriction along the product of `D` and `e` is a weak equivalence on maps into `W`. -/
theorem isWeakEquivalence_precomp_product [SSet.Quasicategory S] (e : T ⟶ Q) (i : D₀ ⟶ D)
    (hD : SSet.leftFibrations D.hom) (hW : SSet.leftFibrations W.hom)
    (hi : ∀ V : Over S, SSet.leftFibrations V.hom → SSet.IsLocalAlong i V)
    (hfib : ∀ d : D₀.left _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map (mappingFibration Q W).hom (SSet.const (X := Δ[0]) (D₀.hom.app _ d))
        (mappingFibration T W).hom (SSet.const (D₀.hom.app _ d)) (precomp e W).left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w (precomp e W)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (pairsEnd e D)
      (pairsEnd_hom e D) W.hom) := by
  have hQ : SSet.leftFibrations (mappingFibration Q W).hom := leftFibrations_hom hW
  have hT : SSet.leftFibrations (mappingFibration T W).hom := leftFibrations_hom hW
  have hD' := SSet.IsLocalAlong.isWeakEquivalence_postcomp hQ hT (hi _ hQ) (hi _ hT)
    (precomp e W) hfib
  have htriples : HigherCat.IsWeakEquivalence (mapOver.precomp (endMap D.hom e.left (Over.w e))
      (endMap_hom D.hom e.left (Over.w e)) W.hom) := by
    refine (HigherCat.isWeakEquivalence_of_isIso (curriedMap D Q W)).of_comp_left ?_
    rw [← postcomp_curriedMap e]
    exact hD'.comp (HigherCat.isWeakEquivalence_of_isIso _)
  have key : mapOver.precomp (endMap D.hom e.left (Over.w e))
        (endMap_hom D.hom e.left (Over.w e)) W.hom ≫
      mapOver.precomp (constTriple D.hom T.hom) (constTriple_hom D.hom T.hom) W.hom =
      mapOver.precomp (constTriple D.hom Q.hom) (constTriple_hom D.hom Q.hom) W.hom ≫
        mapOver.precomp (pairsEnd e D)
          (pairsEnd_hom e D) W.hom := by
    rw [precomp_comp, precomp_comp]
    congr 1
    exact constTriple_endMap e D
  refine (isWeakEquivalence_precomp_constTriple D.hom hD Q.hom W.hom).of_comp_left ?_
  rw [← key]
  exact htriples.comp (isWeakEquivalence_precomp_constTriple D.hom hD T.hom W.hom)

end InfinityCat.mappingFibration
