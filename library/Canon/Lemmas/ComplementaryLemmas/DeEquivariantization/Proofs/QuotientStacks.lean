import Canon.AlgebraicGeometry.Group.Action.Category.DeEquivariantization
import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineConservative
import Canon.Bridge.Proofs.DerivedGeometry.ExteriorProductExistence
import Canon.Bridge.Proofs.InfinityCat.ModuleExteriorProduct.TensorProduct
import Canon.Lemmas.DerivedGeometry.BaseChange.LeftFibrationSquares
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingPerfect
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaConverse
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect
import Canon.Lemmas.FurtherNotions.SelfModule.Sheaves
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf

/-!
# De-equivariantization of sheaves on quotient stacks

Let `G` be a smooth affine group over a field of characteristic zero and `P ⟶ pt/G` an affine
morphism, that is the quotient `X/G` of an affine `X`.  The sheaves on `X/G` form a module over the
representations of `G`, the sheaves on `pt/G`, and their de-equivariantization is the sheaves on
`X`, the fibre product of `X/G` with the trivial torsor.  In particular the complexes, the sheaves
on the point, de-equivariantize to the sheaves on the fibre product of two trivial torsors.

This is the tensor product theorem for sheaves on fibre products over the perfect stack `pt/G`, in
which one morphism is affine and the other is any.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main results

* `ComplementaryLemmas.DeEquivariantization.isModuleTensorProduct_of_isAffineMorphism`: the theorem on
  fibre products.
* `ComplementaryLemmas.DeEquivariantization.exists_deEquivariantization`: sheaves on `X/G`.
* `ComplementaryLemmas.DeEquivariantization.exists_deEquivariantization_complexes`: complexes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  DerivedGeometry.Prestack

namespace ComplementaryLemmas.DeEquivariantization

variable {k : Type u} [Field k] [CharZero k] {P D Y Z : Prestack k}

/-- **Sheaves on a fibre product over a perfect stack**, one morphism being affine, are the tensor
product of the sheaves on the factors over those on the base, as modules. -/
theorem isModuleTensorProduct_of_isAffineMorphism (hZ : IsPerfectArtinStack Z)
    (hD : IsPerfectArtinStack D) (p : P ⟶ Z) (hp : leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p)) (f : D ⟶ Z) {a : Y ⟶ P} {b : Y ⟶ D}
    (w : a ≫ p = b ≫ f)
    (hsq : IsPullback (Hom.points a) (Hom.points b) (Hom.points p) (Hom.points f))
    {r : Y ⟶ Z}
    {E : functorPairs (qcohProj P) (qcohProj D) (pullback p) (pullback f) ⟶
      functorModule (qcohProj Y) (pullback r)}
    (hE : IsExternalTensorProduct (qcohProj P) (qcohProj D) (qcohProj Y) (pullback p) (pullback f)
      (pullback r) (pullback a) (pullback b) E) :
    IsModuleTensorProduct.{u} (qcohProj Z) (functorModule.toBase (qcohProj P) (pullback p))
      (functorModule.toAlgebra (qcohProj P) (pullback p))
      (functorModule.toBase (qcohProj D) (pullback f))
      (functorModule.toAlgebra (qcohProj D) (pullback f))
      (functorModule.toBase (qcohProj Y) (pullback r))
      (functorModule.toAlgebra (qcohProj Y) (pullback r)) E := by
  have := quasicategory_dgAlgebra k
  have hT := isEquivalence_toAnimated (k := k)
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hm.1.of_isPullback isPullback_moduleOneProj
  have hpd := leftFibrations_dgPointsMap p hp
  have had := isAffineMorphism_dgPointsMap p hp hT ha
  have hsqd := isPullback_dgPointsMap_of_points hsq w
  have hbl : leftFibrations (Hom.points b) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z
  have hba : IsAffineMorphism (Hom.points b) :=
    ha.of_isPullback_over hp Z.property (by rw [Hom.points_proj f]; exact D.property) hsq
  have hbd := leftFibrations_dgPointsMap b hbl
  have hbda := isAffineMorphism_dgPointsMap b hbl hT hba
  -- sheaves on the four stacks are presentable
  have hP₁ := LanglandsSpectral.qcoh_perfect_of_isAffineMorphism p hpd had hZ
  have hY₁ := LanglandsSpectral.qcoh_perfect_of_isAffineMorphism b hbd hbda hD
  have hpres : ∀ {X : Prestack k}, InfinityCat.IsCompactlyGenerated.{u} (QCoh X : SSet.{u + 1}) →
      (qcohMonoidal hm X).IsPresentablySymmetricMonoidal.{u} := fun {X} hX =>
    have := hX.1
    FurtherNotions.isPresentablySymmetricMonoidal_sheaves hX.isPresentable
  -- pushforward along `p` and `b`
  obtain ⟨GA, adjA, -⟩ := exists_affinePushforward p hpd had
    (underlyingQCat (qcohMonoidal hm Z)).property (underlyingQCat (qcohMonoidal hm P)).property
  obtain ⟨GB, adjB, -⟩ := exists_affinePushforward b hbd hbda
    (underlyingQCat (qcohMonoidal hm D)).property (underlyingQCat (qcohMonoidal hm Y)).property
  have hA := hasPointwisePushforward_and_forall_adjoint p hpd had
    (underlyingQCat (qcohMonoidal hm Z)).property (underlyingQCat (qcohMonoidal hm P)).property
  have hB := (hasPointwisePushforward_and_forall_adjoint b hbd hbda
    (underlyingQCat (qcohMonoidal hm D)).property
    (underlyingQCat (qcohMonoidal hm Y)).property).2 GB adjB
  obtain ⟨Γ, adjΓ, hΓ⟩ := exists_affineProjection hm b hbl hba
  have hQ : underlyingPullback p ≫ underlyingPullback a =
      underlyingPullback f ≫ underlyingPullback b := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  exact (InfinityCat.IsExternalTensorProduct.isModuleTensorProduct
    (C := qcohMonoidal hm Z) (A := qcohMonoidal hm P) (B := qcohMonoidal hm D)
    (T := qcohMonoidal hm Y) (hpres hZ.2.1) hZ.2.1 (fun x hx => (hZ.2.2 x).1 hx) (hpres hP₁.1)
    (hpres hD.2.1) (hpres hY₁.1)
    (isSymMonFunctor_pullback hm p) (isSymMonFunctor_pullback hm f)
    (isSymMonFunctor_pullback hm r) (isSymMonFunctor_pullback hm a) (isSymMonFunctor_pullback hm b)
    (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    (preservesSmallColimits_underlyingPullback_field _)
    adjA (hA.2 GA adjA).1 (hA.2 GA adjA).2 adjB hB.1 hB.2
    (Operators.satisfiesProjectionFormula_of_isIso_projectionMap (C := qcohMonoidal hm D)
      (D := qcohMonoidal hm Y) (isSymMonFunctor_pullback hm b) adjB adjΓ hΓ)
    (Adjunction.isExchangeEquivalence_of_isStronglyFinal adjA adjB
      (ObjectProperty.homMk (underlyingPullback f)) (ObjectProperty.homMk (underlyingPullback a)) hQ
      fun d => isStronglyFinal_mapSquare_of_leftFibration hm.1 hq₁ p hp hA.1 adjA f hsqd hQ d) hE).1

open SSet.MonoidalDGCatCont in
/-- **The de-equivariantization of the sheaves on `X/G` is the sheaves on `X`.** -/
theorem exists_deEquivariantization {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {η : classifyingPoints k H ⟶ Z.obj} {π : point k ⟶ Z}
    (hη : IsClassifyingStack k H η) (hπ : IsTrivialTorsorPoint k H η π) (p : P ⟶ Z)
    (hp : leftFibrations (Hom.points p)) (ha : IsAffineMorphism (Hom.points p)) :
    ∃ D : DeEquivariantization hη hπ (functorModule.toBase (qcohProj P) (pullback p))
        (functorModule.toAlgebra (qcohProj P) (pullback p)),
      D.cat = functorModule (qcohProj (strictPullback π p hp))
        (pullback (strictPullback.fst π p hp ≫ π)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have w := strictPullback.condition π p hp
  obtain ⟨E, hE⟩ := exists_isExternalTensorProduct (isSymmetricMonoidal_qcohProj hm Z)
    (isSymmetricMonoidal_qcohProj hm P) (isSymmetricMonoidal_qcohProj hm (point k))
    (isSymmetricMonoidal_qcohProj hm (strictPullback π p hp)) (isSymMonFunctor_pullback hm p)
    (isSymMonFunctor_pullback hm π) (isSymMonFunctor_pullback hm (strictPullback.snd π p hp))
    (isSymMonFunctor_pullback hm (strictPullback.fst π p hp))
    (fT := pullback (strictPullback.fst π p hp ≫ π))
    (by rw [← pullback_comp, w]) (by rw [← pullback_comp])
  exact ⟨⟨_, _, _, E, isModuleTensorProduct_of_isAffineMorphism
    (isPerfectArtinStack_of_isClassifyingStack hη) (isPerfectArtinStack_pointPrestack k) p hp ha π
    w.symm
    (strictPullback.isPullback_points π p hp).flip hE⟩, rfl⟩

open SSet.MonoidalDGCatCont in
/-- **The de-equivariantization of the complexes is the sheaves on the fibre product of two trivial
torsors.**  The first is read as the objects under the trivial torsor, which are a point. -/
theorem exists_deEquivariantization_complexes {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {η : classifyingPoints k H ⟶ Z.obj} {π : point k ⟶ Z}
    (hη : IsClassifyingStack k H η) (hπ : IsTrivialTorsorPoint k H η π) :
    let x := η.left.app _ (trivialTorsor k H)
    ∃ D : DeEquivariantization hη hπ
        (functorModule.toBase (qcohProj (pointSlice Z x)) (pullback (pointSlice.toBase Z x)))
        (functorModule.toAlgebra (qcohProj (pointSlice Z x)) (pullback (pointSlice.toBase Z x))),
      D.cat = functorModule
        (qcohProj (strictPullback π (pointSlice.toBase Z x) (pointSlice.leftFibrations_points Z x)))
        (pullback (strictPullback.fst π (pointSlice.toBase Z x)
          (pointSlice.leftFibrations_points Z x) ≫ π)) :=
  exists_deEquivariantization hη hπ _ _ (SatakeTheory.isAffineMorphism_trivialTorsor hη).1

end ComplementaryLemmas.DeEquivariantization
