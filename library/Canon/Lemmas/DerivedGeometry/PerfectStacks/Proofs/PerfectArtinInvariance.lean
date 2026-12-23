import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.EquivalentStacks
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Atlas
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.EquivalenceInvariance
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.Proofs.PointPerfect
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductPushforward

/-!
# Perfect Artin stacks along equivalences and in products

An equivalence of prestacks over animated algebras carries a smooth atlas to one, so Artin stacks
and, since it identifies the quasi-coherent sheaves, perfect Artin stacks are carried to such
stacks.  A product is the fibre product over the point, so a product of perfect Artin stacks is
one.

## Main results

* `DerivedGeometry.IsJointlySurjective.map_of_isEquivalence`: jointly surjective families.
* `DerivedGeometry.Prestack.IsArtinStack.map_of_isEquivalence`: Artin stacks.
* `DerivedGeometry.Prestack.IsPerfectArtinStack.map_of_isEquivalence`: perfect Artin stacks.
* `DerivedGeometry.Prestack.isPerfectArtinStack_prod`: products.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- **An equivalence carries jointly surjective families to jointly surjective families.** -/
theorem IsJointlySurjective.map_of_isEquivalence {W Y : SSet.{u + 1}} {p : W ⟶ B} {q : Y ⟶ B}
    {F : W ⟶ Y} (hF : InfinityCat.IsEquivalence F) (hw : F ≫ q = p) {ι : Type (u + 1)}
    {u : ι → W _⦋0⦌} (hu : IsJointlySurjective π p u) :
    IsJointlySurjective π q fun i => F.app _ (u i) := by
  subst hw
  have : Quasicategory Y := hF.2.1
  intro y P
  obtain ⟨x, j, hj⟩ := hF.exists_invertible_edge_to y
  obtain ⟨I⟩ := hj.nonempty_invStruct
  let P' : PrimeSpectrum (pointRing π q (F.app _ x)) :=
    PrimeSpectrum.comap (pointMap π q j).hom.toRingHom P
  have hP' : PrimeSpectrum.comap (pointMap π q I.inv).hom.toRingHom P' = P := by
    have h : pointMap π q I.inv ≫ pointMap π q j = 𝟙 _ := by
      exact (nerve.homEquiv_comp (I.invHomId.map (q ≫ π))).trans
        ((congrArg nerve.homEquiv (Edge.map_id y (q ≫ π))).trans (nerve.homEquiv_id _))
    apply PrimeSpectrum.ext
    ext r
    exact Iff.of_eq (congrArg (· ∈ P.asIdeal) (DFunLike.congr_fun
      (congrArg (fun f => f.hom.toRingHom) h) r))
  obtain ⟨i, z, e, d, h⟩ := hu x P'
  obtain ⟨e'', ⟨t⟩⟩ := InfinityCat.exists_compStruct I.inv (e.map F)
  exact ⟨i, F.app _ z, e'', d.map F, mem_range_pointMap_comp π q t hP' h⟩

namespace Prestack

section

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- **An equivalence carries smooth atlases to smooth atlases.** -/
theorem IsSmoothAtlas.map_of_isEquivalence (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (Hom.points e)) {ι : Type (u + 1)} {u : ι → X.points _⦋0⦌}
    (hu : IsSmoothAtlas X u) : IsSmoothAtlas Y fun i => (Hom.points e).app _ (u i) :=
  ⟨fun i => IsSmoothPoint.app_of_isEquivalence e.hom he (hu.1 i),
    IsJointlySurjective.map_of_isEquivalence _ he (Over.w e.hom) hu.2⟩

/-- **An equivalence carries Artin stacks to Artin stacks.** -/
theorem IsArtinStack.map_of_isEquivalence (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (Hom.points e)) (hX : IsArtinStack X) : IsArtinStack Y := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨hs, hd, ι, hι, u, hu⟩ := hX
  exact ⟨(isDerivedStack_iff_of_isEquivalenceOver e.hom (he.isEquivalenceOver
      (SSet.leftFibrations.isCoCartesianFibration X.property)
      (SSet.leftFibrations.isCoCartesianFibration Y.property) (Over.w e.hom))).1 hs,
    (HasAffineDiagonal.iff_of_isEquivalence X.property Y.property (Over.w e.hom) he).1 hd,
    ι, hι, _, hu.map_of_isEquivalence e he⟩

end

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- **An equivalence carries perfect Artin stacks to perfect Artin stacks.** -/
theorem IsPerfectArtinStack.map_of_isEquivalence (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (Hom.points e)) (hX : IsPerfectArtinStack X) :
    IsPerfectArtinStack Y := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := hq.1.1
  have := quasicategory_moduleFamily k
  have : Quasicategory X.obj.left := quasicategory_of_leftFibrations X.property
  have : Quasicategory Y.obj.left := quasicategory_of_leftFibrations Y.property
  obtain ⟨-, g, hg, h₁, h₂⟩ := he.isEquivalenceOver
    (SSet.leftFibrations.isCoCartesianFibration X.property)
    (SSet.leftFibrations.isCoCartesianFibration Y.property) (Over.w e.hom)
  let g' : Y ⟶ X := ObjectProperty.homMk (Over.homMk g hg)
  exact IsPerfectArtinStack.of_isEquivalence hq (fun R => isSymmetricMonoidal_modProj R)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange g'
    (hX.1.map_of_isEquivalence e he) hX.2
    (isEquivalence_underlyingPullback_of_isEquivalence g'
      ⟨inferInstance, inferInstance, Hom.points e,
        (AreNaturallyEquivalentOver.areNaturallyEquivalent h₂).symm,
        (AreNaturallyEquivalentOver.areNaturallyEquivalent h₁).symm⟩)

/-- **The product of perfect Artin stacks is a perfect Artin stack.** -/
theorem isPerfectArtinStack_prod (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y) :
    IsPerfectArtinStack (prod X Y) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hpt := isPerfectArtinStack_pointPrestack k
  obtain ⟨c, hc, -⟩ := exists_iso_prod_fibreProduct X Y
  have h := fibreProduct.isPerfectArtinStack (isCoCartesianFamily_moduleFamilyProj k) (toPoint Y)
    (toPoint X) hY hX hpt
  refine h.map_of_isEquivalence (inv c) ?_
  have : Quasicategory (prod X Y).obj.left := quasicategory_of_leftFibrations (prod X Y).property
  have : IsIso (Hom.points (inv c)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (inv c)))
  have : Quasicategory (fibreProduct (toPoint Y) (toPoint X)).obj.left :=
    quasicategory_of_leftFibrations (fibreProduct (toPoint Y) (toPoint X)).property
  exact isEquivalence_of_isIso_map (Hom.points (inv c))

end Prestack

end DerivedGeometry

end
