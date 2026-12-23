/-
The value of a punctured surface as a factorization homology of a small copy.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.LiftedJoining
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureLift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ValueReadings
import Canon.Lemmas.FactorizationHomology.PuncturedConnected

/-!
# The value of a punctured surface on a small copy

The value of a map on surfaces at a punctured surface is a disc cocone on the small copy without
the centre, a factorization homology when the map is a left Kan extension from the disks, and an
action compared with attaching along the collar on tame planes is compared with joining at the
joint of the collar.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.valueCocone`: the disc cocone on the copy.

## Main results

* `FactorizationHomology.Bridge.Puncture.connectedSpace_of_isPlaneBesidePuncture`.
* `FactorizationHomology.Bridge.Puncture.isFactorizationHomology_valueCocone`.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve Topology

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

open PrTensor PrTensor.PrOp.Fam DiskFunctor

section Space

variable {S S' : Surface.{w} false} [BoundarylessManifold S.corners S]
  {e : Surface.plane.{w} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{w} false ⟶ S'}
  (hc : Surface.IsPlaneBesidePuncture e j c)

include hc in
/-- A connected surface without the centre of a plane is connected. -/
theorem connectedSpace_of_isPlaneBesidePuncture [ConnectedSpace S] : ConnectedSpace S' := by
  have hj := Surface.Hom.isOpenEmbedding j
  have : PreconnectedSpace S' := by
    refine ⟨hj.isInducing.isPreconnected_image.1 ?_⟩
    rw [Set.image_univ, range_eq_of_isPlaneBesidePuncture hc]
    have hp := Surface.isPreconnected_compl_finset S
      {Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0)}
    rwa [Finset.coe_singleton] at hp
  exact ⟨⟨Surface.Hom.toContinuousMap c (ModelDisk.ofPlane 0)⟩⟩

end Space

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  (hA : IsDiskAlgebra false false (PrOp.proj k) ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
  {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [Canon.BalancedBraided A.carrier]
  {K : PlaneCoordinates (disksReading 𝔽) A.carrier} (O : PlaneMultiplication K)
  (hO : O.IsBalanced) {B : Pr.{w, w, w + 1} k}
  (eB : readObj (diskData ((Disk2Op.{w + 1} false false).ι ≫ 𝔽)) ⟨Disk2Op.planes 1, K.mem 1⟩ =
    PrOp.Fam.single B)
  (hone' : (K.one ⋙ oneEval eB).IsEquivalence)
  (hone : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB))
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
  [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : S ≃ₜ M₀)
  {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{w + 1} false ⟶ S'}
  (hc : Surface.IsPlaneBesidePuncture e j c)
  {D : Pr.{w, w, w + 1} k}
  (eS : readObj (familiesData 𝔽) ⟨Mfld2Op.single S', trivial⟩ = PrOp.Fam.single D)

include h in
omit [BoundarylessManifold S.corners S] [BoundarylessManifold S'.corners S'] [T2Space M₀] in
/-- A surface inside one with a small copy is small. -/
theorem small_of_hom (j : S' ⟶ S) : Small.{w} S' :=
  small_of_injective (f := fun x => h (Surface.Hom.toContinuousMap j x))
    (h.injective.comp (Surface.Hom.isOpenEmbedding j).injective)

include h in
omit [BoundarylessManifold S'.corners S'] [T2Space M₀] in
/-- The values at the punctured surface are universal on unions of disks. -/
theorem isUniversal_valueRestricted (j : S' ⟶ S)
    (hK : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽) :
    (diskReadingLinear hA).IsUniversal (D := asPresentable D) (readingRestricted hA eS) :=
  isUniversal_readingRestricted hA eS (small_of_hom h j) hK

variable (hK : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽)

/-- The value of the punctured surface, as a disc cocone on the copy. -/
abbrev valueCocone : Canon.DiscCocone k A.carrier (asPresentable D).carrier
    (punctured (chartDisc h e)) :=
  readingDiscCocone hA O hO eB hone' hone (copyMap h hc) eS
    (isUniversal_valueRestricted hA h eS j hK).isLinearLeg

include hA in
/-- It is a factorization homology. -/
theorem isFactorizationHomology_valueCocone [ConnectedSpace S] :
    (valueCocone hA O hO eB hone' hone h hc eS hK).IsFactorizationHomology :=
  have := connectedSpace_of_isPlaneBesidePuncture hc
  isFactorizationHomology_readingDiscCocone hA O hO eB hone' hone (copyMap h hc) eS
    (small_of_hom h j) hK

variable (hp : Surface.IsProperAtEnd c)
  [LocallyCompactSpace ({(chartDisc h e).centrePoint}ᶜ : Set M₀)]
  {Φ : A.carrier ⥤ D.carrier ⥤ D.carrier}
  (T : (copyCollarLift h hc hp).LiftedIso
    (O.ofDisk.surfaceOps (singleEquiv eS) (smoothModel S' (K.ofDisk 𝔽).mem)) Φ)

end FactorizationHomology.Bridge.Puncture

end
