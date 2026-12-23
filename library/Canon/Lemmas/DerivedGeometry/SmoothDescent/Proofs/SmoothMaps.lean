import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechClause
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.SmoothCones
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothMapsBridge
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsRestriction
import Canon.Lemmas.InfinityCat.MarkedDescent.Proofs.DescendsOfPairing

/-!
# Restriction to the smooth maps between smooth affines

The initial tuples of a smooth atlas form, over the semisimplex category, a diagram of smooth dg
points with smooth maps along which sections descend.  The smooth dg points have a pairing when
the prestack has affine diagonal, and sections descend along its cones on this diagram.  So
sections descend to the smooth dg points, and restriction of sheaves to the affines smooth over
the prestack with the smooth maps between them is an equivalence.

## Main results

* `DerivedGeometry.Prestack.descends_smoothPoints_ι`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffinesSmoothMaps`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_flatDescent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (family toBase)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  {Y : Prestack k} (hdiag : HasAffineDiagonal Y.proj)
  {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌} (hv : ∀ i, IsSmoothPoint Y (v i))
  (hW : Descends (moduleFamilyProj k)
    (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
    (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      (imageVertices (toBase (sliceUnion.proj v) (dgPoints.point Y)))).ι)
  (hlocal : ∀ z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
    IsSmoothPoint Y ((dgPoints.point Y).app _ z) →
    Descends (moduleFamilyProj k)
      (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})) ≫
        baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex _ (imageVertices
        (toBase (toBase (sliceUnion.proj v) (dgPoints.point Y))
          (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})))))).ι)

include hT hdiag hv hW hlocal

/-- **Sections descend to the smooth dg points with the smooth maps between them.** -/
theorem descends_smoothPoints_ι :
    Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_dgPoints Y
  have := quasicategory_smoothPoints Y
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  choose x hx hxs using fun i => (exists_atlasTuple_dgPoints hT hv semiSimplices.{u + 1} i).2
  let v₀ := baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
  obtain ⟨φ, hφ, hφv, -, -⟩ := relativeContravariantNerve.exists_section_descends hq
    (relativeContravariantNerve.desc (semiAtlasImage v) ≫ v₀) x hx
  have hφx : ∀ i, ∃ x, IsStronglyInitial x ∧ φ.app (op ⦋0⦌) (nerveEquiv.symm i) =
      (relativeContravariantNerve.inclusion (semiAtlasTuples v) i).app _ x :=
    fun i => ⟨x i, hx i, hφv i⟩
  let j : nerve (LabelledIndex semiSimplices.{u + 1} ι) ⟶ (smoothPoints Y : SSet.{u + 1}) :=
    Subcomplex.lift (φ ≫ relativeContravariantNerve.desc (semiAtlasImage v))
      (range_tupleDiagram_le hT hv hφx)
  obtain ⟨μ, α, β, α₀, α₁, β₀, β₁, hright, hleft⟩ := exists_pairing_cones_smoothPoints hT hdiag j
    (fun c => Descends (moduleFamilyProj k) (c ≫ (smoothPoints Y).ι ≫ v₀) (cylinderCone.base _))
    fun l c γ₀ γ₁ δ δ₀ δ₁ h =>
      descends_base_of_smoothCone hT hv hlocal hφ hφx j rfl l c γ₀ γ₁ δ δ₀ δ₁ h
  refine MarkedPair.Descends.of_pairing hq μ α β α₀ α₁ β₀ β₁ _ j hright hleft ?_
  refine (descends_image_iff_of_section (D := semiShift) (η := semiShiftSucc) (η₀ := semiShiftZero)
    (τ := semiShiftComparison) semiSimplices.{u + 1} _ _ (fun _ _ => rfl) hq v₀
    (leftFibrations_toBase (leftFibrations_atlasPoints v) _) rfl
    semiShiftSucc_comparison semiShiftZero_comparison hφ fun a => ?_).1 hW
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective a
  rw [hφv i]
  refine relativeContravariantNerve.isInitialOver_proj _ fun {i'} h => ?_
  obtain rfl : i = i' := h
  exact relativeContravariantNerve.isStronglyInitial_firstValue_inclusion i (hx i) _ rfl rfl

/-- **Restriction to the smooth maps between the affines smooth over a prestack with affine
diagonal and a smooth atlas is an equivalence**, given descent to the points of the atlas. -/
theorem isEquivalence_diagramRestriction_smoothAffinesSmoothMaps :
    InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι) :=
  isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_descends Y
    (descends_smoothPoints_ι hT hdiag hv hW hlocal)

end

/-- **Descent to the smooth maps between smooth affines**, given flat descent over semifree
algebras. -/
theorem isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_flatDescent
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    (Y : Prestack k) (hdiag : HasAffineDiagonal Y.proj) {ι : Type (u + 1)} [Small.{u} ι]
    (v : ι → Y.points _⦋0⦌) (hv : IsSmoothAtlas Y v) :
    InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι) :=
  isEquivalence_diagramRestriction_smoothAffinesSmoothMaps hT hdiag hv.1
    (descends_coveredPoints hflat Y _ fun x _ hR =>
      ⟨ι, exists_smooth_cover hT Y v hv x hR⟩)
    fun z _ => descends_atlas_slice hT hflat Y v hv z

end DerivedGeometry.Prestack

end
