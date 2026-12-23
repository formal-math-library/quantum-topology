import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.IndProper.SubprestackAdjointable
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# The de Rham prestack of a closed subscheme as a locus

The points of `X_dR` whose image in the underlying scheme lies in a subset form a prestack, with a
left fibration on points to `X_dR`.  For a closed immersion `i : Z ⟶ X` the map from `Z_dR` to
the locus of its image is a pointwise equivalence.

## Main definitions and results

* `DerivedGeometry.ClosedSupport.deRhamLocus`: the locus.
* `DerivedGeometry.ClosedSupport.isPointwiseEquivalence_toDeRhamLocus`: the equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits SSet
  AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry.ClosedSupport

open Prestack

variable {k : Type u} [CommRing k] {X₀ Z₀ : Over (Spec (CommRingCat.of k))} {X Z : Prestack k}
  (eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀)
  {eZ : (classicalPoints Z.obj).left ⟶ schemePointsNerve Z₀} {i : Z ⟶ X} {i₀ : Z₀ ⟶ X₀}
  (hi : IsUnderlyingMap i.hom eZ eX i₀)

/-- The points of `X_dR` with image in a subset. -/
def deRhamLocusSet (T : Set X₀.left) : Set ((deRham X).points _⦋0⦌) :=
  (deRhamClassicalPoint X).app _ ⁻¹' classicalLocus eX T

/-- The points with image in a subset are closed under targets of edges. -/
theorem deRhamLocusSet_closed (T : Set X₀.left) (a b : (deRham X).points _⦋0⦌) (g : Edge a b)
    (ha : a ∈ deRhamLocusSet eX T) : b ∈ deRhamLocusSet eX T :=
  classicalLocus_closed eX T _ _ (g.map (deRhamClassicalPoint X)) ha

/-- The points of `X_dR` with image in a subset, as a prestack. -/
abbrev deRhamLocus (T : Set X₀.left) : Prestack k :=
  subprestack _ (deRhamLocusSet_closed eX T)

/-- Maps of prestacks act on classical points of points of de Rham prestacks. -/
theorem deRhamMap_deRhamClassicalPoint {Y Y' : Prestack k} (f : Y ⟶ Y') :
    Hom.points (deRhamMap f) ≫ deRhamClassicalPoint Y' =
      deRhamClassicalPoint Y ≫ classicalPointsMap f.hom := by
  ext d x
  rfl

/-- The map of `Z_dR` to the locus of the image of `Z`. -/
def toDeRhamLocus : deRham Z ⟶ deRhamLocus eX (Set.range i₀.left) :=
  ObjectProperty.homMk (Over.homMk
    (Subcomplex.lift (Hom.points (deRhamMap i)) (range_le_fullSubcomplex _ fun z => by
      exact classicalPointsMap_mem_classicalLocus eX hi ((deRhamClassicalPoint Z).app _ z)))
    (Hom.points_proj (deRhamMap i)))

/-- The map to the locus factors the map of de Rham prestacks. -/
theorem toDeRhamLocus_ι :
    toDeRhamLocus eX hi ≫ subprestackMap _ (deRhamLocusSet_closed eX (Set.range i₀.left)) =
      deRhamMap i :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

/-- The reduced quotient of the components, as a reduced algebra. -/
def toReduced (k : Type u) [CommRing k] :
    animatedAlgebras k ⟶ (InfinityCat.fullSubcomplex _ (reducedVertices k) : SSet.{u + 1}) :=
  Subcomplex.lift (animatedAlgebras.reducedPiZero k)
    (range_le_fullSubcomplex _ fun _ => ReducedPoints.isReduced_quotient_nilradical)

/-- A point of a de Rham prestack lies over a reduced algebra. -/
theorem deRhamClassicalPoint_mem_reduced (Y : Prestack k) (z : (deRham Y).points _⦋0⦌) :
    (deRhamClassicalPoint Y).app _ z ∈ reducedPointsSet Y := by
  show (classicalPointsAlgebra Y.obj).app _ ((deRhamClassicalPoint Y).app _ z) ∈ reducedVertices k
  rw [show (classicalPointsAlgebra Y.obj).app _ ((deRhamClassicalPoint Y).app _ z) = _ from
    congrArg (fun m : (deRham Y).points ⟶ _ => m.app _ z) (isPullback_deRhamClassicalPoint Y).w]
  exact ReducedPoints.isReduced_quotient_nilradical

/-- The points of a de Rham prestack, as classical points over reduced algebras. -/
def reducedDeRhamPoint (Y : Prestack k) :
    (deRham Y).points ⟶
      (InfinityCat.fullSubcomplex _ (reducedPointsSet Y) : SSet.{u + 1}) :=
  Subcomplex.lift (deRhamClassicalPoint Y)
    (range_le_fullSubcomplex _ (deRhamClassicalPoint_mem_reduced Y))

/-- The points of a de Rham prestack are the classical points over the reduced quotients. -/
theorem isPullback_reducedDeRhamPoint (Y : Prestack k) :
    IsPullback (reducedDeRhamPoint Y) (deRham Y).proj
      (reducedProj Y (subset_refl (reducedPointsSet Y))) (toReduced k) := by
  have h := InfinityCat.isPullback_fullMap (Q := reducedVertices k)
    (classicalPointsAlgebra Y.obj) (P := reducedPointsSet Y) rfl
  refine IsPullback.of_right (h₁₂ := (InfinityCat.fullSubcomplex _ _).ι)
    (h₂₂ := (InfinityCat.fullSubcomplex _ _).ι) ?_ ?_ h.flip
  · exact isPullback_deRhamClassicalPoint Y
  · exact (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 (isPullback_deRhamClassicalPoint Y).w

/-- The points of a locus, as classical points over reduced algebras in it. -/
def locusDeRhamPoint (T : Set X₀.left) :
    (deRhamLocus eX T).points ⟶
      (InfinityCat.fullSubcomplex _ (classicalLocus eX T ∩ reducedPointsSet X) :
        SSet.{u + 1}) :=
  InfinityCat.fullMap (deRhamClassicalPoint X) fun z hz =>
    ⟨hz, deRhamClassicalPoint_mem_reduced X z⟩

/-- The points of a locus are the classical points in it over the reduced quotients. -/
theorem isPullback_locusDeRhamPoint (T : Set X₀.left) :
    IsPullback (locusDeRhamPoint eX T) (deRhamLocus eX T).proj
      (reducedProj X (C := classicalLocus eX T ∩ reducedPointsSet X) Set.inter_subset_right)
      (toReduced k) := by
  have hP : deRhamLocusSet eX T =
      (deRhamClassicalPoint X).app _ ⁻¹' (classicalLocus eX T ∩ reducedPointsSet X) := by
    ext z
    exact ⟨fun hz => ⟨hz, deRhamClassicalPoint_mem_reduced X z⟩, fun hz => hz.1⟩
  exact isPullback_of_comp_mono (m := (InfinityCat.fullSubcomplex _ (reducedVertices k)).ι)
    ((InfinityCat.isPullback_fullMap (deRhamClassicalPoint X) hP).paste_vert
      (isPullback_deRhamClassicalPoint X))

variable (hX : IsUnderlyingScheme X.obj X₀ eX) (hZ : IsUnderlyingScheme Z.obj Z₀ eZ)

include hX hZ in
/-- **For a closed immersion `Z_dR` is the locus of `Z` in `X_dR`.** -/
theorem isPointwiseEquivalence_toDeRhamLocus [IsClosedImmersion i₀.left] :
    IsPointwiseEquivalence (toDeRhamLocus eX hi) := fun A => by
  refine InfinityCat.IsEquivalence.isWeakEquivalence ?_
  have := (leftFibrations_reducedProj Z).innerFibration
  have := (leftFibrations_reducedProj_inter eX (Set.range i₀.left)).innerFibration
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  refine (isEquivalenceOver_reducedPointsMap eX hi hX hZ
    (liftsReducedPoints_of_isClosedImmersion i₀)).isEquivalence_baseChange
    ((IsPullback.of_hasPullback _ (SSet.const (X := Δ[0]) A)).paste_horiz
      (isPullback_reducedDeRhamPoint Z))
    ((IsPullback.of_hasPullback _ (SSet.const (X := Δ[0]) A)).paste_horiz
      (isPullback_locusDeRhamPoint eX _)) ?_ ?_
  · rw [← Category.assoc, SSet.pullbackFibreMap_fst, Category.assoc, Category.assoc]
    refine congrArg (pullback.fst _ _ ≫ ·) ?_
    exact (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 (deRhamMap_deRhamClassicalPoint i)
  · exact SSet.pullbackFibreMap_snd _ _ _

end DerivedGeometry.ClosedSupport

end
