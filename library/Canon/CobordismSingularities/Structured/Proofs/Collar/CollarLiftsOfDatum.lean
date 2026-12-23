import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismSingularities.Proofs.Structured.Assembly.ForgetInstances
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassLocality
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassOrbitsLocal
import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarLifts
import Canon.CobordismSingularities.Structured.Proofs.Collar.ExtendedIdentifications
import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameSmoothing
import Canon.CobordismSingularities.Structured.Proofs.Collar.GluedMembers
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedConfig
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedBase
import Canon.CobordismSingularities.Structured.Proofs.Collar.UnlinkedSquare
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkDataOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkProjectionsOfDatum
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlueCollar
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlueKan
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.ForgetSmoothing

/-!
# The collar lifts of a datum

The frames of the deepest bundle of a datum over a Hausdorff CW complex form a principal bundle,
the linked ones those over a clopen part of the base, and forgetting their smoothings is a weak
equivalence.  So configurations of the point and smoothed frames lift to collar families, those
without wall to those without deepest stratum, and for targets with duals the square of the lifts
is cocartesian.

## Main definitions

* `CobordismSingularities.Collar.topProj X`: the projection of the frames.
* `CobordismSingularities.Collar.topForget X`: forgetting the smoothings.
* `CobordismSingularities.Collar.topCollarLift X`, `topCollarLowerLift X`: the lifts of a datum.

## Main results

* `CobordismSingularities.Collar.topCollarLowerLift_homOfLE`: the lifts commute.
* `CobordismSingularities.Collar.isCocartesianFor_topCollarLifts`: the square of the lifts.
-/

open CategoryTheory Simplicial Opposite Bundle Set Topology Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismSingularities.Structured.Excision (ofShape isLinkData_ofShape
  hasLinkProjections_ofShape hasGluedSmoothWalls hasGluedCollarWalls collarSub collarLowerSub
  collarLowerSub_le_collarSub)
open HigherBord CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Collar

open StructuredSingularityDatum

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The projection of the frames of the deepest bundle of a datum. -/
def topProj : C((ofShape X.toStructuredShape).Frame (Fin.last k).succ,
    (X.bundle (Fin.last k).succ).Base) :=
  ⟨fun f ↦ f.proj, OrthonormalFrameB.continuous_proj⟩

/-- The frames form a principal bundle. -/
theorem isPrincipalBundle_topProj :
    IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (topProj X) :=
  OrthonormalFrameB.isPrincipalBundle_proj

/-- The matrices act continuously on them. -/
instance continuousSMul_topFrame' :
    ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)
      ((ofShape X.toStructuredShape).Frame (Fin.last k).succ) :=
  continuousSMul_topFrame X

/-- The linked frames are those over the points with a link. -/
theorem isLinked_iff_topProj (f : (ofShape X.toStructuredShape).Frame (Fin.last k).succ) :
    IsLinked (ofShape X.toStructuredShape) f ↔ topProj X f ∈ linkedBase X :=
  isLinked_ofShape_iff X f

/-- Forgetting the smoothings, into the simplices of the frames. -/
def topForget : X.smoothFrames ⟶
    extComplex ((ofShape X.toStructuredShape).Frame (Fin.last k).succ) :=
  X.forgetSmoothing

/-- Forgetting the smoothings is equivariant. -/
instance isModHom_topForget :
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) (topForget X) :=
  X.isModHom_forgetSmoothing

/-- The smoothed frames have walls along their frames. -/
theorem isSimplexWalls_topForget :
    IsSimplexWalls (X := ofShape X.toStructuredShape) (topForget X)
      fun _ s t ↦ smoothWalls s.1.2 (HigherBord.stdToExt t) :=
  isSimplexWalls_smoothFrames X

section Models

variable [T2Space (X.bundle (Fin.last k).succ).Base]
  [CWComplex (univ : Set (X.bundle (Fin.last k).succ).Base)]

/-- **Configurations and frames model the class configurations.** -/
theorem isLocal_topOrbitMap : Local.IsLocal (classOrbitMap
    (isRotationStable_pointShape (X.length_le : k + 1 ≤ n))
    ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) :=
  isLocal_classOrbitMap _ (isPrincipalBundle_topProj X) fun _ _ _ hU hV hT ↦
    isLocal_classConfigSub_union _ _ X.length_le hU hV hT

/-- **So do those without wall.** -/
theorem isLocal_topLowerOrbitMap : Local.IsLocal (classLowerOrbitMap
    (isRotationStable_pointShape (X.length_le : k + 1 ≤ n))
    ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) :=
  isLocal_classLowerOrbitMap _ (isPrincipalBundle_topProj X) fun _ _ _ hU hV hT ↦
    isLocal_classLowerSub_union _ _ X.length_le hU hV hT

/-- **Configurations for empty links and frames model their class configurations.** -/
theorem isLocal_topUnlinkedOrbitMap : Local.IsLocal (classOrbitMap
    (isRotationStable_unlinkedShape (pointShape n k))
    ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) :=
  isLocal_classOrbitMap _ (isPrincipalBundle_topProj X) fun _ _ _ hU hV hT ↦
    isLocal_classConfigSub_union _ _ X.length_le hU hV hT

/-- **So do those for empty links without wall.** -/
theorem isLocal_topUnlinkedLowerOrbitMap : Local.IsLocal (classLowerOrbitMap
    (isRotationStable_unlinkedShape (pointShape n k))
    ((ofShape X.toStructuredShape).Frame (Fin.last k).succ)) :=
  isLocal_classLowerOrbitMap _ (isPrincipalBundle_topProj X) fun _ _ _ hU hV hT ↦
    isLocal_classLowerSub_union _ _ X.length_le hU hV hT

end Models

/-- Identifications over the frames of a datum give collar families. -/
theorem hasRecordedFamilies_ofShape :
    HasRecordedFamilies (ofShape X.toStructuredShape) :=
  hasRecordedFamilies (X.length_le : k + 1 ≤ n) (isLinkData_ofShape X) (isLinkFamily_ofShape X)

variable [T2Space (X.bundle (Fin.last k).succ).Base]

/-- **The lift of the configurations and smoothed frames of a datum** to collar families. -/
def topCollarLift :
    configOrbitsWith (isRotationStable_pointShape (X.length_le : k + 1 ≤ n)) X.smoothFrames ⟶
      (collarSub (ofShape X.toStructuredShape)).toDiagram :=
  haveI := t2Space_topFrame X
  collarLift (topProj X) (isPrincipalBundle_topProj X).map_smul (topForget X)
    (isClopen_linkedBase X) eq_one_of_smul_frame_eq (X.length_le : k + 1 ≤ n)
    (hasRecordedFamilies_ofShape X) (isSimplexWalls_topForget X) (isLinked_iff_topProj X)
    (unlinkedLift (X.length_le : k + 1 ≤ n) (topProj X) (topForget X) (isClopen_linkedBase X)
      (isPrincipalBundle_topProj X).map_smul fun f ↦ (isLinked_iff_topProj X f).1)

/-- **The lift without wall**, to those without deepest stratum. -/
def topCollarLowerLift :
    lowerOrbitsWith (isRotationStable_pointShape (X.length_le : k + 1 ≤ n)) X.smoothFrames ⟶
      (collarLowerSub (ofShape X.toStructuredShape)).toDiagram :=
  haveI := t2Space_topFrame X
  collarLowerLift (topProj X) (isPrincipalBundle_topProj X).map_smul (topForget X)
    (isClopen_linkedBase X) eq_one_of_smul_frame_eq (X.length_le : k + 1 ≤ n)
    (hasRecordedFamilies_ofShape X) (isSimplexWalls_topForget X) (isLinked_iff_topProj X)
    (unlinkedLowerLift (X.length_le : k + 1 ≤ n) (topProj X) (topForget X) (isClopen_linkedBase X)
      (isPrincipalBundle_topProj X).map_smul fun f ↦ (isLinked_iff_topProj X f).1)

/-- **The two lifts commute.** -/
theorem topCollarLowerLift_homOfLE :
    topCollarLowerLift X ≫
        Local.Sub.homOfLE (collarLowerSub_le_collarSub (ofShape X.toStructuredShape)) =
      lowerOrbitsIncl (isRotationStable_pointShape (X.length_le : k + 1 ≤ n)) X.smoothFrames ≫
        topCollarLift X :=
  haveI := t2Space_topFrame X
  collarLowerLift_homOfLE (topProj X) _ (topForget X) (isClopen_linkedBase X) _ _
    (hasRecordedFamilies_ofShape X) _ _ _ _
    (unlinkedLowerLift_homOfLE (topProj X) _ (topForget X) (isClopen_linkedBase X) _
      fun f ↦ (isLinked_iff_topProj X f).1)

variable [CWComplex (univ : Set (X.bundle (Fin.last k).succ).Base)]
  {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)

include hC hD

/-- **The square of the lifts of a datum is cocartesian** for targets with duals. -/
theorem isCocartesianFor_topCollarLifts :
    IsCocartesianFor C (topCollarLowerLift X)
      (lowerOrbitsIncl (isRotationStable_pointShape (X.length_le : k + 1 ≤ n)) X.smoothFrames)
      (Local.Sub.homOfLE (collarLowerSub_le_collarSub (ofShape X.toStructuredShape)))
      (topCollarLift X) :=
  haveI := t2Space_topFrame X
  have hv : HigherCat.IsWeakEquivalence (topForget X) :=
    (Bridge.isWeakEquivalence_iff _).1 (StrataSmoothing.isWeakEquivalence_forgetSmoothing X)
  isCocartesianFor_pointLifts (topProj X) (topForget X) (isClopen_linkedBase X) _ _
    (hasRecordedFamilies_ofShape X) _ _ (isPrincipalBundle_topProj X) hC hD hv
    (isLinkData_ofShape X) (hasGluedSmoothWalls _ (hasLinkProjections_ofShape X))
    (hasGluedCollarWalls _ (hasLinkProjections_ofShape X))
    (hasGluedIdentifications _ (X.length_le : k + 1 ≤ n) (isLinkData_ofShape X)
      (isLinkFamily_ofShape X) (hasLinkProjections_ofShape X))
    (hasExtendedIdentifications_ofShape X) (isLocal_topOrbitMap X) (isLocal_topLowerOrbitMap X)
    (Structured.smulApp_smoothFrames_injective X) (isLocal_topUnlinkedOrbitMap X)
    (isLocal_topUnlinkedLowerOrbitMap X)

end CobordismSingularities.Collar
