import Canon.CobordismSingularities.Structured.Proofs.Collar.LiftSquare
import Canon.CobordismSingularities.Structured.Proofs.Collar.RotationStable
import Canon.CobordismSingularities.Structured.Proofs.Collar.SideOrbits
import Canon.CobordismSingularities.Structured.Proofs.Collar.UnlinkedSides
import Canon.CobordismSingularities.Structured.Proofs.Collar.WallConfigSquare

/-!
# The lifts over the side of the empty links

Over the side of the empty links the lift of a configuration of the point and a simplex of frames
keeps the top stratum, pairs it with the frames and moves it by the compression.  So the two lifts
factor through the orbits of the collapsed square and form a cocartesian square for every target
with duals.

## Main definitions

* `CobordismSingularities.Collar.unlinkedLift`, `unlinkedLowerLift`: the two lifts.

## Main results

* `CobordismSingularities.Collar.isCocartesianFor_unlinkedLifts`: the square.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.Local (IsTarget)
open CobordismLow.Opens (fieldBord valueSub)
open CobordismSingularities.Excision
open CobordismSingularities.Structured.Excision (ConfigShape)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

/-- Compressions of two classes commute with their inclusion. -/
theorem compressPart_homOfLE {n k : ℕ} {X : ConfigShape n (k + 1)}
    {T T' : Local.Sub (fieldBord (Structured.Excision.collarType X))}
    (hT : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (τ₀ : ((fieldBord (Structured.Excision.collarType X)).obj d).obj L)
      (u : C(Canon.TopologicalSimplex L.unop.len, unitInterval)), T.Mem τ₀ →
        T.Mem (d := d) (l := L) (compressCollar u
          (τ₀ : StructuredFamily (fieldStructure (Structured.Excision.collarType X)) _ _ _)))
    (hT' : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (τ₀ : ((fieldBord (Structured.Excision.collarType X)).obj d).obj L)
      (u : C(Canon.TopologicalSimplex L.unop.len, unitInterval)), T'.Mem τ₀ →
        T'.Mem (d := d) (l := L) (compressCollar u
          (τ₀ : StructuredFamily (fieldStructure (Structured.Excision.collarType X)) _ _ _)))
    {h : T ≤ T'} :
    compressPart hT ≫ Local.Sub.homOfLE h = Local.Sub.homOfLE h ≫ compressPart hT' :=
  (cancel_mono T'.ι).1 rfl

variable {n k : ℕ} {X : ConfigShape n (k + 1)} (hk : k < n) {B : Type} [TopologicalSpace B]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)]
  (π : C(X.Frame (Fin.last k).succ, B)) {S : SSet.{0}}
  [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S]
  (v : S ⟶ extComplex (X.Frame (Fin.last k).succ))
  [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v]
  {B₁ : Set B} (hB : IsClopen B₁)
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)
  (hne : ∀ f, IsLinked X f → π f ∈ B₁)

/-- The pairing of walls over the side. -/
def unlinkedWallMap :
    letI := wallModObj (pointShape n k)
    haveI := wallIsModHom (pointShape n k)
    sideOrbits π v hB hπ (configWallSub (pointShape n k)).toDiagram false ⟶
      (sideWallSub π hπ B₁).toDiagram :=
  letI := wallModObj (pointShape n k)
  haveI := wallIsModHom (pointShape n k)
  sideMap π v hB hπ (mapsInto_classWallOrbitMap (pointShape n k) π hπ) false

/-- The pairing of families without points over the side. -/
def unlinkedEmptyMap :
    letI := wallEmptyModObj (pointShape n k)
    haveI := wallEmptyIsModHom (pointShape n k)
    sideOrbits π v hB hπ (configEmptySub (pointShape n k)).toDiagram false ⟶
      (sideEmptySub π hπ B₁).toDiagram :=
  letI := wallEmptyModObj (pointShape n k)
  haveI := wallEmptyIsModHom (pointShape n k)
  sideMap π v hB hπ (mapsInto_classEmptyOrbitMap (pointShape n k) π hπ) false

/-- Pairs of walls over the side as collar families, moved by the compression. -/
def unlinkedWallLift :
    letI := wallModObj (pointShape n k)
    haveI := wallIsModHom (pointShape n k)
    sideOrbits π v hB hπ (configWallSub (pointShape n k)).toDiagram false ⟶
      (sideCollarSub π B₁).toDiagram :=
  unlinkedWallMap π v hB hπ ≫ sideToCollar hπ hne ≫
    compressPart (fun τ₀ u h ↦ sideCollarSub_mem_compress τ₀ u h)

/-- Pairs of families without points over the side as collar families without deepest stratum. -/
def unlinkedEmptyLift :
    letI := wallEmptyModObj (pointShape n k)
    haveI := wallEmptyIsModHom (pointShape n k)
    sideOrbits π v hB hπ (configEmptySub (pointShape n k)).toDiagram false ⟶
      (sideLowerSub π B₁).toDiagram :=
  unlinkedEmptyMap π v hB hπ ≫ sideToCollarLower hπ hne ≫
    compressPart (fun τ₀ u h ↦ sideLowerSub_mem_compress τ₀ u h)

/-- **The lift over the side of the empty links**: keep the top stratum, pair and move. -/
def unlinkedLift : configSideOrbits (isRotationStable_pointShape hk) π v hB hπ false ⟶
    (sideCollarSub π B₁).toDiagram :=
  letI := configModObj (isRotationStable_pointShape hk)
  letI := wallModObj (pointShape n k)
  letI := sideModObj π v hB hπ false
  haveI := configIsModHom (isRotationStable_pointShape hk)
  haveI := wallIsModHom (pointShape n k)
  haveI := collapseIsModHom (isRotationStable_pointShape hk)
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (𝟙 (sideSimplices π v hB false : SSet.{0})) := isModHom_id
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (configCollapse (pointShape n k)) (𝟙 _) ≫ unlinkedWallLift π v hB hπ hne

/-- **The lift over that side without wall.** -/
def unlinkedLowerLift : lowerSideOrbits (isRotationStable_pointShape hk) π v hB hπ false ⟶
    (sideLowerSub π B₁).toDiagram :=
  letI := lowerModObj (isRotationStable_pointShape hk)
  letI := wallEmptyModObj (pointShape n k)
  letI := sideModObj π v hB hπ false
  haveI := lowerIsModHom (isRotationStable_pointShape hk)
  haveI := wallEmptyIsModHom (pointShape n k)
  haveI := collapseLowerIsModHom (isRotationStable_pointShape hk)
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (𝟙 (sideSimplices π v hB false : SSet.{0})) := isModHom_id
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (configCollapseLower (pointShape n k)) (𝟙 _) ≫ unlinkedEmptyLift π v hB hπ hne

/-- **The two lifts out of pairs of walls commute** with the inclusions. -/
theorem unlinkedEmptyLift_homOfLE :
    letI := wallModObj (pointShape n k)
    letI := wallEmptyModObj (pointShape n k)
    letI := sideModObj π v hB hπ false
    haveI := wallIsModHom (pointShape n k)
    haveI := wallEmptyIsModHom (pointShape n k)
    haveI := wallEmptyInclusionIsModHom (pointShape n k)
    haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
      (𝟙 (sideSimplices π v hB false : SSet.{0})) := isModHom_id
    PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
        (Local.Sub.homOfLE (configEmptySub_le (pointShape n k))) (𝟙 _) ≫
          unlinkedWallLift π v hB hπ hne =
      unlinkedEmptyLift π v hB hπ hne ≫
        Local.Sub.homOfLE (sideLowerSub_le_sideCollarSub B₁) := by
  let _ := wallModObj (pointShape n k)
  let _ := wallEmptyModObj (pointShape n k)
  let _ := sideModObj π v hB hπ false
  have := wallIsModHom (pointShape n k)
  have := wallEmptyIsModHom (pointShape n k)
  have := wallEmptyInclusionIsModHom (pointShape n k)
  have : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (𝟙 (sideSimplices π v hB false : SSet.{0})) := isModHom_id
  have hmap : PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
        (Local.Sub.homOfLE (configEmptySub_le (pointShape n k))) (𝟙 _) ≫
          unlinkedWallMap π v hB hπ =
      unlinkedEmptyMap π v hB hπ ≫
        Local.Sub.homOfLE (sideEmptySub_le_sideWallSub π hπ B₁) := by
    refine (cancel_mono (sideWallSub π hπ B₁).ι).1 ?_
    refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind with
    | _ z => rfl
  rw [unlinkedWallLift, reassoc_of% hmap, unlinkedEmptyLift, Category.assoc, Category.assoc,
    compressPart_homOfLE (fun τ₀ u h ↦ sideLowerSub_mem_compress τ₀ u h)
      (fun τ₀ u h ↦ sideCollarSub_mem_compress τ₀ u h),
    ← reassoc_of% sideToCollarLower_homOfLE hπ hne]

/-- **The two lifts commute** with the inclusions. -/
theorem sideLowerIncl_unlinkedLift :
    sideLowerIncl (isRotationStable_pointShape hk) π v hB hπ false ≫
        unlinkedLift hk π v hB hπ hne =
      unlinkedLowerLift hk π v hB hπ hne ≫
        Local.Sub.homOfLE (sideLowerSub_le_sideCollarSub B₁) := by
  rw [unlinkedLowerLift, Category.assoc, ← unlinkedEmptyLift_homOfLE, unlinkedLift,
    ← Category.assoc, ← Category.assoc]
  congr 1
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
  ext z
  induction z using Quot.ind with
  | _ z => rfl

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The pairs of walls over the side model the collar families there. -/
theorem isEquivFor_unlinkedWallLift (hC : IsTarget C)
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) π)
    (hv : HigherCat.IsWeakEquivalence v) (hk : k + 1 ≤ n)
    (hwall : Local.IsLocal (classOrbitMap (isRotationStable_unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) :
    IsEquivFor C (unlinkedWallLift π v hB h.map_smul hne) := by
  let _ := wallModObj (pointShape n k)
  have := wallIsModHom (pointShape n k)
  refine (isEquivFor_sideMap π v hB (mapsInto_classWallOrbitMap (pointShape n k) π h.map_smul) hC h
    hv (isLocal_classWallOrbitMap hwall) (classEmptySub_le _ _) ?_ false).comp
    (.of_isLocal ((isLocal_sideToCollar h.map_smul hne).comp
      (isLocal_compressPart fun τ₀ u h ↦ sideCollarSub_mem_compress τ₀ u h)) hC)
  exact isLocal_classWallSub_cover _ π h.map_smul (isLocal_classConfigSub_union π h.map_smul hk
    (isOpen_clopenSide hB _) (isOpen_clopenSide hB _) (univ_subset_clopenSide B₁))

/-- The pairs of families without points over the side model the collar families without deepest
stratum there. -/
theorem isEquivFor_unlinkedEmptyLift (hC : IsTarget C)
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) π)
    (hv : HigherCat.IsWeakEquivalence v)
    (hlower : Local.IsLocal (classLowerOrbitMap (isRotationStable_unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) :
    IsEquivFor C (unlinkedEmptyLift π v hB h.map_smul hne) := by
  let _ := wallEmptyModObj (pointShape n k)
  have := wallEmptyIsModHom (pointShape n k)
  exact (isEquivFor_sideMap π v hB (mapsInto_classEmptyOrbitMap (pointShape n k) π h.map_smul) hC h
    hv (isLocal_classEmptyOrbitMap hlower) le_rfl
    (isLocal_classEmptySub_cover _ π h.map_smul) false).comp
    (.of_isLocal ((isLocal_sideToCollarLower h.map_smul hne).comp
      (isLocal_compressPart fun τ₀ u h ↦ sideLowerSub_mem_compress τ₀ u h)) hC)

/-- **The lifts over the side of the empty links form a cocartesian square** for targets with
duals. -/
theorem isCocartesianFor_unlinkedLifts (hk : k < n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) π)
    (hv : HigherCat.IsWeakEquivalence v)
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (s : S.obj c), Function.Injective
      fun g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj c =>
        smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S g s)
    (hwall : Local.IsLocal (classOrbitMap (isRotationStable_unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ)))
    (hlower : Local.IsLocal (classLowerOrbitMap (isRotationStable_unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) :
    IsCocartesianFor C (unlinkedLowerLift hk π v hB h.map_smul hne)
      (sideLowerIncl (isRotationStable_pointShape hk) π v hB h.map_smul false)
      (Local.Sub.homOfLE (sideLowerSub_le_sideCollarSub B₁))
      (unlinkedLift hk π v hB h.map_smul hne) := by
  have hT : IsTarget C := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hX := isRotationStable_pointShape (n := n) hk
  let _ := configModObj hX
  let _ := lowerModObj hX
  let _ := wallModObj (pointShape n k)
  let _ := wallEmptyModObj (pointShape n k)
  let _ := sideModObj π v hB h.map_smul false
  have := configIsModHom hX
  have := lowerIsModHom hX
  have := wallIsModHom (pointShape n k)
  have := wallEmptyIsModHom (pointShape n k)
  have := collapseIsModHom hX
  have := collapseLowerIsModHom hX
  have := wallEmptyInclusionIsModHom (pointShape n k)
  have := lowerInclusionIsModHom hX (lowerSub_le_configSub (X := pointShape n k))
  have : IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    (𝟙 (sideSimplices π v hB false : SSet.{0})) := isModHom_id
  refine isCocartesianFor_of_orbit_collapse (S := (sideSimplices π v hB false : SSet.{0})) hT
    (fun c s g g' e ↦ hfree c s.1 ?_)
    (configCollapse_lower (pointShape n k)).symm (isCocartesianFor_configCollapse hk hC hD)
    (isEquivFor_unlinkedEmptyLift π v hB hne hT h hv hlower)
    (isEquivFor_unlinkedWallLift π v hB hne hT h hv hk hwall) rfl rfl ?_
  · exact congrArg Subtype.val e
  · exact unlinkedEmptyLift_homOfLE π v hB h.map_smul hne

end CobordismSingularities.Collar

end
