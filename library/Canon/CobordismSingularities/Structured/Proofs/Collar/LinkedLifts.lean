import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedForget

/-!
# The lifts of the pairings over the non-empty links

Over the clopen part of the base with the linked frames, simplices with walls along their frames
and configurations of the point have collar families on that side.  The two maps out of the orbits
commute with the inclusions, and when forgetting and pairing are local they are equivalences for
every target.

## Main definitions

* `CobordismSingularities.Collar.linkedLift`, `linkedLowerLift`: the lifts.

## Main results

* `CobordismSingularities.Collar.isFrameCollar_linkedLift`: the lift on a representative.
* `CobordismSingularities.Collar.sideLowerIncl_linkedLift`: the two commute.
* `CobordismSingularities.Collar.isEquivFor_linkedLifts`: they are equivalences.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData HasGluedSmoothWalls
  HasGluedCollarWalls collarType collarSub collarLowerSub)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : ConfigShape n (k + 1)}
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)]
  [T2Space (X.Frame (Fin.last k).succ)]
  {B : Type} [TopologicalSpace B] (π : C(X.Frame (Fin.last k).succ, B)) {B₁ : Set B}
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)
  {S : SSet.{0}} [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S]
  (v : S ⟶ extComplex (X.Frame (Fin.last k).succ))
  [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v]
  (hB : IsClopen B₁)
  {W : ∀ c : SimplexCategoryᵒᵖ, S.obj c → Canon.TopologicalSimplex c.unop.len → Walls n}
  (hfree : ∀ (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (f : X.Frame (Fin.last k).succ), g • f = f → g = 1)
  (hk : k < n) (hex : HasRecordedFamilies X) (hW : IsSimplexWalls v W)
  (hB₁ : ∀ f, IsLinked X f ↔ π f ∈ B₁)

include hπ hW in
omit [T2Space (X.Frame (Fin.last k).succ)] in
/-- The simplices over the side keep their walls. -/
theorem isSimplexWalls_sideSimplices (b : Bool) :
    letI := sideModObj π v hB hπ b
    IsSimplexWalls ((sideSimplices π v hB b).ι ≫ v) fun c s ↦ W c s.1 :=
  letI := sideModObj π v hB hπ b
  haveI := sideIsModHom π v hB hπ b
  hW.comp (sideSimplices π v hB b).ι

include hB₁ in
omit [T2Space (X.Frame (Fin.last k).succ)]
  [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S]
  [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)] in
/-- The frames of the simplices over the linked side are linked. -/
theorem isLinked_sideSimplices (c : SimplexCategoryᵒᵖ)
    (s : (sideSimplices π v hB true : SSet.{0}).obj c) (t : Canon.TopologicalSimplex c.unop.len) :
    IsLinked X (stdRestrict (((sideSimplices π v hB true).ι ≫ v).app c s) t) :=
  (hB₁ _).2 ((mem_clopenSide_of_mem_sideSimplices π v hB s.2 _).2 rfl)

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ)]
  [T2Space (X.Frame (Fin.last k).succ)] in
/-- On the linked side the collar families without deepest stratum are collar families. -/
theorem linkedCollarLowerSub_le_linkedCollarSub :
    linkedCollarLowerSub X π B₁ ≤ linkedCollarSub X π B₁ :=
  fun _ _ z h ↦ ⟨h.1, Structured.Excision.collarLowerSub_le_collarSub X z h.2⟩

/-- The lift of the pairing on the simplices over the linked side, as collar families. -/
def sideFrameLift : configSideOrbits (isRotationStable_pointShape hk) π v hB hπ true ⟶
    (collarSub X).toDiagram :=
  letI := sideModObj π v hB hπ true
  haveI := sideIsModHom π v hB hπ true
  frameLift (v := (sideSimplices π v hB true).ι ≫ v) hfree hk hex
    (isSimplexWalls_sideSimplices π hπ v hB hW true) (isLinked_sideSimplices π v hB hB₁)

/-- It is the collar family of the pair on a representative. -/
theorem isFrameCollar_sideFrameLift (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (x : ((Excision.configSub (pointShape n k)).toDiagram.obj d).obj c)
    (s : (sideSimplices π v hB true : SSet.{0}).obj c) :
    IsFrameCollar (stdRestrict (v.app c s.1)) (W c s.1) x.1
      (((sideFrameLift π hπ v hB hfree hk hex hW hB₁).app d).app c (Quot.mk _ (x, s))).1 := by
  let _ := sideModObj π v hB hπ true
  have := sideIsModHom π v hB hπ true
  exact isFrameCollar_frameLift (v := (sideSimplices π v hB true).ι ≫ v) hfree hk hex
    (isSimplexWalls_sideSimplices π hπ v hB hW true) (isLinked_sideSimplices π v hB hB₁) d c x s

/-- **The lift over the non-empty links.** -/
def linkedLift : configSideOrbits (isRotationStable_pointShape hk) π v hB hπ true ⟶
    (linkedCollarSub X π B₁).toDiagram :=
  Local.Sub.lift (sideFrameLift π hπ v hB hfree hk hex hW hB₁ ≫ (collarSub X).ι) _
    fun {d c} z ↦ by
    induction z using Quot.ind with
    | _ z =>
      exact ⟨fun p ↦ iff_of_true ((isFrameCollar_sideFrameLift π hπ v hB hfree hk hex hW hB₁
          d c z.1 z.2).shadow.mem_topSide (hπ := hπ)
          (fun q ↦ mem_clopenSide_of_mem_sideSimplices π v hB z.2.2 _) p) rfl,
        (((sideFrameLift π hπ v hB hfree hk hex hW hB₁).app d).app c (Quot.mk _ z)).2⟩

/-- The lift on a representative. -/
theorem isFrameCollar_linkedLift (d : Local.Index n) (c : SimplexCategoryᵒᵖ)
    (x : ((Excision.configSub (pointShape n k)).toDiagram.obj d).obj c)
    (s : (sideSimplices π v hB true : SSet.{0}).obj c) :
    IsFrameCollar (stdRestrict (v.app c s.1)) (W c s.1) x.1
      (((linkedLift π hπ v hB hfree hk hex hW hB₁).app d).app c (Quot.mk _ (x, s))).1 :=
  isFrameCollar_sideFrameLift π hπ v hB hfree hk hex hW hB₁ d c x s

/-- **The lift without wall over the non-empty links.** -/
def linkedLowerLift : lowerSideOrbits (isRotationStable_pointShape hk) π v hB hπ true ⟶
    (linkedCollarLowerSub X π B₁).toDiagram :=
  Local.Sub.lift (sideLowerIncl (isRotationStable_pointShape hk) π v hB hπ true ≫
      linkedLift π hπ v hB hfree hk hex hW hB₁ ≫ (linkedCollarSub X π B₁).ι) _ fun {d c} z ↦ by
    induction z using Quot.ind with
    | _ z =>
      have h := isFrameCollar_linkedLift π hπ v hB hfree hk hex hW hB₁ d c ⟨z.1.1, z.1.2.1⟩ z.2
      exact ⟨(((linkedLift π hπ v hB hfree hk hex hW hB₁).app d).app c _).2.1,
        h.collar, h.config, fun p ↦ h.codim_le z.1.2.2 p⟩

/-- **The two lifts commute.** -/
theorem sideLowerIncl_linkedLift :
    sideLowerIncl (isRotationStable_pointShape hk) π v hB hπ true ≫
        linkedLift π hπ v hB hfree hk hex hW hB₁ =
      linkedLowerLift π hπ v hB hfree hk hex hW hB₁ ≫ Local.Sub.homOfLE
        (linkedCollarLowerSub_le_linkedCollarSub π) :=
  (cancel_mono (linkedCollarSub X π B₁).ι).1 rfl

/-- **The lifts over the non-empty links are equivalences** for every target. -/
theorem isEquivFor_linkedLifts {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C)
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) π)
    (hv : HigherCat.IsWeakEquivalence v) (hX : IsLinkData X) (hsmooth : HasGluedSmoothWalls X)
    (hcollar : HasGluedCollarWalls X) (hglue : HasGluedIdentifications X)
    (hext : HasExtendedIdentifications X)
    (hS : Local.IsLocal
      (classOrbitMap (isRotationStable_pointShape hk) (X.Frame (Fin.last k).succ)))
    (hS₀ : Local.IsLocal
      (classLowerOrbitMap (isRotationStable_pointShape hk) (X.Frame (Fin.last k).succ))) :
    IsEquivFor C (linkedLift π h.map_smul v hB hfree hk hex hW hB₁) ∧
      IsEquivFor C (linkedLowerLift π h.map_smul v hB hfree hk hex hW hB₁) := by
  refine ⟨isEquivFor_linkedLift hk v hB hC h hv hsmooth hcollar hS
      (isShadow_linkedForget hB₁ hk hX)
      (isLocal_linkedForget hB₁ hk hX hsmooth hcollar hex hglue hext) _ fun z ↦ ?_,
    isEquivFor_linkedLowerLift hk v hB hC h hv hS₀ (isShadow_linkedForgetLower hB₁ hk hX)
      (isLocal_linkedForgetLower hB₁ hk hX hsmooth hcollar hex hglue hext) _ fun z ↦ ?_⟩
  · induction z using Quot.ind with
    | _ z =>
      exact (isFrameCollar_linkedLift π h.map_smul v hB hfree hk hex hW hB₁ _ _ z.1 z.2).shadow
  · induction z using Quot.ind with
    | _ z =>
      have h' : IsShadow (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
          isAdmissible_classPairMap (stdRestrict (v.app _ z.2.1)) z.1.1)
          (((sideLowerIncl (isRotationStable_pointShape hk) π v hB h.map_smul true ≫
            linkedLift π h.map_smul v hB hfree hk hex hW hB₁ ≫
              (linkedCollarSub X π B₁).ι).app _).app _ (Quot.mk _ z)) :=
        (isFrameCollar_linkedLift π h.map_smul v hB hfree hk hex hW hB₁ _ _
          ⟨z.1.1, z.1.2.1⟩ z.2).shadow
      exact h'

end CobordismSingularities.Collar
