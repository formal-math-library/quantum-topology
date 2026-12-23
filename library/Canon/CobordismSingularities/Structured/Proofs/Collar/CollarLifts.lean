import Canon.CobordismSingularities.Structured.Proofs.Collar.LiftSquare
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkedLifts
import Canon.CobordismSingularities.Structured.Proofs.Collar.SideDesc
import Canon.CobordismSingularities.Structured.Proofs.Collar.UnlinkedSquare

/-!
# The lifts of the pairings to collar families

Over the non-empty links configurations of the point and simplices with walls have collar
families; with lifts over the other side of the base these give lifts out of all orbits, to the
collar families and to those without deepest stratum.  Their square with the inclusions is
cocartesian for a target when that over the other side is, so, with the lifts which collapse the
configurations onto their walls over the empty links, for every target with duals.

## Main definitions

* `CobordismSingularities.Collar.collarLift`, `collarLowerLift`: the lifts out of all orbits.

## Main results

* `CobordismSingularities.Collar.collarLowerLift_homOfLE`: the two commute.
* `CobordismSingularities.Collar.isCocartesianFor_collarLifts`: the square.
* `CobordismSingularities.Collar.isCocartesianFor_pointLifts`: the square with both sides given.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismSingularities.Excision (IsExcisionClass)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData HasGluedSmoothWalls
  HasGluedCollarWalls collarType collarSub collarLowerSub collarLowerSub_le_collarSub)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

/-- The sides of a smaller class lie in those of a larger. -/
theorem clopenPart_mono {n : ℕ} {D : FieldType n} {C C' : Local.Sub (Opens.fieldBord D)}
    (h : C ≤ C') (S : Set D.Value) (b : Bool) : clopenPart C S b ≤ clopenPart C' S b :=
  fun _ _ z hz ↦ ⟨hz.1, h z hz.2⟩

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
  (q₀ : configSideOrbits (isRotationStable_pointShape hk) π v hB hπ false ⟶
    (clopenPart (collarSub X) (topSide π B₁) false).toDiagram)
  (p₀ : lowerSideOrbits (isRotationStable_pointShape hk) π v hB hπ false ⟶
    (clopenPart (collarLowerSub X) (topSide π B₁) false).toDiagram)

/-- **The lift out of all orbits.** -/
def collarLift : configOrbitsWith (isRotationStable_pointShape hk) S ⟶ (collarSub X).toDiagram :=
  letI := configModObj (isRotationStable_pointShape hk) (n := n)
  haveI := configIsModHom (isRotationStable_pointShape hk) (n := n)
  sideDesc π v hB hπ fun b ↦ match b with
    | true => linkedLift π hπ v hB hfree hk hex hW hB₁ ≫
        Local.Sub.homOfLE (clopenPart_le (collarSub X) (topSide π B₁) true)
    | false => q₀ ≫ Local.Sub.homOfLE (clopenPart_le (collarSub X) (topSide π B₁) false)

/-- **The lift out of all orbits without wall.** -/
def collarLowerLift :
    lowerOrbitsWith (isRotationStable_pointShape hk) S ⟶ (collarLowerSub X).toDiagram :=
  letI := lowerModObj (isRotationStable_pointShape hk) (n := n)
  haveI := lowerIsModHom (isRotationStable_pointShape hk) (n := n)
  sideDesc π v hB hπ fun b ↦ match b with
    | true => linkedLowerLift π hπ v hB hfree hk hex hW hB₁ ≫
        Local.Sub.homOfLE (clopenPart_le (collarLowerSub X) (topSide π B₁) true)
    | false => p₀ ≫ Local.Sub.homOfLE (clopenPart_le (collarLowerSub X) (topSide π B₁) false)

/-- Over the linked side the lift is that with the walls. -/
theorem sideIncl_collarLift_true :
    letI := configModObj (isRotationStable_pointShape hk) (n := n)
    haveI := configIsModHom (isRotationStable_pointShape hk) (n := n)
    sideIncl π v hB hπ true ≫ collarLift π hπ v hB hfree hk hex hW hB₁ q₀ =
      linkedLift π hπ v hB hfree hk hex hW hB₁ ≫
        Local.Sub.homOfLE (clopenPart_le (collarSub X) (topSide π B₁) true) :=
  letI := configModObj (isRotationStable_pointShape hk) (n := n)
  haveI := configIsModHom (isRotationStable_pointShape hk) (n := n)
  sideIncl_sideDesc π v hB hπ _ true

/-- Over the other side the lift is the given one. -/
theorem sideIncl_collarLift_false :
    letI := configModObj (isRotationStable_pointShape hk) (n := n)
    haveI := configIsModHom (isRotationStable_pointShape hk) (n := n)
    sideIncl π v hB hπ false ≫ collarLift π hπ v hB hfree hk hex hW hB₁ q₀ =
      q₀ ≫ Local.Sub.homOfLE (clopenPart_le (collarSub X) (topSide π B₁) false) :=
  letI := configModObj (isRotationStable_pointShape hk) (n := n)
  haveI := configIsModHom (isRotationStable_pointShape hk) (n := n)
  sideIncl_sideDesc π v hB hπ _ false

omit [T2Space (X.Frame (Fin.last k).succ)] in
/-- The inclusions of orbits without wall commute with those of the sides. -/
theorem sideLowerIncl_sideIncl (b : Bool) :
    letI := configModObj (isRotationStable_pointShape hk) (n := n)
    haveI := configIsModHom (isRotationStable_pointShape hk) (n := n)
    letI := lowerModObj (isRotationStable_pointShape hk) (n := n)
    haveI := lowerIsModHom (isRotationStable_pointShape hk) (n := n)
    sideLowerIncl (isRotationStable_pointShape hk) π v hB hπ b ≫ sideIncl π v hB hπ b =
      sideIncl π v hB hπ b ≫ lowerOrbitsIncl (isRotationStable_pointShape hk) S := by
  refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun c ↦ ?_))
  ext z
  induction z using Quot.ind with
  | _ z => rfl

variable (w₀ : p₀ ≫ Local.Sub.homOfLE
    (clopenPart_mono (collarLowerSub_le_collarSub X) (topSide π B₁) false) =
  sideLowerIncl (isRotationStable_pointShape hk) π v hB hπ false ≫ q₀)
include w₀

/-- **The two lifts commute.** -/
theorem collarLowerLift_homOfLE :
    collarLowerLift π hπ v hB hfree hk hex hW hB₁ p₀ ≫
        Local.Sub.homOfLE (collarLowerSub_le_collarSub X) =
      lowerOrbitsIncl (isRotationStable_pointShape hk) S ≫
        collarLift π hπ v hB hfree hk hex hW hB₁ q₀ := by
  let _ := configModObj (isRotationStable_pointShape hk) (n := n)
  have := configIsModHom (isRotationStable_pointShape hk) (n := n)
  let _ := lowerModObj (isRotationStable_pointShape hk) (n := n)
  have := lowerIsModHom (isRotationStable_pointShape hk) (n := n)
  refine side_hom_ext π v hB hπ fun b ↦ ?_
  rw [collarLowerLift, ← Category.assoc, sideIncl_sideDesc, ← Category.assoc,
    ← sideLowerIncl_sideIncl π hπ v hB hk, Category.assoc]
  cases b
  · rw [sideIncl_collarLift_false, ← Category.assoc, ← w₀]
    exact (Category.assoc p₀ _ _).trans (Eq.trans (congrArg (p₀ ≫ ·)
      ((Local.Sub.homOfLE_comp _ _).trans (Local.Sub.homOfLE_comp _ _).symm))
        (Category.assoc _ _ _).symm)
  · rw [sideIncl_collarLift_true, ← Category.assoc, sideLowerIncl_linkedLift]
    exact (Category.assoc (linkedLowerLift π hπ v hB hfree hk hex hW hB₁) _ _).trans
      (Eq.trans (congrArg (linkedLowerLift π hπ v hB hfree hk hex hW hB₁ ≫ ·)
        ((Local.Sub.homOfLE_comp _ _).trans (Local.Sub.homOfLE_comp _ _).symm))
          (Category.assoc _ _ _).symm)

omit w₀

omit [T2Space (X.Frame (Fin.last k).succ)] in
/-- Over the empty links the two lifts commute. -/
theorem unlinkedLowerLift_homOfLE (hne : ∀ f, IsLinked X f → π f ∈ B₁) :
    unlinkedLowerLift hk π v hB hπ hne ≫
        Local.Sub.homOfLE (clopenPart_mono (collarLowerSub_le_collarSub X) (topSide π B₁) false) =
      sideLowerIncl (isRotationStable_pointShape hk) π v hB hπ false ≫
        unlinkedLift hk π v hB hπ hne :=
  (sideLowerIncl_unlinkedLift hk π v hB hπ hne).symm

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : Local.IsTarget C)
  (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) π)

include hC in
/-- **The square of the lifts is cocartesian** when that over the other side is. -/
theorem isCocartesianFor_collarLifts
    (hv : HigherCat.IsWeakEquivalence v) (hX : IsLinkData X) (hsmooth : HasGluedSmoothWalls X)
    (hcollar : HasGluedCollarWalls X) (hglue : HasGluedIdentifications X)
    (hext : HasExtendedIdentifications X)
    (hS : Local.IsLocal
      (classOrbitMap (isRotationStable_pointShape hk) (X.Frame (Fin.last k).succ)))
    (hS₀ : Local.IsLocal
      (classLowerOrbitMap (isRotationStable_pointShape hk) (X.Frame (Fin.last k).succ)))
    (q₀ : configSideOrbits (isRotationStable_pointShape hk) π v hB h.map_smul false ⟶
      (clopenPart (collarSub X) (topSide π B₁) false).toDiagram)
    (p₀ : lowerSideOrbits (isRotationStable_pointShape hk) π v hB h.map_smul false ⟶
      (clopenPart (collarLowerSub X) (topSide π B₁) false).toDiagram)
    (w₀ : p₀ ≫ Local.Sub.homOfLE
        (clopenPart_mono (collarLowerSub_le_collarSub X) (topSide π B₁) false) =
      sideLowerIncl (isRotationStable_pointShape hk) π v hB h.map_smul false ≫ q₀)
    (h₀ : IsCocartesianFor C p₀
      (sideLowerIncl (isRotationStable_pointShape hk) π v hB h.map_smul false)
      (Local.Sub.homOfLE (clopenPart_mono (collarLowerSub_le_collarSub X) (topSide π B₁) false))
      q₀) :
    IsCocartesianFor C (collarLowerLift π h.map_smul v hB hfree hk hex hW hB₁ p₀)
      (lowerOrbitsIncl (isRotationStable_pointShape hk) S)
      (Local.Sub.homOfLE (collarLowerSub_le_collarSub X))
      (collarLift π h.map_smul v hB hfree hk hex hW hB₁ q₀) := by
  let _ := configModObj (isRotationStable_pointShape hk) (n := n)
  have := configIsModHom (isRotationStable_pointShape hk) (n := n)
  let _ := lowerModObj (isRotationStable_pointShape hk) (n := n)
  have := lowerIsModHom (isRotationStable_pointShape hk) (n := n)
  obtain ⟨hq, hp⟩ := isEquivFor_linkedLifts π v hB hfree hk hex hW hB₁ hC h hv hX hsmooth hcollar
    hglue hext hS hS₀
  have hne : ∀ f, (∃ j, (X.link (Fin.last k) f j).Nonempty) → π f ∈ B₁ := fun f ↦ (hB₁ f).1
  have hle := clopenPart_mono (collarLowerSub_le_collarSub X) (topSide π B₁)
  refine isCocartesianFor_of_sum hC
    (A' := lowerSideOrbits (isRotationStable_pointShape hk) π v hB h.map_smul)
    (B' := fun b ↦ (clopenPart (collarLowerSub X) (topSide π B₁) b).toDiagram)
    (V' := configSideOrbits (isRotationStable_pointShape hk) π v hB h.map_smul)
    (D' := fun b ↦ (clopenPart (collarSub X) (topSide π B₁) b).toDiagram)
    (t' := fun b ↦ match b with
      | true => linkedLowerLift π h.map_smul v hB hfree hk hex hW hB₁
      | false => p₀)
    (l' := sideLowerIncl (isRotationStable_pointShape hk) π v hB h.map_smul)
    (r' := fun b ↦ Local.Sub.homOfLE (hle b))
    (b' := fun b ↦ match b with
      | true => linkedLift π h.map_smul v hB hfree hk hex hW hB₁
      | false => q₀)
    ?_ ?_ (α := sideIncl π v hB h.map_smul)
    (β := fun b ↦ Local.Sub.homOfLE (clopenPart_le (collarLowerSub X) (topSide π B₁) b))
    (ν := sideIncl π v hB h.map_smul)
    (δ := fun b ↦ Local.Sub.homOfLE (clopenPart_le (collarSub X) (topSide π B₁) b))
    (isEquivFor_sigmaDesc_sideIncl π v hB h.map_smul hC)
    (.of_isLocal (isLocal_sigmaDesc_collarLowerSub h.map_smul hne π.continuous hB hk
      (Structured.Excision.isExcisionClass_collarLowerSub X hsmooth hcollar)) hC)
    (isEquivFor_sigmaDesc_sideIncl π v hB h.map_smul hC)
    (.of_isLocal (isLocal_sigmaDesc_collarSub h.map_smul hne π.continuous hB hk
      (Structured.Excision.isExcisionClass_collarSub X hsmooth hcollar)) hC)
    (fun b ↦ ?_) (fun b ↦ sideLowerIncl_sideIncl π h.map_smul v hB hk b) (fun b ↦ ?_)
    (fun b ↦ ?_) (collarLowerLift_homOfLE π h.map_smul v hB hfree hk hex hW hB₁ q₀ p₀ w₀)
  · intro b
    cases b
    exacts [w₀, (sideLowerIncl_linkedLift π h.map_smul v hB hfree hk hex hW hB₁).symm]
  · intro b
    cases b
    · exact h₀
    · exact (isCocartesianFor_iff_bottom hp
        (sideLowerIncl_linkedLift π h.map_smul v hB hfree hk hex hW hB₁).symm).2 hq
  · rw [collarLowerLift, sideIncl_sideDesc]
    cases b <;> rfl
  · exact (Local.Sub.homOfLE_comp _ _).trans (Local.Sub.homOfLE_comp _ _).symm
  · cases b
    exacts [(sideIncl_collarLift_false π h.map_smul v hB hfree hk hex hW hB₁ q₀).symm,
      (sideIncl_collarLift_true π h.map_smul v hB hfree hk hex hW hB₁ q₀).symm]

omit hC in
/-- **The square of the lifts is cocartesian for targets with duals**: frames with walls over the
non-empty links, collapsed configurations over the empty ones. -/
theorem isCocartesianFor_pointLifts (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hv : HigherCat.IsWeakEquivalence v) (hX : IsLinkData X) (hsmooth : HasGluedSmoothWalls X)
    (hcollar : HasGluedCollarWalls X) (hglue : HasGluedIdentifications X)
    (hext : HasExtendedIdentifications X)
    (hS : Local.IsLocal
      (classOrbitMap (isRotationStable_pointShape hk) (X.Frame (Fin.last k).succ)))
    (hS₀ : Local.IsLocal
      (classLowerOrbitMap (isRotationStable_pointShape hk) (X.Frame (Fin.last k).succ)))
    (hSfree : ∀ (c : SimplexCategoryᵒᵖ) (s : S.obj c), Function.Injective
      fun g : (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj c =>
        smulApp (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S g s)
    (hwall : Local.IsLocal (classOrbitMap (isRotationStable_unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ)))
    (hlower : Local.IsLocal (classLowerOrbitMap (isRotationStable_unlinkedShape (pointShape n k))
      (X.Frame (Fin.last k).succ))) :
    IsCocartesianFor C
      (collarLowerLift π h.map_smul v hB hfree hk hex hW hB₁
        (unlinkedLowerLift hk π v hB h.map_smul fun f ↦ (hB₁ f).1))
      (lowerOrbitsIncl (isRotationStable_pointShape hk) S)
      (Local.Sub.homOfLE (collarLowerSub_le_collarSub X))
      (collarLift π h.map_smul v hB hfree hk hex hW hB₁
        (unlinkedLift hk π v hB h.map_smul fun f ↦ (hB₁ f).1)) :=
  isCocartesianFor_collarLifts π v hB hfree hk hex hW hB₁
    (Local.isTarget_of_isSymmetricMonoidalComplete hC) h hv hX hsmooth hcollar hglue hext hS hS₀
    _ _ (unlinkedLowerLift_homOfLE π h.map_smul v hB hk fun f ↦ (hB₁ f).1)
    (isCocartesianFor_unlinkedLifts π v hB (fun f ↦ (hB₁ f).1) hk hC hD h hv hSfree hwall hlower)

end CobordismSingularities.Collar
