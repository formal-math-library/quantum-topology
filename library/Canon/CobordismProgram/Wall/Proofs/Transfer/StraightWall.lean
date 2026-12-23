import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightMembership
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightPairs
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightStandardSweep
import Canon.CobordismProgram.Wall.Proofs.Models.WallArctan
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPart
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarStraightening

/-!
# Straight families on the wall

Straight data with framings in the hyperplane have with the positions of the wall the pullbacks of
their families along the arctangent.  So equal families stay equal, deformations by straight data
are deformations on the wall, and corresponding centres have the same times, colours, data and
readings.  Hence with orthogonal last vectors these families are pairs on the wall exactly when
their folds have two critical points, and then they deform to the standard cubics over the boxes.

## Main definitions

* `CobordismProgram.Transfer.wallStraightSweep`: a deformation by straight data put on the wall.

## Main results

* `CobordismProgram.Transfer.wallStraightFamily_eq_of_family_eq`: equal families stay equal.
* `CobordismProgram.Transfer.exists_straight_centre`: the centres of the families on the wall.
* `CobordismProgram.Transfer.wallStraightFamily_mem_wallPairPart_iff`: the pairs.
* `CobordismProgram.Transfer.isHomotopic_wallBoxData`: pairs deform to the boxes.
-/

open CategoryTheory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep HasTwoCriticalPoints)
open CobordismGeneral (labelType CriticalData IsCriticalIn)
open CobordismGeneral.Generation (StraightData IsCentre pairPart readAt isReadable_framingRows
  framingLabel isOpenCondition_isBeforeBirths isOpenCondition_isInFiltration cubeIndex)
open CobordismProgram.Collar (collarSub IsWallModel)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] [T2Space P] [CompactSpace P]
  {j i m : ℕ} {k : Fin (j + 2) → ℕ} {X : StraightData P k m i} {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- **Equal families stay equal on the wall.** -/
theorem wallStraightFamily_eq_of_family_eq [T2Space P'] [CompactSpace P']
    {Y : StraightData P' k m i} (g' : C(Canon.TopologicalSimplex a.len, P'))
    (h : IsInHyperplane X) (h' : IsInHyperplane Y) (e : X.family g = Y.family g') :
    wallStraightFamily g h = wallStraightFamily g' h' := by
  have key : ∀ {F F' : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
      (hF : Collar.IsInBand F.family) (hF' : Collar.IsInBand F'.family), F = F' →
      Collar.arctanStructured F hF = Collar.arctanStructured F' hF' := by
    rintro _ _ _ _ rfl
    rfl
  exact ((isWallModel_straightData h).family_eq_arctanStructured X.isProfileModel _ g
    ((isWallModel_straightData h).isInBand_family X.isProfileModel _ g)).trans
    ((key _ ((isWallModel_straightData h').isInBand_family Y.isProfileModel
      (framingLabel Y.framing).continuous.continuousOn g') e).trans
      ((isWallModel_straightData h').family_eq_arctanStructured Y.isProfileModel _ g' _).symm)

section Centre

variable {i : ℕ} {X : StraightData P k m (i + 1)} (h : IsInHyperplane X)
  (y : (wallStraightFamily g h).family.total)

/-- **A Morse centre of the upper index on the wall** comes from one of the family of the data
with the same parameter, times, colour and rows. -/
theorem exists_straight_centre (hy : IsCentre (wallStraightFamily g h) y.1.1 y.1.2)
    (hM : IsCriticalIn (fun J ↦ J.IsMorse (i + 1)) (wallStraightFamily g h) y) :
    ∃ x : (X.family g).family.total, x.1.2 = y.1.2 ∧ x.1.1.2 = y.1.1.2 ∧
      IsCentre (X.family g) x.1.1 x.1.2 ∧
      IsCriticalIn (fun J ↦ J.IsMorse (i + 1)) (X.family g) x ∧
      readAt (fun J ↦ J.framingRows (i + 1)) (wallStraightFamily g h) y =
        (X.framing (g y.1.2)).1 ∧
      Tower.labelAt (wallStraightFamily g h).family y = X.colour := by
  have hW := isWallModel_straightData h
  have hF := X.isProfileModel
  obtain ⟨l, u, x, hone, hu, hx, hy', hs⟩ :=
    hW.exists_corresponding hF (framingLabel X.framing).continuous.continuousOn g y
  have hcx : IsCentre (X.family g) x.1.1 x.1.2 :=
    (Collar.isCentre_reposition_iff hF.isPlaced (hW.isPlaced hF)
      (fun _ ↦ (framingLabel X.framing).continuous.continuousOn) g hone hu hx hy' hs).1 hy
  have hMx : IsCriticalIn (fun J ↦ J.IsMorse (i + 1)) (X.family g) x :=
    (Collar.isCriticalIn_reposition_iff hF.isPlaced (hW.isPlaced hF)
      (fun _ ↦ (framingLabel X.framing).continuous.continuousOn) g hone hu hx hy' hs
      (isReadable_framingRows (i + 1)).isKernelDetermined).1 hM
  refine ⟨x, hs.symm, ?_, hcx, hMx, ?_, ?_⟩
  · rw [← hx, ← hy']
    rfl
  · refine ((Collar.readAt_reposition hF.isPlaced (hW.isPlaced hF)
      (fun _ ↦ (framingLabel X.framing).continuous.continuousOn) g hone hu hx hy' hs
      (isReadable_framingRows (i + 1)) hcx).trans (X.readAt_framingRows g x hcx hMx)).trans ?_
    rw [hs]
  · refine Tower.labelAt_eq ((CobordismLow.Patches.mem_piece_iff _ g
      (fun b ↦ (Collar.wallPatches X.grid (CobordismGeneral.Generation.timedRows X.framing)
        (CobordismGeneral.Generation.foldProfile j X.profile)
        (CobordismGeneral.Generation.modelForm X.framing (i + 1 - 1))
        (CobordismGeneral.Generation.standardFrame (j + 1) P) (some X.colour)).label b = X.colour)
      _).2 ⟨l, u, ?_, ?_, ?_⟩)
    · exact List.mem_singleton.1 (List.get_mem _ _)
    · rw [hs]
      exact hu
    · rw [hs]
      exact hy'

end Centre

section Pairs

variable {p : Fin (j + 2)} {d : Local.Index (j + 2)}
  {X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)}
  (h : IsInHyperplane X)
  (horth : ∀ s, ∀ b : Fin p,
    (X.framing (g s)).1 b.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last p) = 0)
include horth

/-- **The pairs on the wall** among the families of straight data with framings in the hyperplane
and orthogonal last vectors are those with two critical points in each member. -/
theorem wallStraightFamily_mem_wallPairPart_iff :
    wallStraightFamily g h ∈ (Relative.wallPairPart p (collarSub (j + 1)) d).obj (op a) ↔
      HasTwoCriticalPoints (fun z ↦ X.profile (z.1, g z.2)) (X.left.comp g) (X.right.comp g) := by
  rw [← X.family_mem_pairPart_iff g horth]
  have hW := isWallModel_straightData h
  have hF := X.isProfileModel
  have hB := (isOpenCondition_isBeforeBirths (n := j + 1) ((p : ℕ) + 1)).isKernelDetermined
  have hI := (isOpenCondition_isInFiltration (n := j + 1) ((p : ℕ) + 1)).isKernelDetermined
  constructor
  · rintro ⟨hpair, -⟩
    obtain ⟨-, hmid, hold⟩ :=
      (CobordismGeneral.Generation.mem_pairPart_iff (fun _ hJ ↦ hJ.1) _).1 hpair
    exact (CobordismGeneral.Generation.mem_pairPart_iff (fun _ hJ ↦ hJ.1) _).2
      ⟨X.family_mem_starPart g horth, hW.hasCriticalPointsIn_of_family hF _ g hB hmid,
        fun ho ↦ hold (hW.hasCriticalPointsIn_family hF _ g hI ho)⟩
  · intro hpair
    obtain ⟨⟨⟨C⟩, hσ⟩, hmid, hold⟩ :=
      (CobordismGeneral.Generation.mem_pairPart_iff (fun _ hJ ↦ hJ.1) _).1 hpair
    refine ⟨(CobordismGeneral.Generation.mem_pairPart_iff (fun _ hJ ↦ hJ.1) _).2
      ⟨hW.starData_family hF (framingLabel X.framing).continuous.continuousOn g rfl C hσ,
        hW.hasCriticalPointsIn_family hF _ g hB hmid,
        fun ho ↦ hold (hW.hasCriticalPointsIn_of_family hF _ g hI ho)⟩,
      hasCollar_wallStraightFamily g h, fun q hq ↦ ?_⟩
    exact hW.fst_eq_zero_of_isCentre hF _ g q hq

end Pairs

section Sweep

variable {d : Local.Index (j + 2)} {K : SSet.{0}}

/-- **A deformation by straight data put on the wall.** -/
def wallStraightSweep (H : Sweep K ((fieldBord (labelType (j + 2))).obj d))
    (W : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      StraightData (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card i)
    (hW : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsInHyperplane (W x))
    (hH : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I)),
        H.value x w = (W x).family (a := ⦋b⦌) w) :
    Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := wallStraightFamily (a := ⦋b⦌) w (hW x)
  map_value _ x b _ α w := (wallStraightFamily_comp_map (a := ⦋b⦌) w (hW x) α).symm
  value_map _ _ f x b w := wallStraightFamily_eq_of_family_eq (a := ⦋b⦌) w _ (hW _) (hW x)
    ((hH _ w).symm.trans ((H.value_map f x w).trans (hH x _)))

variable {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card i}
  (hT : StraightData.IsNatural T)
  {h2 : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    HasTwoCriticalPoints (T x).profile (T x).left (T x).right}
  {θ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    ∀ r, Fin ((d.2.unop r).len + 1) →o Fin ((cubeIndex (j + 2) r).len + 1)}
  (hθ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (T x).IsSideMap (h2 x) (θ x))
  (hhyp : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsInHyperplane (T x))
include hT hθ

/-- **Natural straight data on the wall with two critical points deform to the boxes**, inside any
subcomplex containing the families of such data with the same framings and colours. -/
theorem isHomotopic_wallBoxData (S : ((fieldBord (labelType (j + 2))).obj d).Subcomplex)
    (hS : ∀ {L : SimplexCategoryᵒᵖ} (x : K.obj L)
      (W : StraightData (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card i) (hW : IsInHyperplane W),
      (∀ s, W.framing s = (T x).framing s.1) →
        HasTwoCriticalPoints W.profile W.left W.right →
          ∀ (b : ℕ) (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × I)),
            wallStraightFamily (a := ⦋b⦌) w hW ∈ S.obj (op ⦋b⦌))
    (u v : K ⟶ (S : SSet.{0}))
    (hu : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
      (u.app L x).1 = wallStraightFamily (a := ⦋L.unop.len⦌) (ContinuousMap.id _) (hhyp x))
    (hv : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
      (v.app L x).1 = wallStraightFamily (a := ⦋L.unop.len⦌) (ContinuousMap.id _)
        (show IsInHyperplane ((T x).boxData (hθ x)) from hhyp x)) :
    Canon.IsHomotopic u v := by
  let N := (wallStraightSweep (StraightData.normalSweep hT h2)
    (fun L x ↦ (T x).normalised (h2 x)) (fun L x s ↦ hhyp x s.1) fun _ _ _ _ ↦ rfl).lift S
      fun L x b w ↦ hS x ((T x).normalised (h2 x)) (fun s ↦ hhyp x s.1) (fun _ ↦ rfl)
        ((T x).hasTwoCriticalPoints_normalised (h2 x)) b w
  let M := (wallStraightSweep (StraightData.standardSweep hT h2)
    (fun L x ↦ (T x).standardised (h2 x)) (fun L x s ↦ hhyp x s.1) fun _ _ _ _ ↦ rfl).lift S
      fun L x b w ↦ hS x ((T x).standardised (h2 x)) (fun s ↦ hhyp x s.1) (fun _ ↦ rfl)
        ((T x).hasTwoCriticalPoints_standardised (h2 x)) b w
  let B := (wallStraightSweep (StraightData.boxSweep hT hθ)
    (fun L x ↦ (T x).boxed (hθ x)) (fun L x s ↦ hhyp x s.1) fun _ _ _ _ ↦ rfl).lift S
      fun L x b w ↦ hS x ((T x).boxed (hθ x)) (fun s ↦ hhyp x s.1) (fun _ ↦ rfl)
        ((T x).hasTwoCriticalPoints_boxed (hθ x)) b w
  refine ((N.isHomotopic_finish (u := u) fun L x ↦ Subtype.ext ?_).trans
    (M.isHomotopic (v := M.finish) (fun L x ↦ Subtype.ext ?_) fun _ _ ↦ rfl)).trans
      (B.isHomotopic (fun L x ↦ Subtype.ext ?_) fun L x ↦ Subtype.ext ?_)
  · exact (wallStraightFamily_eq_of_family_eq _ _
      (show IsInHyperplane ((T x).normalised (h2 x)) from fun s ↦ hhyp x s.1) (hhyp x)
      ((T x).family_normalised_zero (ContinuousMap.id _))).trans (hu L x).symm
  · exact wallStraightFamily_eq_of_family_eq _ _
      (show IsInHyperplane ((T x).standardised (h2 x)) from fun s ↦ hhyp x s.1)
      (show IsInHyperplane ((T x).normalised (h2 x)) from fun s ↦ hhyp x s.1)
      ((T x).family_standardised_zero (ContinuousMap.id _))
  · exact wallStraightFamily_eq_of_family_eq _ _
      (show IsInHyperplane ((T x).boxed (hθ x)) from fun s ↦ hhyp x s.1)
      (show IsInHyperplane ((T x).standardised (h2 x)) from fun s ↦ hhyp x s.1)
      ((T x).family_boxed_zero (hθ x) (ContinuousMap.id _))
  · exact (wallStraightFamily_eq_of_family_eq _ _
      (show IsInHyperplane ((T x).boxed (hθ x)) from fun s ↦ hhyp x s.1)
      (show IsInHyperplane ((T x).boxData (hθ x)) from hhyp x)
      ((T x).family_boxed_one (hθ x) (ContinuousMap.id _))).trans (hv L x).symm

end Sweep

end CobordismProgram.Transfer
