import Canon.CobordismGeneral.Generation.Proofs.Legs.LineLinks
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarLineStages
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarStraightening

/-!
# The links from line data across the wall to straight data

Natural line data over the star part which lie across the wall at the stars with their fold on the
wall give, with the positions of the wall, collared families over these stars.  The five stages
from line data to standard data are links between such families, as they change neither the
profile nor the last two intervals and stay across the wall.  They end at the families on the wall
of straight data with framings in the hyperplane, so a path of links to the families of the line
data gives a straightening.

## Main definitions

* `CobordismProgram.Transfer.axisStar`: a star with its fold on the wall as one of the star part.
* `CobordismProgram.Transfer.wallLineValues`: the families of the line data.

## Main results

* `CobordismProgram.Transfer.foldLink_lineStage`: a stage across the wall is a link.
* `CobordismProgram.Transfer.transGen_wallNormalised`: the five stages as links.
* `CobordismProgram.Transfer.IsWallLine.wallStraightFamily_straightData`: standard data across
  the wall are straight data in the hyperplane.
* `CobordismProgram.Transfer.exists_isFoldStraightening_of_wallLine`: the straightening.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open CobordismGeneral (labelType CriticalData HasCriticalPointsIn)
open CobordismGeneral.Generation (Coord LineData IsLineData IsLineFamily axisStarPart starChart
  StraightData IsStraightBirth timedRows modelForm frameLabel lastTwoGrid lastTwoGrid_stretchGrid
  profileTimes framingLabel atTime)
open CobordismProgram.Collar (HasCollar)
open Relation (TransGen)
open scoped Matrix unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

/-- **Standard data across the wall are straight data in the hyperplane**, with the same
families on the wall. -/
theorem IsWallLine.wallStraightFamily_straightData {P : Type} [TopologicalSpace P]
    [CompactSpace P] [T2Space P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}
    {X : LineData P k m p} (hX : IsWallLine X) (h : IsLineData X)
    (hrows : X.rows = timedRows X.framing) (hform : X.form = modelForm X.framing (p : ℕ))
    (hlabel : ∀ s, X.label s = frameLabel (X.framing s))
    (hs : IsStraightBirth ((p : ℕ) + 1) X.grid X.profile X.left X.right) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    wallStraightFamily g (X := X.straightData hs) (hX.framing_last h) = hX.family h g := by
  have hone : ∀ s, lineWallFactor X s = 1 := fun s ↦ by
    change Real.sqrt (X.form s (normalVec j) (normalVec j)) = 1
    rw [hform, modelForm_normalVec (hX.framing_last h)]
    simp [normalVec]
  refine CobordismGeneral.Sites.labelled_congr_point
    ((isWallModel_straightData (X := X.straightData hs) (hX.framing_last h)).isPlaced
      (X.straightData hs).isProfileModel)
    (tag := fun _ ↦ framingLabel X.framing)
    (fun _ ↦ (framingLabel X.framing).continuous.continuousOn) g
    (hX.isPlaced h) (tag' := fun _ q ↦ X.label q.2)
    (fun _ ↦ (X.label.continuous.comp continuous_snd).continuousOn) g (Equiv.refl _)
    (fun _ ↦ rfl)
    (fun _ u s ↦ ?_) rfl (fun _ u s _ ↦ ?_) (fun _ _ _ _ ↦ rfl) fun _ _ s _ ↦ hlabel (g s)
  · change profileTimes X.rows _ X.form (u, g s) ∈ X.grid.span (g s) ↔ _
    rw [hrows, hform]
    exact Iff.rfl
  · change inclLinear (j + 1 + 1) (j + 1 + 1 + 1)
        (Collar.markPositions (lineWallFactor X) (u, g s),
          profileTimes X.rows _ X.form (u, g s)) =
      inclLinear (j + 1 + 1) (j + 1 + 1 + 1)
        (Collar.markPositions (fun _ ↦ (1 : ℝ)) (u, g s), _)
    rw [hrows, hform]
    simp only [Collar.markPositions, wallPosition, hone]
    rfl

variable {j : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)}

/-- A star with its fold on the wall as a member of the star part. -/
def axisStar {L : SimplexCategoryᵒᵖ} (x : (foldStarPart p d : SSet.{0}).obj L) :
    (axisStarPart p d : SSet.{0}).obj L :=
  ⟨x.1, x.2.1.1⟩

variable {Y : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
    LineData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card p}
  (hY : IsLineFamily Y)
  (hW : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    IsWallLine (Y (axisStar x)))

/-- The families on the wall of line data across it. -/
def wallLineValues : FoldValues p d :=
  fun L x ↦ (hW x).family (hY.line _) (a := L.unop) (ContinuousMap.id _)

section Stage

variable {Z : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
    LineData (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card p}
  (hZ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L), IsLineData (Z x))
  (hZW : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    IsWallLine (Z (axisStar x)))
  (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (axisStarPart p d : SSet.{0}).obj L),
    Z ((axisStarPart p d : SSet.{0}).map f x) =
      (Z x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)))

/-- The deformation by a stage across the wall. -/
def wallLineSweep :
    Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := (hZW x).family (hZ _) (a := ⦋b⦌) w
  map_value _ x b c α w := ((hZW x).family_comp_map (hZ _) (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map _ _ f x b w :=
    (((hZW x).comap _).family_congr ((hZ (axisStar x)).comap _)
      (hZW ((foldStarPart p d : SSet.{0}).map f x)) (hZ _) (hface f (axisStar x))
        (a := ⦋b⦌) w).trans ((hZW x).family_comap (hZ _) _ w)

include hY hface hZW in
/-- **A stage across the wall is a link**: data over a time which agree on faces and have the
profile and the last two intervals of natural line data. -/
theorem foldLink_lineStage
    (hμ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
      (Z x).profile = fun z ↦ (Y x).profile (z.1, z.2.1))
    (hD : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
      lastTwoGrid (Z x).grid = (lastTwoGrid (Y x).grid).comap ContinuousMap.fst) :
    FoldLink
      (fun L x ↦ ((hZW x).comap (atTime 0)).family ((hZ _).comap (atTime 0)) (a := L.unop)
        (ContinuousMap.id _) : FoldValues p d)
      fun L x ↦ ((hZW x).comap (atTime 1)).family ((hZ _).comap (atTime 1)) (a := L.unop)
        (ContinuousMap.id _) := by
  refine ⟨wallLineSweep hZ hZW hface, keepsFoldClasses_of_charts fun L x C b w ↦ ?_,
    fun L x ↦ ((hZW x).family_comap (hZ _) (atTime 0) (a := L.unop) (ContinuousMap.id _)).symm,
    fun L x ↦ ((hZW x).family_comap (hZ _) (atTime 1) (a := L.unop) (ContinuousMap.id _)).symm⟩
  obtain ⟨C', hf, hμ', hwall, hdata⟩ := (hZW x).exists_birthChart (hZ _) (a := ⦋b⦌) w
  refine ⟨hdata, (hZW x).hasCollar_family (hZ _) w, hwall, C', fun s ↦ ?_⟩
  set y : (axisStarPart p d : SSet.{0}).obj L := axisStar x
  have e : (fun Z₀ ↦ C'.profile (Z₀, s)) = fun Z₀ ↦ (Y y).profile (Z₀, (w s).1) :=
    funext fun Z₀ ↦ (hμ' (Z₀, s)).trans (congrFun (hμ y) (Z₀, w s))
  have hset : C'.foldSet s = spanFold (lastTwoGrid (Y y).grid) (Y y).profile (w s).1 := by
    rw [hf, hD, hμ]
    rfl
  refine ⟨fun hno X hX ↦ ?_, fun ⟨X, hX, hd⟩ ↦ ?_⟩
  · have hX' : X ∈ spanFold (lastTwoGrid (Y y).grid) (Y y).profile (w s).1 := hset ▸ hX
    exact ((congrArg (fun F ↦ deriv F X) e).trans_ne (hY.rise y (w s).1 (fun T hT ↦
      ((C.deriv_profile_eq (starChart y) ((starChart y).fold_congr C hT).1).trans_ne
        (hno T ((starChart y).fold_congr C hT).1) :)) X hX') :)
  · obtain ⟨X₀, hX₀, hd'⟩ := hY.fall y (w s).1 ⟨X, (C.fold_congr (starChart y) hX).1,
      (C.deriv_profile_eq (starChart y) hX).trans_lt hd⟩
    exact ⟨X₀, hset ▸ hX₀, (congrArg (fun F ↦ deriv F X₀) e).trans_lt hd'⟩

end Stage

/-- **Growing, raising, following, straightening and normalising prolong a path of links** from
the families of line data across the wall to those of their normalised data. -/
theorem transGen_wallNormalised
    (h : TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d) (wallLineValues hY hW)) :
    TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d) fun L x ↦
      (((hW x).isWallLine_normalising (hY.line _)).comap (atTime 1)).family
        ((hY.line _).isLineData_normalising.comap (atTime 1)) (a := L.unop)
          (ContinuousMap.id _) := by
  have hG := foldLink_lineStage hY (fun _ x ↦ (hY.line x).isLineData_growing)
    (fun _ x ↦ (hW x).isWallLine_growing (hY.line _))
    (hY.stage_face (S := fun _ _ h ↦ h.growing) fun _ _ _ _ h h' ↦ h.growing_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_growingRate
  have hR := foldLink_lineStage hY (fun _ x ↦ (hY.line x).isLineData_raising)
    (fun _ x ↦ (hW x).isWallLine_raising (hY.line _))
    (hY.stage_face (S := fun _ _ h ↦ h.raising) fun _ _ _ _ h h' ↦ h.raising_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_farRate_comp
  have hF := foldLink_lineStage hY (fun _ x ↦ (hY.line x).isLineData_following)
    (fun _ x ↦ (hW x).isWallLine_following (hY.line _))
    (hY.stage_face (S := fun _ _ h ↦ h.following) fun _ _ _ _ h h' ↦ h.following_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_farRate_comp
  have hS := foldLink_lineStage hY (fun _ x ↦ (hY.line x).isLineData_straightening)
    (fun _ x ↦ (hW x).isWallLine_straightening (hY.line _))
    (hY.stage_face (S := fun _ _ h ↦ h.straightening) fun _ _ _ _ h h' ↦
      h.straightening_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_farRate_comp
  have hN := foldLink_lineStage hY (fun _ x ↦ (hY.line x).isLineData_normalising)
    (fun _ x ↦ (hW x).isWallLine_normalising (hY.line _))
    (hY.stage_face (S := fun _ _ h ↦ h.normalising) fun _ _ _ _ h h' ↦ h.normalising_comap _ h')
    (fun _ _ ↦ rfl) fun _ x ↦ lastTwoGrid_stretchGrid _ (hY.line x).one_le_farRate_comp
  have e₀ : (fun L x ↦ (((hW x).isWallLine_growing (hY.line _)).comap (atTime 0)).family
      ((hY.line _).isLineData_growing.comap (atTime 0)) (a := L.unop) (ContinuousMap.id _) :
      FoldValues p d) = wallLineValues hY hW :=
    funext fun L ↦ funext fun x ↦
      (hW x).family_congr _ _ _ (hY.line (axisStar x)).growing_start _
  rw [← e₀] at h
  have h₁ := h.tail hG
  rw [show (fun L x ↦ (((hW x).isWallLine_growing (hY.line _)).comap (atTime 1)).family
      ((hY.line _).isLineData_growing.comap (atTime 1)) (a := L.unop) (ContinuousMap.id _) :
      FoldValues p d) = _ from funext fun L ↦ funext fun x ↦
      ((((hW x).isWallLine_growing (hY.line _)).comap _).family_congr _
        (((hW x).isWallLine_raising (hY.line _)).comap (atTime 0))
        ((hY.line _).isLineData_raising.comap (atTime 0))
        (hY.line (axisStar x)).raising_start _).symm] at h₁
  have h₂ := h₁.tail hR
  rw [show (fun L x ↦ (((hW x).isWallLine_raising (hY.line _)).comap (atTime 1)).family
      ((hY.line _).isLineData_raising.comap (atTime 1)) (a := L.unop) (ContinuousMap.id _) :
      FoldValues p d) = _ from funext fun L ↦ funext fun x ↦
      ((((hW x).isWallLine_raising (hY.line _)).comap _).family_congr _
        (((hW x).isWallLine_following (hY.line _)).comap (atTime 0))
        ((hY.line _).isLineData_following.comap (atTime 0))
        (hY.line (axisStar x)).following_start _).symm] at h₂
  have h₃ := h₂.tail hF
  rw [show (fun L x ↦ (((hW x).isWallLine_following (hY.line _)).comap (atTime 1)).family
      ((hY.line _).isLineData_following.comap (atTime 1)) (a := L.unop) (ContinuousMap.id _) :
      FoldValues p d) = _ from funext fun L ↦ funext fun x ↦
      ((((hW x).isWallLine_following (hY.line _)).comap _).family_congr _
        (((hW x).isWallLine_straightening (hY.line _)).comap (atTime 0))
        ((hY.line _).isLineData_straightening.comap (atTime 0))
        (hY.line (axisStar x)).straightening_start _).symm] at h₃
  have h₄ := h₃.tail hS
  rw [show (fun L x ↦ (((hW x).isWallLine_straightening (hY.line _)).comap (atTime 1)).family
      ((hY.line _).isLineData_straightening.comap (atTime 1)) (a := L.unop) (ContinuousMap.id _) :
      FoldValues p d) = _ from funext fun L ↦ funext fun x ↦
      ((((hW x).isWallLine_straightening (hY.line _)).comap _).family_congr _
        (((hW x).isWallLine_normalising (hY.line _)).comap (atTime 0))
        ((hY.line _).isLineData_normalising.comap (atTime 0))
        (hY.line (axisStar x)).normalising_start _).symm] at h₄
  exact h₄.tail hN

include hY in
/-- **A path of links to the families of line data across the wall gives a straightening** of the
stars with their fold on the wall. -/
theorem exists_isFoldStraightening_of_wallLine
    (h : TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d) (wallLineValues hY hW)) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
        Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d))
      (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (foldStarPart p d : SSet.{0}).obj L →
        StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
          (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)),
      IsFoldStraightening H T := by
  have hwall : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
      IsWallLine ((hY.line (axisStar x)).normalising.comap (atTime 1)) :=
    fun _ x ↦ ((hW x).isWallLine_normalising (hY.line _)).comap _
  have hfin : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
      IsLineData ((hY.line (axisStar x)).normalising.comap (atTime 1)) :=
    fun _ x ↦ (hY.line _).isLineData_normalising.comap _
  have hnat : StraightData.IsNatural fun L (x : (foldStarPart p d : SSet.{0}).obj L) ↦
      ((hY.line (axisStar x)).normalising.comap (atTime 1)).straightData
        (hY.line _).isStraightBirth_normalising :=
    LineData.isNatural_straightData _ fun L L' f x ↦ by
      rw [show axisStar ((foldStarPart p d : SSet.{0}).map f x) =
          (axisStarPart p d : SSet.{0}).map f (axisStar x) from rfl,
        hY.stage_face (S := fun _ _ h ↦ h.normalising)
          (fun _ _ _ _ h h' ↦ h.normalising_comap _ h') f (axisStar x)]
      rfl
  obtain ⟨n, H, hH⟩ := exists_isFoldStraightening_of_transGen
    (transGen_wallNormalised hY hW h) hnat (fun _ x ↦ (hwall x).framing_last (hfin x))
    (fun _ x s b ↦ (hfin x).orth_last (hY.line _).normalising_finish.1
      (hY.line _).normalising_finish.2.1 (hY.line _).normalising_finish.2.2 s b)
    fun L x ↦ ((hwall x).wallStraightFamily_straightData (hfin x)
      (hY.line _).normalising_finish.1 (hY.line _).normalising_finish.2.1
      (hY.line _).normalising_finish.2.2 (hY.line _).isStraightBirth_normalising
      (ContinuousMap.id _)).symm
  exact ⟨n, H, _, hH⟩

end CobordismProgram.Transfer
