import Canon.CobordismGeneral.Generation.Proofs.Legs.OldLeg
import Canon.CobordismProgram.Wall.Proofs.Models.StarPositions
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarStraightening

/-!
# The stars without critical points along the wall

Straight data with framings in the hyperplane of the wall and orthogonal last vectors give, with
the positions of the wall, collared stars with their fold on the wall, which have no critical
point exactly when the fold rises.  So a straightening of these stars followed by the tilt of its
data deforms them into those without critical points and keeps those.  The other collared stars
with all centres on the wall have no critical point, so the inclusion of those without is a weak
equivalence.

## Main definitions

* `CobordismProgram.Transfer.wallTiltSweep`: the tilts with the positions of the wall.

## Main results

* `CobordismProgram.Transfer.wallStraightFamily_mem_foldStarPart`: the class of the families.
* `CobordismProgram.Transfer.IsFoldStraightening.isWeakEquivalence_inf_filtration_zero`: the old
  leg of a step along the wall.
-/

open CategoryTheory Simplicial Opposite Set Function Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open CobordismGeneral (labelType CriticalData HasCriticalPointsIn)
open CobordismGeneral.Generation (StraightData BirthChart filtration lastTwoGrid
  frameProjection_eq_sum starPart_inf_filtration)
open CobordismProgram.Collar (collarSub wallOfMark wallOfMark_markPoint
  isSmoothAlongFibres_wallOfMark isRepositioned_reposition)
open scoped Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

section Data

variable {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] {j m : ℕ}
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)} {X : StraightData P k m ((p : ℕ) + 1)}
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) (h : IsInHyperplane X)
  (horth : ∀ s, ∀ b : Fin (p : ℕ),
    (X.framing (g s)).1 b.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last (p : ℕ)) = 0)

include horth in
/-- **The families have charts of stars with the folds of the data**, their fold on the wall, and
at the births the slope of the data. -/
theorem exists_birthChart_wallStraightFamily :
    ∃ C : BirthChart p (Relative.AxisData p) (wallStraightFamily g h),
      (∀ s, C.foldSet s = spanFold (lastTwoGrid X.grid) X.profile (g s)) ∧
      (∀ z, C.profile z = X.profile (z.1, g z.2)) ∧
      FoldOnWall (wallStraightFamily g h) ∧
      HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) (wallStraightFamily g h) := by
  let C₀ := X.birthChart g horth
  have hR := isRepositioned_reposition X.isProfileModel.isPlaced
    ((isWallModel_straightData h).isPlaced X.isProfileModel)
    (tag := fun _ ↦ CobordismGeneral.Generation.framingLabel X.framing)
    (fun _ ↦ (CobordismGeneral.Generation.framingLabel X.framing).continuous.continuousOn) g
    (i := (0 : Fin 1)) (fun l ↦ Subsingleton.elim (α := Fin 1) l 0)
    (G := wallOfMark (d := j + 1) fun _ ↦ (1 : ℝ))
    (O := {z | Real.cos (z.1.1 (Fin.last (j + 1)).succ) ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const)
    (isSmoothAlongFibres_wallOfMark continuous_const)
    (fun q _ ↦ ⟨by simp [Patches.markPoint, (Real.cos_arctan_pos _).ne'],
      (wallOfMark_markPoint _ q.1 _ q.2).symm⟩) C₀.isPatch
  refine ⟨hR.birthChart C₀, X.foldSet_birthChart g horth,
    fun z ↦ congrFun (X.profile_birthChart g horth) z,
    (foldOnWall_iff (hR.birthChart C₀)).2 fun s Y _ ↦ ?_,
    hR.hasCriticalPointsIn C₀
      ((CobordismGeneral.Generation.isOpenCondition_isAllowed _).isKernelDetermined.and
        (CobordismGeneral.Generation.isKernelDetermined_isBirthSlope _))
      (X.hasCriticalPointsIn_isBirthSlope g horth)⟩
  -- the axis is in the span of the framing, so in the hyperplane
  have haxis : X.birthCoords g s (Pi.single p Y) (Fin.last (j + 1)) = 0 := by
    rw [← X.frameProjection_birthCoords g (w := Pi.single p Y) fun i hi ↦
      Pi.single_eq_of_ne hi.ne' _, frameProjection_eq_sum]
    simp [Finset.sum_apply, h (g s)]
  show (inclPoint (j + 1 + 1 + 1) ((wallOfMark (d := j + 1) (fun _ ↦ (1 : ℝ))
      (projLinear (j + 1 + 1) (j + 1 + 1 + 1) (inclLinear (j + 1 + 1) (j + 1 + 1 + 1)
        (X.birthMap g (CobordismGeneral.Generation.axisLine p (Y, s), s))), g s),
      (X.birthMap g (CobordismGeneral.Generation.axisLine p (Y, s), s)).2), s)).1.1 0 = 0
  rw [inclPoint_eq, projLinear_inclLinear]
  simp only [StraightData.birthMap, wallOfMark_markPoint, CobordismGeneral.Sites.inclLinear_fst,
    CobordismGeneral.Generation.axisLine]
  simp [haxis, Collar.markPositions_zero]

end Data

section Index

variable {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] {j : ℕ} {p : Fin (j + 2)}
  {d : Local.Index (j + 2)} {a : SimplexCategory}
  {X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)}
  (g : C(Canon.TopologicalSimplex a.len, P)) (h : IsInHyperplane X)
  (horth : ∀ s, ∀ b : Fin (p : ℕ),
    (X.framing (g s)).1 b.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last (p : ℕ)) = 0)
include horth

/-- **Their class**: collared stars with their fold on the wall. -/
theorem wallStraightFamily_mem_foldStarPart :
    wallStraightFamily g h ∈ (foldStarPart p d).obj (op a) := by
  obtain ⟨C, -, -, hfold, hdata⟩ := exists_birthChart_wallStraightFamily g h horth
  exact ⟨⟨⟨⟨C⟩, hdata⟩, hasCollar_wallStraightFamily g h, centresOnWall_of_foldOnWall hfold⟩,
    hfold⟩

/-- **They have no critical point exactly when the fold rises.** -/
theorem wallStraightFamily_mem_filtration_zero_iff :
    wallStraightFamily g h ∈ ((filtration (j + 1) 0).set d).obj (op a) ↔
      ∀ s, ∀ x ∈ Icc (X.left (g s)) (X.right (g s)),
        0 < deriv (fun x ↦ X.profile (x, g s)) x := by
  have hQ : ∀ J, Relative.AxisData p J → J.IsAllowed ((p : ℕ) + 1) := fun _ hJ ↦ hJ.1
  -- in the star part the first class is the class before the step, read on the fold
  have key : ∀ z : ((fieldBord (labelType (j + 2))).obj d).obj (op a),
      z ∈ (CobordismGeneral.Generation.starPart p (Relative.AxisData p) d).obj (op a) →
        (z ∈ ((filtration (j + 1) 0).set d).obj (op a) ↔
          z ∈ ((filtration (j + 1) ((p : ℕ) + 1)).set d).obj (op a)) := fun z hz ↦
    ⟨fun hz0 ↦ CobordismGeneral.Generation.monotone_filtration (Nat.zero_le _) z hz0,
      fun hold ↦ ((starPart_inf_filtration hQ).le (op a) ⟨hz, hold⟩).2⟩
  obtain ⟨C, hC, hμ, hfold, hdata⟩ := exists_birthChart_wallStraightFamily g h horth
  refine (key _ ⟨⟨C⟩, hdata⟩).trans (Iff.trans ?_
    ((key _ (X.family_mem_starPart g horth)).symm.trans (X.mem_filtration_zero_iff g)))
  refine (C.hasCriticalPointsIn_old_iff hQ).trans (Iff.trans ?_
    ((X.birthChart g horth).hasCriticalPointsIn_old_iff hQ).symm)
  refine forall_congr' fun z ↦ imp_congr ?_ ?_
  · exact (Set.ext_iff.1 (hC z.2) z.1).trans
      (Set.ext_iff.1 (X.foldSet_birthChart g horth z.2) z.1).symm
  · rw [funext hμ, X.profile_birthChart g horth]

end Index

/-! ### The tilt -/

variable {j n : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)} {K : SSet.{0}}
  {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → StraightData (Canon.TopologicalSimplex L.unop.len)
    (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)}
  (hT : StraightData.IsNatural T)
  (hhyp : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsInHyperplane (T x))

/-- The tilts of natural data in the hyperplane, with the positions of the wall. -/
def wallTiltSweep : Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := wallStraightFamily (a := ⦋b⦌) w (hhyp x).tilt
  map_value _ x b _ α w := (wallStraightFamily_comp_map (a := ⦋b⦌) w (hhyp x).tilt α).symm
  value_map L L' f x b w := by
    refine wallStraightFamily_congr _ _ _ _ (hT.colour f x) ?_ (fun u s ↦ ?_) fun s ↦ ?_
    · exact congrArg (fun D ↦ D.grid w) ((T x).straight.tiltGrid_comap (T (K.map f x)).straight
        (Canon.TopologicalSimplex.map f.unop) (hT.grid f x) (hT.profile f x) (hT.left f x)
        (hT.right f x))
    · exact ((T x).straight.fold.tilt_comap (T (K.map f x)).straight.fold
        (Canon.TopologicalSimplex.map f.unop) (hT.profile f x) (hT.left f x) (hT.right f x) u
        (w s)).symm
    · exact (hT.framing f x (w s).1).symm

/-- It starts at the families of the data. -/
theorem wallTiltSweep_zero {L : SimplexCategoryᵒᵖ} (x : K.obj L) :
    (wallTiltSweep hT hhyp).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      wallStraightFamily (a := L.unop) (ContinuousMap.id _) (hhyp x) :=
  wallStraightFamily_congr _ _ (hhyp x).tilt (hhyp x) rfl
    (congrArg (fun D ↦ D.grid (ContinuousMap.id _)) (T x).straight.tiltGrid_zero)
    (fun u s ↦ ((T x).straight.fold.tilt_zero u s).symm) fun _ ↦ rfl

/-! ### The old leg -/

variable {H : Fin (n + 1) →
    Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)}
  {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (foldStarPart p d : SSet.{0}).obj L →
    StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)}

namespace IsFoldStraightening

variable (h : IsFoldStraightening H T)
include h

/-- Tilted data stay collared stars with their fold on the wall. -/
theorem tilt_mem_foldStarPart {L : SimplexCategoryᵒᵖ} (x : (foldStarPart p d : SSet.{0}).obj L)
    {b : ℕ}
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    (wallTiltSweep h.natural h.hyperplane).value x w ∈ (foldStarPart p d).obj (op ⦋b⦌) :=
  wallStraightFamily_mem_foldStarPart (a := ⦋b⦌) w (h.hyperplane x).tilt fun s i ↦
    h.orth x (w s).1 i

/-- **The stars with their fold on the wall and without critical points.** -/
theorem isWeakEquivalence_foldStarPart_inf :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show foldStarPart p d ⊓ (filtration (j + 1) 0).set d ≤ foldStarPart p d from
        inf_le_left)) := by
  refine Sweep.isWeakEquivalence_homOfLE_of_sweeps inf_le_left
    (Fin.snoc H (wallTiltSweep h.natural h.hyperplane)) (fun l L x b w ↦ ?_)
    (fun l L x hx b w ↦ ?_) (fun L x ↦ ?_) (fun l L x ↦ ?_) fun L x ↦ ?_
  · cases l using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact h.tilt_mem_foldStarPart x w
    | cast l => rw [Fin.snoc_castSucc]; exact (h.keeps l).star x w
  · cases l using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      refine ⟨h.tilt_mem_foldStarPart x w, (wallStraightFamily_mem_filtration_zero_iff
        (a := ⦋b⦌) w (h.hyperplane x).tilt fun s i ↦ h.orth x (w s).1 i).2 fun s _ hy ↦ ?_⟩
      have hend := (h.keeps (Fin.last n)).old x hx.2 (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
      rw [h.finish x] at hend
      exact (T x).deriv_tilt_profile_pos (w s) (Or.inr ((wallStraightFamily_mem_filtration_zero_iff
        (a := L.unop) (ContinuousMap.id _) (h.hyperplane x) fun s i ↦ h.orth x s i).1 hend
          (w s).1)) hy
    | cast l =>
      rw [Fin.snoc_castSucc]
      exact ⟨(h.keeps l).star x w, (h.keeps l).old x hx.2 w⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    exact h.start x
  · cases l using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact (wallTiltSweep_zero h.natural h.hyperplane x).trans (h.finish x).symm
    | cast l =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h.link l x
  · rw [Fin.snoc_last]
    exact ⟨h.tilt_mem_foldStarPart x _, (wallStraightFamily_mem_filtration_zero_iff
      (a := L.unop) _ (h.hyperplane x).tilt fun s i ↦ h.orth x s i).2
        fun _ _ hy ↦ (T x).deriv_tilt_profile_pos _ (Or.inl rfl) hy⟩

/-- **The old leg of a step along the wall**: the collared stars with all centres on the wall and
no critical point include into all of them by a weak equivalence. -/
theorem isWeakEquivalence_inf_filtration_zero :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show Relative.wallStarPart p (collarSub (j + 1)) d ⊓ (filtration (j + 1) 0).set d ≤
        Relative.wallStarPart p (collarSub (j + 1)) d from inf_le_left)) :=
  have hle : foldStarPart p d ≤ Relative.wallStarPart p (collarSub (j + 1)) d := inf_le_left
  have sq : SSet.Subcomplex.BicartSq (foldStarPart p d ⊓ (filtration (j + 1) 0).set d)
      (foldStarPart p d)
      (Relative.wallStarPart p (collarSub (j + 1)) d ⊓ (filtration (j + 1) 0).set d)
      (Relative.wallStarPart p (collarSub (j + 1)) d) :=
    { sup_eq := le_antisymm (sup_le hle inf_le_left) (wallStarPart_le_foldStarPart_sup p)
      inf_eq := by rw [← inf_assoc, inf_eq_left.2 hle] }
  h.isWeakEquivalence_foldStarPart_inf.of_isPushout sq.isPushout.flip

end IsFoldStraightening

end CobordismProgram.Transfer
