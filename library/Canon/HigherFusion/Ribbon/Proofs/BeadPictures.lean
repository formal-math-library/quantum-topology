import Canon.HigherFusion.Ribbon.Proofs.BeadSpace
import Canon.HigherFusion.Ribbon.Proofs.BeadTubes
import Canon.HigherFusion.Ribbon.Proofs.PictureSqueeze
import Canon.HigherFusion.Ribbon.Proofs.ZoneStep

/-!
# Pictures into standard cells and spread tubes with beads

A picture with the rotation `1` into a standard cell, folded onto the cell of one point, is a
framed spread tube, and its gaps and its height give it beads, with zones of width a sixteenth.
A spread tube with beads gives back a picture: the tube within the radius in the gaps, with the
height stepped in the zones.

## Main definitions

* `HigherFusion.IntoSimplex len J p`, `HigherFusion.intoSSet`: the pictures.
* `HigherFusion.intoSpread`, `HigherFusion.spreadInto`: the two maps over the parameters.

## Main results

* `HigherFusion.BeadSpreadSimplex.sliceDeriv_pictureHeight`: the slope of the stepped height.
-/

open CategoryTheory Simplicial Opposite HigherBord Set Filter
open scoped ContDiff Matrix Topology

noncomputable section

namespace HigherFusion

/-- Outside the zones the step is a natural number. -/
theorem exists_zoneStep_eq_natCast {c : ℕ} {w y : ℝ} (hw : 0 < w)
    (hy : ∀ j < c, w ≤ abs (y - ((j : ℝ) + 1 / 2))) : ∃ n ≤ c, zoneStep c w y = n := by
  classical
  have hex : ∃ n, c ≤ n ∨ y ≤ (n : ℝ) + 1 / 2 - w := ⟨c, Or.inl le_rfl⟩
  have hn : Nat.find hex ≤ c := Nat.find_min' hex (Or.inl le_rfl)
  refine ⟨_, hn, zoneStep_eq_natCast hw hn (fun i hi => ?_) fun i hi hic => ?_⟩
  · have h' := Nat.find_min hex hi
    simp only [not_or, not_le] at h'
    rcases le_abs'.1 (hy i (hi.trans_le hn)) with h'' | h'' <;> linarith [h'.2]
  · rcases Nat.find_spec hex with h' | h'
    · omega
    · have := Nat.cast_le (α := ℝ).2 hi
      linarith

/-- The step lies between zero and the number of gaps. -/
theorem zoneStep_mem_Icc (c : ℕ) (w y : ℝ) : zoneStep c w y ∈ Icc (0 : ℝ) c := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.smoothTransition.nonneg _, ?_⟩
  exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => Real.smoothTransition.le_one _).trans_eq
    (by simp)

/-- The zones of the width with the logarithm of eight have the width a sixteenth. -/
theorem zoneWidth_log_eight : zoneWidth (Real.log 8) = 1 / 16 := by
  rw [zoneWidth, Real.exp_log (by norm_num)]
  norm_num

variable {J : Cell} {len : Fin 3 → ℕ} {p q r : ℕ}

/-- A picture with the rotation `1` into a standard cell, from a restriction of a cell. -/
structure IntoSimplex (len : Fin 3 → ℕ) (J : Cell) (p : ℕ) where
  /-- The operator on the parameters. -/
  param : Fin (p + 1) →o Fin (J.dim + 1)
  /-- The picture. -/
  picture : PictureCell.mk (J.restrictParam param) ⟶ PictureCell.mk (Cell.standard len)
  rot_eq : picture.rot = 1

namespace IntoSimplex

/-- Pictures with the same operator, set, map and frames are equal. -/
theorem ext' {a b : IntoSimplex len J p} (h₀ : a.param = b.param)
    (h₁ : a.picture.tube.U = b.picture.tube.U) (h₂ : a.picture.tube.ψ = b.picture.tube.ψ)
    (h₃ : a.picture.frame = b.picture.frame) : a = b := by
  obtain ⟨θ, f, hf⟩ := a
  obtain ⟨θ', g, hg⟩ := b
  subst h₀
  obtain rfl : f = g := Picture.ext (TubeMap.ext (OrderHom.ext _ _ (funext fun i =>
    Subsingleton.elim (α := Fin 1) _ _)) h₁ h₂) (hf.trans hg.symm) h₃
  rfl

/-- The restriction of a picture along an operator. -/
def restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : IntoSimplex len J p) : IntoSimplex len J q where
  param := a.param.comp α
  picture := restrictPictureTo a.param α ≫ a.picture
  rot_eq := (restrictPictureTo_comp a.param α a.picture).2.2.1.trans (by rw [a.rot_eq]; rfl)

/-- The set of a restriction. -/
theorem restrict_U (α : Fin (q + 1) →o Fin (p + 1)) (a : IntoSimplex len J p) :
    (a.restrict α).picture.tube.U = overParam α ⁻¹' a.picture.tube.U :=
  (restrictPictureTo_comp a.param α a.picture).1

/-- The map of a restriction. -/
theorem restrict_ψ (α : Fin (q + 1) →o Fin (p + 1)) (a : IntoSimplex len J p) (x : SpacePoint q) :
    (a.restrict α).picture.tube.ψ x = a.picture.tube.ψ (overParam α x) :=
  (restrictPictureTo_comp a.param α a.picture).2.1 x

/-- The frames of a restriction. -/
theorem restrict_frame (α : Fin (q + 1) →o Fin (p + 1)) (a : IntoSimplex len J p)
    (x : SpacePoint q) : (a.restrict α).picture.frame x = a.picture.frame (overParam α x) :=
  (restrictPictureTo_comp a.param α a.picture).2.2.2 x

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (a : IntoSimplex len J p) : a.restrict OrderHom.id = a :=
  ext' rfl ((a.restrict_U _).trans
      (Set.ext fun x => iff_of_eq (congrArg (· ∈ a.picture.tube.U) (overParam_id x))))
    (funext fun x => (a.restrict_ψ _ x).trans (congrArg _ (overParam_id x)))
    (funext fun x => (a.restrict_frame _ x).trans (congrArg _ (overParam_id x)))

/-- Restriction in two steps is restriction along the composite. -/
theorem restrict_comp (α : Fin (q + 1) →o Fin (p + 1)) (β : Fin (r + 1) →o Fin (q + 1))
    (a : IntoSimplex len J p) : a.restrict (α.comp β) = (a.restrict α).restrict β :=
  ext' rfl
    ((a.restrict_U _).trans (((Set.ext fun (x : SpacePoint r) => iff_of_eq
      (congrArg (· ∈ a.picture.tube.U) (overParam_comp α β x))).trans
        (congrArg (overParam β ⁻¹' ·) (a.restrict_U α)).symm).trans
          ((a.restrict α).restrict_U β).symm))
    (funext fun x => (a.restrict_ψ _ x).trans (((congrArg _ (overParam_comp α β x)).trans
      (a.restrict_ψ α _).symm).trans ((a.restrict α).restrict_ψ β x).symm))
    (funext fun x => (a.restrict_frame _ x).trans (((congrArg _ (overParam_comp α β x)).trans
      (a.restrict_frame α _).symm).trans ((a.restrict α).restrict_frame β x).symm))

/-- The picture folded onto the cell of one point. -/
def fold (a : IntoSimplex len J p) : PictureSimplex J p :=
  ⟨a.param, a.picture ≫ foldPicture len⟩

/-- Folding commutes with restriction. -/
theorem fold_restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : IntoSimplex len J p) :
    (a.restrict α).fold = a.fold.restrict α :=
  congrArg (PictureSimplex.mk (a.param.comp α)) (Category.assoc _ _ _)

/-- The set of the folded picture. -/
theorem fold_U (a : IntoSimplex len J p) : a.fold.picture.tube.U = a.picture.tube.U :=
  Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, a.picture.tube.mapsTo x h⟩⟩

/-- The gap of a point of a picture. -/
theorem exists_inGap (a : IntoSimplex len J p) {x : SpacePoint p}
    (hx : x ∈ a.picture.tube.U) : ∃ σ : GapColour len, InGap σ (a.picture.tube.ψ x) :=
  (mem_tubeSpace_standard.1 (a.picture.tube.mapsTo x hx)).1

/-- The map of the folded picture. -/
theorem fold_ψ (a : IntoSimplex len J p) {x : SpacePoint p} (hx : x ∈ a.picture.tube.U)
    {σ : GapColour len} (hσ : InGap σ (a.picture.tube.ψ x)) :
    a.fold.picture.tube.ψ x = ![a.picture.tube.ψ x 0 - gapCentre σ 0,
      a.picture.tube.ψ x 1 - gapCentre σ 1, -2] :=
  (TubeMap.compMap_of_mem a.picture.tube (foldTube len) (x := x)
    ⟨hx, a.picture.tube.mapsTo x hx⟩).trans
      ((indicator_of_mem (a.picture.tube.mapsTo x hx) _).trans (foldMap_of_inGap hσ))

/-- The frames of the folded picture. -/
theorem fold_frame (a : IntoSimplex len J p) {x : SpacePoint p} (hx : x ∈ a.picture.tube.U)
    (t : unitInterval) : a.fold.picture.frame x t =
      Matrix.diagonal ![1, 1, (t : ℝ)] * a.picture.frame x t :=
  (Picture.compFrame_of_mem a.picture (foldPicture len) (x := x)
    ⟨hx, a.picture.tube.mapsTo x hx⟩ t).trans
      (congrArg (· * a.picture.frame x t) (congrFun (indicator_of_mem
        (s := (Cell.standard len).tubeSpace) (a.picture.tube.mapsTo x hx)
        (fun _ (t : unitInterval) => Matrix.diagonal ![1, 1, (t : ℝ)])) t))

/-- The rows of the derivative of the folded picture. -/
theorem planeRows_fold (a : IntoSimplex len J p) {x : SpacePoint p}
    (hx : x ∈ a.picture.tube.U) :
    planeRows (spaceJacobian a.fold.picture.tube.ψ x) =
      planeRows (spaceJacobian a.picture.tube.ψ x) := by
  have h : spaceJacobian a.fold.picture.tube.ψ x = Matrix.diagonal ![1, 1, 0] *
      spaceJacobian a.picture.tube.ψ x :=
    (TubeMap.spaceJacobian_compMap a.picture.tube (foldTube len) (x := x)
      ⟨hx, a.picture.tube.mapsTo x hx⟩).trans
        (congrArg (· * spaceJacobian a.picture.tube.ψ x)
          (spaceJacobian_foldMap (a.picture.tube.mapsTo x hx)))
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  rw [h, planeRows_apply, planeRows_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

/-- The height of a picture. -/
def height (a : IntoSimplex len J p) : SpacePoint p → ℝ :=
  a.picture.tube.U.indicator fun x => a.picture.tube.ψ x 2 / 4 + 1 / 2

/-- The gap of a picture. -/
def colour (a : IntoSimplex len J p) : SpacePoint p → Option (GapColour len) :=
  colourOn a.picture.tube.U fun x => gapColour (a.picture.tube.ψ x)

/-- The gap at a point of the picture. -/
theorem colour_of_inGap (a : IntoSimplex len J p) {x : SpacePoint p}
    (hx : x ∈ a.picture.tube.U) {σ : GapColour len} (hσ : InGap σ (a.picture.tube.ψ x)) :
    a.colour x = some σ :=
  (colourOn_of_mem _ hx).trans (gapColour_of_inGap hσ)

/-- The derivative of the height. -/
theorem sliceDeriv_height (a : IntoSimplex len J p) {x : SpacePoint p}
    (hx : x ∈ a.picture.tube.U) (v : Fin 3 → ℝ) :
    sliceDeriv a.height x v = (spaceJacobian a.picture.tube.ψ x *ᵥ v) 2 / 4 := by
  have he : (fun y => a.height (y, x.2)) =ᶠ[𝓝 x.1]
      fun y => a.picture.tube.ψ (y, x.2) 2 * 4⁻¹ + 1 / 2 :=
    Filter.eventually_of_mem ((a.picture.tube.isOpen.preimage
      (continuous_id.prodMk continuous_const)).mem_nhds
        (show (x.1, x.2) ∈ a.picture.tube.U from hx)) fun y hy =>
      (indicator_of_mem (show (y, x.2) ∈ a.picture.tube.U from hy) _).trans
        (by rw [div_eq_mul_inv]; rfl)
  have hd := ((hasFDerivAt_pi'.1 (a.picture.tube.differentiableAt_slice hx).hasFDerivAt
    (2 : Fin 3)).mul_const (4⁻¹ : ℝ)).add_const (1 / 2 : ℝ)
  refine (DFunLike.congr_fun ((hd.congr_of_eventuallyEq he).fderiv :) v).trans ?_
  simp [spaceJacobian, LinearMap.toMatrix'_mulVec, div_eq_mul_inv, mul_comm]

/-- A picture into a standard cell as a spread tube with beads. -/
def toBeadSpread (a : IntoSimplex len J p) :
    BeadSpreadSimplex (GapColour len) (len 2) J p where
  toFramedSpreadSimplex := a.fold.toFramedSpread
  rot_eq := ContinuousMap.ext fun s => by
    change (1 : Matrix.rotationGroup 3) * a.picture.rot s = 1
    rw [one_mul, a.rot_eq]
    rfl
  colour := a.colour
  height := a.height
  zoneRate := fun _ _ => Real.log 8
  isBeadTube := by
    let f := a.picture.tube
    have hU : ∀ x, x ∈ a.fold.picture.tube.U ↔ x ∈ f.U := fun x =>
      Set.ext_iff.1 a.fold_U x
    refine ⟨fun x => ?_, fun x hx => ?_,
      fun x hx => indicator_of_notMem (fun h => hx ((hU x).2 h)) _, ?_, contDiff_const,
      fun x hx _ j hj hz => ?_⟩
    · refine Iff.trans ?_ (hU x).symm
      by_cases hx : x ∈ f.U
      · obtain ⟨σ, hσ⟩ := a.exists_inGap hx
        exact iff_of_true (by rw [a.colour_of_inGap hx hσ]; rfl) hx
      · refine iff_of_false ?_ hx
        have hn : a.colour x = none := colourOn_of_notMem _ hx
        rw [hn]
        simp
    · have hx' := (hU x).1 hx
      obtain ⟨σ, hσ⟩ := a.exists_inGap hx'
      have hc : ContinuousAt (fun y => f.ψ y) x :=
        (continuousOn_of_contDiffOn f.smooth).continuousAt (f.isOpen.mem_nhds hx')
      filter_upwards [f.isOpen.mem_nhds hx',
        hc.eventually (eventually_inGap hσ)] with y hy hy'
      rw [a.colour_of_inGap hy hy', a.colour_of_inGap hx' hσ]
    · have hs := ((contDiffOn_pi.1 f.smooth (2 : Fin 3)).div_const 4).add
        (contDiffOn_const (c := (1 / 2 : ℝ)))
      exact (hs.mono fun v hv => (hU _).1 hv).congr
        fun v hv => indicator_of_mem ((hU (spaceRetract v)).1 hv) _
    · have hx' : x ∈ f.U := (hU x).1 hx
      have hh : a.height x = f.ψ x 2 / 4 + 1 / 2 := indicator_of_mem hx' _
      simp only [zoneAt] at hz
      rw [zoneWidth_log_eight, hh] at hz
      have hnr : ¬ (Cell.standard len).InSlab 2 (f.ψ x, ExtSimplex.map f.param x.2) := fun hs => by
        obtain ⟨i, -, hi⟩ := inSlab_two_standard.1 hs
        rw [abs_le] at hz hi
        change -1 ≤ f.ψ x 2 - (4 * (i : ℝ) - 2) ∧ f.ψ x 2 - (4 * (i : ℝ) - 2) ≤ 1 at hi
        rcases le_or_gt i j with h | h
        · have := Nat.cast_le (α := ℝ).2 h
          linarith [hz.1, hi.2]
        · have := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt h)
          push_cast at this
          linarith [hz.2, hi.1]
      refine ⟨fun hs => hnr (f.cut x hx' hs).1, fun t _ => ?_⟩
      have hδ : sliceDeriv a.fold.toFramedSpread.δ x = 0 := fderiv_const_apply _
      have hφ : sliceDeriv a.fold.toFramedSpread.φ x = planeRows (spaceJacobian f.ψ x) :=
        (planeRows_spaceJacobian a.fold.picture.tube hx).symm.trans (a.planeRows_fold hx')
      have hdet : 0 < (spaceJacobian f.ψ x).det :=
        (f.det_nonneg x hx').lt_of_ne fun h => hnr (f.singular x hx' h.symm).1
      have e : (sliceDeriv a.fold.toFramedSpread.φ x - (t • sliceDeriv a.fold.toFramedSpread.δ x
          ).smulRight (a.fold.toFramedSpread.φ x)) = planeRows (spaceJacobian f.ψ x) := by
        rw [hδ, hφ]
        ext v i
        simp
      refine lt_of_lt_of_eq ?_ (congrArg (fun R => sliceDeriv a.height x (rowCross R)) e).symm
      rw [a.sliceDeriv_height hx']
      refine div_pos (lt_of_lt_of_eq hdet ?_) (by norm_num)
      change _ = spaceJacobian f.ψ x 2 ⬝ᵥ _
      rw [← det_frameMatrix, frameMatrix_planeRows]

/-- Pictures as spread tubes with beads restrict. -/
theorem toBeadSpread_restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : IntoSimplex len J p) :
    (a.restrict α).toBeadSpread = a.toBeadSpread.restrict α := by
  refine BeadSpreadSimplex.ext' ((congrArg PictureSimplex.toFramedSpread (a.fold_restrict α)).trans
    (a.fold.toFramedSpread_restrict α)) ?_ ?_ rfl
  · funext x
    change (a.restrict α).colour x = a.colour (overParam α x)
    by_cases hx : overParam α x ∈ a.picture.tube.U
    · obtain ⟨σ, hσ⟩ := a.exists_inGap hx
      exact ((a.restrict α).colour_of_inGap ((Set.ext_iff.1 (a.restrict_U α) x).2 hx)
        ((a.restrict_ψ α x).symm ▸ hσ)).trans (a.colour_of_inGap hx hσ).symm
    · exact (colourOn_of_notMem _ fun h => hx ((Set.ext_iff.1 (a.restrict_U α) x).1 h)).trans
        (colourOn_of_notMem _ hx).symm
  · funext x
    change (a.restrict α).height x = a.height (overParam α x)
    by_cases hx : overParam α x ∈ a.picture.tube.U
    · exact ((indicator_of_mem ((Set.ext_iff.1 (a.restrict_U α) x).2 hx) _).trans
        (congrArg (fun u : Fin 3 → ℝ => u 2 / 4 + 1 / 2) (a.restrict_ψ α x))).trans
          (indicator_of_mem hx (fun x => a.picture.tube.ψ x 2 / 4 + 1 / 2)).symm
    · exact (indicator_of_notMem (fun h => hx ((Set.ext_iff.1 (a.restrict_U α) x).1 h)) _).trans
        (indicator_of_notMem hx (fun x => a.picture.tube.ψ x 2 / 4 + 1 / 2)).symm

end IntoSimplex

namespace BeadSpreadSimplex

variable (a : BeadSpreadSimplex (GapColour len) (len 2) J p)

/-- The height stepped in the zones, in the coordinates of the standard cell. -/
def pictureHeight (x : SpacePoint p) : ℝ :=
  4 * zoneStep (len 2) (zoneWidth (a.zoneLog x)) (a.height x) - 2

/-- Outside the closed zones the stepped height is locally constant, at the middle of an
interval. -/
theorem eventually_pictureHeight_eq {x : SpacePoint p} (hx : x ∈ a.W)
    (h : ∀ j < len 2, zoneWidth (a.zoneLog x) < abs (a.height x - ((j : ℝ) + 1 / 2))) :
    ∀ᶠ y in 𝓝 x, a.pictureHeight y = a.pictureHeight x := by
  have hW := a.isSpreadTube.isOpen.mem_nhds hx
  have hh : ContinuousAt a.height x :=
    (continuousOn_of_contDiffOn a.isBeadTube.smooth_height).continuousAt hW
  have hw : ContinuousAt (fun y => zoneWidth (a.zoneLog y)) x := by
    have hL : ContinuousAt a.zoneLog x :=
      (continuousOn_of_contDiffOn a.isBeadTube.smooth_zone).continuousAt
        ((J.restrictParam a.param).isOpen_box.mem_nhds (a.isSpreadTube.subset hx).1)
    exact ((continuousAt_const.add (Real.continuous_exp.continuousAt.comp hL)).inv₀
      (add_pos (by norm_num : (0 : ℝ) < 8) (Real.exp_pos _)).ne' :)
  have hz : ContinuousAt (fun y => zoneStep (len 2) (zoneWidth (a.zoneLog y)) (a.height y)) x := by
    have := (contDiffAt_zoneStep (c := len 2) (n := (0 : ℕ∞)) (f := Prod.fst) (g := Prod.snd)
      (x := (zoneWidth (a.zoneLog x), a.height x)) contDiffAt_fst contDiffAt_snd
      (zoneWidth_pos _).ne').continuousAt
    exact ContinuousAt.comp (f := fun y => (zoneWidth (a.zoneLog y), a.height y)) this
      (hw.prodMk hh)
  have hev : ∀ᶠ y in 𝓝 x, ∀ j < len 2,
      zoneWidth (a.zoneLog y) < abs (a.height y - ((j : ℝ) + 1 / 2)) :=
    (Filter.eventually_all_finite (Set.finite_Iio (len 2))).2 fun j hj =>
      hw.eventually_lt (hh.sub continuousAt_const).abs (h j hj)
  filter_upwards [hev, hz.eventually (Metric.ball_mem_nhds _ one_pos)] with y hy hd
  obtain ⟨m, -, hm⟩ := exists_zoneStep_eq_natCast (zoneWidth_pos _) fun j hj => (hy j hj).le
  obtain ⟨n, -, hn⟩ := exists_zoneStep_eq_natCast (zoneWidth_pos _) fun j hj => (h j hj).le
  rw [hm, hn, Real.dist_eq] at hd
  have hmn : m = n := by
    by_contra hne
    have : (1 : ℝ) ≤ abs ((m : ℝ) - n) := by
      rcases Nat.lt_or_gt_of_ne hne with h' | h' <;>
      · have := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt h')
        push_cast at this
        rw [le_abs]
        first
          | exact Or.inr (by linarith)
          | exact Or.inl (by linarith)
    linarith
  rw [pictureHeight, pictureHeight, hm, hn, hmn]

/-- In the gaps the slope of the stepped height is that of the height times the slope of the
step. -/
theorem sliceDeriv_pictureHeight_of_not_inSlab {x : SpacePoint p} (hx : x ∈ a.W)
    (hs : ¬ (J.restrictParam a.param).InSlab 2 x) :
    sliceDeriv a.pictureHeight x = (4 * deriv (zoneStep (len 2) (zoneWidth (a.zoneLog x)))
      (a.height x)) • sliceDeriv a.height x := by
  have hxb := (a.isSpreadTube.subset hx).1
  have hdw : HasFDerivAt (fun y => zoneWidth (a.zoneLog (y, x.2)))
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x.1 := by
    have hL := (hasFDerivAt_slice_of_contDiffOn (J.restrictParam a.param).isOpen_box
      a.isBeadTube.smooth_zone hxb).differentiableAt.hasFDerivAt
    have h := ((hasDerivAt_inv (add_pos (by norm_num : (0 : ℝ) < 8) (Real.exp_pos _)).ne'
      ).comp (a.zoneLog x) ((Real.hasDerivAt_exp (a.zoneLog x)).const_add 8)).comp_hasFDerivAt
        x.1 (hL.congr_fderiv (a.isBeadTube.zone_deriv x hxb hs))
    rwa [smul_zero] at h
  have hdh : HasFDerivAt (fun y => a.height (y, x.2)) (sliceDeriv a.height x) x.1 :=
    (hasFDerivAt_slice_of_contDiffOn a.isSpreadTube.isOpen a.isBeadTube.smooth_height
      hx).differentiableAt.hasFDerivAt
  let F : ℝ × ℝ → ℝ := fun z => zoneStep (len 2) z.1 z.2
  have hF : HasFDerivAt F (fderiv ℝ F (zoneWidth (a.zoneLog x), a.height x))
      (zoneWidth (a.zoneLog x), a.height x) :=
    ((contDiffAt_zoneStep (n := (1 : ℕ∞)) contDiffAt_fst contDiffAt_snd
      (zoneWidth_pos _).ne').differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun y => F (zoneWidth (a.zoneLog x), y))
      (fderiv ℝ F (zoneWidth (a.zoneLog x), a.height x) (0, 1)) (a.height x) :=
    hF.comp_hasDerivAt (a.height x)
      ((hasDerivAt_const (a.height x) (zoneWidth (a.zoneLog x))).prodMk (hasDerivAt_id _))
  have hd := ((hF.comp x.1 (hdw.prodMk hdh)).const_mul (4 : ℝ)).sub_const (2 : ℝ)
  refine (hd.fderiv :).trans (ContinuousLinearMap.ext fun v => ?_)
  rw [show deriv (zoneStep (len 2) (zoneWidth (a.zoneLog x))) (a.height x) =
    fderiv ℝ F (zoneWidth (a.zoneLog x), a.height x) (0, 1) from hline.deriv]
  have hv : ((0 : ℝ), sliceDeriv a.height x v) =
      sliceDeriv a.height x v • ((0 : ℝ), (1 : ℝ)) := by simp
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, smul_eq_mul]
  rw [hv, map_smul, smul_eq_mul]
  ring

/-- The stepped height is smooth. -/
theorem contDiffOn_pictureHeight : ContDiffOn ℝ ∞ (fun v => a.pictureHeight (spaceRetract v))
    (spaceRetract ⁻¹' a.W) := by
  have hL := a.isBeadTube.smooth_zone.mono
    fun v (hv : v ∈ spaceRetract ⁻¹' a.W) => (a.isSpreadTube.subset hv).1
  intro v hv
  have hv' : v ∈ spaceRetract ⁻¹' a.W := hv
  have hw : ContDiffWithinAt ℝ ∞ (fun u => zoneWidth (a.zoneLog (spaceRetract u)))
      (spaceRetract ⁻¹' a.W) v :=
    (((contDiffWithinAt_const).add (hL v hv').exp).inv
      (add_pos (by norm_num : (0 : ℝ) < 8) (Real.exp_pos _)).ne')
  exact ((((contDiffAt_zoneStep (n := (⊤ : ℕ∞)) (f := Prod.fst) (g := Prod.snd) contDiffAt_fst
    contDiffAt_snd (zoneWidth_pos _).ne').comp_contDiffWithinAt v
      (f := fun u => (zoneWidth (a.zoneLog (spaceRetract u)), a.height (spaceRetract u)))
        (hw.prodMk (a.isBeadTube.smooth_height v hv'))).const_smul (4 : ℝ)).sub
          contDiffWithinAt_const :)

/-- The slope of the stepped height is that of the height times the slope of the step. -/
theorem sliceDeriv_pictureHeight {x : SpacePoint p} (hx : x ∈ a.inside) :
    sliceDeriv a.pictureHeight x = (4 * deriv (zoneStep (len 2) (zoneWidth (a.zoneLog x)))
      (a.height x)) • sliceDeriv a.height x := by
  by_cases hs : (J.restrictParam a.param).InSlab 2 x
  · have hout : ∀ j < len 2, zoneWidth (a.zoneLog x) < abs (a.height x - ((j : ℝ) + 1 / 2)) :=
      fun j hj => lt_of_not_ge fun hle => (a.isBeadTube.zone x hx.1 hx.2.le j hj hle).1 hs
    rw [deriv_zoneStep_eq_zero (zoneWidth_pos _) fun j hj => (hout j hj).le, mul_zero, zero_smul]
    have hc : Continuous fun y : Fin 3 → ℝ => (y, x.2) := continuous_id.prodMk continuous_const
    have he := (hc.tendsto x.1).eventually (a.eventually_pictureHeight_eq hx.1 hout)
    exact (Filter.EventuallyEq.fderiv_eq (f₁ := fun y => a.pictureHeight (y, x.2))
      (f := fun _ => a.pictureHeight x) he).trans (fderiv_const_apply _)
  · exact a.sliceDeriv_pictureHeight_of_not_inSlab hx.1 hs

/-- The height increases along the rescaled rows in the zones. -/
theorem apply_rowCross_pos {x : SpacePoint p} (hx : x ∈ a.inside) {j : ℕ} (hj : j < len 2)
    (hz : abs (a.height x - ((j : ℝ) + 1 / 2)) ≤ zoneWidth (a.zoneLog x)) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) {R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hR : ∀ v, R v = Real.exp (-(b * a.δ x)) •
      (sliceDeriv a.φ x v - (b * sliceDeriv a.δ x v) • a.φ x)) :
    0 < sliceDeriv a.height x (rowCross R) := by
  obtain rfl : R = Real.exp (-(b * a.δ x)) •
      (sliceDeriv a.φ x - (b • sliceDeriv a.δ x).smulRight (a.φ x)) :=
    ContinuousLinearMap.ext fun v => (hR v).trans (by ext i; simp)
  rw [rowCross_smul, map_smul, smul_eq_mul]
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    ((a.isBeadTube.zone x hx.1 hx.2.le j hj hz).2 b hb)

/-- The stepped height increases along the rescaled rows, and rests outside the zones. -/
theorem sliceDeriv_pictureHeight_rowCross {x : SpacePoint p} (hx : x ∈ a.inside) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) {R : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hR : ∀ v, R v = Real.exp (-(b * a.δ x)) •
      (sliceDeriv a.φ x v - (b * sliceDeriv a.δ x v) • a.φ x)) :
    0 < sliceDeriv a.pictureHeight x (rowCross R) ∨
      sliceDeriv a.pictureHeight x = 0 ∧ RestsAt len (a.pictureHeight x) := by
  rw [a.sliceDeriv_pictureHeight hx]
  by_cases hz : ∃ j < len 2, abs (a.height x - ((j : ℝ) + 1 / 2)) < zoneWidth (a.zoneLog x)
  · obtain ⟨j, hj, hz⟩ := hz
    refine Or.inl ?_
    rw [smul_apply, smul_eq_mul]
    exact mul_pos (mul_pos (by norm_num) (deriv_zoneStep_pos (zoneWidth_pos _) hj hz))
      (a.apply_rowCross_pos hx hj hz.le hb hR)
  · push Not at hz
    obtain ⟨n, hn, hval⟩ := exists_zoneStep_eq_natCast (zoneWidth_pos _) hz
    refine Or.inr ⟨by rw [deriv_zoneStep_eq_zero (zoneWidth_pos _) hz, mul_zero, zero_smul],
      n, hn, ?_⟩
    rw [pictureHeight, hval, sub_self, abs_zero]
    exact zero_le_one

/-- The gaps and the stepped height on the tube within the radius. -/
theorem isGapHeight :
    IsGapHeight len a.isSpreadTube.toTubeMap a.colour a.pictureHeight := by
  have hrows : ∀ x ∈ a.inside, ∀ v,
      planeRows (spaceJacobian a.isSpreadTube.toTubeMap.ψ x) v = Real.exp (-(1 * a.δ x)) •
        (sliceDeriv a.φ x v - (1 * sliceDeriv a.δ x v) • a.φ x) := fun x hx v => funext fun i => by
    rw [planeRows_apply]
    refine (congrFun (a.isSpreadTube.spaceJacobian_rescaledMap hx.1 hx.2 v) i.castSucc).trans ?_
    fin_cases i <;> simp <;> rfl
  have key := fun x (hx : x ∈ a.inside) =>
    a.sliceDeriv_pictureHeight_rowCross hx ⟨zero_le_one, le_rfl⟩ (hrows x hx)
  refine ⟨fun x hx => (a.isBeadTube.isSome_iff x).2 hx.1,
    fun x hx => a.isBeadTube.colour_eventually x hx.1, ?_,
    fun L _ _ => ⟨-2, 4 * (len 2 : ℝ) - 2, by norm_num, by linarith, fun x _ _ => ?_⟩,
    fun x hx => ?_,
    fun x hx h0 => ?_, fun x hx hs => ?_⟩
  · exact a.contDiffOn_pictureHeight.mono fun v hv => hv.1
  · obtain ⟨h₁, h₂⟩ := zoneStep_mem_Icc (len 2) (zoneWidth (a.zoneLog x)) (a.height x)
    change -2 ≤ 4 * _ - 2 ∧ 4 * _ - 2 ≤ _
    constructor <;> linarith
  · rcases key x hx with h | ⟨h, -⟩
    · exact h.le
    · exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L _) h).ge
  · rcases key x hx with h | ⟨h, hr⟩
    · exact absurd h0 h.ne'
    · exact ⟨hr, h⟩
  · have hout : ∀ j < len 2, zoneWidth (a.zoneLog x) ≤ abs (a.height x - ((j : ℝ) + 1 / 2)) :=
      fun j hj => (lt_of_not_ge fun hle => (a.isBeadTube.zone x hx.1 hx.2.le j hj hle).1 hs).le
    obtain ⟨n, hn, hval⟩ := exists_zoneStep_eq_natCast (zoneWidth_pos _) hout
    have hval' : a.pictureHeight x = 4 * (n : ℝ) - 2 := congrArg (fun z => 4 * z - 2) hval
    have h0 : sliceDeriv a.pictureHeight (x : SpacePoint p) = 0 :=
      (a.sliceDeriv_pictureHeight hx).trans
        (by rw [deriv_zoneStep_eq_zero (zoneWidth_pos _) hout, mul_zero, zero_smul])
    exact ⟨⟨n, hn, by rw [hval', sub_self, abs_zero]; exact zero_le_one⟩,
      fun v _ => congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v) h0⟩

/-- The frames of the picture: those of the tube into the point with the slope of the height. -/
def intoFrame : SpacePoint p → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  a.inside.indicator fun x t =>
    addThird (a.pictureFrame x t) (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.pictureHeight x))

/-- The frames frame the tube into the standard cell. -/
theorem isFraming_intoFrame :
    IsFraming (a.isGapHeight.tube : J.restrictParam a.param ⟶ Cell.standard len) a.rot
      a.intoFrame := by
  obtain ⟨-, hcont, h₀, hdet, h₁⟩ := a.toFramedSpreadSimplex.isFraming_pictureFrame
  have he : ∀ x ∈ a.inside, ∀ t, a.intoFrame x t = addThird (a.pictureFrame x t)
      (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.pictureHeight x)) :=
    fun x hx t => congrFun (indicator_of_mem hx _) t
  dsimp only [IsFraming]
  refine ⟨fun x hx t => congrFun (indicator_of_notMem hx _) t, ?_, fun x hx => ?_,
    fun x hx t ht => ?_, fun x hx => ?_⟩
  · refine ContinuousOn.congr ?_ fun z hz => he _ hz.1 _
    have hb : Continuous fun z : SpacePoint p × unitInterval => slideBack 1 (z.2 : ℝ) := by
      unfold slideBack
      fun_prop
    have hs : ContinuousOn (fun x : SpacePoint p => sliceDeriv a.pictureHeight x) a.inside :=
      continuousOn_sliceDeriv a.isSpreadTube.isOpen_inside a.isGapHeight.smooth
    have hs' : ContinuousOn (fun z : SpacePoint p × unitInterval =>
        sliceDeriv a.pictureHeight z.1) (a.inside ×ˢ univ) :=
      hs.comp continuousOn_fst fun (z : SpacePoint p × unitInterval) hz => (Set.mem_prod.1 hz).1
    have hd : ContinuousOn (fun z : SpacePoint p × unitInterval =>
        rowOf (sliceDeriv a.pictureHeight z.1)) (a.inside ×ˢ univ) :=
      continuousOn_pi.2 fun j => hs'.clm_apply continuousOn_const
    have hp : ContinuousOn (fun z : SpacePoint p × unitInterval => a.pictureFrame z.1 z.2)
        (a.inside ×ˢ univ) := hcont
    have hsm : ContinuousOn (fun z : SpacePoint p × unitInterval =>
        slideBack 1 (z.2 : ℝ) • rowOf (sliceDeriv a.pictureHeight z.1)) (a.inside ×ˢ univ) :=
      hb.continuousOn.smul hd
    exact continuous_addThird.comp_continuousOn (f := fun z : SpacePoint p × unitInterval =>
      (a.pictureFrame z.1 z.2, slideBack 1 (z.2 : ℝ) • rowOf (sliceDeriv a.pictureHeight z.1)))
      (hp.prodMk hsm)
  · rw [he x hx, h₀ x hx, Set.Icc.coe_zero, slideBack_start zero_le_one, one_smul, addThird]
    refine Eq.trans ?_ (a.isGapHeight.spaceJacobian_map hx).symm
    refine congrArg _ ?_
    have hrow : spaceJacobian a.isSpreadTube.toTubeMap.ψ x 2 = 0 := funext fun j => by
      have h := congrFun (a.isSpreadTube.spaceJacobian_rescaledMap hx.1 hx.2 (Pi.single j 1)) 2
      simp at h
      exact h
    rw [hrow, zero_add]
    rfl
  · rw [he x hx, det_addThird]
    refine add_pos_of_pos_of_nonneg (hdet x hx t ht) ?_
    rw [smul_dotProduct, rowOf_dotProduct, smul_eq_mul]
    rcases (slideBack_nonneg 1 (t : ℝ)).eq_or_lt with h | h
    · rw [← h, zero_mul]
    refine mul_nonneg h.le ?_
    have hp : a.pictureFrame x t =
        a.slideFrame 1 (slideTime 1 t) ((1 - slideTime 1 t) * t) x t :=
      congrFun (indicator_of_mem hx _) t
    rw [hp, show planeRows (a.slideFrame 1 (slideTime 1 t) ((1 - slideTime 1 t) * t) x t) =
      a.slideRows 1 x t from planeRows_frameMatrix _ _]
    rcases a.sliceDeriv_pictureHeight_rowCross hx
      ⟨slideBack_nonneg 1 (t : ℝ), slideBack_le zero_le_one t.2.1⟩
      (FramedSpreadSimplex.slideRows_of_time_eq_zero (slideTime_eq_zero h) hx.1) with h' | ⟨h', -⟩
    · exact h'.le
    · rw [h']
      exact le_rfl
  · rw [he x hx, Set.Icc.coe_one, slideBack_end, zero_smul, addThird_zero]
    exact h₁ x hx

/-- A spread tube with beads as a picture into the standard cell. -/
def toInto : IntoSimplex len J p where
  param := a.param
  picture := ⟨(a.isGapHeight.tube, a.rot, a.intoFrame), a.isFraming_intoFrame⟩
  rot_eq := a.rot_eq.trans rfl

/-- The stepped height of a restriction. -/
theorem pictureHeight_restrict (α : Fin (q + 1) →o Fin (p + 1)) :
    (a.restrict α).pictureHeight = fun y => a.pictureHeight (overParam α y) :=
  funext fun y => congrArg (fun L => 4 * zoneStep (len 2) (zoneWidth L)
    (a.height (overParam α y)) - 2) (a.zoneLog_restrict α y)

/-- Spread tubes with beads as pictures restrict. -/
theorem toInto_restrict (α : Fin (q + 1) →o Fin (p + 1)) :
    (a.restrict α).toInto = a.toInto.restrict α := by
  refine IntoSimplex.ext' rfl (a.toInto.restrict_U α).symm (funext fun x => ?_)
    (funext fun x => ?_)
  · refine Eq.trans ?_ (a.toInto.restrict_ψ α x).symm
    change gapMap (a.restrict α).isSpreadTube.toTubeMap (a.restrict α).colour
      (a.restrict α).pictureHeight x =
        gapMap a.isSpreadTube.toTubeMap a.colour a.pictureHeight (overParam α x)
    rw [a.pictureHeight_restrict α]
    refine Eq.trans ?_ (indicator_comp_right (s := a.inside) (overParam α) (g := fun x =>
      (![centreOf (a.colour x) 0 + a.isSpreadTube.toTubeMap.ψ x 0,
        centreOf (a.colour x) 1 + a.isSpreadTube.toTubeMap.ψ x 1, a.pictureHeight x] :
          Fin 3 → ℝ)))
    refine congrFun (congrArg (indicator _) (funext fun y => ?_)) x
    have hψ : (a.restrict α).isSpreadTube.toTubeMap.ψ y =
        a.isSpreadTube.toTubeMap.ψ (overParam α y) :=
      indicator_comp_right (g := rescaledMap a.φ a.δ) (s := a.inside) (overParam α)
    rw [hψ]
    rfl
  · refine Eq.trans ?_ (a.toInto.restrict_frame α x).symm
    refine Eq.trans ?_ (indicator_comp_right (s := a.inside) (overParam α)
      (g := fun x (t : unitInterval) => addThird (a.pictureFrame x t)
        (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.pictureHeight x))))
    change (a.restrict α).intoFrame x = _
    unfold intoFrame
    rw [a.pictureHeight_restrict α]
    change (overParam α ⁻¹' a.inside).indicator (fun y (t : unitInterval) =>
      addThird ((a.restrict α).pictureFrame y t)
        (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.pictureHeight (overParam α y)))) x = _
    refine congrFun (congrArg (indicator _) (funext fun y => funext fun t => ?_)) x
    exact congrArg (fun A => addThird A
      (slideBack 1 (t : ℝ) • rowOf (sliceDeriv a.pictureHeight (overParam α y))))
      (congrFun (indicator_comp_right (M := unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
        (s := a.inside) (overParam α)
        (g := fun (x : SpacePoint p) (t : unitInterval) => (a.slideFrame 1 (slideTime 1 (t : ℝ))
          ((1 - slideTime 1 (t : ℝ)) * t) x t : Matrix (Fin 3) (Fin 3) ℝ)) (x := y)) t)

end BeadSpreadSimplex

variable (len J)

/-- The pictures with the rotation `1` into a standard cell, as a simplicial set. -/
def intoSSet : SSet.{0} where
  obj L := IntoSimplex len J L.unop.len
  map f := TypeCat.ofHom (IntoSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact a.restrict_id
  map_comp f g := by
    ext a : 3
    exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom

/-- The operator of a picture. -/
def intoProj : intoSSet J len ⟶ Δ[J.dim] where
  app _ := TypeCat.ofHom fun a => paramSimplex J a.param
  naturality _ _ _ := rfl

/-- Pictures as spread tubes with beads. -/
def intoSpread : intoSSet J len ⟶ beadSpreadSSet (GapColour len) (len 2) J where
  app _ := TypeCat.ofHom IntoSimplex.toBeadSpread
  naturality _ _ f := by
    ext a : 3
    exact IntoSimplex.toBeadSpread_restrict f.unop.toOrderHom a

/-- Spread tubes with beads as pictures. -/
def spreadInto : beadSpreadSSet (GapColour len) (len 2) J ⟶ intoSSet J len where
  app _ := TypeCat.ofHom BeadSpreadSimplex.toInto
  naturality _ _ f := by
    ext a : 3
    exact BeadSpreadSimplex.toInto_restrict a f.unop.toOrderHom

/-- Pictures as spread tubes with beads lie over the same parameters. -/
theorem intoSpread_proj :
    intoSpread J len ≫ beadSpreadProj (GapColour len) (len 2) J = intoProj J len :=
  rfl

/-- Spread tubes with beads as pictures lie over the same parameters. -/
theorem spreadInto_proj :
    spreadInto J len ≫ intoProj J len = beadSpreadProj (GapColour len) (len 2) J :=
  rfl

end HigherFusion

end
