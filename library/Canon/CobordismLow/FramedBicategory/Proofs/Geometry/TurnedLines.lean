import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Cusps
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CylinderShift
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ObjectsReached
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Rotation
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurnUnique

/-!
# Lines by their numbers of turns

The numbers of turns of turned lines at one framed point add under composition, and on the two
ends of an elbow only their difference counts.

## Main results

* `CobordismLow.FramedBordism.nonempty_turnedLine_comp_iso`: composites of turned lines.
* `CobordismLow.FramedModel.nonempty_stateTurn_comp_iso`,
  `CobordismLow.FramedModel.nonempty_comp_ev_iso`: lines at the elbows.
* `CobordismLow.FramedModel.eq_of_iso_stateTurn`: states are classified by their turns.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedBordism

variable {X X' Y Y' : FramedPoints}

/-- Bordisms with one surface, rotated by angles which differ by whole turns on the curve, have
one surface. -/
theorem toSurface_rotate_congr {M N : FramedBordism X Y} {χ χ' : ℝ × Ambient → ℝ}
    (hs : M.toSurface = N.toSurface) (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ)
    (hχ' : ContDiffOn ℝ ∞ χ' N.curve) (h' : N.IsWholeNearEnds χ')
    (heq : ∀ x ∈ M.curve, IsWholeTurn (χ x - χ' x)) :
    (M.rotate χ hχ h).toSurface = (N.rotate χ' hχ' h').toSurface := by
  refine FramedSurface.ext ?_ (funext fun q ↦ ?_)
  · change M.toSurface.carrier = N.toSurface.carrier
    rw [hs]
  rw [frame_rotate, frame_rotate, ← hs]
  exact recombine_rotation2_congr fun hq ↦ heq _ ((M.mem_curve_iff q).2 hq)

/-- A union of rotations is a rotation of the union by any angle which is that of each summand on
its points. -/
theorem disjUnion_rotate (M : FramedBordism X Y) (N : FramedBordism X' Y')
    {χ χ₁ χ₂ : ℝ × Ambient → ℝ} (h₁c : ContDiffOn ℝ ∞ χ₁ M.curve) (h₁ : M.IsWholeNearEnds χ₁)
    (h₂c : ContDiffOn ℝ ∞ χ₂ N.curve) (h₂ : N.IsWholeNearEnds χ₂)
    (hc : ContDiffOn ℝ ∞ χ (M.disjUnion N).curve) (h : (M.disjUnion N).IsWholeNearEnds χ)
    (e₁ : ∀ x ∈ M.curve, IsWholeTurn (χ (x.1, pointTag 0 x.2) - χ₁ x))
    (e₂ : ∀ x ∈ N.curve, IsWholeTurn (χ (x.1, pointTag 1 x.2) - χ₂ x)) :
    (M.rotate χ₁ h₁c h₁).disjUnion (N.rotate χ₂ h₂c h₂) = (M.disjUnion N).rotate χ hc h := by
  have hlin : ∀ (θ : ℝ) (v : Fin 2 → SurfaceSpace) (i : Fin 2),
      surfaceShift (recombine (rotation2 θ) v i) =
        recombine (rotation2 θ) (fun j ↦ surfaceShift (v j)) i := fun θ v i ↦ by
    simp only [recombine, map_sum, map_smul]
  refine FramedBordism.ext rfl (FramedSurface.ext rfl (funext fun q ↦ ?_))
  by_cases hq : q ∈ (M.disjUnion N).toSurface.carrier
  · rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · refine (frame_disjUnion_left _ _ p).trans (funext fun i ↦ ?_)
      rw [frame_rotate, hlin, frame_rotate,
        show (M.disjUnion N).toSurface.frame (surfaceTag 0 p) =
          fun j ↦ surfaceShift (M.toSurface.frame p j) from frame_disjUnion_left _ _ p,
        show rotation2 (χ (surfaceTag 0 p).2) = rotation2 (χ₁ p.2) from
          rotation2_eq_of_sub (e₁ p.2 ((M.mem_curve_iff p).2 hp))]
    · refine (frame_disjUnion_right _ _ p).trans (funext fun i ↦ ?_)
      rw [frame_rotate, hlin, frame_rotate,
        show (M.disjUnion N).toSurface.frame (surfaceTag 1 p) =
          fun j ↦ surfaceShift (N.toSurface.frame p j) from frame_disjUnion_right _ _ p,
        show rotation2 (χ (surfaceTag 1 p).2) = rotation2 (χ₂ p.2) from
          rotation2_eq_of_sub (e₂ p.2 ((N.mem_curve_iff p).2 hp))]
  · rw [((M.rotate χ₁ h₁c h₁).disjUnion (N.rotate χ₂ h₂c h₂)).toSurface.frame_eq_zero q hq,
      frame_rotate, (M.disjUnion N).toSurface.frame_eq_zero q hq, recombine_zero]

/-- The straight line on a union is the union of the straight lines. -/
theorem cylinder_disjUnion (X Y : FramedPoints) {L : ℝ} (hL : 0 ≤ L) :
    (cylinder X L hL).disjUnion (cylinder Y L hL) = cylinder (X.disjUnion Y) L hL :=
  FramedBordism.ext (max_self L) (FramedPoints.sheet_disjUnion X Y).symm

/-- Lines without turns are straight. -/
theorem turnedLine_zero (Y : FramedPoints) : turnedLine Y 0 = cylinder Y 1 zero_le_one :=
  rotate_eq_self _ _ fun x _ ↦ by simpa [lineTurn] using isWholeTurn_zero

/-- Turned lines which turn no times are isomorphic to the identity. -/
theorem nonempty_turnedLine_zero_iso (Y : FramedPoints) :
    Nonempty (FramedBordism.id Y ≅ turnedLine Y 0) :=
  turnedLine_zero Y ▸ nonempty_id_iso_cylinder Y 1 zero_le_one

/-- The turned lines on a union are the unions of the turned lines. -/
theorem turnedLine_disjUnion (X Y : FramedPoints) (k : ℤ) :
    (turnedLine X k).disjUnion (turnedLine Y k) = turnedLine (X.disjUnion Y) k := by
  have hw : ∀ (Z : FramedPoints) (L : ℝ) (hL : 0 ≤ L), 2 / 3 < L →
      (cylinder Z L hL).IsWholeNearEnds (lineTurn k) := fun Z L hL hL' ↦
    ⟨1 / 3, 2 / 3, by norm_num, hL', fun x _ h ↦ isWholeTurn_lineTurn h⟩
  refine (disjUnion_rotate (χ := lineTurn k) _ _ (contDiff_lineTurn k).contDiffOn
    (hw X 1 zero_le_one (by norm_num)) (contDiff_lineTurn k).contDiffOn
    (hw Y 1 zero_le_one (by norm_num)) (contDiff_lineTurn k).contDiffOn
    ((cylinder_disjUnion X Y zero_le_one).symm ▸ hw _ 1 zero_le_one (by norm_num))
    (fun x _ ↦ by simpa [lineTurn] using isWholeTurn_zero)
    fun x _ ↦ by simpa [lineTurn] using isWholeTurn_zero).trans ?_
  exact FramedBordism.ext (max_self (1 : ℝ)) (toSurface_rotate_congr
    (congrArg toSurface (cylinder_disjUnion X Y zero_le_one)) _ _ _ _
    fun x _ ↦ by simpa using isWholeTurn_zero)

/-- Numbers of turns add. -/
theorem nonempty_turnedLine_comp_iso (Y : FramedPoints) (a b : ℤ) :
    Nonempty ((turnedLine Y a).comp (turnedLine Y b) ≅ turnedLine Y (a + b)) := by
  set C := cylinder Y 2 zero_le_two
  set χ : ℝ × Ambient → ℝ := fun x ↦ lineTurn a x + lineTurn b (x.1 - 1, x.2) with hχd
  have hχ : ContDiff ℝ ∞ χ := (contDiff_lineTurn a).add
    ((contDiff_lineTurn b).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))
  have hw : C.IsWholeNearEnds χ := ⟨1 / 3, 5 / 3, by norm_num, show 5 / 3 < (2 : ℝ) by norm_num,
    fun x _ h ↦ (isWholeTurn_lineTurn (h.imp id fun h ↦ by linarith)).add
      (isWholeTurn_lineTurn (h.imp (fun h ↦ show x.1 - 1 < 1 / 3 by linarith)
        fun h ↦ show 2 / 3 < x.1 - 1 by linarith))⟩
  have hw' : C.IsWholeNearEnds (lineTurn (a + b)) :=
    ⟨1 / 3, 5 / 3, by norm_num, show 5 / 3 < (2 : ℝ) by norm_num,
      fun x _ h ↦ isWholeTurn_lineTurn (h.imp id fun h ↦ by linarith)⟩
  have hs : ((turnedLine Y a).comp (turnedLine Y b)).toSurface =
      (C.rotate χ hχ.contDiffOn hw).toSurface := by
    refine eq_of_agreeOn_univ fun q _ ↦ ?_
    rcases le_or_gt q.2.1 1 with h | h
    · refine ⟨((turnedLine Y a).agreeOn_comp_of_le (turnedLine Y b) q h).1, ?_⟩
      rw [((turnedLine Y a).agreeOn_comp_of_le (turnedLine Y b) q h).2]
      change recombine (rotation2 (lineTurn a q.2)) (Y.sheet.frame q) =
        recombine (rotation2 (χ q.2)) (Y.sheet.frame q)
      simp only [hχd, lineTurn, arcsProgress_of_le (show q.2.1 - 1 ≤ 1 / 3 by linarith), mul_zero,
        add_zero]
    · have he := (turnedLine Y a).agreeOn_comp_of_gt (turnedLine Y b) q h
      refine ⟨he.1.trans ?_, ?_⟩
      · rw [mem_translate]
        exact Iff.rfl
      · rw [he.2, frame_translate]
        change recombine (rotation2 (lineTurn b (q.2.1 - 1, q.2.2))) (Y.sheet.frame q) =
          recombine (rotation2 (χ q.2)) (Y.sheet.frame q)
        refine recombine_rotation2_congr fun _ ↦ ?_
        simp only [hχd]
        rw [sub_add_cancel_right]
        exact (isWholeTurn_lineTurn (Or.inr (by linarith))).neg
  obtain ⟨i⟩ := nonempty_rotate_iso_rotate (M := C) hχ.contDiffOn hw
    (contDiff_lineTurn (a + b)).contDiffOn hw' (a := 1 / 3) (b := 5 / 3) (by norm_num)
    fun x _ h ↦ by
      rcases h with h | h
      · simp only [hχd, lineTurn, arcsProgress_of_le h.le,
          arcsProgress_of_le (show x.1 - 1 ≤ 1 / 3 by linarith), mul_zero, add_zero]
      · simp only [hχd, lineTurn, arcsProgress_of_ge (show 2 / 3 ≤ x.1 by linarith),
          arcsProgress_of_ge (show 2 / 3 ≤ x.1 - 1 by linarith)]
        push_cast
        ring
  exact ⟨FramedTwoCell.shapeIso _ _ hs ≪≫ i ≪≫ FramedTwoCell.shapeIso _ _ rfl⟩

end FramedBordism

namespace FramedModel

open FramedBordism
open FramedPoints (positive negative)

/-- The angle of `a` turns on the line at the origin and `b` on the one at the first axis
point. -/
def pairTurn (a b : ℤ) (x : ℝ × Ambient) : ℝ :=
  lineTurn a x * (1 - Canon.firstCoord x.2) + lineTurn b x * Canon.firstCoord x.2

/-- The angle of the two lines is smooth. -/
theorem contDiff_pairTurn (a b : ℤ) : ContDiff ℝ ∞ (pairTurn a b) :=
  ((contDiff_lineTurn a).mul
    (contDiff_const.sub (Canon.firstCoord.contDiff.comp contDiff_snd))).add
    ((contDiff_lineTurn b).mul (Canon.firstCoord.contDiff.comp contDiff_snd))

/-- On the pair of points the angle is a whole turn near and beyond the ends. -/
theorem isWholeTurn_pairTurn {a b : ℤ} {x : ℝ × Ambient} (hx : x.2 ∈ pairEnd.carrier)
    (h : x.1 < 1 / 3 ∨ 2 / 3 < x.1) : IsWholeTurn (pairTurn a b x) := by
  rcases mem_pairEnd.1 hx with e | e <;>
    simp [pairTurn, e, Canon.firstCoord_firstAxis, isWholeTurn_lineTurn h]

/-- Two turned lines side by side are the pair of straight lines rotated. -/
theorem turnedLine_disjUnion_eq (a b : ℤ) :
    (turnedLine positive a).disjUnion (turnedLine negative b) =
      (cylinder pairEnd 1 zero_le_one).rotate (pairTurn a b) (contDiff_pairTurn a b).contDiffOn
        ⟨1 / 3, 2 / 3, by norm_num, show (2 / 3 : ℝ) < 1 by norm_num,
          fun _ hx h ↦ isWholeTurn_pairTurn hx h⟩ := by
  have hpt : ∀ u : Ambient, u = 0 →
      pointTag 0 u = 0 ∧ Canon.firstCoord (pointTag 1 u) = 1 := fun u hu ↦ by
    subst hu
    refine ⟨by simp [pointTag], ?_⟩
    rw [show pointTag 1 0 = Canon.firstAxis by simp [pointTag, tagAxis, Canon.firstAxis],
      Canon.firstCoord_firstAxis]
  have hw : ∀ (Z : FramedPoints) (k : ℤ),
      (cylinder Z 1 zero_le_one).IsWholeNearEnds (lineTurn k) := fun Z k ↦
    ⟨1 / 3, 2 / 3, by norm_num, show (2 / 3 : ℝ) < 1 by norm_num,
      fun _ _ h ↦ isWholeTurn_lineTurn h⟩
  have he := cylinder_disjUnion positive negative zero_le_one
  refine (disjUnion_rotate (χ := pairTurn a b) _ _ (contDiff_lineTurn a).contDiffOn (hw _ a)
    (contDiff_lineTurn b).contDiffOn (hw _ b) (contDiff_pairTurn a b).contDiffOn
    (he.symm ▸ ⟨1 / 3, 2 / 3, by norm_num, show (2 / 3 : ℝ) < 1 by norm_num,
      fun x hx h ↦ isWholeTurn_pairTurn hx h⟩)
    (fun x hx ↦ ?_) fun x hx ↦ ?_).trans ?_
  · have h0 := (hpt x.2 (Finset.mem_singleton.1 hx)).1
    simpa [pairTurn, h0, lineTurn] using isWholeTurn_zero
  · have h1 := (hpt x.2 (Finset.mem_singleton.1 hx)).2
    simpa [pairTurn, h1, lineTurn] using isWholeTurn_zero
  · exact FramedBordism.ext (max_self (1 : ℝ)) (toSurface_rotate_congr
      (congrArg toSurface he) _ _ _ _ fun x _ ↦ by simpa using isWholeTurn_zero)

/-- Lines after a state add the difference of their turns. -/
theorem nonempty_stateTurn_comp_iso (n a b : ℤ) :
    Nonempty ((stateTurn n).comp ((turnedLine positive a).disjUnion (turnedLine negative b)) ≅
      stateTurn (n + a - b)) := by
  rw [turnedLine_disjUnion_eq]
  set C := coev.comp (cylinder pairEnd 1 zero_le_one)
  have hC : C.toSurface = coev.toSurface := coev.toSurface_comp_cylinder zero_le_one
  have hlate : ∀ x ∈ C.curve, 1 ≤ x.1 → x.2 ∈ pairEnd.carrier := fun x hx h ↦ by
    refine (agreeOn_coev_pairEnd ((0 : ℝ), x) (show 3 / 4 < x.1 by linarith)).1.1 ?_
    exact hC ▸ hx
  set χ : ℝ × Ambient → ℝ := fun x ↦ stateAngle n x + pairTurn a b (x.1 - 1, x.2) with hχd
  have hχ : ContDiff ℝ ∞ χ := (contDiff_stateAngle n).add
    ((contDiff_pairTurn a b).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))
  obtain ⟨u, hu, hnone⟩ := C.exists_pos_of_source_empty rfl
  have hfar : ∀ x ∈ C.curve, (x.1 < u ∨ 5 / 3 < x.1) → 5 / 3 < x.1 := fun x hx h ↦
    h.resolve_left (not_lt.2 (hnone ((0 : ℝ), x) hx))
  have hlen : (5 / 3 : ℝ) < C.length := show 5 / 3 < (1 : ℝ) + 1 by norm_num
  have hw : C.IsWholeNearEnds χ := ⟨u, 5 / 3, hu, hlen, fun x hx h ↦ by
    have h' := hfar x hx h
    have hp := hlate x hx (by linarith)
    refine IsWholeTurn.add ?_ (isWholeTurn_pairTurn hp (Or.inr (show 2 / 3 < x.1 - 1 by linarith)))
    rw [stateAngle_of_ge (show 7 / 8 ≤ x.1 by linarith)]
    rcases mem_pairEnd.1 hp with e | e <;> rw [e]
    · exact ⟨n, by simp⟩
    · exact ⟨0, by simp [Canon.firstCoord_firstAxis]⟩⟩
  set χ' : ℝ × Ambient → ℝ := fun x ↦ stateAngle (n + a - b) x + b * (2 * π)
  have hw' : C.IsWholeNearEnds χ' := ⟨u, 5 / 3, hu, hlen, fun x hx h ↦ by
    have h' := hfar x hx h
    refine IsWholeTurn.add ?_ ⟨b, rfl⟩
    rw [stateAngle_of_ge (show 7 / 8 ≤ x.1 by linarith)]
    rcases mem_pairEnd.1 (hlate x hx (by linarith)) with e | e <;> rw [e]
    · exact ⟨n + a - b, by simp⟩
    · exact ⟨0, by simp [Canon.firstCoord_firstAxis]⟩⟩
  obtain ⟨i⟩ := nonempty_rotate_iso_rotate (M := C) hχ.contDiffOn hw
    (χ' := χ') ((contDiff_stateAngle _).add contDiff_const).contDiffOn hw' hu fun x hx h ↦ by
      have h' := hfar x hx h
      simp only [hχd, χ', pairTurn, lineTurn, arcsProgress_of_ge (show 2 / 3 ≤ x.1 - 1 by linarith),
        stateAngle_of_ge (show 7 / 8 ≤ x.1 by linarith)]
      push_cast
      ring
  refine ⟨FramedTwoCell.shapeIso _ _ (eq_of_agreeOn_univ fun q _ ↦ ?_) ≪≫ i ≪≫
    FramedTwoCell.shapeIso _ _ (toSurface_rotate_congr hC _ _ _ _ fun x _ ↦ ?_)⟩
  · rcases le_or_gt q.2.1 1 with h | h
    · have h1 := (stateTurn n).agreeOn_comp_of_le ((cylinder pairEnd 1 zero_le_one).rotate
        (pairTurn a b) (contDiff_pairTurn a b).contDiffOn ⟨1 / 3, 2 / 3, by norm_num,
          show (2 / 3 : ℝ) < 1 by norm_num, fun _ hx h ↦ isWholeTurn_pairTurn hx h⟩) q h
      refine ⟨h1.1.trans (Set.ext_iff.1 (congrArg FramedSurface.carrier hC) q).symm, ?_⟩
      rw [h1.2, frame_rotate, hC]
      change recombine (rotation2 (stateAngle n q.2)) (coev.toSurface.frame q) = _
      simp only [hχd, pairTurn, lineTurn, arcsProgress_of_le (show q.2.1 - 1 ≤ 1 / 3 by linarith),
        mul_zero, zero_mul, add_zero]
    · have h1 := (stateTurn n).agreeOn_comp_of_gt ((cylinder pairEnd 1 zero_le_one).rotate
        (pairTurn a b) (contDiff_pairTurn a b).contDiffOn ⟨1 / 3, 2 / 3, by norm_num,
          show (2 / 3 : ℝ) < 1 by norm_num, fun _ hx h ↦ isWholeTurn_pairTurn hx h⟩) q h
      have h2 := agreeOn_coev_pairEnd q (show 3 / 4 < q.2.1 by linarith)
      refine ⟨h1.1.trans ?_, ?_⟩
      · rw [mem_translate]
        change q.2.2 ∈ pairEnd.carrier ↔ q ∈ C.toSurface.carrier
        rw [hC]
        exact h2.1.symm
      · rw [h1.2, frame_translate, frame_rotate (M := C), hC, h2.2]
        change recombine (rotation2 (pairTurn a b (q.2.1 - 1, q.2.2))) (pairEnd.sheet.frame q) = _
        refine recombine_rotation2_congr fun hq ↦ ?_
        simp only [hχd]
        rw [sub_add_cancel_right, stateAngle_of_ge (show 7 / 8 ≤ q.2.1 by linarith)]
        rcases mem_pairEnd.1 hq with e | e <;> rw [e]
        · exact ⟨-n, by simp⟩
        · exact ⟨0, by simp [Canon.firstCoord_firstAxis]⟩
  · simp only [χ']
    rw [add_sub_cancel_left]
    exact ⟨b, rfl⟩

/-- Equal turns on both ends slide off the evaluation. -/
theorem nonempty_comp_ev_iso (a : ℤ) :
    Nonempty (((turnedLine positive a).disjUnion (turnedLine negative a)).comp ev ≅ ev) := by
  rw [turnedLine_disjUnion]
  set C := (cylinder pairEnd 1 zero_le_one).comp ev
  obtain ⟨v, hv⟩ := C.exists_le_of_target_empty rfl
  have hw : C.IsWholeNearEnds (lineTurn a) :=
    ⟨1 / 3, 2 / 3, by norm_num, show (2 / 3 : ℝ) < 1 + ev.length by
      linarith [ev.length_nonneg], fun _ _ h ↦ isWholeTurn_lineTurn h⟩
  have hw0 : C.IsWholeNearEnds fun _ ↦ (0 : ℝ) :=
    ⟨1 / 3, 2 / 3, by norm_num, show (2 / 3 : ℝ) < 1 + ev.length by
      linarith [ev.length_nonneg], fun _ _ _ ↦ isWholeTurn_zero⟩
  obtain ⟨i⟩ := nonempty_rotate_iso_rotate (M := C) (contDiff_lineTurn a).contDiffOn hw
    (χ' := fun _ ↦ (0 : ℝ)) contDiffOn_const hw0 (a := 1 / 3) (b := v) (by norm_num)
    fun x hx h ↦ by
      rw [lineTurn, arcsProgress_of_le
        (h.resolve_right (not_lt.2 (hv ((0 : ℝ), x) hx))).le, mul_zero]
  obtain ⟨j⟩ := ev.nonempty_cylinder_comp_iso (L := 1) zero_le_one
  refine ⟨eqToIso ?_ ≪≫ i ≪≫ eqToIso (rotate_eq_self _ _ fun _ _ ↦ isWholeTurn_zero) ≪≫ j⟩
  exact rotate_comp (cylinder pairEnd 1 zero_le_one) ev _ _ _ hw
    (fun x _ _ ↦ by rw [sub_self]; exact isWholeTurn_zero)
    fun x _ h ↦ isWholeTurn_lineTurn (Or.inr (show 2 / 3 < x.1 by
      have h' : (1 : ℝ) < x.1 := h
      linarith))

/-- Turned coevaluations are isomorphic only when they turn equally often. -/
theorem eq_of_iso_stateTurn {n m : ℤ} (e : stateTurn n ≅ stateTurn m) : n = m := by
  refine eq_of_hom_stateTurn e.hom ?_
  have h : (stateTurn n).oriented = (stateTurn m).oriented :=
    (oriented_stateTurn n).trans (oriented_stateTurn m).symm
  let t : (stateTurn n).oriented ≅ (stateTurn n).oriented :=
    (orientedFunctor _ _).mapIso e ≪≫ eqToIso h.symm
  have ht : t.hom = 𝟙 _ := eq_id_of_toSubmanifold_eq FramedPoints.orientedPoints_empty
    orientedPoints_pairEnd (A := (stateTurn n).oriented)
    (B := (Canon.Bord2.Oriented.pointCellData (1 : ℤˣ)).coev) rfl
    (by rw [oriented_stateTurn]; exact toSubmanifold_oriented_coev)
    (fun t ht ↦ @eq_id_of_isIso_coevaluation 1 t ht) t.hom inferInstance
  exact (comp_eqToHom_iff h.symm _ _).1 ht |>.trans (Category.id_comp _)

end FramedModel

end CobordismLow
