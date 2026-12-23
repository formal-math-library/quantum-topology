import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedReflection
import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedReading
import Canon.CobordismGeneral.Values.Proofs.CounitLink.HandlePath
import Canon.CobordismGeneral.Values.Proofs.Forced.ShiftedForced
import Canon.CobordismGeneral.Values.Proofs.StepPath.PairEnd

/-!
# The raised handle is part of a mirrored configuration

Listing the cuts of the configuration of a pair backwards negates the time before the last.  So the
end of the path of the handle is, in the last two directions, the mirrored reading of the reversed
configuration over the framing with the last vector negated, on the upper right box and the
triangle below it.

## Main results

* `CobordismGeneral.Values.reverse_raisedHandle`: the families agree.
* `CobordismGeneral.Values.toLastTwo_raisedHandle`: **the maps agree.**
* `CobordismGeneral.Values.π₀_mk_toLastTwo_exchangeHandle`: the handle of the exchange is joined
  to the mirrored configuration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Local (insertParam pairIndex vertexMap)
open CobordismLow.Sites (pairGrid pairProfile intervalReading)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

/-- Listing backwards commutes with putting the cube in front. -/
theorem revIndex_map_prefixHom (j : ℕ) {d : Local.Index 2}
    (z : Local.Index.mk 1 (cubePairIndex 0) ⟶ d) :
    (revIndex (cutDir j)).map (prefixHom j z) = prefixHom j ((revIndex (0 : Fin 2)).map z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine Prod.ext (congrArg Prod.fst ih :) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    induction i using Fin.cases with
    | zero =>
      change revMap (cutDir (j + 1)) _ 0 = _
      rw [revMap_of_ne _ _ (by simp [Fin.ext_iff])]
      rfl
    | succ i =>
      refine Eq.trans ?_ (congrFun (congrArg (fun f ↦ f.2.unop) ih) i)
      refine if_congr ⟨fun e ↦ Fin.ext ?_, fun e ↦ Fin.ext ?_⟩ rfl rfl
      all_goals
        have := congrArg Fin.val e
        simp at this ⊢
        omega

/-- The vertices of the direction before the last, listed backwards. -/
theorem cutVertex_rev (j : ℕ) (x : Fin ((cubePairIndex j (cutDir j)).len + 1)) :
    cutVertex j x.rev = (cutVertex j x).rev := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih x

/-- In the direction reversed the vertices are listed backwards. -/
theorem vertexMap_revIndex_self {m : ℕ} (i : Fin m) {k : Fin m → SimplexCategory}
    {d : Local.Index m} (z : Local.Index.mk 1 k ⟶ d) (x : Fin ((d.2.unop i).len + 1)) :
    vertexMap (k := k) (d := d) ((revIndex i).map z) i x = (vertexMap z i x.rev).rev := by
  change (revMap i z.2.unop i).toOrderHom x = _
  rw [revMap_self]
  rfl

/-- In the other directions they are kept. -/
theorem vertexMap_revIndex_of_ne {m : ℕ} {i r : Fin m} (h : r ≠ i) {k : Fin m → SimplexCategory}
    {d : Local.Index m} (z : Local.Index.mk 1 k ⟶ d) (x : Fin ((d.2.unop r).len + 1)) :
    vertexMap (k := k) (d := d) ((revIndex i).map z) r x = vertexMap z r x := by
  change (revMap i z.2.unop r).toOrderHom x = _
  rw [revMap_of_ne _ _ h]
  rfl

variable {j c : ℕ} (hc : c ≤ j + 1) {B : C(I, FramingSpace (c + 2) (j + 3))}
  (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)

/-- On the direction before the last the raised grid is the shifted one listed backwards with the
opposite sign. -/
theorem raisedGrid_cut (v : Fin ((cubePairIndex (j + 1) (cutDir (j + 1))).len + 1)) :
    let E : MovingGrid I fun r : Fin (j + 3) ↦ (cubePairIndex (j + 1) r).len :=
      saddleGrid (linearGrid (grownGrid Unit) (mirroredPairGrid Unit)) (shiftedEdge I) (pairEdge I)
        j;
    -(shiftedGrid (pairGrid I) j).hi (cutDir (j + 1)) v.rev 1 = E.lo (cutDir (j + 1)) v 1 ∧
      -(shiftedGrid (pairGrid I) j).lo (cutDir (j + 1)) v.rev 1 = E.hi (cutDir (j + 1)) v 1 := by
  intro E
  simp only [E, saddleGrid, (shiftedGrid_of_le (pairGrid I) (r := cutDir (j + 1)) (by simp)).1,
    (shiftedGrid_of_le (pairGrid I) (r := cutDir (j + 1)) (by simp)).2,
    if_neg (show ¬((cutDir (j + 1) : Fin (j + 3)) : ℕ) < j by simp),
    if_neg (show ¬((cutDir (j + 1) : Fin (j + 3)) : ℕ) = j by simp),
    (prefixGrid_cutVertex _ (j + 1) _).1, (prefixGrid_cutVertex _ (j + 1) _).2, cutVertex_rev]
  rw [(linearGrid_raise_row 1 _).1, (linearGrid_raise_row 1 _).2]
  generalize cutVertex (j + 1) v = w
  fin_cases w <;> norm_num [pairGrid, Sites.Exchange.boxGrid, Fin.rev]

/-- In the other directions it is the shifted one. -/
theorem raisedGrid_of_ne {r : Fin (j + 3)} (hr : r ≠ cutDir (j + 1))
    (x : Fin ((cubePairIndex (j + 1) r).len + 1)) :
    let E : MovingGrid I fun r : Fin (j + 3) ↦ (cubePairIndex (j + 1) r).len :=
      saddleGrid (linearGrid (grownGrid Unit) (mirroredPairGrid Unit)) (shiftedEdge I) (pairEdge I)
        j
    (shiftedGrid (pairGrid I) j).lo r x 1 = E.lo r x 1 ∧
      (shiftedGrid (pairGrid I) j).hi r x 1 = E.hi r x 1 := by
  intro E
  simp only [E, saddleGrid, shiftedGrid, ContinuousMap.smul_apply, smul_eq_mul]
  split_ifs with h₁ h₂
  · rw [(prefixGrid_side (pairGrid I) (j + 1) r (by omega) x 1).1,
      (prefixGrid_side (pairGrid I) (j + 1) r (by omega) x 1).2]
    generalize sideVertex x = v
    fin_cases v <;> norm_num [shiftedEdge, edgeGrid]
  · rw [(prefixGrid_side (pairGrid I) (j + 1) r (by omega) x 1).1,
      (prefixGrid_side (pairGrid I) (j + 1) r (by omega) x 1).2]
    generalize sideVertex x = v
    fin_cases v <;> norm_num [pairEdge, edgeGrid]
  · obtain ⟨e₁, e₂⟩ := prefixGrid_congr_of_ne (D := mirroredPairGrid I) (D' := pairGrid I)
      rfl rfl (j + 1) r hr
    obtain ⟨e₃, e₄⟩ := prefixGrid_congr (D := mirroredPairGrid I)
      (D' := linearGrid (grownGrid Unit) (mirroredPairGrid Unit)) (p := 1) (p' := 1)
      (fun r x ↦ (linearGrid_one (grownGrid Unit) (mirroredPairGrid Unit) r x).imp
        Eq.symm Eq.symm) (j + 1) r x
    rw [one_mul, one_mul, ← e₁, ← e₂]
    exact ⟨e₃, e₄⟩

include hB in
/-- The times at the end are those of the configuration with the direction before the last
negated. -/
theorem profileTimes_raised_eq {q : I} (hq : q = 1) (u : Fin (j + 1 + 2) → ℝ)
    (r : Fin (j + 3)) :
    profileTimes (timedRows B) (planeProfile (shiftedProfile fun q : ℝ × I ↦ topProfile q.2 q.1))
        (modelForm B c) (u, q) r =
      timeSign (cutDir (j + 1)) r *
        profileTimes (timedRows (Generation.flipLast B))
          (planeProfile (shiftedProfile fun q ↦ pairProfile 0 q.1))
          (modelForm (Generation.flipLast B) c) (u, q) r := by
  cases r using Fin.lastCases with
  | last =>
    rw [timeSign_of_ne _ (by simp [Fin.ext_iff]), one_mul]
    simp only [profileTimes_last, planeProfile, shiftedProfile, plane_apply, timedRows_flipLast,
      modelForm_apply, modelBilin_flipLast B hB, hq, Set.Icc.coe_one, topProfile_one]
    rw [show timeSign (cutDir (j + 1)) (planeDir j 0).castSucc = 1 from
        timeSign_of_ne _ (by simp [Fin.ext_iff]),
      show timeSign (cutDir (j + 1)) (planeDir j 1).castSucc = -1 from
        (congrArg (timeSign (cutDir (j + 1))) (Fin.ext (by simp))).trans (timeSign_self _)]
    simp
  | cast r =>
    simp only [profileTimes_castSucc, timedRows_flipLast, ← mul_assoc, timeSign_mul_self, one_mul]

include hB in
/-- **The end of the path of the handle is the configuration of a pair read backwards**, over the
framing with the last vector negated. -/
theorem reverse_raisedHandle {d : Local.Index (j + 3)}
    (z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
    (hz : Local.face z ∈ cubeFaces (j + 1) handleShape)
    (h : IsProfileModel
      (faceGrid (shiftedGrid (pairGrid I) j) ((revIndex (cutDir (j + 1))).map z))
      (timedRows (Generation.flipLast B)) (planeProfile (shiftedProfile fun q ↦ pairProfile 0 q.1))
      (modelForm (Generation.flipLast B) c) (standardFrame (j + 2) I)
      (colour ((revIndex (cutDir (j + 1))).map z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) (hg : ∀ s, g s = 1) :
    reverseStructured (cutDir (j + 1))
        (h.family (shiftedLabel (Generation.flipLast B)).continuous.continuousOn g) =
      ((isSaddleModel_raise (B := B) hc).isProfileModel z hz).family
        (saddleLabel B (ContinuousMap.const I ![0, -1])).continuous.continuousOn g := by
  set E : MovingGrid I fun r : Fin (j + 3) ↦ (cubePairIndex (j + 1) r).len :=
    saddleGrid (linearGrid (grownGrid Unit) (mirroredPairGrid Unit)) (shiftedEdge I) (pairEdge I)
        j
  have hI : reverseGrid (cutDir (j + 1)) ((faceGrid (k := cubePairIndex (j + 1))
      (shiftedGrid (pairGrid I) j) (c := d) ((revIndex (cutDir (j + 1))).map z)).grid g) =
        (faceGrid E z).grid g := by
    refine funext fun r ↦ ?_
    rcases eq_or_ne r (cutDir (j + 1)) with rfl | hr
    · rw [reverseGrid_self]
      refine IntervalFamily.ext (funext fun x ↦ funext fun s ↦ ?_)
        (funext fun x ↦ funext fun s ↦ ?_)
      · change -(shiftedGrid (pairGrid I) j).hi _
          (vertexMap (k := cubePairIndex (j + 1)) (d := d) _ _ x.rev) (g s) = E.lo _ _ (g s)
        rw [vertexMap_revIndex_self, Fin.rev_rev, hg]
        exact (raisedGrid_cut _).1
      · change -(shiftedGrid (pairGrid I) j).lo _
          (vertexMap (k := cubePairIndex (j + 1)) (d := d) _ _ x.rev) (g s) = E.hi _ _ (g s)
        rw [vertexMap_revIndex_self, Fin.rev_rev, hg]
        exact (raisedGrid_cut _).2
    · rw [reverseGrid_of_ne _ _ hr]
      refine IntervalFamily.ext (funext fun x ↦ funext fun s ↦ ?_)
        (funext fun x ↦ funext fun s ↦ ?_)
      · change (shiftedGrid (pairGrid I) j).lo r
          (vertexMap (k := cubePairIndex (j + 1)) (d := d) _ r x) (g s) = E.lo r _ (g s)
        rw [vertexMap_revIndex_of_ne hr, hg]
        exact (raisedGrid_of_ne hr _).1
      · change (shiftedGrid (pairGrid I) j).hi r
          (vertexMap (k := cubePairIndex (j + 1)) (d := d) _ r x) (g s) = E.hi r _ (g s)
        rw [vertexMap_revIndex_of_ne hr, hg]
        exact (raisedGrid_of_ne hr _).2
  refine reverse_labelled (cutDir (j + 1)) h.isPlaced
    ((isSaddleModel_raise (B := B) hc).isProfileModel z hz).isPlaced (fun _ ↦ _) (fun _ ↦ _) g g
    (Equiv.refl _) (fun _ ↦ rfl) hI (fun _ u s ↦ ?_) (fun _ u s _ ↦ ?_) (fun _ _ _ _ ↦ rfl)
    fun _ u s _ ↦ ?_
  · let x : Point (j + 3) a.len :=
      ((0, profileTimes (timedRows B)
        (planeProfile (shiftedProfile fun q : ℝ × I ↦ topProfile q.2 q.1))
        (modelForm B c) (u, g s)), s)
    have hbox := timeParam_mem_box_reverseGrid (cutDir (j + 1))
      ((faceGrid (k := cubePairIndex (j + 1)) (shiftedGrid (pairGrid I) j) (c := d)
        ((revIndex (cutDir (j + 1))).map z)).grid g) x
    rw [hI, MovingGrid.mem_box_grid, MovingGrid.mem_box_grid] at hbox
    refine hbox.trans (iff_of_eq (congrArg (· ∈ _) (funext fun r ↦ ?_)))
    change timeSign (cutDir (j + 1)) r * profileTimes (timedRows B)
      (planeProfile (shiftedProfile fun q : ℝ × I ↦ topProfile q.2 q.1))
      (modelForm B c) (u, g s) r = _
    rw [profileTimes_raised_eq hB (hg s), ← mul_assoc, timeSign_mul_self, one_mul]
  · refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
    · exact (CobordismGeneral.Sites.inclLinear_fst _ _ l).trans
        (CobordismGeneral.Sites.inclLinear_fst _ _ l).symm
    · rw [reflectTimes_snd]
      exact profileTimes_raised_eq hB (hg s) u r
  · rw [shiftedLabel, Generation.saddleLabel_flipLast B (ContinuousMap.const I ![0, -1]) _
      fun p ↦ by simp]

variable (b : FramingSpace (c + 2) (j + 3))
  (hb : ∀ i l, b.1 i ⬝ᵥ b.1 l = if i = l then 1 else 0)

/-- **In the last two directions the raised handle is part of the mirrored configuration** over
the framing with the last vector negated. -/
theorem toLastTwo_raisedHandle :
    toLastTwo (j + 1) (cubeAll handleShape (j + 1) ≫ raisedHandle hc b hb) =
      Local.Sub.homOfLE (Local.part_mono handleShape_le_mirrorRegion) ≫ mirroredReading
        (shiftedReversed (Generation.flipLast (ContinuousMap.const I b)) hc
          (flipLast_orthonormal _ fun _ ↦ hb) intervalReading (pathVertex 1)) := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext ?_)
  have hF := face_revIndex_map_mem _ (handleShape_le_mirrorRegion z.2)
  let y := ((cubeAll handleShape (j + 1)).app ((lastTwo (j + 1)).obj d)).app l
    (((cubeUnit (j + 1) (Local.part handleShape).toDiagram).app d).app l z)
  let y' := ((cubeAll Local.pairRegion (j + 1)).app ((lastTwo (j + 1)).obj d)).app l
    (((cubeUnit (j + 1) (Local.part Local.pairRegion).toDiagram).app d).app l
      ⟨(revIndex (0 : Fin 2)).map z.1, hF⟩)
  have e : y'.1 = (revIndex (cutDir (j + 1))).map y.1 :=
    (cubeUnit_cubeAll_val Local.pairRegion (j + 1) d l _).trans
      ((revIndex_map_prefixHom (j + 1) z.1).symm.trans (congrArg (revIndex (cutDir (j + 1))).map
        (cubeUnit_cubeAll_val handleShape (j + 1) d l z).symm))
  let g := intervalReading.read ((SSet.const
    (X := (Local.part (cubeFaces (j + 1) handleShape)).toDiagram.obj ((lastTwo (j + 1)).obj d))
    (pathVertex 1)).app l y)
  have hg : ∀ s, g s = 1 := fun s ↦ (congrArg (fun f : C(_, I) ↦ f s)
    (intervalReading.read_map (SimplexCategory.const l.unop ⦋0⦌ 0).op (pathVertex 1))).trans
      (read_pathVertex 1 _)
  change ((isSaddleModel_raise (B := ContinuousMap.const I b) hc).isProfileModel y.1 y.2).family
      (saddleLabel (ContinuousMap.const I b)
        (ContinuousMap.const I ![0, -1])).continuous.continuousOn g (a := l.unop) =
    reverseStructured (cutDir (j + 1)) ((isProfileModel_shiftedPair
      (V := Generation.flipLast (ContinuousMap.const I b)) hc y'.1 y'.2).family
      (shiftedLabel (Generation.flipLast (ContinuousMap.const I b))).continuous.continuousOn g)
  have key : ∀ w (hw : Local.face w ∈ cubeRegion (j + 1)), w = (revIndex (cutDir (j + 1))).map y.1 →
      reverseStructured (cutDir (j + 1)) ((isProfileModel_shiftedPair
        (V := Generation.flipLast (ContinuousMap.const I b)) hc w hw).family
        (shiftedLabel (Generation.flipLast (ContinuousMap.const I b))).continuous.continuousOn g) =
      ((isSaddleModel_raise (B := ContinuousMap.const I b) hc).isProfileModel y.1 y.2).family
        (saddleLabel (ContinuousMap.const I b)
          (ContinuousMap.const I ![0, -1])).continuous.continuousOn g (a := l.unop) := by
    rintro w hw rfl
    exact reverse_raisedHandle hc (fun _ ↦ hb) y.1 y.2 _ g hg
  exact (key y'.1 y'.2 e).symm

/-- **In the last two directions the handle of the exchange is joined to the mirrored
configuration** over the framing with the last vector negated. -/
theorem π₀_mk_toLastTwo_exchangeHandle :
    SSet.π₀.mk (mapSpace.ofHom
        (toLastTwo (j + 1) (cubeAll handleShape (j + 1) ≫ exchangeHandle hc b hb))) =
      SSet.π₀.mk (mapSpace.ofHom
        (Local.Sub.homOfLE (Local.part_mono handleShape_le_mirrorRegion) ≫ mirroredReading
          (shiftedReversed (Generation.flipLast (ContinuousMap.const I b)) hc
            (flipLast_orthonormal _ fun _ ↦ hb) intervalReading (pathVertex 1)))) :=
  (π₀_mk_toLastTwo_congr (cubeAll handleShape (j + 1)) (π₀_mk_exchangeHandle hc b hb)).trans
    (congrArg (fun t ↦ SSet.π₀.mk (mapSpace.ofHom t)) (toLastTwo_raisedHandle hc b hb))

end CobordismGeneral.Values
