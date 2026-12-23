import Canon.CobordismGeneral.Generation.Proofs.Exports.CornerTurn
import Canon.CobordismGeneral.Generation.Proofs.Exports.ReversedPatches
import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedTurnedMap
import Canon.CobordismGeneral.Sites.Proofs.Patches.Moved

/-!
# The turned corner of a shifted birth at minus one

Turning by minus one gives the intervals of the pair negated and listed backwards, and the cubic
read backwards.  So the turned corner there is the corner of a birth over the framing with the
last vector negated, listed backwards, with the time before the last reversed.

## Main definitions

* `CobordismGeneral.Generation.flipLast`: the framing with the last vector negated.

## Main results

* `CobordismGeneral.Generation.reverse_shiftedPair`: the families agree.
-/

open CategoryTheory Simplicial Opposite Set Matrix Canon Canon.Bordism CobordismLow
open CobordismLow.Local (Index vertexMap pairIndex)
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismGeneral.Values (reflectTimes reverseStructured reverseGrid timeSign)

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P]

/-- The sign of a vector: minus for the last of `c + 2`. -/
def lastSign (c : ℕ) (l : Fin (c + 2)) : ℝ := if l = Fin.natAdd c 1 then -1 else 1

/-- Negating the last vector keeps independence. -/
theorem linearIndependent_lastSign {n : ℕ} {V : Fin (c + 2) → Coord n}
    (hV : LinearIndependent ℝ V) : LinearIndependent ℝ fun l ↦ lastSign c l • V l := by
  have e : (fun l ↦ lastSign c l • V l) =
      (fun l ↦ if l = Fin.natAdd c (1 : Fin 2) then (-1 : ℝˣ) else 1) • V := funext fun l ↦ by
    simp only [lastSign, Pi.smul_apply']
    split_ifs <;> simp [Units.smul_def]
  exact e ▸ hV.units_smul _

/-- The framing with the last vector negated. -/
def flipLast (B : C(P, FramingSpace (c + 2) (j + 3))) : C(P, FramingSpace (c + 2) (j + 3)) where
  toFun p := ⟨fun l ↦ lastSign c l • (B p).1 l, linearIndependent_lastSign (B p).2⟩
  continuous_toFun := (continuous_pi fun l ↦
    (continuous_framingVector B l).fun_const_smul (lastSign c l)).subtype_mk _

variable (B : C(P, FramingSpace (c + 2) (j + 3)))

/-- Its vectors. -/
theorem flipLast_apply (p : P) (l : Fin (c + 2)) :
    (flipLast B p).1 l = (if l = Fin.natAdd c 1 then (-1 : ℝ) else 1) • (B p).1 l :=
  rfl

/-- Its rows are those of the framing with the time before the last negated. -/
theorem timedRows_flipLast (p : P) (u : Coord (j + 3)) (r : Fin (j + 2)) :
    timedRows (flipLast B) p u r = timeSign (cutDir (j + 1)) r.castSucc * timedRows B p u r := by
  rw [timedRows_apply, timedRows_apply, timedRow_apply, timedRow_apply]
  split_ifs with h
  · rw [flipLast_apply, smul_dotProduct, smul_eq_mul]
    congr 1
    simp only [timeSign, Fin.ext_iff, Fin.val_natAdd, Fin.val_castSucc, Fin.val_last]
    refine if_congr ⟨fun e ↦ ?_, fun e ↦ ?_⟩ rfl rfl
    · have := r.isLt
      simp at e ⊢
      omega
    · simp at e ⊢
      omega
  · simp

variable (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)
include hB

/-- It is orthonormal too. -/
theorem flipLast_orthonormal (p : P) (i l : Fin (c + 2)) :
    (flipLast B p).1 i ⬝ᵥ (flipLast B p).1 l = if i = l then 1 else 0 := by
  rw [flipLast_apply, flipLast_apply, smul_dotProduct, dotProduct_smul, hB]
  split_ifs <;> simp_all

/-- It has the same form. -/
theorem modelBilin_flipLast (p : P) :
    modelBilin c (flipLast B p).1 = modelBilin c (B p).1 := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [modelBilin_apply, modelBilin_apply, frameProjection_orthonormal (flipLast_orthonormal B hB p),
    frameProjection_orthonormal (hB p)]
  refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun i _ ↦ ?_)
  · refine congrArg (fun s ↦ (u - s) ⬝ᵥ v) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [flipLast_apply, smul_dotProduct, smul_smul]
    split_ifs <;> simp
  · by_cases h : (i : ℕ) < c
    · have hne : i ≠ Fin.natAdd c (1 : Fin 2) := fun e ↦ by simp [e] at h
      simp [h, flipLast_apply, hne]
    · simp [h]

omit hB

/-- The label of a saddle with the planar covector negated along the last vector. -/
theorem saddleLabel_flipLast (w w' : C(P, Coord 2))
    (hw : ∀ p, w' p 0 = w p 0 ∧ w' p 1 = -w p 1) :
    saddleLabel (flipLast B) w' = saddleLabel B w := by
  refine ContinuousMap.ext fun x ↦ funext fun i ↦ ?_
  change dite _ _ _ = dite _ _ _
  by_cases h : (i : ℕ) < c
  · rw [dif_pos h, dif_pos h, flipLast_apply, if_neg fun e ↦ ?_, one_smul]
    have := congrArg Fin.val e
    simp at this
    omega
  · rw [dif_neg h, dif_neg h]
    refine if_congr Iff.rfl ?_ rfl
    simp only [planeVector, Fin.sum_univ_two, flipLast_apply, (hw x.2).1, (hw x.2).2]
    simp [Fin.ext_iff]

/-- Two planar grids with the same last intervals give the same intervals off the cut. -/
theorem prefixGrid_congr_of_ne {D D' : MovingGrid P fun r ↦ (pairIndex r).len}
    (h₁ : D.lo 1 = D'.lo 1) (h₂ : D.hi 1 = D'.hi 1) : ∀ (j : ℕ) (r : Fin (j + 2)),
    r ≠ cutDir j → (prefixGrid D j).lo r = (prefixGrid D' j).lo r ∧
      (prefixGrid D j).hi r = (prefixGrid D' j).hi r := by
  intro j
  induction j with
  | zero =>
    intro r h
    induction r using Fin.cases with
    | zero => exact absurd rfl h
    | succ r =>
      obtain rfl : r = 0 := Subsingleton.elim _ _
      exact ⟨h₁, h₂⟩
  | succ j ih =>
    intro r h
    induction r using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ r => exact ih r fun e ↦ h (e ▸ rfl)

variable [T2Space P] (hc : c ≤ j + 1) (f : C(P, ℝ)) (hf : ∀ s, f s ∈ Icc (-1 : ℝ) 1)
  (w w' : C(P, Coord 2)) (hw : ∀ p, w' p 0 = w p 0 ∧ w' p 1 = -w p 1)

omit [T2Space P] in
include hB in
/-- Where the parameter is minus one the times of the turned corner are those of the flipped birth
with the time before the last negated. -/
theorem profileTimes_turned_eq_timeSign_mul {s : P} (hs : f s = -1) (u : Coord (j + 3))
    (r : Fin (j + 3)) :
    profileTimes (timedRows B) (planeProfile (shiftedProfile fun q ↦ turnedProfile (f q.2) q.1))
        (modelForm B c) (u, s) r =
      timeSign (cutDir (j + 1)) r *
        profileTimes (timedRows (flipLast B))
          (planeProfile (shiftedProfile fun q ↦ pairProfile 0 q.1))
          (modelForm (flipLast B) c) (u, s) r := by
  cases r using Fin.lastCases with
  | last =>
    rw [Values.timeSign_of_ne _ (by simp [Fin.ext_iff]), one_mul]
    simp only [profileTimes_last, planeProfile, shiftedProfile, plane_apply, timedRows_flipLast,
      modelForm_apply, modelBilin_flipLast B hB, hs, turnedProfile_neg_one]
    rw [show timeSign (cutDir (j + 1)) (planeDir j 0).castSucc = 1 from
        Values.timeSign_of_ne _ (by simp [Fin.ext_iff]),
      show timeSign (cutDir (j + 1)) (planeDir j 1).castSucc = -1 from
        (congrArg (timeSign (cutDir (j + 1))) (Fin.ext (by simp))).trans
          (Values.timeSign_self _)]
    simp
  | cast r =>
    simp only [profileTimes_castSucc, timedRows_flipLast, ← mul_assoc, Values.timeSign_mul_self,
      one_mul]

include hB hw in
/-- **The turned corner at minus one is the corner of the flipped birth, reversed.** -/
theorem reverse_shiftedPair {d : Index (j + 3)} (z : Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
    (hz : Local.face z ∈ cubeCorner (j + 1))
    (h : IsProfileModel (faceGrid (shiftedGrid (pairGrid P) j) (turnPair (j + 1) z))
      (timedRows (flipLast B)) (planeProfile (shiftedProfile fun q ↦ pairProfile 0 q.1))
      (modelForm (flipLast B) c) (standardFrame (j + 2) P) (colour (turnPair (j + 1) z)))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    (hg : ∀ s, f (g s) = -1) :
    reverseStructured (cutDir (j + 1))
        (h.family (saddleLabel (flipLast B) w').continuous.continuousOn g) =
      (isProfileModel_shiftedTurned f hf hc B z hz).family
        (saddleLabel B w).continuous.continuousOn g := by
  have hcut : ∀ x, cutVertex (j + 1) (vertexMap z (cutDir (j + 1)) x) ∈
      ({1, 2, 3} : Finset (Fin 4)) := fun x ↦ by
    refine (mem_cubeFaces.1 hz).1.1 ?_
    rw [lastFace_fst_zero]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hle : j ≤ ((cutDir (j + 1) : Fin (j + 3)) : ℕ) := by simp
  have ev : ∀ (x : Fin ((d.2.unop (cutDir (j + 1))).len + 1)) (p : P), f p = -1 →
      -(faceGrid (shiftedGrid (pairGrid P) j) (turnPair (j + 1) z)).hi (cutDir (j + 1)) x.rev p =
          (faceGrid (shiftedGrid (turnedGrid f hf) j) z).lo (cutDir (j + 1)) x p ∧
        -(faceGrid (shiftedGrid (pairGrid P) j) (turnPair (j + 1) z)).lo (cutDir (j + 1)) x.rev p =
          (faceGrid (shiftedGrid (turnedGrid f hf) j) z).hi (cutDir (j + 1)) x p := by
    intro x p hp
    simp only [MovingGrid.reindex, (shiftedGrid_of_le _ hle).1, (shiftedGrid_of_le _ hle).2,
      (prefixGrid_cutVertex (pairGrid P) (j + 1) _).1,
      (prefixGrid_cutVertex (pairGrid P) (j + 1) _).2,
      (prefixGrid_cutVertex (turnedGrid f hf) (j + 1) _).1,
      (prefixGrid_cutVertex (turnedGrid f hf) (j + 1) _).2, cutVertex_turn, Fin.rev_rev]
    have hv := hcut x
    generalize cutVertex (j + 1) (vertexMap z (cutDir (j + 1)) x) = v at hv
    change -((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) ((![3, 3, 2, 1] : Fin 4 → Fin 4) v)) =
        turnedLo (f p) v ∧
      -((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) ((![3, 3, 2, 1] : Fin 4 → Fin 4) v)) =
        turnedHi (f p) v
    rw [hp]
    fin_cases v <;> first | (simp at hv; done) |
      (simp [turnedLo, turnedHi]; norm_num)
  have off : ∀ (r : Fin (j + 3)), r ≠ cutDir (j + 1) → ∀ x p,
      (faceGrid (shiftedGrid (pairGrid P) j) (turnPair (j + 1) z)).lo r x p =
          (faceGrid (shiftedGrid (turnedGrid f hf) j) z).lo r x p ∧
        (faceGrid (shiftedGrid (pairGrid P) j) (turnPair (j + 1) z)).hi r x p =
          (faceGrid (shiftedGrid (turnedGrid f hf) j) z).hi r x p := fun r hr x p ↦ by
    obtain ⟨e₁, e₂⟩ := prefixGrid_congr_of_ne (D := turnedGrid f hf) (D' := pairGrid P) rfl rfl
      (j + 1) r hr
    simp only [MovingGrid.reindex, shiftedGrid, vertexMap_turn_of_ne z hr, e₁, e₂, and_self]
  have hI : reverseGrid (cutDir (j + 1))
      ((faceGrid (shiftedGrid (pairGrid P) j) (turnPair (j + 1) z)).grid g) =
      (faceGrid (shiftedGrid (turnedGrid f hf) j) z).grid g := by
    refine funext fun r ↦ ?_
    rcases eq_or_ne r (cutDir (j + 1)) with rfl | hr
    · rw [Values.reverseGrid_self]
      exact IntervalFamily.ext (funext fun x ↦ funext fun s ↦ (ev x _ (hg s)).1)
        (funext fun x ↦ funext fun s ↦ (ev x _ (hg s)).2)
    · rw [Values.reverseGrid_of_ne _ _ hr]
      exact IntervalFamily.ext (funext fun x ↦ funext fun s ↦ (off r hr x _).1)
        (funext fun x ↦ funext fun s ↦ (off r hr x _).2)
  have htimes : ∀ u s r,
      profileTimes (timedRows B) (planeProfile (shiftedProfile fun q ↦ turnedProfile (f q.2) q.1))
          (modelForm B c) (u, g s) r =
        timeSign (cutDir (j + 1)) r *
          profileTimes (timedRows (flipLast B))
            (planeProfile (shiftedProfile fun q ↦ pairProfile 0 q.1))
            (modelForm (flipLast B) c) (u, g s) r :=
    fun u s ↦ profileTimes_turned_eq_timeSign_mul B hB f (hg s) u
  refine reverse_labelled (cutDir (j + 1)) h.isPlaced
    (isProfileModel_shiftedTurned f hf hc B z hz).isPlaced (fun _ ↦ _) (fun _ ↦ _) g g
    (Equiv.refl _) (fun _ ↦ rfl) hI (fun _ u s ↦ ?_) (fun _ u s _ ↦ ?_) (fun _ _ _ _ ↦ rfl)
    fun _ u s _ ↦ by rw [saddleLabel_flipLast B w w' hw]
  · let x : Point (j + 3) a.len :=
      ((0, profileTimes (timedRows B)
        (planeProfile (shiftedProfile fun q ↦ turnedProfile (f q.2) q.1))
        (modelForm B c) (u, g s)), s)
    have hbox := Values.timeParam_mem_box_reverseGrid (cutDir (j + 1))
      ((faceGrid (shiftedGrid (pairGrid P) j) (turnPair (j + 1) z)).grid g) x
    rw [hI, MovingGrid.mem_box_grid, MovingGrid.mem_box_grid] at hbox
    refine hbox.trans (iff_of_eq (congrArg (· ∈ _) (funext fun r ↦ ?_)))
    change timeSign (cutDir (j + 1)) r *
        profileTimes (timedRows B) (planeProfile (shiftedProfile fun q ↦ turnedProfile (f q.2) q.1))
          (modelForm B c) (u, g s) r = _
    rw [htimes, ← mul_assoc, Values.timeSign_mul_self, one_mul]
  · refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
    · exact (CobordismGeneral.Sites.inclLinear_fst _ _ l).trans
        (CobordismGeneral.Sites.inclLinear_fst _ _ l).symm
    · rw [Values.reflectTimes_snd]
      exact htimes u s r

end CobordismGeneral.Generation
