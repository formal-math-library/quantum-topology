import Canon.CobordismGeneral.Generation.Proofs.Exports.CornerTurn
import Canon.CobordismGeneral.Generation.Proofs.Exports.ReversedPatches
import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedCorner

/-!
# The turned corner at minus one is the corner of the opposite framing read backwards

Negating the vectors of a framing negates the lower times and keeps the form.  So the corner
turned to minus one is, member by member, the corner of the pair at the opposite framing with the
time before the last reversed, read with its vertices listed backwards.

## Main definitions

* `CobordismGeneral.Generation.oppositeFraming`: the framing by the opposite vectors.

## Main results

* `CobordismGeneral.Generation.frameProjection_neg`, `timedRow_neg`.
* `CobordismGeneral.Generation.reverseStructured_turn`.
-/

open CategoryTheory Opposite Set Matrix Canon Canon.Bordism CobordismLow
open CobordismLow.Local (Index part pairIndex pairCorner vertexMap)
open CobordismLow.Sites (pairGrid pairProfile)

noncomputable section

namespace CobordismGeneral.Generation

section Opposite

variable {d k n : ℕ}

/-- The framing by the opposite vectors. -/
def oppositeFraming : C(FramingSpace k n, FramingSpace k n) where
  toFun B := ⟨-B.1, B.2.map' (LinearEquiv.neg ℝ).toLinearMap (LinearEquiv.ker _)⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val.neg _

/-- Opposite vectors have the same projection. -/
@[simp]
theorem frameProjection_neg (B : Fin k → Coord n) : frameProjection (-B) = frameProjection B := by
  have e : Matrix.of (-B) = -Matrix.of B := rfl
  have h : projectionMatrix (-B) = projectionMatrix B := by
    rw [projectionMatrix, gramMatrix, e, transpose_neg]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rfl
  rw [frameProjection, h]
  rfl

/-- Opposite vectors negate the rows. -/
theorem timedRow_neg (B : Fin k → Coord (d + 1)) (u : Coord (d + 1)) :
    timedRow (-B) u = -timedRow B u := by
  funext r
  simp only [Pi.neg_apply, timedRow_apply]
  split_ifs <;> simp

end Opposite

open Values (reverseStructured reverseGrid timeSign reflectTimes)

variable {j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- Turned to minus one the intervals of the corner are those of the pair negated, listed
backwards. -/
theorem turnedLo_neg_one_eq (v : Fin 4) (hv : v ≠ 0) (q : Q) :
    turnedLo (-1) v = -(pairGrid Q).hi 0 ((![3, 3, 2, 1] : Fin 4 → Fin 4) v) q ∧
      turnedHi (-1) v = -(pairGrid Q).lo 0 ((![3, 3, 2, 1] : Fin 4 → Fin 4) v) q := by
  change turnedLo (-1) v = -(![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) _ ∧
    turnedHi (-1) v = -(![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) _
  obtain rfl | rfl | rfl : v = 1 ∨ v = 2 ∨ v = 3 := by
    revert hv v
    decide
  · change turnedLo (-1) 1 = -(4 : ℝ) ∧ turnedHi (-1) 1 = -(3 : ℝ)
    norm_num [turnedLo, turnedHi, Matrix.cons_val]
  · change turnedLo (-1) 2 = -(-1 / 64 : ℝ) ∧ turnedHi (-1) 2 = -(-1 / 32 : ℝ)
    norm_num [turnedLo, turnedHi, Matrix.cons_val]
    exact ⟨rfl, rfl⟩
  · change turnedLo (-1) 3 = -(-3 / 8 : ℝ) ∧ turnedHi (-1) 3 = -(-5 / 8 : ℝ)
    norm_num [turnedLo, turnedHi, Matrix.cons_val]
    exact ⟨rfl, rfl⟩

/-- Away from the direction before the last the intervals of the turned corner are those of the
pair. -/
theorem prefixGrid_turnedGrid_of_ne (c : C(P, ℝ)) (hc : ∀ s, c s ∈ Icc (-1 : ℝ) 1) (q : Q)
    (s : P) : ∀ {j : ℕ} {r : Fin (j + 2)}, r ≠ cutDir j →
      ∀ x, (prefixGrid (pairGrid Q) j).lo r x q = (prefixGrid (turnedGrid c hc) j).lo r x s ∧
        (prefixGrid (pairGrid Q) j).hi r x q = (prefixGrid (turnedGrid c hc) j).hi r x s
  | 0, r, h, x => by
    induction r using Fin.cases with
    | zero => exact absurd rfl h
    | succ r => exact ⟨rfl, rfl⟩
  | j + 1, r, h, x => by
    induction r using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ r => exact prefixGrid_turnedGrid_of_ne c hc q s (r := r) (fun e ↦ h (e ▸ rfl)) x

variable {d : Index (j + 2)} (z : Index.mk 1 (cubePairIndex j) ⟶ d)
  (hz : Local.face z ∈ cubeCorner j) (c : C(P, ℝ)) (hc : ∀ s, c s ∈ Icc (-1 : ℝ) 1)
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
  (g' : C(Canon.TopologicalSimplex a.len, Q)) (hcg : ∀ s, c (g s) = -1)

include hz hcg in
/-- Listed backwards the intervals of the pair are those of the corner turned to minus one. -/
theorem reverseGrid_turn :
    reverseGrid (cutDir j) ((faceGrid (pairCubeGrid Q j) (turnPair j z)).grid g') =
      (faceGrid (prefixGrid (turnedGrid c hc) j) z).grid g := by
  funext r
  by_cases hr : r = cutDir j
  · subst hr
    have hv : ∀ x, cutVertex j (vertexMap z (cutDir j) x) ≠ 0 := fun x ↦ by
      have h : cutVertex j (vertexMap z (cutDir j) x) ∈ (lastFace j (Local.face z)).1 0 := by
        rw [lastFace_fst_zero]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      exact (by decide : ∀ v : Fin 4, v ∈ ({1, 2, 3} : Finset (Fin 4)) → v ≠ 0) _
        ((mem_cubeFaces.1 hz : lastFace j (Local.face z) ∈ pairCorner).1.1 h)
    rw [Values.reverseGrid_self]
    refine IntervalFamily.ext (funext fun x ↦ funext fun s ↦ ?_)
      (funext fun x ↦ funext fun s ↦ ?_)
    · change -((prefixGrid (pairGrid Q) j).hi (cutDir j)
          (vertexMap (turnPair j z) (cutDir j) x.rev) (g' s)) =
        (prefixGrid (turnedGrid c hc) j).lo (cutDir j) (vertexMap z (cutDir j) x) (g s)
      rw [(prefixGrid_cutVertex _ j _).2, (prefixGrid_cutVertex _ j _).1, cutVertex_turn,
        Fin.rev_rev]
      exact (turnedLo_neg_one_eq _ (hv x) (g' s)).1.symm.trans
        (congrArg (turnedLo · _) (hcg s).symm)
    · change -((prefixGrid (pairGrid Q) j).lo (cutDir j)
          (vertexMap (turnPair j z) (cutDir j) x.rev) (g' s)) =
        (prefixGrid (turnedGrid c hc) j).hi (cutDir j) (vertexMap z (cutDir j) x) (g s)
      rw [(prefixGrid_cutVertex _ j _).1, (prefixGrid_cutVertex _ j _).2, cutVertex_turn,
        Fin.rev_rev]
      exact (turnedLo_neg_one_eq _ (hv x) (g' s)).2.symm.trans
        (congrArg (turnedHi · _) (hcg s).symm)
  · rw [Values.reverseGrid_of_ne _ _ hr]
    refine IntervalFamily.ext (funext fun x ↦ funext fun s ↦ ?_)
      (funext fun x ↦ funext fun s ↦ ?_)
    · change (prefixGrid (pairGrid Q) j).lo r (vertexMap (turnPair j z) r x) (g' s) =
        (prefixGrid (turnedGrid c hc) j).lo r (vertexMap z r x) (g s)
      rw [vertexMap_turn_of_ne z hr]
      exact (prefixGrid_turnedGrid_of_ne c hc (g' s) (g s) hr _).1
    · change (prefixGrid (pairGrid Q) j).hi r (vertexMap (turnPair j z) r x) (g' s) =
        (prefixGrid (turnedGrid c hc) j).hi r (vertexMap z r x) (g s)
      rw [vertexMap_turn_of_ne z hr]
      exact (prefixGrid_turnedGrid_of_ne c hc (g' s) (g s) hr _).2

variable [T2Space P] [T2Space Q] (B : C(P, FramingSpace 1 (j + 2)))
  (B' : C(Q, FramingSpace 1 (j + 2))) (hB : ∀ s, (B' (g' s)).1 = -(B (g s)).1)
  (h : IsBirthModel 1 (faceGrid (pairCubeGrid Q j) (turnPair j z))
    (fun q ↦ pairProfile 0 q.1) (colour (turnPair j z)))

include hcg hB in
/-- **The corner turned to minus one is the opposite corner read backwards.** -/
theorem reverseStructured_turn :
    reverseStructured (cutDir j) ((h.isProfileModel_standardFrame B' le_rfl (by omega)).family
        (framingLabel B').continuous.continuousOn g') =
      ((isTurnedFace_cubeCorner c hc j z hz).isBirthModel.isProfileModel_standardFrame B le_rfl
          (by omega)).family (turnedLabel B c).continuous.continuousOn g := by
  let hA := h.isProfileModel_standardFrame B' le_rfl (show 1 ≤ j + 2 by omega)
  let hT := (isTurnedFace_cubeCorner c hc j z hz).isBirthModel.isProfileModel_standardFrame B le_rfl
    (show 1 ≤ j + 2 by omega)
  have htimes : ∀ u s, profileTimes (timedRows B)
      (foldProfile j fun q ↦ turnedProfile (c q.2) q.1) (modelForm B 0) (u, g s) =
      fun r ↦ timeSign (cutDir j) r * profileTimes (timedRows B')
        (foldProfile j fun q ↦ pairProfile 0 q.1) (modelForm B' 0) (u, g' s) r := fun u s ↦ by
    funext r
    cases r using Fin.lastCases with
    | last =>
      rw [Values.timeSign_of_ne _ (Fin.castSucc_lt_last _).ne', one_mul]
      simp [foldProfile, hB, hcg, timedRow_neg, turnedProfile_neg_one]
    | cast r =>
      simp only [profileTimes_castSucc, timedRows_apply, hB, timedRow_neg, Pi.neg_apply]
      by_cases hr : r = Fin.last j
      · subst hr
        simp
      · rw [timedRow_apply_untimed]
        · simp
        · have := Fin.val_lt_last hr
          omega
  have hI := reverseGrid_turn z hz c hc g g' hcg
  refine reverse_labelled (cutDir j) hA.isPlaced hT.isPlaced _ _ g' g (Equiv.refl _)
    (fun _ ↦ rfl) hI (fun _ u s ↦ ?_) (fun _ u s _ ↦ ?_) (fun _ u s _ ↦ rfl) fun _ u s _ ↦ ?_
  · have hbox := Values.timeParam_mem_box_reverseGrid (cutDir j)
      ((faceGrid (pairCubeGrid Q j) (turnPair j z)).grid g')
      (((0 : ℕ → ℝ), profileTimes (timedRows B)
        (foldProfile j fun q ↦ turnedProfile (c q.2) q.1) (modelForm B 0) (u, g s)), s)
    rw [hI] at hbox
    refine hbox.trans (iff_of_eq (congrArg
      (· ∈ (faceGrid (pairCubeGrid Q j) (turnPair j z)).span (g' s)) (funext fun r ↦ ?_)))
    change timeSign (cutDir j) r * _ = _
    refine (congrArg (timeSign (cutDir j) r * ·) (congrFun (htimes u s) r)).trans ?_
    rw [← mul_assoc, Values.timeSign_mul_self, one_mul]
  · simp only [Patches.point]
    refine Prod.ext (funext fun l ↦ ?_) (funext fun r ↦ ?_)
    · simp only [Values.reflectTimes_fst, inclLinear, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.pi_apply]
      split_ifs <;> rfl
    change profileTimes (timedRows B) (foldProfile j fun q ↦ turnedProfile (c q.2) q.1)
      (modelForm B 0) (u, g s) r = timeSign (cutDir j) r * _
    rw [htimes u s]
    rfl
  · change c (g s) • framingLabel B (u, g s) = framingLabel B' (u, g' s)
    rw [hcg]
    funext r
    simp only [framingLabel, ContinuousMap.coe_mk, Pi.smul_apply, hB]
    split_ifs <;> simp

end CobordismGeneral.Generation
