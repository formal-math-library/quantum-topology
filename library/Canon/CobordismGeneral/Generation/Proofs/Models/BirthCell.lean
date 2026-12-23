import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModelData
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMap
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached

/-!
# Birth models over boxes where the profile is concave

The rows of a birth model are the vectors of the framing and its labels are these vectors, so a
critical point at which the profile is concave has the data of the step of Morse points of the
upper index, with slope, and the rows read there are the framing.  A critical value of the profile
over the box, with zero over the box in the directions before, is that of such a point of the axis.

## Main results

* `CobordismGeneral.Generation.IsBirthModel.morse_of_criticalChart`: the data and the rows.
* `CobordismGeneral.Generation.IsBirthModel.hasCriticalPointsIn_isMorseStepData`.
* `CobordismGeneral.Generation.IsBirthModel.exists_morseChart_of_axis`: the point of the axis.
-/

open Set Matrix Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open scoped ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j kk m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin (j + 2) → ℕ}
  {D : MovingGrid P k} {μ : ℝ × P → ℝ} {o : Option (Fin m)}
  (B : C(P, FramingSpace kk (j + 2))) (h : IsBirthModel kk D μ o) (h1 : 1 ≤ kk) (h2 : kk ≤ j + 2)
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The family of a birth model with the vectors of the framing as labels. -/
abbrev IsBirthModel.family :
    StructuredFamily (fieldStructure (labelType (j + 2))) m k a :=
  (h.isProfileModel_standardFrame B h1 h2).family (framingLabel B).continuous.continuousOn g

namespace IsBirthModel

include h

/-- **The data where the profile is concave**: at a critical chart over a value of the last row
where the profile is concave they are those of the step of the upper index, and the rows are the
framing. -/
theorem morse_of_criticalChart
    (hconc : ∀ (s : Canon.TopologicalSimplex a.len) X,
      X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s)) (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
        deriv (deriv fun x ↦ μ (x, g s)) X < 0)
    (p : (h.family B h1 h2 g).family.total) {c : Coord (j + 2) → Ambient (j + 2)}
    (hc : IsFrameChart (fibre (h.family B h1 h2 g).family.total p.1.2) p.1.1
      (value (h.family B h1 h2 g) p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (j + 1))) 0 = 0) :
    IsMorseStepData kk (criticalData c (value (h.family B h1 h2 g) p).2) ∧
      (criticalData c (value (h.family B h1 h2 g) p).2).IsMorse kk ∧
      (criticalData c (value (h.family B h1 h2 g) p).2).framingRows kk = (B (g p.1.2)).1 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h1
  have hp := h.isProfileModel_standardFrame B h1 h2
  obtain ⟨i, u, hu, he⟩ := (hp.isPlaced.mem_total_family_iff g p.1).1 p.2
  set J := criticalData c (value (h.family B h1 h2 g) p).2 with hJdef
  set B₀ := B (g p.1.2)
  obtain ⟨-, hJ, -⟩ := hp.isFoldData_of_criticalChart B h.smooth g p hc hcrit hu he
  have ha : deriv (deriv fun t ↦ μ (t, g p.1.2)) (B₀.1 (Fin.last k') ⬝ᵥ u) < 0 := by
    refine hconc _ _ ?_
    have hX := hu (Fin.last j).castSucc
    rwa [profileTimes_castSucc, timedRows_apply,
      timedRow_apply_row (i := Fin.last k') _ u (by simp only [Fin.val_last]; omega)] at hX
  have hreg : J.IsRegular := isRegular_criticalData hc.contDiffAt_snd _
  have hM := hJ.isMorse_of_neg ha
  have hrows := hJ.framingRows_of_neg hreg ha
  refine ⟨⟨CriticalData.IsMorse.isBeforeBirths hM le_rfl, fun hk Q hQ w hw hneg ↦ ?_⟩, hM, hrows⟩
  obtain ⟨_, M, hM', -, hpos, hlin⟩ := (CriticalData.isMorse_iff hreg).1 hM
  obtain rfl := hM'.eq_of_isPositiveOff hQ hpos
  have hQrow : ∀ l : Fin (k' + 1), Q *ᵥ J.label (l.castLE h2) = B₀.1 l := fun l ↦ by
    rw [← congrFun hrows l, CriticalData.framingRows_eq h2,
      CriticalData.framingProjection_eq hQ (Or.inr hpos)]
  -- the differential of the times is that of the model
  have hslope : ∀ l : Fin (k' + 1), J.slope w (rowDir l) = B₀.1 l ⬝ᵥ w := fun l ↦ by
    change fderiv ℝ (fun ξ ↦ (c ξ).2) 0 w (rowDir l) = _
    rw [hc.fderiv_snd, show value (h.family B h1 h2 g) p = _ from
      Sites.value_labelled hp.isPlaced (tag := fun _ ↦ framingLabel B)
        (fun _ ↦ (framingLabel B).continuous.continuousOn) g p hu he]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hd : (profilePatches (timedRows B) (foldProfile j μ) (modelForm B (k' + 1 - 1)) D
        (standardFrame (j + 1) P) o).deriv i (u, g p.1.2) =
        (fderiv ℝ (Patches.markPoint 0) u).prod
          (profileDeriv (timedRows B) (foldProfile j μ) (modelForm B (k' + 1 - 1)) (u, g p.1.2)) :=
      (hasFDerivAt_profileParam (isSmoothAlongFibres_foldProfile h.smooth) (u, g p.1.2)).fderiv
    rw [show (rowDir l : Fin (j + 2)) = Fin.castSucc ⟨j + 1 + l - (k' + 1), by omega⟩ from
      Fin.ext (by simp [val_rowDir])]
    simp only [hd, inclLinear, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
      profileDeriv_castSucc, timedRows_apply]
    rw [← Finset.sum_congr rfl fun i' _ ↦ congrArg (w i' * ·)
      (timedRow_apply_row B₀.1 (standardFrame (j + 1) P (u, g p.1.2) i')
        (j := ⟨j + 1 + l - (k' + 1), by omega⟩) (i := l) (by simp only; omega)).symm]
    simp [dotProduct, standardFrame, mul_comm, Pi.single_apply]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ ?_) fun h0 ↦ ?_
  · rw [hslope, hQrow]
    exact mul_self_nonneg _
  · have hneg' : w ⬝ᵥ J.hessianMatrix *ᵥ w ≤ 0 := hreg.hessian_eq w w ▸ hneg
    refine IsNegativeProjection.mulVec_ne_zero hpos hw hneg'
      (mulVec_eq_zero_of_orthogonal hQ (B := B₀.1) B₀.2 (fun l ↦ ?_) fun l ↦ ?_)
    · rw [← hQrow, mulVec_mulVec, hQ.mul_self]
    · have h1' := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ ?_).1 h0.symm l (Finset.mem_univ l)
      · rw [hslope, hQrow] at h1'
        exact mul_self_eq_zero.1 h1'
      · rw [hslope, hQrow]
        exact mul_self_nonneg _

/-- **A birth model over a box where the profile is concave is in the step of the upper index.** -/
theorem hasCriticalPointsIn_isMorseStepData
    (hconc : ∀ (s : Canon.TopologicalSimplex a.len) X,
      X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s)) (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
        deriv (deriv fun x ↦ μ (x, g s)) X < 0) :
    HasCriticalPointsIn (IsMorseStepData kk) (h.family B h1 h2 g) :=
  fun p _ hc hcrit ↦ (h.morse_of_criticalChart B h1 h2 g hconc p hc hcrit).1

/-- **The point of the axis.** A critical value of the profile over the box, with zero over the
box in the directions before, is that of a Morse point of the upper index whose rows are the
framing. -/
theorem exists_morseChart_of_axis (hconc : ∀ (s : Canon.TopologicalSimplex a.len) X,
      X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s)) (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
        deriv (deriv fun x ↦ μ (x, g s)) X < 0)
    {β : Fin m} (ho : o = some β) (s : Canon.TopologicalSimplex a.len) {X : ℝ}
    (hlow : ∀ r : Fin (j + 2), (r : ℕ) < j →
      (0 : ℝ) ∈ Ioo (D.lo r 0 (g s)) (D.hi r (Fin.last _) (g s)))
    (hX : X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
      (D.hi (Fin.last j).castSucc (Fin.last _) (g s)))
    (hT : μ (X, g s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 (g s))
      (D.hi (Fin.last (j + 1)) (Fin.last _) (g s)))
    (hd : deriv (fun x ↦ μ (x, g s)) X = 0) :
    ∃ (p : (h.family B h1 h2 g).family.total) (c : Coord (j + 2) → Ambient (j + 2)),
      p.1.2 = s ∧
        IsFrameChart (fibre (h.family B h1 h2 g).family.total p.1.2) p.1.1
          (value (h.family B h1 h2 g) p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (j + 1))) 0 = 0 ∧
        (criticalData c (value (h.family B h1 h2 g) p).2).IsMorse kk ∧
        (criticalData c (value (h.family B h1 h2 g) p).2).framingRows kk = (B (g s)).1 := by
  have hp := h.isProfileModel_standardFrame B h1 h2
  obtain ⟨u, hfix, hval⟩ := exists_framing_values (B (g s)) fun l ↦
    if (l : ℕ) = kk - 1 then X else 0
  have h0 : ∀ l : Fin kk, (l : ℕ) < kk - 1 → (B (g s)).1 l ⬝ᵥ u = 0 := fun l hl ↦ by
    rw [hval, if_neg hl.ne]
  have htop : (B (g s)).1 ⟨kk - 1, by omega⟩ ⬝ᵥ u = X := by rw [hval, if_pos rfl]
  have hu : profileTimes (timedRows B) (foldProfile j μ) (modelForm B (kk - 1)) (u, g s) ∈
      D.span (g s) := fun r ↦ by
    cases r using Fin.lastCases with
    | last =>
      rw [profileTimes_last_of_fixed B h1 (q := (u, g s)) hfix, htop, Finset.sum_eq_zero, sub_zero]
      · exact hT
      · intro l _
        split_ifs with hl
        · rw [h0 l hl, zero_pow two_ne_zero]
        · rfl
    | cast r =>
      rw [profileTimes_castSucc, timedRows_apply]
      rcases (Nat.le_of_lt_succ r.2).lt_or_eq with hrj | hrj
      · have hz : timedRow (B (g s)).1 u r = 0 := by
          rw [timedRow_apply]
          split_ifs with hr
          · exact h0 _ (by simp; omega)
          · rfl
        exact hz ▸ hlow r.castSucc hrj
      · obtain rfl : r = Fin.last j := Fin.ext hrj
        rw [timedRow_apply_row (i := ⟨kk - 1, by omega⟩) _ u (by simp only [Fin.val_last]; omega),
          htop]
        exact hX
  have hcr : ∀ v, profileDeriv (timedRows B) (foldProfile j μ) (modelForm B (kk - 1)) (u, g s) v
      (Fin.last (j + 1)) = 0 := fun v ↦ by
    rw [foldModel_deriv_last h.smooth B h1, htop, hd, mul_zero, zero_add, modelBilin_apply, hfix,
      sub_self, zero_dotProduct, zero_sub, Finset.sum_eq_zero, neg_zero, mul_zero]
    intro l _
    split_ifs with hl
    · rw [h0 l hl, zero_mul]
    · rfl
  obtain ⟨p, c, hps, -, hc, hcrit⟩ := hp.exists_criticalChart (tag := fun _ ↦ framingLabel B)
    (fun _ ↦ (framingLabel B).continuous.continuousOn) g ⟨0, by simp [ho]⟩ s hu hcr
  obtain ⟨-, hM, hrows⟩ := h.morse_of_criticalChart B h1 h2 g hconc p hc hcrit
  exact ⟨p, c, hps, hc, hcrit, hM, hps ▸ hrows⟩

end IsBirthModel

end CobordismGeneral.Generation
