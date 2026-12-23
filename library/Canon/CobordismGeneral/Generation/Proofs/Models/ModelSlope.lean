import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightData
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModelData
import Canon.CobordismGeneral.Generation.Proofs.Models.FoldSlope

/-!
# The slopes at the critical points of the models of births

In a chart of a profile model the differential of the times is that of the model on the frame.
So where the last vector of the framing is orthogonal to the others the critical points of a model
of a birth of upper index `i + 1` whose degenerate critical values have positive third derivative
have data allowed at the end of the step and the slope of its births; in particular those of the
families of straight births.

## Main results

* `IsProfileModel.slope_of_criticalChart`: the differential of the times.
* `IsProfileModel.hasCriticalPointsIn_isBirthSlope`,
  `StraightData.hasCriticalPointsIn_isBirthSlope`: the conditions of the step of births.
-/

open Set Function Matrix Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

section Profile

variable {d m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin (d + 1) → ℕ}
  {D : MovingGrid P k} {R : Rows P d} {μ : Coord d × P → ℝ} {B : Forms P d}
  {F : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)} {o : Option (Fin m)}
  (h : IsProfileModel D R μ B F o)
  {tag : Fin o.toList.length → Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}
  (ha : ∀ l, ContinuousOn (tag l) ((profilePatches R μ B D F o).dom l))
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

include h in
/-- **The differential of the times** in a chart of a profile model is that of the model on the
vectors of the frame. -/
theorem IsProfileModel.slope_of_criticalChart
    (p : (Sites.labelled h.isPlaced ha g).family.total) {c : Coord (d + 1) → Ambient (d + 1)}
    (hc : IsFrameChart (fibre (Sites.labelled h.isPlaced ha g).family.total p.1.2) p.1.1
      (value (Sites.labelled h.isPlaced ha g) p).1 c) {l : Fin o.toList.length}
    {u : Coord (d + 1)} (hu : profileTimes R μ B (u, g p.1.2) ∈ D.span (g p.1.2))
    (he : (profilePatches R μ B D F o).point l (u, g p.1.2) = p.1.1) (w : Coord (d + 1)) :
    (criticalData c (value (Sites.labelled h.isPlaced ha g) p).2).slope w =
      profileDeriv R μ B (u, g p.1.2) (frameMap (F (u, g p.1.2)) w) := by
  have hd : (profilePatches R μ B D F o).deriv l (u, g p.1.2) =
      (fderiv ℝ (Patches.markPoint 0) u).prod (profileDeriv R μ B (u, g p.1.2)) :=
    (hasFDerivAt_profileParam h.smooth (u, g p.1.2)).fderiv
  change fderiv ℝ (fun ξ ↦ (c ξ).2) 0 w = _
  rw [hc.fderiv_snd, Sites.value_labelled h.isPlaced ha g p hu he, frameMap_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smul, hd]
  rfl

end Profile

variable {j i m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {μ : ℝ × P → ℝ}
  (B : C(P, FramingSpace (i + 1) (j + 2))) {k : Fin (j + 2) → ℕ} {D : MovingGrid P k}
  {o : Option (Fin m)}

/-- **The models of births have the conditions of the step of births.** With the last vector
orthogonal to the others and positive third derivative at the degenerate critical values of the
profile over the box, the critical points have data allowed at the end of the step, with slope. -/
theorem IsProfileModel.hasCriticalPointsIn_isBirthSlope
    (h : IsProfileModel D (timedRows B) (foldProfile j μ) (modelForm B i)
      (standardFrame (j + 1) P) o)
    (hμ : IsSmoothAlongFibres μ univ) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P))
    (horth : ∀ s (b : Fin i), (B (g s)).1 b.castSucc ⬝ᵥ (B (g s)).1 (Fin.last i) = 0)
    (hthird : ∀ s X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 (g s))
        (D.hi (Fin.last j).castSucc (Fin.last _) (g s)) →
      deriv (fun t ↦ μ (t, g s)) X = 0 → deriv (deriv fun t ↦ μ (t, g s)) X = 0 →
        0 < iteratedDeriv 3 (fun t ↦ μ (t, g s)) X) :
    HasCriticalPointsIn (fun J ↦ J.IsAllowed (i + 1) ∧ J.IsBirthSlope i)
      (h.family (framingLabel B).continuous.continuousOn g) := by
  intro p c hc hcrit
  obtain ⟨l, u, hu, he⟩ := (h.isPlaced.mem_total_family_iff g p.1).1 p.2
  obtain ⟨⟨hfix, hl, hd⟩, hJ, hcub⟩ := h.isFoldData_of_criticalChart B hμ g p hc hcrit hu he
  rcases ne_or_eq (deriv (deriv fun t ↦ μ (t, g p.1.2))
    ((B (g p.1.2)).1 (Fin.last i) ⬝ᵥ u)) 0 with hne | h0
  · refine ⟨?_, fun _ _ _ v _ _ hv1 hker ↦ absurd (hJ.kernel ?_ hker).2.2.2 hne⟩
    · rcases hne.lt_or_gt with hlt | hgt
      · exact Or.inl ⟨i + 1, le_rfl, hJ.isMorse_of_neg hlt⟩
      · exact Or.inl ⟨i, i.le_succ, hJ.isMorse_of_pos hgt⟩
    · rintro rfl
      simp at hv1
  refine hJ.isAllowed_and_isBirthSlope (fun v hv hv' hpos ↦ ?_)
    (isRegular_criticalData hc.contDiffAt_snd _) (fun b w hb ↦ ?_) (horth p.1.2)
  · rw [hcub v (hJ.hessian_eq_zero h0 hv hv')]
    refine mul_pos (pow_pos hpos 3) (hthird p.1.2 _ ?_ hd h0)
    have := hu (Fin.last j).castSucc
    rwa [profileTimes_castSucc, timedRows_apply,
      timedRow_apply_row (i := Fin.last i) _ u (by simp only [Fin.val_last]; omega)] at this
  · have e := congrFun (h.slope_of_criticalChart (tag := fun _ ↦ framingLabel B)
      (fun _ ↦ (framingLabel B).continuous.continuousOn) g p hc hu he w) (rowDir b)
    refine e.trans ?_
    rw [show (rowDir b : Fin (j + 1 + 1)) = Fin.castSucc ⟨j + 1 + b - (i + 1), by omega⟩ from
      Fin.ext (by simp [val_rowDir]), profileDeriv_castSucc, timedRows_apply,
      frameMap_standardFrame]
    exact timedRow_apply_row _ w (by simp only; omega)

/-- **The families of straight births have the conditions of the step of births** when the last
vector is orthogonal to the others. -/
theorem StraightData.hasCriticalPointsIn_isBirthSlope (X : StraightData P k m (i + 1))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    (horth : ∀ s (b : Fin i),
      (X.framing (g s)).1 b.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last i) = 0) :
    HasCriticalPointsIn (fun J ↦ J.IsAllowed (i + 1) ∧ J.IsBirthSlope i) (X.family g) :=
  IsProfileModel.hasCriticalPointsIn_isBirthSlope X.framing X.isProfileModel X.straight.fold.smooth
    g horth fun s x _ _ _ ↦ X.straight.fold.third (g s) x

end CobordismGeneral.Generation
