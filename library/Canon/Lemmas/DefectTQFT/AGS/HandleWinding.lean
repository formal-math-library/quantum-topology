import Canon.DefectTQFT.AGS.CurveMonodromy
import Canon.DefectTQFT.AGS.FatGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# A map to the circle that counts the turns along the first band of the torus

On the part `y ≤ -1/2` of the band `0` of the punctured torus, where `z = y`, the angle rises
from `0` to `2π` while `x` runs from `1` to `2`; elsewhere the angle is `0`.

## Main results

* `DefectTQFT.AGS.bandMap_loops`: this map kills the loop of the second handle and not that of
  the first.
-/

open Set

noncomputable section

namespace DefectTQFT.AGS

/-- The fraction of a turn at the abscissa `x`. -/
def turnFraction (x : ℝ) : ℝ :=
  max 0 (min 1 (x - 1))

/-- The map of the surface of the punctured torus to the circle. -/
def bandMapFun (m : GluingPattern.Carrier.{0} (standardPattern 1)) : Circle :=
  haveI := Classical.propDecidable (m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 ≤ -1 / 2)
  if m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 ≤ -1 / 2 then
    Circle.exp (2 * Real.pi * turnFraction (m.down.1.1 0)) else 1

theorem toEquiv_standardPattern_one :
    (((standardPattern 1).toEquiv (.inl (0 : Fin (2 * 1))) : ℕ) = 0 ∧
      ((standardPattern 1).toEquiv (.inr (0 : Fin (2 * 1))) : ℕ) = 2) ∧
    ((standardPattern 1).toEquiv (.inl (1 : Fin (2 * 1))) : ℕ) = 1 ∧
      ((standardPattern 1).toEquiv (.inr (1 : Fin (2 * 1))) : ℕ) = 3 := by
  decide

theorem exp_turnFraction_of_le {x : ℝ} (h : x ≤ 1 ∨ 2 ≤ x) :
    Circle.exp (2 * Real.pi * turnFraction x) = 1 := by
  rcases h with h | h
  · simp [turnFraction, min_eq_right (show x - 1 ≤ 1 by linarith),
      max_eq_left (show x - 1 ≤ 0 by linarith)]
  · simp [turnFraction, min_eq_left (show (1 : ℝ) ≤ x - 1 by linarith)]

theorem continuous_bandMapFun : Continuous bandMapFun := by
  classical
  have hp : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have h0 : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp hp)
  have h1 : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (continuous_fst.comp hp)
  have hz : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) => m.down.1.2 :=
    continuous_snd.comp hp
  have he : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern 1) =>
      Circle.exp (2 * Real.pi * turnFraction (m.down.1.1 0)) :=
    Circle.exp.continuous.comp (continuous_const.mul
      (continuous_const.max (continuous_const.min (h0.sub continuous_const))))
  refine Continuous.congr (f := fun m : GluingPattern.Carrier.{0} (standardPattern 1) =>
    if m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 ≤ -1 / 2 then
      Circle.exp (2 * Real.pi * turnFraction (m.down.1.1 0)) else 1)
    (Continuous.if (fun m hm => ?_) he continuous_const) fun m => by
      unfold bandMapFun
      congr 1
  have hA : IsClosed {m : GluingPattern.Carrier.{0} (standardPattern 1) |
      m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 ≤ -1 / 2} :=
    (isClosed_eq hz h1).inter (isClosed_le h1 continuous_const)
  have hB : IsClosed {m : GluingPattern.Carrier.{0} (standardPattern 1) |
      -1 / 2 ≤ m.down.1.1 1 ∨ m.down.1.2 = 2 * m.down.1.1 1} :=
    (isClosed_le continuous_const h1).union (isClosed_eq hz (continuous_const.mul h1))
  have hcover : {m : GluingPattern.Carrier.{0} (standardPattern 1) |
      m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 ≤ -1 / 2}ᶜ ⊆
      {m | -1 / 2 ≤ m.down.1.1 1 ∨ m.down.1.2 = 2 * m.down.1.1 1} := by
    intro m hm
    rcases m.down.2 with ⟨h, -, -⟩ | ⟨i, -, hi⟩
    · exact Or.inl (by linarith)
    · rcases le_or_gt (-1 / 2) (m.down.1.1 1) with h | h
      · exact Or.inl h
      · rw [min_eq_left (by linarith : m.down.1.1 1 ≤ 0)] at hi
        fin_cases i
        · exact absurd ⟨by simpa using hi, h.le⟩ hm
        · exact Or.inr (by norm_num at hi; linarith)
  have hmA : m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 1 ≤ -1 / 2 :=
    hA.closure_subset (frontier_subset_closure hm)
  have hmB := closure_minimal hcover hB
    (frontier_subset_closure (by rwa [frontier_compl]))
  have hy : m.down.1.1 1 = -1 / 2 := by
    rcases hmB with h | h <;> linarith [hmA.1, hmA.2]
  refine exp_turnFraction_of_le ?_
  rcases m.down.2 with ⟨h, -, -⟩ | ⟨i, hi, hiz⟩
  · linarith
  · rw [min_eq_left (by linarith : m.down.1.1 1 ≤ 0), hmA.1] at hiz
    obtain ⟨⟨ha, hb⟩, -⟩ := toEquiv_standardPattern_one
    fin_cases i
    · rcases hi.2 with ⟨-, h⟩ | ⟨h, -⟩
      · rcases h with h | h
        · have := h.2
          simp only [Fin.isValue, Fin.zero_eta, ha] at this
          exact Or.inl (by norm_num at this; linarith)
        · have := h.1
          simp only [Fin.isValue, Fin.zero_eta, hb] at this
          exact Or.inr (by norm_num at this; linarith)
      · linarith
    · norm_num at hiz
      linarith

/-- The map, bundled. -/
def bandMap : C(GluingPattern.Carrier.{0} (standardPattern 1), Circle) :=
  ⟨bandMapFun, continuous_bandMapFun⟩

theorem extend_segment {a b : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (Path.segment a b).extend s = a + s • (b - a) := by
  rw [Path.extend_apply _ hs, Path.segment_apply, AffineMap.lineMap_apply_module']
  exact add_comm _ _

/-- The map sends the loop of the first handle once around the circle and that of the second
handle to the point `1`. -/
theorem bandMap_loops :
    FundamentalGroup.Concat.map bandMap rfl
        (graphClassHom (standardPattern 1) (FreeGroup.of 0)) ≠ 1 ∧
      FundamentalGroup.Concat.map bandMap rfl
        (graphClassHom (standardPattern 1) (FreeGroup.of 1)) = 1 := by
  classical
  obtain ⟨⟨ha, hb⟩, -⟩ := toEquiv_standardPattern_one
  have hval : ∀ i t, bandMap (handleLoop (standardPattern 1) i t) =
      if ((i : ℕ) + 1 : ℝ) * min ((planeLoop (standardPattern 1) i).extend t 1) 0 =
          (planeLoop (standardPattern 1) i).extend t 1 ∧
          (planeLoop (standardPattern 1) i).extend t 1 ≤ -1 / 2 then
        Circle.exp (2 * Real.pi *
          turnFraction ((planeLoop (standardPattern 1) i).extend t 0)) else 1 := fun i t => by
    rw [Path.extend_apply _ t.2]
    show bandMapFun _ = _
    unfold bandMapFun
    by_cases hc : ((i : ℕ) + 1 : ℝ) * min (planeLoop (standardPattern 1) i t 1) 0 =
        planeLoop (standardPattern 1) i t 1 ∧ planeLoop (standardPattern 1) i t 1 ≤ -1 / 2
    · exact (if_pos hc).trans (if_pos hc).symm
    · exact (if_neg hc).trans (if_neg hc).symm
  have hone : ∀ t, bandMap (handleLoop (standardPattern 1) 1 t) = 1 := fun t => by
    rw [hval, if_neg]
    rintro ⟨h, h'⟩
    rw [min_eq_left (by linarith)] at h
    rw [Path.extend_apply _ t.2] at h h'
    norm_num at h h'
    linarith
  have hzero : ∀ t : unitInterval, bandMap (handleLoop (standardPattern 1) 0 t) =
      Circle.exp (2 * Real.pi * max 0 (min 1 (16 * (t : ℝ) - 5 / 2))) := fun t => by
    rw [hval]
    have ht0 := t.2.1
    have ht1 := t.2.2
    unfold planeLoop
    have h0 : max 0 (min 1 (16 * (t : ℝ) - 5 / 2)) = 0 ∨ 1 / 8 ≤ (t : ℝ) := by
      rcases le_or_gt (1 / 8) (t : ℝ) with h | h
      · exact Or.inr h
      · exact Or.inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
    have h1 : max 0 (min 1 (16 * (t : ℝ) - 5 / 2)) = 1 ∨ (t : ℝ) ≤ 1 / 4 := by
      rcases le_or_gt (t : ℝ) (1 / 4) with h | h
      · exact Or.inr h
      · exact Or.inl (by rw [min_eq_left (by linarith : (1 : ℝ) ≤ _), max_eq_right zero_le_one])
    rcases le_or_gt (t : ℝ) (1 / 2) with hA | hA
    · rw [Path.extend_trans_of_le_half _ _ hA]
      rcases le_or_gt (2 * (t : ℝ)) (1 / 2) with hB | hB
      · rw [Path.extend_trans_of_le_half _ _ hB]
        rcases le_or_gt (2 * (2 * (t : ℝ))) (1 / 2) with hC | hC
        · rw [Path.extend_trans_of_le_half _ _ hC]
          have h2 : Circle.exp (2 * Real.pi * max 0 (min 1 (16 * (t : ℝ) - 5 / 2))) = 1 := by
            rcases h0 with h | h
            · simp [h]
            · rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
              simp
          rw [h2]
          rcases le_or_gt (2 * (2 * (2 * (t : ℝ)))) (1 / 2) with hD | hD
          · rw [Path.extend_trans_of_le_half _ _ hD, extend_segment ⟨by linarith, by linarith⟩]
            simp only [footVec, baseVec, ha]
            rw [if_neg]
            rintro ⟨-, h⟩
            norm_num at h
          · rw [Path.extend_trans_of_half_le _ _ hD.le,
              extend_segment ⟨by linarith, by linarith⟩]
            simp only [footVec, ha]
            split_ifs
            · exact exp_turnFraction_of_le (Or.inl (by norm_num))
            · rfl
        · rw [Path.extend_trans_of_half_le _ _ hC.le, extend_segment ⟨by linarith, by linarith⟩]
          simp only [footVec, ha, hb]
          rw [if_pos (by constructor <;> norm_num)]
          congr 2
          norm_num [turnFraction]
          congr 2
          ring
      · rw [Path.extend_trans_of_half_le _ _ hB.le, extend_segment ⟨by linarith, by linarith⟩]
        simp only [footVec, hb]
        rcases h1 with h | h
        · rw [h]
          split_ifs
          · rw [exp_turnFraction_of_le (Or.inr (by norm_num))]
            simp
          · simp
        · linarith
    · rw [Path.extend_trans_of_half_le _ _ hA.le, extend_segment ⟨by linarith, by linarith⟩]
      simp only [footVec, baseVec, hb]
      rcases h1 with h | h
      · rw [h, if_neg]
        · simp
        · rintro ⟨-, h'⟩
          norm_num at h'
      · linarith
  constructor
  · intro h
    have hh : Path.Homotopic ((handleLoop (standardPattern 1) 0).map bandMap.continuous)
        (Path.refl _) := by
      have hg : graphClassHom (standardPattern 1) (FreeGroup.of 0) =
          FundamentalGroup.Concat.mk (handleLoop (standardPattern 1) 0) :=
        FreeGroup.lift_apply_of ..
      rw [hg] at h
      have h' := congrArg MulOpposite.unop h
      change FundamentalGroup.mapOfEq bandMap rfl (FundamentalGroup.fromPath _) = 1 at h'
      rw [FundamentalGroup.mapOfEq_apply] at h'
      exact Path.Homotopic.Quotient.eq.1 h'
    let L : C(unitInterval, ℝ) :=
      ⟨fun t => 2 * Real.pi * max 0 (min 1 (16 * (t : ℝ) - 5 / 2)), by fun_prop⟩
    have e0 : bandMap (handleLoop (standardPattern 1) 0 0) = Circle.exp (L 0) := hzero 0
    have hs : bandMap (basePoint (standardPattern 1)) = Circle.exp 0 := by
      rw [← (handleLoop (standardPattern 1) 0).source, e0]
      norm_num [L]
    have e := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := ((handleLoop (standardPattern 1) 0).map bandMap.continuous).toContinuousMap)
      (γ₁ := (Path.refl _).toContinuousMap) hh 0 (by simpa using hs) (by simpa using hs)
    have hL : L = Circle.isCoveringMap_exp.liftPath
        ((handleLoop (standardPattern 1) 0).map bandMap.continuous).toContinuousMap 0
        (by simpa using hs) :=
      (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2
        ⟨funext fun t => (hzero t).symm, by norm_num [L]⟩
    have hc : ContinuousMap.const _ (0 : ℝ) = Circle.isCoveringMap_exp.liftPath
        (Path.refl (bandMap (basePoint (standardPattern 1)))).toContinuousMap 0
        (by simpa using hs) :=
      (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun t => hs.symm, rfl⟩
    rw [← hL, ← hc] at e
    norm_num [L] at e
  · rw [show graphClassHom (standardPattern 1) (FreeGroup.of 1) =
      FundamentalGroup.Concat.mk (handleLoop (standardPattern 1) 1) from FreeGroup.lift_apply_of ..]
    refine MulOpposite.unop_injective ?_
    change FundamentalGroup.mapOfEq bandMap rfl (FundamentalGroup.fromPath _) = _
    rw [FundamentalGroup.mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk ?_
    refine Path.ext (funext fun t => ?_)
    show bandMap (handleLoop (standardPattern 1) 1 t) = bandMap (basePoint (standardPattern 1))
    rw [hone, ← (handleLoop (standardPattern 1) 1).source, hone]

end DefectTQFT.AGS
