/-
The pull to the drawing is an immersion over the slab.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pulled

/-!
# The pull is an immersion

Every step of the pull has a smooth inverse where the point lies over the slab, so its differential
there is injective: a velocity and a framing that are independent in the tube stay independent in
the drawing.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.injective_fderiv_risingPull`: the differential is injective.
* `DefectTQFT.FRS.Horseshoe.linearIndependent_risingPull`: independence is kept.
-/

open Set Real Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε R : ℝ}

/-- The pull has a smooth left inverse over the slab. -/
theorem exists_leftInverse_risingPull (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32) :
    ∃ G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ G ∧
      ∀ w, (polesUndo ε (spiralsUndo (tubeUndo w))).2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8) →
        G (risingPull ε R w) = w := by
  obtain ⟨S, hS, -, -⟩ := exists_risingShear hε hR hRε
  have hspirals : ContDiff ℝ ∞ spirals := (contDiff_spiral π 1).comp (contDiff_spiral 0 (-1))
  have hturn : ∀ c, ContDiff ℝ ∞ (discTurn c (poleTurn ε) (poleRadius ε)) := fun c =>
    contDiff_discTurn c contDiff_poleTurn contDiff_poleRadius
  have hT : ContDiff ℝ ∞ (S.symm : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) := S.symm.contDiff
  have hST : ∀ p, S.symm (risingShear ε R p) = p := fun p => by rw [← hS, S.symm_apply_apply]
  generalize (S.symm : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = T at hT hST
  refine ⟨fun p => toTube (spirals (discTurn 0 (poleTurn ε) (poleRadius ε)
    (discTurn π (poleTurn ε) (poleRadius ε) (T (bendStep ε (columnCoord ε p)))))),
    ?_, fun w hw => ?_⟩
  · exact contDiff_toTube.comp (hspirals.comp ((hturn 0).comp ((hturn π).comp
      (hT.comp (contDiff_bendStep.comp contDiff_columnCoord)))))
  · have e : risingPull ε R w = columnUndo ε
        (bendUndo ε (risingShear ε R (polesUndo ε (spiralsUndo (tubeUndo w))))) := rfl
    have hm : (bendUndo ε (risingShear ε R (polesUndo ε (spiralsUndo (tubeUndo w))))).2.1 ∈
        Ioo (-(1 / 8)) (π + 1 / 8) := hw
    dsimp only
    rw [e, columnCoord_columnUndo hε hm, bendStep_bendUndo, hST]
    simp only [polesUndo, Function.comp_apply, discTurn_neg', spirals_spiralsUndo, toTube_tubeUndo]

/-- **The differential of the pull is injective over the slab.** -/
theorem injective_fderiv_risingPull (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32)
    {q : ℝ × ℝ × ℝ}
    (hq : (polesUndo ε (spiralsUndo (tubeUndo q))).2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8)) :
    Function.Injective (fderiv ℝ (risingPull ε R) q) := by
  obtain ⟨G, hG, hinv⟩ := exists_leftInverse_risingPull hε hR hRε
  have hs : Continuous spiralsUndo :=
    (contDiff_spiral 0 1).continuous.comp (contDiff_spiral π (-1)).continuous
  have hp : Continuous (fun w : ℝ × ℝ × ℝ => polesUndo ε (spiralsUndo (tubeUndo w))) :=
    (contDiff_polesUndo (ε := ε)).continuous.comp (hs.comp contDiff_tubeUndo.continuous)
  have hcont : Continuous fun w => (polesUndo ε (spiralsUndo (tubeUndo w))).2.1 :=
    hp.snd.fst
  have hev : G ∘ risingPull ε R =ᶠ[𝓝 q] id :=
    eventually_of_mem ((isOpen_Ioo.preimage hcont).mem_nhds hq) hinv
  have hcomp : (fderiv ℝ G (risingPull ε R q)).comp (fderiv ℝ (risingPull ε R) q) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    rw [← fderiv_comp q (hG.differentiable (by simp) _)
      ((contDiffAt_risingPull hq).differentiableAt (by simp)), hev.fderiv_eq, fderiv_id]
  exact Function.LeftInverse.injective (g := fderiv ℝ G (risingPull ε R q))
    fun v => DFunLike.congr_fun hcomp v

/-- A pair of independent vectors of the tube stays independent in the drawing. -/
theorem linearIndependent_risingPull (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32)
    {q v w : ℝ × ℝ × ℝ}
    (hq : (polesUndo ε (spiralsUndo (tubeUndo q))).2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8))
    (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![fderiv ℝ (risingPull ε R) q v, fderiv ℝ (risingPull ε R) q w] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t e
  refine h s t (injective_fderiv_risingPull hε hR hRε hq ?_)
  rw [map_zero, map_add, map_smul, map_smul, e]

end DefectTQFT.FRS.Horseshoe

end
