/-
The drawing with a valley and the middle turn, for the picture of the new core.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnPull

/-!
# The pull to the drawing with a valley

The shear raises the arc towards both poles by less than `9 / 4 ε`, by an amount which is
constant near the middle, and the quarter turn at the middle has the radius `ε / 80`.  The turn
fades in the height as the turn it replaces, so the pull is supported in the column.

## Main results

* `DefectTQFT.FRS.exists_valleyPull`: the equivalence which takes the tube to the drawing.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Real
open DGGPR.Spanning (column columnSlab)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

namespace Horseshoe

variable {ε : ℝ}

/-- A smooth absolute value which is zero within `b` of zero. -/
def flatAbs (b v : ℝ) : ℝ :=
  v * (smoothTransition (v / b - 1) - smoothTransition (-v / b - 1))

/-- The rise along the core, a function of the cosine of the place: `ε / 4` where that is at most
`ε / 960` in absolute value, largest at the two poles. -/
def valleyShift (ε u : ℝ) : ℝ :=
  ε / 4 + 2 * ε * (flatAbs (ε / 960) (cos u) / (ε / 4 + flatAbs (ε / 960) (cos u)))

/-- The amount of the shear with a valley. -/
def valleyWeight (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 - lowerWeight (p.1 / ε)) * shearCutoff ε p * valleyShift ε (sliceAngle p)

/-- The shear of the drawing with a valley. -/
def valleyShear (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 + valleyWeight ε p)

/-- From the tube to the column, with a quarter turn of radius `ε / 80` at the middle. -/
def valleyPull (ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  columnUndo ε ∘ bendUndo ε ∘ valleyShear ε ∘
    discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius (ε / 80)) ∘ polesUndo ε ∘ spiralsUndo ∘
      tubeUndo

theorem flatAbs_nonneg {b : ℝ} (hb : 0 < b) (v : ℝ) : 0 ≤ flatAbs b v := by
  rcases le_total 0 v with h | h
  · rw [flatAbs, smoothTransition.zero_of_nonpos (x := -v / b - 1)
      (by linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h) hb.le]), sub_zero]
    exact mul_nonneg h (smoothTransition.nonneg _)
  · rw [flatAbs, smoothTransition.zero_of_nonpos (x := v / b - 1)
      (by linarith [div_nonpos_of_nonpos_of_nonneg h hb.le]), zero_sub, mul_neg, neg_nonneg]
    exact mul_nonpos_of_nonpos_of_nonneg h (smoothTransition.nonneg _)

/-- The rise is at most `9 / 4 ε`. -/
theorem abs_valleyShift_le (hε : 0 < ε) (u : ℝ) : |valleyShift ε u| ≤ 9 / 4 * ε := by
  rw [valleyShift, abs_le]
  set g := flatAbs (ε / 960) (cos u)
  have hg : 0 ≤ g := flatAbs_nonneg (by positivity) _
  have h2 : g / (ε / 4 + g) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h3 : 0 ≤ g / (ε / 4 + g) := by positivity
  constructor <;> nlinarith

theorem contDiff_valleyWeight (hε : 0 < ε) : ContDiff ℝ ∞ (valleyWeight ε) := by
  have hf : ContDiff ℝ ∞ (flatAbs (ε / 960)) :=
    contDiff_id.mul ((smoothTransition.contDiff.comp (by fun_prop)).sub
      (smoothTransition.contDiff.comp (by fun_prop)))
  have hv : ContDiff ℝ ∞ (valleyShift ε) :=
    contDiff_const.add (contDiff_const.mul ((hf.comp contDiff_cos).div
      (contDiff_const.add (hf.comp contDiff_cos)) fun u =>
        (add_pos_of_pos_of_nonneg (show 0 < ε / 4 by positivity)
          (flatAbs_nonneg (show 0 < ε / 960 by positivity) _)).ne'))
  exact ((contDiff_const.sub (contDiff_lowerWeight.comp (by fun_prop))).mul
    contDiff_shearCutoff).mul (hv.comp contDiff_sliceAngle)

/-- The amount of the shear changes by less than `1` per unit of the vertical. -/
theorem abs_fderiv_valleyWeight_lt (hε : 0 < ε) (p : ℝ × ℝ × ℝ) :
    |fderiv ℝ (valleyWeight ε) p (0, 0, 1)| < 1 := by
  obtain ⟨η, x, z⟩ := p
  have hcurve : HasDerivAt (fun t => (η, x, t)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) z :=
    (hasDerivAt_const z η).prodMk ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))
  have hl : HasDerivAt (fun t => valleyWeight ε (η, x, t))
      (fderiv ℝ (valleyWeight ε) (η, x, z) (0, 0, 1)) z :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t => (η, x, t)) z
      ((contDiff_valleyWeight hε).differentiable (by simp) (η, x, z)).hasFDerivAt hcurve :)
  set u := sliceAngle (η, x, z) with hu
  set A := 1 - lowerWeight (η / ε) with hA
  set B := smoothTransition (2 * (1 - η ^ 2)) * (smoothTransition ((x + 1 / 10) * 20) *
    smoothTransition ((π + 1 / 10 - x) * 20)) with hB
  have hat : HasDerivAt (fun t => (400 * ε ^ 2 - t ^ 2) / (384 * ε ^ 2))
      (-(2 * z) / (384 * ε ^ 2)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_sub (400 * ε ^ 2)).div_const (384 * ε ^ 2)
  have hmain := ((((hasDerivAt_smoothTransition _).comp z hat).mul_const B).const_mul A).mul_const
    (valleyShift ε u)
  have heq : (fun t => valleyWeight ε (η, x, t)) = fun t => A *
      ((smoothTransition ∘ fun t => (400 * ε ^ 2 - t ^ 2) / (384 * ε ^ 2)) t * B) *
      valleyShift ε u := funext fun t => by
    have hut : sliceAngle (η, x, t) = u := rfl
    simp only [valleyWeight, shearCutoff, hut, hA, hB, Function.comp_apply]
    ring
  rw [heq] at hl
  rw [hl.unique hmain]
  have hmem : ∀ y, |smoothTransition y| ≤ 1 := fun y =>
    abs_le.2 ⟨by linarith [smoothTransition.nonneg y], smoothTransition.le_one y⟩
  have hlow : lowerWeight (η / ε) = smoothTransition (-(16 * (η / ε)) - 1) := rfl
  have hA1 : |A| ≤ 1 := abs_le.2
    ⟨by linarith [smoothTransition.le_one (-(16 * (η / ε)) - 1)],
      by linarith [smoothTransition.nonneg (-(16 * (η / ε)) - 1)]⟩
  have hB1 : |B| ≤ 1 := by
    rw [hB, abs_mul, abs_mul]
    exact mul_le_one₀ (hmem _) (by positivity) (mul_le_one₀ (hmem _) (abs_nonneg _) (hmem _))
  rw [abs_mul, abs_mul A, abs_mul _ B]
  refine (mul_le_mul ((mul_le_of_le_one_left (by positivity) hA1).trans
    ((mul_le_of_le_one_right (abs_nonneg _) hB1).trans (abs_slope_cutoff_le hε z)))
    (abs_valleyShift_le hε u) (abs_nonneg _) (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
  linarith

/-- The shear with a valley and the middle turn are a diffeomorphism inside `pullSupport ε`. -/
theorem exists_valleyStage (hε : 0 < ε) :
    ∃ S : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ p ∉ pullSupport ε, S p = p) ∧
      ∀ p : ℝ × ℝ × ℝ, |p.1| ≤ 4 / 5 → S p = valleyShear ε
        (discTurn (π / 2) (fun _ => -(π / 2)) (middleRadius (ε / 80)) p) := by
  have h0 : ∀ p : ℝ × ℝ × ℝ,
      1 ≤ |p.1| ∨ p.2.1 ∉ Ioo (-(1 / 10)) (π + 1 / 10) ∨ 20 * ε ≤ |p.2.2| →
        valleyWeight ε p = 0 := fun p hp => by
    simp [valleyWeight, shearCutoff_eq_zero hε hp]
  have hs : HasCompactSupport (valleyWeight ε) := HasCompactSupport.intro
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-(1 / 10) : ℝ) (π + 1 / 10) ×ˢ Icc (-(20 * ε)) (20 * ε)))
    fun p hp => h0 p (by
      by_contra h
      simp only [not_or, not_le, not_not] at h
      exact hp ⟨abs_le.1 h.1.le, Ioo_subset_Icc_self h.2.1, abs_le.1 h.2.2.le⟩)
  obtain ⟨Sv, hSv, -, -⟩ := exists_verticalShear (contDiff_valleyWeight hε)
    (fun p => (abs_lt.1 (abs_fderiv_valleyWeight_lt hε p)).1) hs
  have hr : 0 < ε / 80 := by positivity
  let Mt : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := discTurn (π / 2) (fun η => -middleFade η) (middleRadius (ε / 80))
      invFun := discTurn (π / 2) middleFade (middleRadius (ε / 80))
      left_inv := discTurn_neg' _ _ _
      right_inv := discTurn_neg _ _ _
      contMDiff_toFun :=
        (contDiff_discTurn _ contDiff_middleFade.neg (contDiff_middleRadius hr)).contMDiff
      contMDiff_invFun :=
        (contDiff_discTurn _ contDiff_middleFade (contDiff_middleRadius hr)).contMDiff }
  have happ : ∀ p, Mt.trans Sv p = valleyShear ε
      (discTurn (π / 2) (fun η => -middleFade η) (middleRadius (ε / 80)) p) := fun p => hSv _
  refine ⟨Mt.trans Sv, fun p hp => ?_, fun p hp => ?_⟩
  · rw [happ, discTurn_fade_of_notMem (φ := fun η => -middleFade η) hr (by linarith)
      (fun η h => by rw [middleFade_of_ge h, neg_zero]) hp, valleyShear,
      apply_eq_self_of_notMem hε (w := valleyWeight ε)
        (fun q hq => by simp [valleyWeight, hq]) h0 hp, add_zero]
  · rw [happ]
    simp only [discTurn, middleFade_of_le hp]

end Horseshoe

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P Q : DecoratedSurface C} {W : BordismB P.surface Q.surface} {τ : Circle × ℂ → W.carrier}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- **The member map with the valley.**  An equivalence supported in the column takes the tube to
the drawing with a valley. -/
theorem exists_valleyPull (Sg : RT.TubeSurgery W τ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ H : Sg.manifold.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Sg.manifold.carrier,
      CGP.IsBordismEquiv Sg.manifold Sg.manifold H ∧
      (∀ y ∉ tubeColumn Sg ε '' columnSlab, ∀ᶠ y' in 𝓝 y, H y' = y') ∧
      ∀ q : ℝ × ℝ × ℝ, Horseshoe.loopUndo ε q ∈ Horseshoe.loopDomain ε →
        |(Horseshoe.spiralsUndo (Horseshoe.tubeUndo q)).1| ≤ 4 / 5 →
          H (tubePlace Sg q) = tubeColumn Sg ε (Horseshoe.valleyPull ε q) := by
  obtain ⟨S, hS, hval'⟩ := Horseshoe.exists_valleyStage hε
  obtain ⟨H, hH, hout, hval⟩ := exists_tubePull Sg hε hε1 S hS
  refine ⟨H, hH, hout, fun q hq hh => ?_⟩
  rw [hval q hq hh,
    hval' (Horseshoe.polesUndo ε (Horseshoe.spiralsUndo (Horseshoe.tubeUndo q))) hh]
  rfl

end DefectTQFT.FRS

end
