import Canon.CobordismLow.DimensionOne.Proofs.Circles.GapBump
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.CobordismProgram.Wall.Proofs.Slices.RisingSides
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tilting the first coordinate by the last time

A move of the first coordinate by a small multiple of the arctangent of the last time, cut off over
the intervals of the first time.  It keeps all times, so it fits every family, and on the wall it
adds a positive multiple of the determinant of the times to the rise.

## Main definitions

* `CobordismProgram.Walls.tiltMove I N ε`: the move, over the stages and parameters.

## Main results

* `CobordismProgram.Walls.fits_tiltMove`, `wallDiff_tiltMove`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.DimensionOne (gapBump gapProfile)
open CobordismGeneral.Slices (lastTimes)
open scoped unitInterval ContDiff

noncomputable section

namespace CobordismProgram.Walls

/-- The amount of tilting at a stage: none up to the middle, then up to `ε`. -/
def tiltAmount (ε : ℝ) (r : I) : ℝ := ε * max 0 (2 * (r : ℝ) - 1)

/-- The amount depends continuously on the stage. -/
theorem continuous_tiltAmount (ε : ℝ) : Continuous (tiltAmount ε) := by
  unfold tiltAmount
  fun_prop

/-- The amount lies between nothing and `ε`. -/
theorem tiltAmount_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) (r : I) : tiltAmount ε r ∈ Icc 0 ε :=
  ⟨mul_nonneg hε (le_max_left _ _),
    mul_le_of_le_one_right hε (max_le zero_le_one (by linarith [r.2.2]))⟩

/-- The chart space in which the tilt is made. -/
abbrev TiltSpace (N : ℕ) : Type := (Fin (N + 1) → ℝ) × (Fin 2 → ℝ)

variable {k l : ℕ} (J : IntervalFamily k l) (N : ℕ) (ε : ℝ)

/-- The change of the tilt: the first coordinate moves. -/
def tiltChange (q : TiltSpace N × (I × Canon.TopologicalSimplex l)) : TiltSpace N :=
  (Pi.single 0 (tiltAmount ε q.2.1 * (Real.arctan (q.1.2 1) * gapBump J (q.1.2 0, q.2.2))), 0)

/-- The change is smooth along fibres. -/
theorem isSmoothAlongFibres_tiltChange : IsSmoothAlongFibres (tiltChange J N ε) univ := by
  let Q := ℝ × ((Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ))
  let ι : ℝ →L[ℝ] TiltSpace N :=
    (ContinuousLinearMap.inl ℝ (Fin (N + 1) → ℝ) (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) ↦ ℝ) 0)
  let G : TiltSpace N × Q → TiltSpace N := fun z ↦
    ι (z.2.1 * (Real.arctan (z.1.2 1) * gapProfile k (z.1.2 0, z.2.2)))
  have hG : ContDiff ℝ ∞ G := ι.contDiff.comp ((contDiff_fst.comp contDiff_snd).mul
    ((Real.contDiff_arctan.comp ((contDiff_apply ℝ ℝ 1).comp (contDiff_snd.comp contDiff_fst))).mul
      ((CobordismLow.DimensionOne.contDiff_gapProfile k).comp
        (((contDiff_apply ℝ ℝ 0).comp (contDiff_snd.comp contDiff_fst)).prodMk
          (contDiff_snd.comp contDiff_snd)))))
  exact IsSmoothAlongFibres.of_contDiff_param hG
    (((continuous_tiltAmount ε).comp continuous_fst).prodMk
      ((CobordismLow.DimensionOne.continuous_ends J).comp continuous_snd)) univ

/-- The derivative of the change. -/
theorem fibreDeriv_tiltChange (q : TiltSpace N × (I × Canon.TopologicalSimplex l))
    (v : TiltSpace N) :
    fibreDeriv (tiltChange J N ε) q v = (Pi.single 0 (tiltAmount ε q.2.1 *
      (1 / (1 + q.1.2 1 ^ 2) * gapBump J (q.1.2 0, q.2.2) * v.2 1 + Real.arctan (q.1.2 1) *
        deriv (fun t ↦ gapBump J (t, q.2.2)) (q.1.2 0) * v.2 0)), 0) := by
  let p : Fin 2 → TiltSpace N →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let ι : ℝ →L[ℝ] TiltSpace N :=
    (ContinuousLinearMap.inl ℝ (Fin (N + 1) → ℝ) (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) ↦ ℝ) 0)
  have h₁ := (Real.hasDerivAt_arctan (q.1.2 1)).comp_hasFDerivAt (f := fun e ↦ p 1 e) q.1
    (p 1).hasFDerivAt
  have h₀ : HasDerivAt (fun t ↦ gapBump J (t, q.2.2))
      (deriv (fun t ↦ gapBump J (t, q.2.2)) (q.1.2 0)) (q.1.2 0) :=
    ((CobordismLow.DimensionOne.isSmoothAlongFibres_gapBump J).1 (q.1.2 0, q.2.2)
      trivial).differentiableAt (by simp) |>.hasDerivAt
  have h₂ := h₀.comp_hasFDerivAt (f := fun e ↦ p 0 e) q.1 (p 0).hasFDerivAt
  have h := ι.hasFDerivAt.comp q.1 ((h₁.mul h₂).const_mul (tiltAmount ε q.2.1))
  refine (congrArg (fun A : TiltSpace N →L[ℝ] TiltSpace N ↦ A v)
    (show fibreDeriv (tiltChange J N ε) q = _ from h.fderiv)).trans ?_
  refine Prod.ext ?_ rfl
  funext j
  rcases eq_or_ne j 0 with rfl | hj
  · simp [ι, p]
    ring
  · simp [ι, p, Pi.single_eq_of_ne hj]

/-- **The tilt.** -/
def tiltMove : Move 2 (N + 1) (I × Canon.TopologicalSimplex l) where
  change := tiltChange J N ε
  isSmoothAlongFibres := isSmoothAlongFibres_tiltChange J N ε
  injective p x x' h := by
    have h₂ : x.2 = x'.2 := by simpa [tiltChange] using congrArg Prod.snd h
    refine Prod.ext ?_ h₂
    simpa [tiltChange, h₂] using congrArg Prod.fst h
  injective_fibreDeriv q v v' h := by
    simp only [fibreDeriv_tiltChange] at h
    have h₂ : v.2 = v'.2 := by simpa using congrArg Prod.snd h
    refine Prod.ext ?_ h₂
    simpa [h₂] using congrArg Prod.fst h
  bounded := by
    obtain ⟨C, hC₀, hC⟩ := CobordismLow.DimensionOne.exists_gapBump_bound J
    refine ⟨|ε| * (2 * C), fun q ↦ max_le ?_ ?_⟩
    · change ‖Pi.single (M := fun _ : Fin (N + 1) ↦ ℝ) 0 _‖ ≤ _
      rw [Pi.norm_single, Real.norm_eq_abs, abs_mul, abs_mul, tiltAmount, abs_mul]
      refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ?_)
        (mul_le_mul (abs_le.2 ?_) ?_ (abs_nonneg _) zero_le_two) (by positivity) (abs_nonneg _)
      · rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith [q.2.1.2.2])
      · constructor <;>
          linarith [Real.neg_pi_div_two_lt_arctan (q.1.2 1),
            Real.arctan_lt_pi_div_two (q.1.2 1), Real.pi_le_four]
      · rw [abs_of_nonneg (CobordismLow.DimensionOne.gapBump_nonneg J _)]
        exact (hC _ _).1
    · simp only [tiltChange, norm_zero]
      positivity

variable {a : SimplexCategory}
  (w : C(Canon.TopologicalSimplex a.len, I × Canon.TopologicalSimplex l))

/-- Tilting keeps all times. -/
theorem time_tiltMove (p : Point 2 a.len) : (((tiltMove J N ε).pull w).apply p).1.2 = p.1.2 := by
  rw [Move.time_apply]
  exact add_zero _

/-- Tilting moves the first coordinate. -/
theorem wallCoord_tiltMove (p : Point 2 a.len) :
    wallCoord (((tiltMove J N ε).pull w).apply p).1 = wallCoord p.1 +
      tiltAmount ε (w p.2).1 * (Real.arctan (p.1.2 1) * gapBump J (p.1.2 0, (w p.2).2)) := by
  simp [wallCoord, Move.apply, Move.pull, tiltMove, tiltChange, inclLinear, projLinear]

/-- Tilting keeps the times of vectors. -/
theorem time_tangentMap_tiltMove (p : Point 2 a.len) (v : Ambient 2) :
    (((tiltMove J N ε).pull w).tangentMap p v).2 = v.2 := by
  change (v + inclLinear 2 (N + 1) (fibreDeriv (tiltChange J N ε)
    (projLinear 2 (N + 1) p.1, w p.2) (projLinear 2 (N + 1) v))).2 = v.2
  rw [fibreDeriv_tiltChange]
  simp [inclLinear]

/-- **The first coordinates of tilted vectors.** -/
theorem wallDiff_tiltMove (p : Point 2 a.len) (v : Fin 2 → Ambient 2) :
    wallDiff (((tiltMove J N ε).pull w).tangentMap p ∘ v) = wallDiff v + tiltAmount ε (w p.2).1 •
      ((1 / (1 + p.1.2 1 ^ 2) * gapBump J (p.1.2 0, (w p.2).2)) • lastTimes v +
        (Real.arctan (p.1.2 1) * deriv (fun t ↦ gapBump J (t, (w p.2).2)) (p.1.2 0)) •
          timesRow 0 v) := by
  funext j
  change wallCoord (v j + inclLinear 2 (N + 1) (fibreDeriv (tiltChange J N ε)
    (projLinear 2 (N + 1) p.1, w p.2) (projLinear 2 (N + 1) (v j)))) = _
  rw [fibreDeriv_tiltChange]
  simp [wallCoord, wallDiff, inclLinear, projLinear, lastTimes, timesRow]
  ring

/-- Tilting fits every family. -/
theorem fits_tiltMove {m : ℕ} {k' : Fin 2 → ℕ} {τ : BordismFamily 2 m k' a.len}
    (hN : IsChartBound τ (N + 1)) : ((tiltMove J N ε).pull w).Fits τ where
  exists_support := ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ Or.inl rfl⟩
  submersive β p hp i j hij z := by
    rw [time_tiltMove] at hij
    obtain ⟨e, he, hez⟩ := (τ.isBordismFamily β).submersive p hp i j hij z
    exact ⟨_, Submodule.mem_map_of_mem he, fun i' hi' ↦
      (congrFun (time_tangentMap_tiltMove J N ε w p e) i').trans (hez i' hi')⟩
  chart := hN

end CobordismProgram.Walls
