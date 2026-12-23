/-
A homeomorphism of the standard surface exchanging the meridian and the parallel of each handle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleBand
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Exchanging meridian and parallel

With `A` the turn along the tubes and `B` the turn along the bands, `H = A ∘ B ∘ A` fixes the rim
and sends, in the fundamental group at the base point, `αᵢ` to `βᵢ⁻¹` and `βᵢ` to
`βᵢ αᵢ βᵢ⁻¹`, the loop around the right foot: on loops `A` sends `βᵢ` to `βᵢ αᵢ` and fixes `αᵢ`,
`B` sends `αᵢ` to `αᵢ βᵢ⁻¹` and fixes `βᵢ`.

## Main results

* `FiniteTypeFoundations.exists_handleSwap`: the homeomorphism.
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations

section Paths

variable {E X : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [TopologicalSpace X]

/-- The image of a path in the parameters, between given points. -/
def liftedPath (Φ : C(E, X)) {a b : E} (c : Path a b) {x y : X} (hx : x = Φ a) (hy : y = Φ b) :
    Path x y :=
  (c.map Φ.continuous).cast hx hy

omit [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
theorem liftedPath_apply (Φ : C(E, X)) {a b : E} (c : Path a b) {x y : X} (hx : x = Φ a)
    (hy : y = Φ b) (t : I) : liftedPath Φ c hx hy t = Φ (c t) := rfl

/-- Paths with lifts with the same ends are homotopic. -/
theorem homotopic_of_lifts (Φ : C(E, X)) {x y : X} {γ₀ γ₁ : Path x y} {a b : E}
    (c₀ c₁ : Path a b) (h₀ : ∀ t, γ₀ t = Φ (c₀ t)) (h₁ : ∀ t, γ₁ t = Φ (c₁ t)) :
    γ₀.Homotopic γ₁ := by
  have hx : x = Φ a := by simpa using h₀ 0
  have hy : y = Φ b := by simpa using h₀ 1
  rw [show γ₀ = liftedPath Φ c₀ hx hy from Path.ext (funext h₀),
    show γ₁ = liftedPath Φ c₁ hx hy from Path.ext (funext h₁)]
  exact ((SimplyConnectedSpace.paths_homotopic c₀ c₁).map Φ).pathCast hx hy

omit [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
theorem lifts_trans (Φ : C(E, X)) {x y z : X} {γ : Path x y} {γ' : Path y z} {a b d : E}
    {c : Path a b} {c' : Path b d} (h : ∀ t, γ t = Φ (c t)) (h' : ∀ t, γ' t = Φ (c' t)) :
    ∀ t, (γ.trans γ') t = Φ ((c.trans c') t) := fun t => by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

omit [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
theorem lifts_symm (Φ : C(E, X)) {x y : X} {γ : Path x y} {a b : E}
    {c : Path a b} (h : ∀ t, γ t = Φ (c t)) : ∀ t, γ.symm t = Φ (c.symm t) :=
  fun _ => h _

end Paths

section Push

variable {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {x y z : X}

/-- The image of a path between fixed points. -/
def pushedPath (γ : Path x y) (hx : f x = x) (hy : f y = y) : Path x y :=
  (γ.map f.continuous).cast hx.symm hy.symm

theorem pushedPath_eq_self (γ : Path x y) (hx : f x = x) (hy : f y = y) (h : ∀ t, f (γ t) = γ t) :
    pushedPath f γ hx hy = γ :=
  Path.ext (funext h)

theorem pushedPath_trans (γ : Path x y) (γ' : Path y z) (hx : f x = x) (hy : f y = y)
    (hz : f z = z) :
    pushedPath f (γ.trans γ') hx hz = (pushedPath f γ hx hy).trans (pushedPath f γ' hy hz) :=
  Path.ext (funext fun t => by
    show f ((γ.trans γ') t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl)

theorem pushedPath_symm (γ : Path x y) (hx : f x = x) (hy : f y = y) :
    pushedPath f γ.symm hy hx = (pushedPath f γ hx hy).symm := rfl

/-- The class of the image of a path between fixed points. -/
theorem mk_pushedPath {γ γ' : Path x y} (h : γ.Homotopic γ') (hx : f x = x) (hy : f y = y) :
    Path.Homotopic.Quotient.mk (pushedPath f γ hx hy) =
      Path.Homotopic.Quotient.mk (pushedPath f γ' hx hy) :=
  Path.Homotopic.Quotient.eq.2
    ((h.map (⟨f, f.continuous⟩ : C(X, X))).pathCast hx.symm hy.symm)

end Push

variable {g : ℕ} (i : Fin g)

/-- The circle around the right foot of handle `i`, at the parameter `0` of the handle. -/
def footCircleRight : Path (footFront i true) (footFront i true) where
  toFun t := ⟨handleTubePoint i (0 : I) (2 * π * t), handleTubePoint_mem i 0 _⟩
  continuous_toFun :=
    ((continuous_handleTubePoint i).comp (Continuous.prodMk continuous_const
      (continuous_const.mul continuous_subtype_val))).subtype_mk _
  source' := Subtype.ext (by simp [footFront, handleTubePoint_zero_zero])
  target' := Subtype.ext (by simp [footFront, handleTubePoint, handlePoint, pairPoint])

/-- The strip over the band of handle `i`, in the angle and the depth, clamped. -/
def bandStrip : C(ℝ × ℝ, standardSurface g) where
  toFun q := handleBand g (i, Circle.exp q.1, projIcc ((-(1 / 24) : ℝ)) (1 / 24) (by norm_num) q.2)
  continuous_toFun := (handleBand g).continuous.comp (continuous_const.prodMk
    ((Circle.exp.continuous.comp continuous_fst).prodMk
      ((continuous_projIcc (h := (by norm_num : -(1 / 24 : ℝ) ≤ 1 / 24))).comp continuous_snd)))

/-- The square in front of the feet, clamped. -/
def frontStrip (g : ℕ) : C(ℝ × ℝ, standardSurface g) where
  toFun q := ⟨!₂[(projIcc (-1 : ℝ) 1 (by norm_num) q.1 : ℝ),
      (projIcc (-1 : ℝ) (-(1 / 12)) (by norm_num) q.2 : ℝ), 0],
    frontPoint_mem (abs_le.2 (projIcc (-1 : ℝ) 1 (by norm_num) q.1).2)
      (projIcc (-1 : ℝ) (-(1 / 12)) (by norm_num) q.2).2.1
      (projIcc (-1 : ℝ) (-(1 / 12)) (by norm_num) q.2).2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    · exact continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    · exact continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
    · exact continuous_const

/-- Half the depth of the feet over the stretched coordinate `X`. -/
def footProfile (X : ℝ) : ℝ :=
  √(max 0 (1 / 144 - (|X| - 1 / 4) ^ 2))

/-- The square between the feet, pushed in front of them. -/
def middlePoint (X s : ℝ) : Space :=
  handlePoint i X (max (-1) (min s (-footProfile X))) 0

theorem middlePoint_mem {X : ℝ} (hX : |X| ≤ 1 / 3) (s : ℝ) :
    middlePoint i X s ∈ standardSurface g := by
  have hp : footProfile X ≤ 1 / 12 := by
    rw [footProfile, Real.sqrt_le_left (by norm_num)]
    exact max_le (by norm_num) (by nlinarith [sq_nonneg (|X| - 1 / 4)])
  have hp0 : 0 ≤ footProfile X := Real.sqrt_nonneg _
  set y := max (-1) (min s (-footProfile X))
  have hy : y ≤ -footProfile X := max_le (by linarith) (min_le_right _ _)
  refine ⟨abs_handlePoint_zero_le i (by linarith) _ _, ?_, le_refl _, Or.inl ⟨rfl, fun j => ?_⟩⟩
  · show |y| ≤ 1
    exact abs_le.2 ⟨le_max_left _ _, by linarith⟩
  · rcases eq_or_ne j i with rfl | hji
    · rw [coreDistSq, middlePoint, handleCoord_handlePoint, sub_self, add_zero]
      show _ ≤ (√(X ^ 2 + 0 ^ 2) - 1 / 4) ^ 2 + y ^ 2
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
      have hsq : 1 / 144 - (|X| - 1 / 4) ^ 2 ≤ footProfile X ^ 2 := by
        rw [footProfile, Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
      nlinarith
    · refine (lt_coreDistSq_of_ne hji ?_).le
      rw [middlePoint, handleCoord_handlePoint, sub_self, add_zero]
      linarith

/-- The strip between the feet. -/
def middleStrip : C(ℝ × ℝ, standardSurface g) where
  toFun q := ⟨middlePoint i (projIcc (-(1 / 3) : ℝ) (1 / 3) (by norm_num) q.1) q.2,
    middlePoint_mem i (abs_le.2 (projIcc (-(1 / 3) : ℝ) (1 / 3) (by norm_num) q.1).2) _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold middlePoint footProfile handlePoint
    fun_prop

theorem middleStrip_apply {X s : ℝ} (hX : |X| ≤ 1 / 3) (hs : -1 ≤ s) (hsp : s ≤ -footProfile X) :
    (middleStrip i (X, s) : Space) = handlePoint i X s 0 := by
  show middlePoint i (projIcc (-(1 / 3) : ℝ) (1 / 3) _ X) s = _
  rw [projIcc_of_mem _ (abs_le.1 hX), middlePoint, min_eq_left hsp, max_eq_right hs]

theorem bandStrip_add_two_pi (φ v : ℝ) : bandStrip i (φ + 2 * π, v) = bandStrip i (φ, v) :=
  congrArg (fun ζ => handleBand g (i, ζ, projIcc ((-(1 / 24) : ℝ)) (1 / 24) (by norm_num) v))
    (Circle.exp_add_two_pi φ)

theorem coe_bandStrip {v : ℝ} (hv : |v| ≤ 1 / 24) (φ : ℝ) :
    (bandStrip i (φ, v) : Space) = handlePoint i (bandRadius v * Real.cos φ) v
      (bandRadius v * max 0 (Real.sin φ)) := by
  show bandPoint i (Circle.exp φ) (projIcc (-(1 / 24) : ℝ) (1 / 24) (by norm_num : (-(1 / 24) : ℝ) ≤ 1 / 24) v) = _
  rw [projIcc_of_mem _ (abs_le.1 hv), bandPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- Below the middle of the tube the band and the tube agree. -/
theorem tubeStrip_eq_bandStrip {t θ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hsin : Real.sin θ ≤ 0)
    (hcos : |Real.cos θ| ≤ 1 / 2) :
    tubeStrip i (t, θ) = bandStrip i (π * t, -(Real.cos θ / 12)) := by
  have hv : |-(Real.cos θ / 12)| ≤ 1 / 24 := by
    rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]; linarith
  refine Subtype.ext ?_
  rw [coe_tubeStrip i ht, coe_bandStrip i hv, handleTubePoint]
  have hs : √(1 / 144 - (-(Real.cos θ / 12)) ^ 2) = -(Real.sin θ / 12) := by
    rw [show 1 / 144 - (-(Real.cos θ / 12)) ^ 2 = (-(Real.sin θ / 12)) ^ 2 by
      linear_combination (-(1 : ℝ) / 144) * Real.sin_sq_add_cos_sq θ,
      Real.sqrt_sq (by linarith)]
  rw [bandRadius, hs, max_eq_right (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le ht.1) (mul_le_of_le_one_right Real.pi_pos.le ht.2))]
  ring_nf

theorem lineMap_two (a b : ℝ × ℝ) (t : I) :
    Path.segment a b t = ((1 - (t : ℝ)) * a.1 + t * b.1, (1 - (t : ℝ)) * a.2 + t * b.2) := by
  show AffineMap.lineMap a b (t : ℝ) = _
  rw [AffineMap.lineMap_apply_module]
  rfl

theorem lifts_handleParallel :
    ∀ t, handleParallel i t = tubeStrip i (Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0) t) := fun t => by
  rw [lineMap_two]
  exact Subtype.ext (by simp [coe_tubeStrip i t.2, handleParallel])

theorem lifts_footCircle :
    ∀ t, footCircle i t = tubeStrip i (Path.segment ((1 : ℝ), (0 : ℝ)) (1, 2 * π) t) := fun t => by
  rw [lineMap_two]
  refine Subtype.ext ?_
  simp only [mul_one, sub_add_cancel, mul_zero, zero_add]
  rw [coe_tubeStrip i ⟨zero_le_one, le_rfl⟩]
  show handleTubePoint i ((1 : I) : ℝ) (2 * π * t) = _
  rw [mul_comm (t : ℝ) (2 * π)]
  rfl

theorem tubeStrip_add_two_pi (t θ : ℝ) : tubeStrip i (t, θ + 2 * π) = tubeStrip i (t, θ) :=
  Subtype.ext (by
    show handleTubePoint i _ (θ + 2 * π) = handleTubePoint i _ θ
    simp only [handleTubePoint, Real.sin_add_two_pi, Real.cos_add_two_pi])

theorem lifts_footCircleRight :
    ∀ t, footCircleRight i t = tubeStrip i (Path.segment ((0 : ℝ), (0 : ℝ)) (0, 2 * π) t) := by
  intro t
  rw [lineMap_two]
  refine Subtype.ext ?_
  simp only [mul_zero, add_zero, zero_add]
  rw [coe_tubeStrip i ⟨le_rfl, zero_le_one⟩]
  show handleTubePoint i ((0 : I) : ℝ) (2 * π * t) = _
  rw [mul_comm (t : ℝ) (2 * π)]
  rfl

/-- The circle around the right foot is the one around the left foot carried along the handle. -/
theorem footCircleRight_homotopic : (footCircleRight i).Homotopic
    ((handleParallel i).trans ((footCircle i).trans (handleParallel i).symm)) := by
  have hp : ∀ t, (handleParallel i).symm t =
      tubeStrip i ((Path.segment ((0 : ℝ), 2 * π) (1, 2 * π)).symm t) :=
    lifts_symm _ (c := Path.segment ((0 : ℝ), 2 * π) (1, 2 * π)) fun t => by
      rw [lifts_handleParallel i t, lineMap_two, lineMap_two, ← tubeStrip_add_two_pi i]
      congr 2
      ring
  exact homotopic_of_lifts (tubeStrip i) _ _ (lifts_footCircleRight i)
    (lifts_trans _ (lifts_handleParallel i) (lifts_trans _ (lifts_footCircle i) hp))

/-- The turn along the tubes lengthens the parallel by the circle around the left foot. -/
theorem tubeTurn_parallel {A : standardSurface g ≃ₜ standardSurface g}
    (hA : ∀ (i : Fin g) (t : I) (ζ : Circle),
      A (handleTube g (i, t, ζ)) = handleTube g (i, t, ζ * Circle.exp (2 * π * t)))
    (hR : A (footFront i true) = footFront i true) (hL : A (footFront i false) = footFront i false) :
    (pushedPath A (handleParallel i) hR hL).Homotopic
      ((handleParallel i).trans (footCircle i)) := by
  refine homotopic_of_lifts (tubeStrip i) (Path.segment ((0 : ℝ), (0 : ℝ)) (1, 2 * π))
    _ (fun t => ?_) (lifts_trans _ (lifts_handleParallel i) (lifts_footCircle i))
  show A (handleParallel i t) = _
  rw [lifts_handleParallel, lineMap_two, lineMap_two]
  simp only [mul_zero, mul_one, add_zero, zero_add]
  rw [← handleTube_exp, hA, ← Circle.exp_add, handleTube_exp, zero_add, mul_comm (2 * π)]

theorem five_pi_div_three : Real.sin (5 * π / 3) = -(√3 / 2) ∧ Real.cos (5 * π / 3) = 1 / 2 := by
  rw [show 5 * π / 3 = -(π / 3) + 2 * π by ring, Real.sin_add_two_pi, Real.cos_add_two_pi,
    Real.sin_neg, Real.cos_neg, Real.sin_pi_div_three, Real.cos_pi_div_three]
  exact ⟨rfl, rfl⟩

theorem four_pi_div_three : Real.sin (4 * π / 3) = -(√3 / 2) ∧ Real.cos (4 * π / 3) = -(1 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_three,
    Real.cos_pi_div_three]
  exact ⟨rfl, rfl⟩

theorem sin_nonpos_of_mem {θ : ℝ} (h : θ ∈ Icc π (2 * π)) : Real.sin θ ≤ 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [h.2]) (by linarith [h.1])

theorem half_le_cos_of_mem {θ : ℝ} (h : θ ∈ Icc (5 * π / 3) (2 * π)) : 1 / 2 ≤ Real.cos θ := by
  rw [← Real.cos_two_pi_sub θ, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [h.2]) (by linarith [Real.pi_pos])
    (by linarith [h.1])

theorem cos_le_neg_half_of_mem {θ : ℝ} (h : θ ∈ Icc π (4 * π / 3)) : Real.cos θ ≤ -(1 / 2) := by
  rw [← four_pi_div_three.2, ← Real.cos_two_pi_sub θ, ← Real.cos_two_pi_sub (4 * π / 3)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
    (by linarith [h.1]) (by linarith [h.2])

theorem abs_cos_le_half_of_mem {θ : ℝ} (h : θ ∈ Icc (4 * π / 3) (5 * π / 3)) :
    |Real.cos θ| ≤ 1 / 2 := by
  rw [← Real.cos_two_pi_sub θ, abs_le]
  constructor
  · rw [← four_pi_div_three.2, ← Real.cos_two_pi_sub (4 * π / 3)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [h.2, Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [h.1])
  · rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [h.1, Real.pi_pos]) (by linarith [h.2])

/-- A point of a foot is outside the open bands unless it is in the inner third. -/
theorem tubeStrip_mem_offBand {θ : ℝ} (h : 0 ≤ Real.sin θ ∨ 1 / 2 ≤ |Real.cos θ|) :
    tubeStrip i (1, θ) ∈ offBand g := by
  intro j
  have e : (tubeStrip i (1, θ) : Space) = handleTubePoint i 1 θ :=
    coe_tubeStrip i ⟨zero_le_one, le_rfl⟩ θ
  rw [e]
  rcases h with h | h
  · refine Or.inr ?_
    rcases eq_or_ne j i with rfl | hji
    · rw [(coreDistSq_handleTubePoint j 1 θ).1]; linarith
    · have h1 := one_le_abs_handleCoord_add hji (handleTubePoint i 1 θ)
      have h2 := abs_handleCoord_handleTubePoint i 1 θ
      exact le_trans (by linarith)
        (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · refine Or.inl ?_
    rw [handleTubePoint_apply_one, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith

/-- The turn along the bands shortens the circle around the left foot by the parallel, closed in
front of the feet. -/
theorem bandTurn_footCircle {B : standardSurface g ≃ₜ standardSurface g}
    (hB₀ : ∀ x ∈ offBand g, B x = x)
    (hB : ∀ (i : Fin g) (ζ : Circle) (v : BandDepth), B (handleBand g (i, ζ, v)) =
        handleBand g (i, ζ * Circle.exp (2 * π * (12 * v + 1 / 2)), v))
    (hL : B (footFront i false) = footFront i false) :
    (pushedPath B (footCircle i) hL hL).Homotopic ((footCircle i).trans
      ((handleParallel i).symm.trans ((footApproach i true).symm.trans (footApproach i false)))) := by
  have hπ := Real.pi_pos
  set θ₁ : ℝ := 4 * π / 3 with hθ₁
  set θ₂ : ℝ := 5 * π / 3 with hθ₂
  have h0 : footFront i false = tubeStrip i (1, 0) := by
    simpa using (footCircle i).source.symm.trans (lifts_footCircle i 0)
  have h4 : footFront i false = tubeStrip i (1, 2 * π) := by
    simpa using (footCircle i).target.symm.trans (lifts_footCircle i 1)
  have h0' : footFront i true = tubeStrip i (0, 2 * π) := by
    simpa using (footCircleRight i).target.symm.trans (lifts_footCircleRight i 1)
  let a := liftedPath (tubeStrip i) (Path.segment ((1 : ℝ), (0 : ℝ)) (1, θ₁)) h0 rfl
  let b := liftedPath (tubeStrip i) (Path.segment ((1 : ℝ), θ₁) (1, θ₂)) rfl rfl
  let c := liftedPath (tubeStrip i) (Path.segment ((1 : ℝ), θ₂) (1, 2 * π)) rfl h4
  let d := liftedPath (tubeStrip i) (Path.segment ((0 : ℝ), 2 * π) (0, θ₂)) h0' rfl
  let K₁ := liftedPath (tubeStrip i) (Path.segment ((1 : ℝ), θ₂) (0, θ₂)) rfl rfl
  have hsplit : (footCircle i).Homotopic (a.trans (b.trans c)) :=
    homotopic_of_lifts _ _ _ (lifts_footCircle i)
      (lifts_trans _ (fun _ => rfl) (lifts_trans _ (fun _ => rfl) fun _ => rfl))
  -- the middle third read in the band
  have hband : ∀ θ ∈ Icc θ₁ θ₂, tubeStrip i (1, θ) = bandStrip i (3 * π, -(Real.cos θ / 12)) := by
    intro θ hθ
    rw [tubeStrip_eq_bandStrip i ⟨zero_le_one, le_rfl⟩
      (sin_nonpos_of_mem ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) (abs_cos_le_half_of_mem hθ),
      show 3 * π = π * 1 + 2 * π by ring, bandStrip_add_two_pi]
  have hv₂ : -(Real.cos θ₂ / 12) = -(1 / 24) := by rw [hθ₂, five_pi_div_three.2]; norm_num
  have hv₁ : -(Real.cos θ₁ / 12) = 1 / 24 := by rw [hθ₁, four_pi_div_three.2]; norm_num
  have hseg : ∀ t : I, ∀ θ θ' : ℝ, θ ≤ θ' → (1 - (t : ℝ)) * θ + t * θ' ∈ Icc θ θ' :=
    fun t θ θ' h => ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  have hq₂ : tubeStrip i (1, θ₂) = bandStrip i (3 * π, -(1 / 24)) := by
    rw [hband θ₂ ⟨by linarith, le_rfl⟩, hv₂]
  have hq₂' : tubeStrip i (1, θ₂) = bandStrip i (π, -(1 / 24)) := by
    rw [hq₂, show 3 * π = π + 2 * π by ring, bandStrip_add_two_pi]
  have hp₂ : tubeStrip i (0, θ₂) = bandStrip i (2 * π, -(1 / 24)) := by
    rw [tubeStrip_eq_bandStrip i ⟨le_rfl, zero_le_one⟩ (sin_nonpos_of_mem ⟨by linarith, by linarith⟩)
      (abs_cos_le_half_of_mem ⟨by linarith, le_rfl⟩), hv₂, mul_zero,
      ← bandStrip_add_two_pi i 0, zero_add]
  have hfix₁ : B (tubeStrip i (1, θ₁)) = tubeStrip i (1, θ₁) :=
    hB₀ _ (tubeStrip_mem_offBand i (Or.inr (by rw [hθ₁, four_pi_div_three.2]; norm_num)))
  have hfix₂ : B (tubeStrip i (1, θ₂)) = tubeStrip i (1, θ₂) :=
    hB₀ _ (tubeStrip_mem_offBand i (Or.inr (by rw [hθ₂, five_pi_div_three.2]; norm_num)))
  let K := liftedPath (bandStrip i) (Path.segment (3 * π, (-(1 / 24) : ℝ)) (π, -(1 / 24))) hq₂ hq₂'
  let K₂ := liftedPath (bandStrip i) (Path.segment (2 * π, (-(1 / 24) : ℝ)) (π, -(1 / 24))) hp₂ hq₂'
  have ha : pushedPath B a hL hfix₁ = a := pushedPath_eq_self B a hL hfix₁ fun t => by
    refine hB₀ _ ?_
    rw [show a t = _ from liftedPath_apply _ _ h0 rfl t, lineMap_two]
    simp only [mul_one, sub_add_cancel, mul_zero, zero_add]
    refine tubeStrip_mem_offBand i ?_
    rcases le_or_gt ((t : ℝ) * θ₁) π with h | h
    · exact Or.inl (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 (by positivity)) h)
    · have := cos_le_neg_half_of_mem ⟨h.le, (mul_le_of_le_one_left (by positivity) t.2.2).trans_eq hθ₁⟩
      exact Or.inr (le_trans (by linarith) (neg_le_abs _))
  have hc : pushedPath B c hfix₂ hL = c := pushedPath_eq_self B c hfix₂ hL fun t => by
    refine hB₀ _ ?_
    rw [show c t = _ from liftedPath_apply _ _ rfl h4 t, lineMap_two]
    simp only [mul_one, sub_add_cancel]
    exact tubeStrip_mem_offBand i (Or.inr
      ((half_le_cos_of_mem (hseg t _ _ (by linarith))).trans (le_abs_self _)))
  -- the turned middle third
  let θ : I → ℝ := fun t => (1 - (t : ℝ)) * θ₁ + t * θ₂
  have hθc : Continuous θ := by fun_prop
  let cb : Path (3 * π, (1 / 24 : ℝ)) (3 * π, -(1 / 24 : ℝ)) :=
    { toFun := fun t => (3 * π, -(Real.cos (θ t) / 12))
      continuous_toFun := by fun_prop
      source' := by
        show (3 * π, -(Real.cos (θ 0) / 12)) = _
        rw [show θ 0 = θ₁ by simp [θ], hv₁]
      target' := by
        show (3 * π, -(Real.cos (θ 1) / 12)) = _
        rw [show θ 1 = θ₂ by simp [θ], hv₂] }
  let cB : Path (3 * π, (1 / 24 : ℝ)) (π, -(1 / 24 : ℝ)) :=
    { toFun := fun t => (π + 2 * π * (12 * -(Real.cos (θ t) / 12) + 1 / 2), -(Real.cos (θ t) / 12))
      continuous_toFun := by fun_prop
      source' := by
        show (π + 2 * π * (12 * -(Real.cos (θ 0) / 12) + 1 / 2), -(Real.cos (θ 0) / 12)) = _
        rw [show θ 0 = θ₁ by simp [θ], hv₁]
        exact Prod.ext (by ring) rfl
      target' := by
        show (π + 2 * π * (12 * -(Real.cos (θ 1) / 12) + 1 / 2), -(Real.cos (θ 1) / 12)) = _
        rw [show θ 1 = θ₂ by simp [θ], hv₂]
        exact Prod.ext (by ring) rfl }
  have hbb : ∀ t, b t = bandStrip i (cb t) := fun t => by
    rw [show b t = _ from liftedPath_apply _ _ rfl rfl t, lineMap_two]
    simp only [mul_one, sub_add_cancel]
    exact hband _ (hseg t _ _ (by linarith))
  have hb : (pushedPath B b hfix₁ hfix₂).Homotopic (b.trans K) := by
    refine homotopic_of_lifts (bandStrip i) cB _ (fun t => ?_) (lifts_trans _ hbb fun _ => rfl)
    show B (b t) = _
    rw [hbb, show cb t = (3 * π, -(Real.cos (θ t) / 12)) from rfl,
      show bandStrip i (3 * π, -(Real.cos (θ t) / 12)) = bandStrip i (π, -(Real.cos (θ t) / 12)) by
        rw [show 3 * π = π + 2 * π by ring, bandStrip_add_two_pi]]
    refine (hB i _ _).trans ?_
    rw [← Circle.exp_add]
    have hv : |-(Real.cos (θ t) / 12)| ≤ 1 / 24 := by
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      linarith [abs_cos_le_half_of_mem (hseg t θ₁ θ₂ (by linarith))]
    rw [projIcc_of_mem _ (abs_le.1 hv)]
    show _ = handleBand g (i, _, projIcc _ _ _ (-(Real.cos (θ t) / 12)))
    rw [projIcc_of_mem _ (abs_le.1 hv)]
    rfl
  have hKs : K.Homotopic (K₁.trans K₂) := by
    refine homotopic_of_lifts (bandStrip i) _ _ (fun _ => rfl) (lifts_trans _
      (c := Path.segment (3 * π, (-(1 / 24) : ℝ)) (2 * π, -(1 / 24))) (fun t => ?_) fun _ => rfl)
    rw [show K₁ t = _ from liftedPath_apply _ _ rfl rfl t, lineMap_two, lineMap_two]
    simp only [mul_zero, add_zero, mul_one]
    rw [show (1 - (t : ℝ)) * θ₂ + t * θ₂ = θ₂ by ring,
      tubeStrip_eq_bandStrip i ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
        (sin_nonpos_of_mem ⟨by linarith, by linarith⟩) (abs_cos_le_half_of_mem ⟨by linarith, le_rfl⟩),
      ← bandStrip_add_two_pi, hv₂]
    congr 1
    exact Prod.ext (by ring) (by ring)
  have hK₁ : K₁.Homotopic (c.trans ((handleParallel i).symm.trans d)) :=
    homotopic_of_lifts (tubeStrip i) _ _ (fun _ => rfl) (lifts_trans _ (fun _ => rfl)
      (lifts_trans _ (lifts_symm _ (c := Path.segment ((0 : ℝ), 2 * π) (1, 2 * π)) fun t => by
        rw [lifts_handleParallel i t, lineMap_two, lineMap_two, ← tubeStrip_add_two_pi i]
        congr 1
        exact Prod.ext rfl (by ring)) fun _ => rfl))
  -- the piece in front of the feet
  let S := liftedPath (middleStrip i)
    (Path.segment ((1 / 4 : ℝ), -(1 / 12 : ℝ)) (-(1 / 4), -(1 / 12)))
    (x := footFront i true) (y := footFront i false) (Subtype.ext (by
      rw [middleStrip_apply i (by norm_num) (by norm_num) (by norm_num [footProfile])]
      simp [footFront, handlePoint, pairPoint])) (Subtype.ext (by
      rw [middleStrip_apply i (by norm_num) (by norm_num) (by norm_num [footProfile])]
      simp [footFront, handlePoint, pairPoint]))
  have hfeet : ∀ (sgn θ : ℝ), (sgn = 1 ∨ sgn = -1) → θ ∈ Icc θ₂ (2 * π) →
      (middleStrip i (sgn * (1 / 4 + Real.sin θ / 12), -(Real.cos θ / 12)) : Space) =
        handlePoint i (sgn * (1 / 4 + Real.sin θ / 12)) (-(Real.cos θ / 12)) 0 := by
    intro sgn θ hsgn hθ
    have hs := sin_nonpos_of_mem (θ := θ) ⟨by linarith [hθ.1], hθ.2⟩
    have hs1 := Real.neg_one_le_sin θ
    have habs : |sgn * (1 / 4 + Real.sin θ / 12)| = 1 / 4 + Real.sin θ / 12 := by
      rcases hsgn with rfl | rfl
      · rw [one_mul, abs_of_nonneg (by linarith)]
      · rw [neg_one_mul, abs_neg, abs_of_nonneg (by linarith)]
    refine middleStrip_apply i (by rw [habs]; linarith) (by linarith [Real.cos_le_one θ]) ?_
    rw [footProfile, habs, neg_le_neg_iff, show (1 / 144 : ℝ) - (1 / 4 + Real.sin θ / 12 - 1 / 4) ^ 2 =
      (Real.cos θ / 12) ^ 2 by linear_combination (-(1 : ℝ) / 144) * Real.sin_sq_add_cos_sq θ,
      max_eq_right (sq_nonneg _), Real.sqrt_sq (by linarith [half_le_cos_of_mem hθ])]
  let foot : ℝ → ℝ → ℝ × ℝ := fun sgn θ => (sgn * (1 / 4 + Real.sin θ / 12), -(Real.cos θ / 12))
  let ψ : I → ℝ := fun t => (1 - (t : ℝ)) * (2 * π) + t * θ₂
  let χ : I → ℝ := fun t => (1 - (t : ℝ)) * θ₂ + t * (2 * π)
  let md : Path (foot 1 (2 * π)) (foot 1 θ₂) :=
    { toFun := fun t => foot 1 (ψ t)
      continuous_toFun := by fun_prop
      source' := by simp [ψ]
      target' := by simp [ψ] }
  let mc : Path (foot (-1) θ₂) (foot (-1) (2 * π)) :=
    { toFun := fun t => foot (-1) (χ t)
      continuous_toFun := by fun_prop
      source' := by simp [χ]
      target' := by simp [χ] }
  let R : ℝ := bandRadius (-(1 / 24))
  have hR : R = 1 / 4 + Real.sin θ₂ / 12 := by
    show 1 / 4 - √(1 / 144 - (-(1 / 24)) ^ 2) = _
    rw [hθ₂, five_pi_div_three.1, show (1 / 144 : ℝ) - (-(1 / 24)) ^ 2 = 3 / 24 ^ 2 by norm_num,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  let mK : Path (foot 1 θ₂) (foot (-1) θ₂) :=
    { toFun := fun t => (R * Real.cos ((1 - (t : ℝ)) * (2 * π) + t * π), -(1 / 24))
      continuous_toFun := by fun_prop
      source' := by simp [foot, hR, hv₂]
      target' := by simp [foot, hR, hv₂] }
  have hfin : (d.trans (K₂.trans c)).Homotopic S := by
    have e : foot 1 (2 * π) = ((1 / 4 : ℝ), -(1 / 12 : ℝ)) := by simp [foot]
    have e' : foot (-1) (2 * π) = (-(1 / 4 : ℝ), -(1 / 12 : ℝ)) := by simp [foot]
    refine homotopic_of_lifts (middleStrip i) ((md.trans (mK.trans mc)).cast e.symm e'.symm)
      (Path.segment ((1 / 4 : ℝ), -(1 / 12 : ℝ)) (-(1 / 4), -(1 / 12)))
      (lifts_trans _ (c := md) (fun t => ?_) (lifts_trans _ (c := mK) (fun t => ?_) (c' := mc)
        fun t => ?_)) fun _ => rfl
    · have hψ : ψ t ∈ Icc θ₂ (2 * π) :=
        ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
      rw [show d t = _ from liftedPath_apply _ _ h0' rfl t, lineMap_two]
      refine Subtype.ext ?_
      simp only [mul_zero, add_zero]
      rw [coe_tubeStrip i ⟨le_rfl, zero_le_one⟩]
      refine Eq.trans ?_ (hfeet 1 (ψ t) (Or.inl rfl) hψ).symm
      simp [handleTubePoint, ψ]
    · rw [show K₂ t = _ from liftedPath_apply _ _ hp₂ hq₂' t, lineMap_two,
        show (1 - (t : ℝ)) * -(1 / 24) + t * -(1 / 24) = -(1 / 24) by ring]
      refine Subtype.ext ?_
      have hv : |(-(1 / 24) : ℝ)| ≤ 1 / 24 := by norm_num
      obtain ⟨hR1, hR2, hR3⟩ := bandRadius_bounds ⟨-(1 / 24), abs_le.1 hv⟩
      set φ := (1 - (t : ℝ)) * (2 * π) + t * π with hφ
      have hsin : Real.sin φ ≤ 0 :=
        sin_nonpos_of_mem ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
      have hX : |R * Real.cos φ| ≤ R := by
        rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hR1)]
        exact mul_le_of_le_one_right (le_trans (by norm_num) hR1) (Real.abs_cos_le_one _)
      rw [coe_bandStrip i hv]
      show _ = (middleStrip i (R * Real.cos φ, -(1 / 24)) : Space)
      rw [middleStrip_apply i (by linarith [show R < 1 / 4 from hR2]) (by norm_num),
        max_eq_left hsin, mul_zero]
      rw [neg_le_neg_iff, footProfile, Real.sqrt_le_left (by norm_num)]
      refine max_le (by norm_num) ?_
      have hR2' : R < 1 / 4 := hR2
      have hR3' : (R - 1 / 4) ^ 2 + (-(1 / 24)) ^ 2 = (1 / 12) ^ 2 := hR3
      nlinarith
    · have hχ : χ t ∈ Icc θ₂ (2 * π) :=
        ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
      rw [show c t = _ from liftedPath_apply _ _ rfl h4 t, lineMap_two]
      refine Subtype.ext ?_
      simp only [mul_one, sub_add_cancel]
      rw [coe_tubeStrip i ⟨zero_le_one, le_rfl⟩]
      refine Eq.trans ?_ (hfeet (-1) (χ t) (Or.inr rfl) hχ).symm
      simp [handleTubePoint, χ]
  have hfront : S.Homotopic ((footApproach i true).symm.trans (footApproach i false)) := by
    have hA : ∀ right, ∀ t, footApproach i right t = frontStrip g
        (Path.segment ((0 : ℝ), (-1 : ℝ)) (pairPoint g i right, -(1 / 12)) t) := fun right t => by
      rw [lineMap_two]
      refine Subtype.ext ?_
      show _ = !₂[_, _, (0 : ℝ)]
      rw [projIcc_of_mem _ (abs_le.1 (show |(1 - (t : ℝ)) * 0 + t * pairPoint g i right| ≤ 1 by
          rw [mul_zero, zero_add, abs_mul, abs_of_nonneg t.2.1]
          exact mul_le_one₀ t.2.2 (abs_nonneg _) (abs_pairPoint_le i right))),
        projIcc_of_mem _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
      ext k
      fin_cases k <;> simp [footApproach]
      ring
    refine homotopic_of_lifts (frontStrip g)
      (Path.segment (pairPoint g i true, -(1 / 12 : ℝ)) (pairPoint g i false, -(1 / 12)))
      _ (fun t => ?_) (lifts_trans _ (lifts_symm _ (hA true)) (hA false))
    rw [show S t = _ from liftedPath_apply _ _ _ _ t, lineMap_two, lineMap_two]
    refine Subtype.ext ?_
    set X : ℝ := (1 - (t : ℝ)) * (1 / 4) + t * -(1 / 4) with hXdef
    rw [show (1 - (t : ℝ)) * -(1 / 12) + t * -(1 / 12) = -(1 / 12) by ring,
      middleStrip_apply i (abs_le.2 ⟨by linarith [t.2.1, t.2.2], by linarith [t.2.1]⟩) (by norm_num)]
    · show _ = !₂[_, _, (0 : ℝ)]
      have hx : (1 - (t : ℝ)) * pairPoint g i true + t * pairPoint g i false ∈ Icc (-1 : ℝ) 1 := by
        obtain ⟨h1, h2⟩ := abs_le.1 (abs_pairPoint_le i true)
        obtain ⟨h3, h4⟩ := abs_le.1 (abs_pairPoint_le i false)
        constructor <;> nlinarith [t.2.1, t.2.2]
      rw [projIcc_of_mem _ hx, projIcc_of_mem _ ⟨by norm_num, le_rfl⟩]
      simp [handlePoint, pairPoint, hXdef]
      ring
    · rw [neg_le_neg_iff, footProfile, Real.sqrt_le_left (by norm_num)]
      exact max_le (by norm_num) (by nlinarith [sq_nonneg (|X| - 1 / 4)])
  -- assembly
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [mk_pushedPath B hsplit, pushedPath_trans B _ _ hL hfix₁, pushedPath_trans B _ _ hfix₁ hfix₂,
    ha, hc]
  have E1 := Path.Homotopic.Quotient.eq.2 hb
  have E2 := Path.Homotopic.Quotient.eq.2 hKs
  have E3 := Path.Homotopic.Quotient.eq.2 hK₁
  have E4 := Path.Homotopic.Quotient.eq.2 (hfin.trans hfront)
  have E5 := Path.Homotopic.Quotient.eq.2 hsplit
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at E1 E2 E3 E4 E5 ⊢
  rw [E1, E2, E3, E5]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [E4]

theorem trans_symm_trans_cancel {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient x z) :
    p.trans (p.symm.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem symm_trans_trans_cancel {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A point of the square in front of the feet is flat and outside the open bands. -/
theorem front_mem (x : standardSurface g) (h2 : (x : Space) 2 = 0)
    (h1 : (x : Space) 1 ≤ -(1 / 12)) : x ∈ flatPart g ∩ offBand g :=
  ⟨h2, fun _ => Or.inl (le_trans (by linarith) (neg_le_abs _))⟩

/-- **A homeomorphism of `F_g` fixing the rim which exchanges meridian and parallel**: it sends
`αᵢ` to `βᵢ⁻¹` and `βᵢ` to the loop around the right foot of handle `i`. -/
theorem exists_handleSwap (g : ℕ) :
    ∃ H : standardSurface g ≃ₜ standardSurface g,
      (∀ x ∈ flatPart g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x) ∧
      H (surfaceBasepoint g) = surfaceBasepoint g ∧
      ∀ i : Fin g,
        (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
          (∀ s, P s = H (alphaLoop i s)) → P.Homotopic
            (((footApproach i false).trans (handleParallel i).symm).trans
              (footApproach i true).symm)) ∧
        (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
          (∀ s, P s = H (betaLoop i s)) → P.Homotopic
            (((footApproach i true).trans (footCircleRight i)).trans
              (footApproach i true).symm)) := by
  obtain ⟨A, hA₀, hA⟩ := exists_tubeTurn g
  obtain ⟨B, hB₀, hB⟩ := exists_bandTurn g
  let fixed := flatPart g ∩ offBand g
  have hAf : ∀ x ∈ fixed, A x = x := fun x hx => hA₀ x hx.1
  have hBf : ∀ x ∈ fixed, B x = x := fun x hx => hB₀ x hx.2
  have hbase : surfaceBasepoint g ∈ fixed :=
    front_mem _ (by simp [surfaceBasepoint]) (by norm_num [surfaceBasepoint])
  have hfront : ∀ i right, footFront i right ∈ fixed := fun i right =>
    front_mem _ (by simp [footFront]) (by simp [footFront])
  have happ : ∀ i right t, footApproach i right t ∈ fixed := fun i right t =>
    front_mem _ (by simp [footApproach]) (by
      show -1 + (t : ℝ) * (11 / 12) ≤ _
      linarith [t.2.2])
  refine ⟨A.trans (B.trans A), fun x hx hmax => ?_, ?_, fun i => ?_⟩
  · have hx' : x ∈ fixed := ⟨hx, fun j => by
      rcases max_choice |(x : Space) 0| |(x : Space) 1| with h | h
      · refine Or.inr (le_trans ?_ (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
        by_contra hc
        push Not at hc
        exact (abs_zero_lt_one (i := j) (hc.trans (by norm_num))).ne (h ▸ hmax)
      · exact Or.inl (by rw [← h, hmax]; norm_num)⟩
    simp [hAf x hx', hBf x hx']
  · simp [hAf _ hbase, hBf _ hbase]
  have hb := hbase
  have hR := hfront i true
  have hL := hfront i false
  let Q {x y : standardSurface g} (γ : Path x y) := Path.Homotopic.Quotient.mk γ
  -- images of the pieces
  have hAapp : ∀ right, pushedPath A (footApproach i right) (hAf _ hb) (hAf _ (hfront i right)) =
      footApproach i right := fun right =>
    pushedPath_eq_self _ _ _ _ fun t => hAf _ (happ i right t)
  have hBapp : ∀ right, pushedPath B (footApproach i right) (hBf _ hb) (hBf _ (hfront i right)) =
      footApproach i right := fun right =>
    pushedPath_eq_self _ _ _ _ fun t => hBf _ (happ i right t)
  have hAc : pushedPath A (footCircle i) (hAf _ hL) (hAf _ hL) = footCircle i :=
    pushedPath_eq_self _ _ _ _ fun t => hA₀ _ (by
      show handleTubePoint i ((1 : I) : ℝ) _ 2 = 0
      simp [handleTubePoint_apply_two])
  have hBp : pushedPath B (handleParallel i) (hBf _ hR) (hBf _ hL) = handleParallel i :=
    pushedPath_eq_self _ _ _ _ fun t => hB₀ _ fun j => Or.inl (by
      show _ ≤ |handleTubePoint i t 0 1|
      rw [handleTubePoint_apply_one]
      norm_num)
  have hAp := Path.Homotopic.Quotient.eq.2 (tubeTurn_parallel i hA (hAf _ hR) (hAf _ hL))
  have hBc := bandTurn_footCircle i hB₀ hB (hBf _ hL)
  constructor
  · intro P hP
    let γ := (footCircle i).trans
      ((handleParallel i).symm.trans ((footApproach i true).symm.trans (footApproach i false)))
    have e : P = pushedPath A (((footApproach i false).trans
        (pushedPath B (footCircle i) (hBf _ hL) (hBf _ hL))).trans (footApproach i false).symm)
        (hAf _ hb) (hAf _ hb) := by
      refine Path.ext (funext fun s => ?_)
      rw [hP s]
      have e1 : pushedPath A (alphaLoop i) (hAf _ hb) (hAf _ hb) = alphaLoop i := by
        rw [alphaLoop, pushedPath_trans A _ _ (hAf _ hb) (hAf _ hL), pushedPath_symm A,
          pushedPath_trans A _ _ (hAf _ hb) (hAf _ hL), hAapp, hAc]
      have e2 : pushedPath B (alphaLoop i) (hBf _ hb) (hBf _ hb) = ((footApproach i false).trans
          (pushedPath B (footCircle i) (hBf _ hL) (hBf _ hL))).trans
          (footApproach i false).symm := by
        rw [alphaLoop, pushedPath_trans B _ _ (hBf _ hb) (hBf _ hL), pushedPath_symm B,
          pushedPath_trans B _ _ (hBf _ hb) (hBf _ hL), hBapp]
      rw [← e2]
      show A (B (A (alphaLoop i s))) = A (B (alphaLoop i s))
      rw [show A (alphaLoop i s) = _ from congrArg (fun p : Path _ _ => p s) e1]
    subst e
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [mk_pushedPath A ((((Path.Homotopic.refl (footApproach i false)).hcomp hBc).hcomp
      (Path.Homotopic.refl (footApproach i false).symm))),
      pushedPath_trans A _ _ (hAf _ hb) (hAf _ hL), pushedPath_symm A,
      pushedPath_trans A _ _ (hAf _ hb) (hAf _ hL), hAapp,
      pushedPath_trans A _ _ (hAf _ hL) (hAf _ hL), hAc,
      pushedPath_trans A _ _ (hAf _ hL) (hAf _ hR), pushedPath_symm A,
      pushedPath_trans A _ _ (hAf _ hR) (hAf _ hb), hAapp, pushedPath_symm A, hAapp]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hAp ⊢
    rw [hAp]
    generalize Path.Homotopic.Quotient.mk (footApproach i false) = al
    generalize Path.Homotopic.Quotient.mk (footApproach i true) = ar
    generalize Path.Homotopic.Quotient.mk (footCircle i) = c
    generalize Path.Homotopic.Quotient.mk (handleParallel i) = p
    have hs : (p.trans c).symm = c.symm.trans p.symm := by
      induction p using Path.Homotopic.Quotient.ind with | mk p =>
      induction c using Path.Homotopic.Quotient.ind with | mk c =>
      simp [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    simp only [hs, Path.Homotopic.Quotient.trans_assoc, trans_symm_trans_cancel,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  · intro P hP
    let m := pushedPath B (pushedPath A (handleParallel i) (hAf _ hR) (hAf _ hL))
      (hBf _ hR) (hBf _ hL)
    have e : P = pushedPath A (((footApproach i true).trans m).trans (footApproach i false).symm)
        (hAf _ hb) (hAf _ hb) := by
      refine Path.ext (funext fun s => ?_)
      rw [hP s]
      have e1 : pushedPath B (pushedPath A (betaLoop i) (hAf _ hb) (hAf _ hb)) (hBf _ hb) (hBf _ hb) =
          ((footApproach i true).trans m).trans (footApproach i false).symm := by
        rw [betaLoop, pushedPath_trans A _ _ (hAf _ hb) (hAf _ hL), pushedPath_symm A,
          pushedPath_trans A _ _ (hAf _ hb) (hAf _ hR), hAapp, hAapp,
          pushedPath_trans B _ _ (hBf _ hb) (hBf _ hL), pushedPath_symm B,
          pushedPath_trans B _ _ (hBf _ hb) (hBf _ hR), hBapp, hBapp]
      rw [← e1]
      rfl
    subst e
    have hm : Path.Homotopic.Quotient.mk m = Path.Homotopic.Quotient.mk
        ((handleParallel i).trans ((footCircle i).trans ((handleParallel i).symm.trans
          ((footApproach i true).symm.trans (footApproach i false))))) := by
      refine (mk_pushedPath B (tubeTurn_parallel i hA (hAf _ hR) (hAf _ hL)) _ _).trans ?_
      rw [pushedPath_trans B _ _ (hBf _ hR) (hBf _ hL), hBp]
      exact Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.refl _).hcomp hBc)
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [mk_pushedPath A (((Path.Homotopic.refl (footApproach i true)).hcomp
      (Path.Homotopic.Quotient.eq.1 hm)).hcomp
      (Path.Homotopic.refl (footApproach i false).symm)),
      pushedPath_trans A _ _ (hAf _ hb) (hAf _ hL), pushedPath_symm A,
      pushedPath_trans A _ _ (hAf _ hb) (hAf _ hR), hAapp, hAapp,
      pushedPath_trans A _ _ (hAf _ hR) (hAf _ hL),
      pushedPath_trans A _ _ (hAf _ hL) (hAf _ hL), hAc,
      pushedPath_trans A _ _ (hAf _ hL) (hAf _ hR), pushedPath_symm A,
      pushedPath_trans A _ _ (hAf _ hR) (hAf _ hb), pushedPath_symm A, hAapp, hAapp]
    have hcr := Path.Homotopic.Quotient.eq.2 (footCircleRight_homotopic i)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hAp hcr ⊢
    rw [hAp, hcr]
    generalize Path.Homotopic.Quotient.mk (footApproach i false) = al
    generalize Path.Homotopic.Quotient.mk (footApproach i true) = ar
    generalize Path.Homotopic.Quotient.mk (footCircle i) = c
    generalize Path.Homotopic.Quotient.mk (handleParallel i) = p
    have hs : (p.trans c).symm = c.symm.trans p.symm := by
      induction p using Path.Homotopic.Quotient.ind with | mk p =>
      induction c using Path.Homotopic.Quotient.ind with | mk c =>
      simp [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    simp only [hs, Path.Homotopic.Quotient.trans_assoc, trans_symm_trans_cancel,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

end FiniteTypeFoundations
