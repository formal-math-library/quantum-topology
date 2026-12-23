/-
The critical point of the time on the completed saddle in the 3-sphere.
-/
import Canon.AlgebraicTopology.InstantonFloer.Cube.TimeCritical
import Canon.Lemmas.InstantonFloer.CubeExample.Sphere

/-!
# The critical point of the example

* `ComplementaryLemmas.isTimeCriticalPoint_sphere_iff`: on the completed surfaces of the cube with one
  ball in the 3-sphere the time has one critical point, the centre of the ball at the time `1/2`.
-/

open Set Filter Topology Metric Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

open InstantonFloer InstantonFloer.CubeExample

/-- Near the centre the distance of the time of a point of the surface from `1/2` is at most a
multiple of the square of the distance of the point from the centre. -/
theorem abs_time_sub_half_le (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ exampleSurface j) (ht : (2 * x.1 - 1) ^ 2 ≤ 1 / 4) (hn : ‖x.2‖ ^ 2 ≤ 1 / 3) :
    |x.1 - 1 / 2| ≤ 3 * ‖x.2‖ ^ 2 := by
  have he := (mem_exampleSurface_iff_inner j (lt_of_le_of_lt hn (by norm_num))).1 hx
  have hl := (saddleEquation_eq_zero.1 he).2
  set q := √3 • (Knot.saddleTurn j).symm x.2 with hq
  have hqn : ‖q‖ ^ 2 = 3 * ‖x.2‖ ^ 2 := by
    rw [hq, norm_smul, mul_pow, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num)]
  have hr : radSq q ≤ ‖q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, radSq]
    nlinarith [sq_nonneg (q 1)]
  have hr0 := radSq_nonneg q
  change q 2 ^ 2 - q 0 ^ 2 - saddleTime x.1 * bend (2 - radSq q) = 0 at hl
  rw [saddleTime_of_sq_le ht, bend_of_ge (by linarith)] at hl
  have h1 : |q 2 ^ 2 - q 0 ^ 2| ≤ radSq q := by
    rw [radSq, abs_le]
    constructor <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 2)]
  have h2 : |2 * x.1 - 1| * (2 - radSq q) = |q 2 ^ 2 - q 0 ^ 2| := by
    rw [sub_eq_zero.1 hl, abs_mul, abs_of_nonneg (show 0 ≤ 2 - radSq q by linarith)]
  have h3 : |2 * x.1 - 1| = 2 * |x.1 - 1 / 2| := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), ← abs_mul, abs_of_nonneg
      (show (0 : ℝ) ≤ 2 by norm_num)]
    congr 1
    ring
  nlinarith [abs_nonneg (x.1 - 1 / 2)]

/-- The centre lies on the surface. -/
theorem centre_mem_exampleSurface (j : ZMod 3) : ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) ∈
    exampleSurface j := by
  have h := (saddleParam_mem j (q := 0) (by norm_num)).2
  have h0 : (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext k
    fin_cases k <;> rfl
  simpa [saddleParam, h0] using h

/-- **The example.**  On the completed surface in `ℝ × S³` the time has one critical point. -/
theorem isTimeCriticalPoint_sphere_iff (j : ZMod 3) (p : ℝ × S₃) :
    IsTimeCriticalPoint (M := threeSphere) (Prod.map id Knot.stereoInv '' exampleSurface j) p ↔
      p = (1 / 2, Knot.stereoInv 0) := by
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (id : ℝ → ℝ) Knot.stereoInv) :=
    contMDiff_fst.prodMk (Knot.contMDiff_stereoInv.comp contMDiff_snd)
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    by_contra hne
    obtain ⟨γ, w, hγ0, hγ, hw, hev⟩ :=
      exists_curve_exampleSurface j hx fun h => hne (by rw [h]; rfl)
    have hd := hγ.differentiableAt
    have h1 : HasDerivAt (fun r => (γ r).1) w.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt 0 hγ
    have h2 := hp (Prod.map id Knot.stereoInv ∘ γ) (congrArg _ hγ0)
      ((hΦ.mdifferentiableAt (by simp)).comp 0
        (hd.fst.mdifferentiableAt.prodMk hd.snd.mdifferentiableAt))
      (hev.mono fun r hr => mem_image_of_mem _ hr)
    exact hw (h1.deriv.symm.trans h2)
  · rintro rfl
    refine ⟨⟨_, centre_mem_exampleSurface j, rfl⟩, fun γ h0 hγ hev => ?_⟩
    let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => Knot.stereoProj ((γ r).2 : S₃)
    have hsnd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => (γ r).2) 0 :=
      (mdifferentiableAt_snd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3)
        (Prod.snd : ℝ × S₃ → S₃) (γ 0)).comp 0 hγ
    have hcoe : DifferentiableAt ℝ (fun r => (((γ r).2 : S₃) : E₄)) 0 := by
      have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
      have h := ((contMDiff_coe_sphere (E := E₄) (n := 3) (m := ∞)).mdifferentiableAt (by simp) :
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₄) ((↑) : S₃ → E₄) (γ 0).2).comp 0 hsnd
      exact h.differentiableAt
    have h0' : (((γ 0).2 : S₃) : E₄) = (Knot.stereoInv 0 : S₃) := by rw [h0]
    have hδ : DifferentiableAt ℝ δ 0 :=
      (Knot.differentiableAt_stereoProj (by
        rw [h0']
        exact Knot.stereoInv_apply_three_ne_one 0)).comp 0 hcoe
    have hδ0 : δ 0 = 0 := by
      change Knot.stereoProj (((γ 0).2 : S₃) : E₄) = 0
      rw [h0', Knot.stereoProj_stereoInv]
    have hfst : ContinuousAt (fun r => (γ r).1) 0 := hγ.continuousAt.fst
    have ht : ∀ᶠ r in 𝓝 0, |(γ r).1 - 1 / 2| ≤ 3 * ‖δ r‖ ^ 2 := by
      have e1 : ∀ᶠ r in 𝓝 0, (2 * (γ r).1 - 1) ^ 2 < 1 / 4 :=
        (((hfst.const_mul 2).sub continuousAt_const).pow 2).eventually_lt continuousAt_const
          (by simp [h0])
      have e2 : ∀ᶠ r in 𝓝 0, ‖δ r‖ ^ 2 < 1 / 3 :=
        (hδ.continuousAt.norm.pow 2).eventually_lt continuousAt_const (by simp [hδ0])
      filter_upwards [hev, e1, e2] with r ⟨x, hx, hxr⟩ h1 h2
      have hx2 : δ r = x.2 := by
        change Knot.stereoProj (((γ r).2 : S₃) : E₄) = x.2
        rw [← hxr]
        exact Knot.stereoProj_stereoInv x.2
      have hx1 : (γ r).1 = x.1 := by
        rw [← hxr]
        rfl
      rw [hx2] at h2 ⊢
      rw [hx1] at h1 ⊢
      exact abs_time_sub_half_le j hx h1.le h2.le
    have : HasDerivAt (fun r => (γ r).1) 0 0 := by
      have hO : δ =O[𝓝 0] fun r => r := by simpa [hδ0] using hδ.isBigO_sub
      have hO2 : (fun r => 3 * ‖δ r‖ ^ 2) =o[𝓝 0] fun r : ℝ => r :=
        ((hO.norm_left.pow 2).const_mul_left 3).trans_isLittleO (isLittleO_pow_id one_lt_two)
      have h1 : (fun r => (γ r).1 - 1 / 2) =o[𝓝 0] fun r : ℝ => r :=
        (IsBigO.of_bound 1 (ht.mono fun r hr => by
          rw [Real.norm_eq_abs, one_mul, Real.norm_of_nonneg (by positivity)]
          exact hr)).trans_isLittleO hO2
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simpa [h0] using h1
    exact this.deriv

end ComplementaryLemmas
