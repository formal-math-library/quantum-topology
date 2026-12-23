import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.NeckLevel
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.PuncturedPieces
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The punctured cylinder with its level function

The cylinder of a surface less two balls about the middle of two of its fibres carries a function
which is minus the height on the collar of the first sphere, the height on that of the second,
`-1/2` where the surface enters and `1/2` where it leaves, regular at its zeros, all of which are
joined to the equators of the spheres when the two fibres meet every component of the surface.

## Main definitions

* `Canon.PuncturedCylinder.levelHeight`, `sphereWeight`, `Marks.levelFunction`.

## Main results

* `Canon.PuncturedCylinder.exists_puncturedCylinder`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.PuncturedCylinder

open Canon.Manifold
open Real (smoothTransition)
open SphereCurves (sphere₂)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The two factors -/

/-- A height that is `t - 1/2` near the middle time and `±1/2` near the ends. -/
def levelHeight (t : ℝ) : ℝ :=
  t - 1 / 2 + smoothTransition (8 * (t - 1 / 2) - 1) * (1 - t) -
    smoothTransition (8 * (1 / 2 - t) - 1) * t

theorem contDiff_levelHeight : ContDiff ℝ ∞ levelHeight := by
  unfold levelHeight
  exact ((contDiff_id.sub contDiff_const).add
    ((smoothTransition.contDiff.comp (by fun_prop)).mul (contDiff_const.sub contDiff_id))).sub
    ((smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_id)

theorem levelHeight_of_mem {t : ℝ} (ht : |t - 1 / 2| ≤ 1 / 8) : levelHeight t = t - 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  rw [levelHeight, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem levelHeight_of_le {t : ℝ} (ht : t ≤ 1 / 4) : levelHeight t = -1 / 2 := by
  rw [levelHeight, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

theorem levelHeight_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : levelHeight t = 1 / 2 := by
  rw [levelHeight, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem levelHeight_eq_zero_iff {t : ℝ} : levelHeight t = 0 ↔ t = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [levelHeight_of_mem (by simp [h]), h, sub_self]⟩
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · rw [levelHeight, smoothTransition.zero_of_nonpos (by linarith : 8 * (t - 1 / 2) - 1 ≤ 0)] at h
    have h₀ := smoothTransition.nonneg (8 * (1 / 2 - t) - 1)
    rcases le_or_gt 0 t with h0 | h0
    · nlinarith
    · nlinarith [smoothTransition.le_one (8 * (1 / 2 - t) - 1)]
  · exact ht
  · rw [levelHeight, smoothTransition.zero_of_nonpos (by linarith : 8 * (1 / 2 - t) - 1 ≤ 0)] at h
    have h₀ := smoothTransition.nonneg (8 * (t - 1 / 2) - 1)
    rcases le_or_gt t 1 with h1 | h1
    · nlinarith
    · nlinarith [smoothTransition.le_one (8 * (t - 1 / 2) - 1)]

/-- A cutoff that is one on the shell of squared radii between `1/2` and `2`. -/
def shellCutoff (r : ℝ) : ℝ := smoothTransition (4 * r - 1) * smoothTransition (3 - r)

/-- Added to one, it divides the height of a mark by its radius near the unit sphere. -/
def sphereWeight (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  shellCutoff (‖v‖ ^ 2) * (128 * ‖v‖⁻¹ - 1)

theorem contDiff_sphereWeight : ContDiff ℝ ∞ sphereWeight := contDiff_iff_contDiffAt.2 fun v ↦ by
  by_cases hv : v = 0
  · subst hv
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E3) (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
    have h : ‖w‖ < 1 / 2 := mem_ball_zero_iff.1 hw
    rw [sphereWeight, shellCutoff, smoothTransition.zero_of_nonpos
      (by nlinarith [norm_nonneg w] : 4 * ‖w‖ ^ 2 - 1 ≤ 0), zero_mul, zero_mul]
  · have hc : ContDiff ℝ ∞ fun w : E3 ↦ shellCutoff (‖w‖ ^ 2) :=
      (smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
        contDiff_const)).mul (smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_norm_sq ℝ)))
    exact hc.contDiffAt.mul ((contDiffAt_const.mul ((contDiffAt_norm ℝ hv).inv
      (norm_ne_zero_iff.2 hv))).sub contDiffAt_const)

theorem sphereWeight_of_two_le {v : EuclideanSpace ℝ (Fin 3)} (hv : 2 ≤ ‖v‖) :
    sphereWeight v = 0 := by
  rw [sphereWeight, shellCutoff, smoothTransition.zero_of_nonpos
    (by nlinarith : 3 - ‖v‖ ^ 2 ≤ 0), mul_zero, zero_mul]

theorem sphereWeight_of_mem {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ ^ 2 ∈ Icc (1 / 2 : ℝ) 2) : sphereWeight v = 128 * ‖v‖⁻¹ - 1 := by
  rw [sphereWeight, shellCutoff, smoothTransition.one_of_one_le (by linarith [hv.1]),
    smoothTransition.one_of_one_le (by linarith [hv.2]), one_mul, one_mul]

theorem one_add_sphereWeight_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < 1 + sphereWeight v := by
  set η := shellCutoff (‖v‖ ^ 2) with hη
  have h₀ : 0 ≤ η := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have h₁ : η ≤ 1 := mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)
  rw [sphereWeight, ← hη, show 1 + η * (128 * ‖v‖⁻¹ - 1) = (1 - η) + η * (128 * ‖v‖⁻¹) by ring]
  rcases h₁.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  · have hv : v ≠ 0 := fun e ↦ by
      subst e
      rw [hη, shellCutoff, smoothTransition.zero_of_nonpos (by simp), zero_mul] at h
      exact zero_ne_one h
    rw [h]
    have := inv_pos.2 (norm_pos_iff.2 hv)
    linarith

/-- A smooth function supported in a ball, carried along a chart and extended by zero, is
smooth. -/
theorem contMDiff_extend_of_ball {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
    [IsManifold (collarModel 2) ∞ M] {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ φ) (hinj : Injective φ)
    {k : EuclideanSpace ℝ (Fin 3) → ℝ} (hk : ContDiff ℝ ∞ k) {r : ℝ}
    (hr : ∀ v, r ≤ ‖v‖ → k v = 0) :
    ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ (Function.extend φ k 0) := fun m ↦ by
  by_cases hm : m ∈ φ '' closedBall 0 r
  · obtain ⟨v, -, rfl⟩ := hm
    refine (hφ v).contMDiffAt_comp_iff_o.1 ?_
    exact hk.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (.of_forall fun w ↦ hinj.extend_apply k 0 w)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_image_closedBall hφ.contMDiff.continuous r).isOpen_compl.mem_nhds hm]
      with q hq
    by_cases hq' : ∃ w, φ w = q
    · obtain ⟨w, rfl⟩ := hq'
      rw [hinj.extend_apply]
      exact hr w (le_of_lt (lt_of_not_ge fun h ↦ hq ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩))
    · exact extend_apply' k (0 : M → ℝ) q hq'

/-- A point of the plane as one of the level plane of space, in the coordinates of a mark. -/
def levelPoint (ε : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 0, ε * u 1, 0]

theorem levelPoint_two (ε : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : levelPoint ε u 2 = 0 := by
  simp [levelPoint]

theorem planePart_levelPoint {ε : ℝ} (hε : ε * ε = 1) (u : EuclideanSpace ℝ (Fin 2)) :
    planePart ε (levelPoint ε u) = u := by
  ext i
  fin_cases i <;> simp [levelPoint, ← mul_assoc, hε]

theorem norm_levelPoint {ε : ℝ} (hε : ε * ε = 1) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖levelPoint ε u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [levelPoint, mul_pow, pow_two ε, hε]

theorem levelPoint_planePart {ε : ℝ} (hε : ε * ε = 1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v 2 = 0) : levelPoint ε (planePart ε v) = v := by
  ext i
  fin_cases i <;> simp [levelPoint, ← mul_assoc, hε, hv]

variable {Z : ClosedOrientedManifold 2}

theorem chart_levelPoint (χ : EuclideanSpace ℝ (Fin 2) → Z.carrier) {ε : ℝ} (hε : ε * ε = 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    chart χ ε (levelPoint ε u) = (χ u, midInterval 0) := by
  refine Prod.ext (by rw [chart_fst, planePart_levelPoint hε]) ?_
  show midInterval (ε * levelPoint ε u 2) = _
  rw [levelPoint_two, mul_zero]

/-- A middle point lies in a mark of the level only over the disc. -/
theorem mem_image_disc_of_chart {χ : EuclideanSpace ℝ (Fin 2) → Z.carrier} {ε : ℝ}
    (hε : ε * ε = 1) {z : Z.carrier}
    (h : (z, midInterval 0) ∈ chart χ ε '' ball 0 1) : z ∈ χ '' ball 0 1 := by
  obtain ⟨v, hv, he⟩ := h
  have h₂ : midTime (ε * v 2) = midTime 0 := by
    rw [← coe_chart_snd χ, he, coe_midInterval]
  have hv2 : v 2 = 0 := by
    rcases mul_eq_zero.1 (strictMono_midTime.injective h₂) with h' | h'
    · simp [h'] at hε
    · exact h'
  refine ⟨planePart ε v, ?_, congrArg Prod.fst he⟩
  rw [mem_ball_zero_iff, ← norm_levelPoint hε, levelPoint_planePart hε hv2]
  exact mem_ball_zero_iff.1 hv

namespace Marks

variable (D : Marks Z)

/-- The factor that makes the height the height of the direction near the spheres. -/
def levelScale (m : Z.carrier × Icc (0 : ℝ) 1) : ℝ :=
  1 + Function.extend D.chartFst sphereWeight 0 m + Function.extend D.chartSnd sphereWeight 0 m

/-- The level function of the punctured cylinder. -/
def levelFunction (m : Z.carrier × Icc (0 : ℝ) 1) : ℝ :=
  D.levelScale m * levelHeight m.2

theorem contMDiff_levelScale :
    ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ D.levelScale :=
  (contMDiff_const.add (contMDiff_extend_of_ball D.isLocalDiffeomorph_chartFst
    D.injective_chartFst contDiff_sphereWeight fun _ ↦ sphereWeight_of_two_le)).add
    (contMDiff_extend_of_ball D.isLocalDiffeomorph_chartSnd
      D.injective_chartSnd contDiff_sphereWeight fun _ ↦ sphereWeight_of_two_le)

theorem contMDiff_levelFunction :
    ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ D.levelFunction :=
  D.contMDiff_levelScale.mul
    (contDiff_levelHeight.contMDiff.comp (contMDiff_subtypeVal_Icc.comp _root_.contMDiff_snd))

theorem levelScale_chartFst (v : EuclideanSpace ℝ (Fin 3)) :
    D.levelScale (D.chartFst v) = 1 + sphereWeight v := by
  rw [levelScale, D.injective_chartFst.extend_apply, extend_apply' _ _ _
    fun ⟨w, hw⟩ ↦ D.chartFst_ne_chartSnd v w hw.symm, Pi.zero_apply, add_zero]

theorem levelScale_chartSnd (v : EuclideanSpace ℝ (Fin 3)) :
    D.levelScale (D.chartSnd v) = 1 + sphereWeight v := by
  rw [levelScale, D.injective_chartSnd.extend_apply, extend_apply' _ _ _
    fun ⟨w, hw⟩ ↦ D.chartFst_ne_chartSnd w v hw, Pi.zero_apply, add_zero]

theorem levelScale_of_notMem {m : Z.carrier × Icc (0 : ℝ) 1}
    (hm : (m.2 : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (m.2 : ℝ)) : D.levelScale m = 1 := by
  have h₁ : ¬∃ v, D.chartFst v = m := fun ⟨v, e⟩ ↦ by
    subst e
    rcases hm with h | h <;> linarith [(D.coe_chartFst_snd_mem v).1, (D.coe_chartFst_snd_mem v).2]
  have h₂ : ¬∃ v, D.chartSnd v = m := fun ⟨v, e⟩ ↦ by
    subst e
    rcases hm with h | h <;> linarith [(D.coe_chartSnd_snd_mem v).1, (D.coe_chartSnd_snd_mem v).2]
  rw [levelScale, extend_apply' _ _ _ h₁, extend_apply' _ _ _ h₂]
  simp

theorem levelScale_pos (m : Z.carrier × Icc (0 : ℝ) 1) : 0 < D.levelScale m := by
  by_cases h₁ : ∃ v, D.chartFst v = m
  · obtain ⟨v, rfl⟩ := h₁
    rw [levelScale_chartFst]
    exact one_add_sphereWeight_pos v
  by_cases h₂ : ∃ v, D.chartSnd v = m
  · obtain ⟨v, rfl⟩ := h₂
    rw [levelScale_chartSnd]
    exact one_add_sphereWeight_pos v
  rw [levelScale, extend_apply' _ _ _ h₁, extend_apply' _ _ _ h₂]
  norm_num

theorem levelFunction_eq_zero_iff {m : Z.carrier × Icc (0 : ℝ) 1} :
    D.levelFunction m = 0 ↔ (m.2 : ℝ) = 1 / 2 := by
  rw [levelFunction, mul_eq_zero, or_iff_right (D.levelScale_pos m).ne', levelHeight_eq_zero_iff]

/-- Near the spheres and on the collar of the surface the level function is that of the ends. -/
theorem levelFunction_collar (x : (Ends Z).carrier) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 64) :
    D.levelFunction (D.collar (x, s)) = Sum.elim Neck.endHeight (fun _ ↦ -1 / 2) x := by
  set r := RadialCollar.radius 1 1 s with hr
  have hr1 : 1 ≤ r := (RadialCollar.le_radius_iff one_pos one_pos).2 hs₀
  have hr2 : r ^ 2 ≤ 2 := by
    rw [hr, RadialCollar.radius, one_mul, one_mul, collarProfile_of_le (by linarith),
      ← Real.exp_nat_mul]
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log (by norm_num : (0 : ℝ) < 2)).le
    have := Real.log_two_gt_d9
    push_cast
    linarith
  have hnorm : ∀ y : UnitSphere 2, ‖RadialCollar.collarMap (0 : E3) 1 1 (y, s)‖ = r :=
    fun y ↦ norm_collarMap_one (y, s)
  have hlast : ∀ y : UnitSphere 2,
      RadialCollar.collarMap (0 : E3) 1 1 (y, s) 2 = r * y.1 2 := fun y ↦ by
    simp [RadialCollar.collarMap, hr]
  have hw : ∀ y : UnitSphere 2,
      1 + sphereWeight (RadialCollar.collarMap (0 : E3) 1 1 (y, s)) = 128 * r⁻¹ := fun y ↦ by
    rw [sphereWeight_of_mem (by rw [hnorm]; exact ⟨by nlinarith, hr2⟩), hnorm]
    ring
  have hy : ∀ y : UnitSphere 2, |r * y.1 2| ≤ 4 := fun y ↦ by
    have h := (PiLp.norm_apply_le (p := 2) (y : E3) (2 : Fin 3)).trans (norm_eq_of_mem_sphere y).le
    rw [Real.norm_eq_abs] at h
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hr1)]
    nlinarith [abs_nonneg (y.1 2)]
  rcases x with (y | y) | z
  · show D.levelFunction (D.chartFst _) = -y.1 2
    rw [levelFunction, levelScale_chartFst, hw, coe_chartFst_snd, hlast,
      midTime_of_mem (by rw [abs_neg]; exact hy y),
      levelHeight_of_mem (by
        obtain ⟨h₁, h₂⟩ := abs_le.1 (hy y)
        rw [abs_le]; constructor <;> linarith)]
    field_simp
    ring
  · show D.levelFunction (D.chartSnd _) = y.1 2
    rw [levelFunction, levelScale_chartSnd, hw, coe_chartSnd_snd, hlast,
      midTime_of_mem (hy y),
      levelHeight_of_mem (by
        obtain ⟨h₁, h₂⟩ := abs_le.1 (hy y)
        rw [abs_le]; constructor <;> linarith)]
    field_simp
    ring
  · show D.levelFunction (z, seamInterval s) = -1 / 2
    have h : (seamInterval s : ℝ) ≤ 1 / 4 := by
      rw [coe_seamInterval]
      linarith [(seamTime_mem s).2]
    rw [levelFunction, D.levelScale_of_notMem (.inl h), one_mul, levelHeight_of_le h]

/-- The level function is regular at the middle time. -/
theorem differential_levelFunction_ne_zero {m : Z.carrier × Icc (0 : ℝ) 1}
    (hm : (m.2 : ℝ) = 1 / 2) :
    differential (collarModel 2) 𝓘(ℝ, ℝ) D.levelFunction m ≠ 0 := by
  let γ : ℝ → Z.carrier × Icc (0 : ℝ) 1 := fun u ↦ (m.1, midInterval u)
  have hγ : ContMDiff 𝓘(ℝ) (collarModel 2) ∞ γ :=
    contMDiff_const.prodMk contMDiff_midInterval
  have hγ0 : γ 0 = m := Prod.ext rfl (Subtype.ext (by
    show (midInterval 0 : ℝ) = _
    rw [coe_midInterval, midTime_of_mem (by norm_num), hm, zero_div, add_zero]))
  have hd : DifferentiableAt ℝ (fun u ↦ D.levelScale (γ u)) 0 :=
    ((D.contMDiff_levelScale.comp hγ).mdifferentiable (by simp) 0).differentiableAt
  have he : (fun u ↦ D.levelFunction (γ u)) =ᶠ[𝓝 0] fun u ↦ D.levelScale (γ u) * (u / 128) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with u hu
    have hu' : |u| < 1 := by simpa using hu
    have hu4 : |u| ≤ 4 := by linarith
    show D.levelScale (γ u) * levelHeight (midInterval u : ℝ) = _
    rw [coe_midInterval, midTime_of_mem hu4, levelHeight_of_mem]
    · ring
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 hu'
      rw [abs_le]
      constructor <;> linarith
  have hder : HasDerivAt (fun u ↦ D.levelFunction (γ u)) (D.levelScale m * (1 / 128)) 0 := by
    refine (((hd.hasDerivAt.mul ((hasDerivAt_id (0 : ℝ)).div_const 128)).congr_deriv ?_)
      ).congr_of_eventuallyEq he
    simp [hγ0]
  intro h0
  have hc := differential_comp (I := 𝓘(ℝ)) (J := collarModel 2) (K := 𝓘(ℝ, ℝ))
    (g := D.levelFunction) (f := γ) (x := 0) (D.contMDiff_levelFunction.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp))
  rw [hγ0, h0, ContinuousLinearMap.zero_comp] at hc
  have hz : fderiv ℝ (fun u ↦ D.levelFunction (γ u)) 0 = 0 := by
    rw [← mfderiv_eq_fderiv]
    exact hc
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (hder.hasFDerivAt.fderiv.symm.trans hz)
  have := D.levelScale_pos m
  simp at h1
  linarith

/-- Every point of the middle outside the open discs reaches the boundary of one of them outside
them, if the discs meet every component. -/
theorem exists_preconnected_middle
    (hcomp : ∀ z, D.fst 0 ∈ connectedComponent z ∨ D.snd 0 ∈ connectedComponent z) {z : Z.carrier}
    (hz : z ∉ D.fst '' ball 0 1 ∪ D.snd '' ball 0 1) :
    ∃ T : Set Z.carrier, IsPreconnected T ∧ z ∈ T ∧
      Disjoint T (D.fst '' ball 0 1 ∪ D.snd '' ball 0 1) ∧
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ (D.fst u ∈ T ∨ D.snd u ∈ T) := by
  have : LocallyPathConnectedSpace Z.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Z.carrier
  obtain ⟨c, hc, hcK⟩ : ∃ c, c ∈ connectedComponent z ∧
      c ∈ D.fst '' closedBall 0 1 ∪ D.snd '' closedBall 0 1 :=
    (hcomp z).elim (fun h ↦ ⟨_, h, .inl ⟨0, by simp, rfl⟩⟩) fun h ↦ ⟨_, h, .inr ⟨0, by simp, rfl⟩⟩
  rw [← pathComponent_eq_connectedComponent] at hc
  obtain ⟨γ⟩ := hc
  set K := D.fst '' closedBall 0 1 ∪ D.snd '' closedBall 0 1 with hK
  have hKc : IsClosed K :=
    (((isCompact_closedBall _ _).image D.contMDiff_fst.continuous).union
      ((isCompact_closedBall _ _).image D.contMDiff_snd.continuous)).isClosed
  set O := D.fst '' ball 0 1 ∪ D.snd '' ball 0 1 with hO
  have hOo : IsOpen O := by
    have ho : ∀ {χ : E2 → Z.carrier}, ContMDiff (𝓡 2) (𝓡 2) ∞ χ →
        IsOrientationPreserving (standardOrientation 2) Z.orientation χ → IsOpenMap χ :=
      fun {χ} hχ hp ↦ IsLocalDiffeomorph.isOpenMap (I := 𝓡 2) (J := 𝓡 2) (n := ∞) (f := χ) fun v ↦
        isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
          BoundarylessManifold.isInteriorPoint univ_mem hχ.contMDiffOn (hp v).bijective
    exact ((ho D.contMDiff_fst D.positive_fst) _ isOpen_ball).union
      ((ho D.contMDiff_snd D.positive_snd) _ isOpen_ball)
  have hOK : O ⊆ K := union_subset_union (image_mono ball_subset_closedBall)
    (image_mono ball_subset_closedBall)
  set S := Icc (0 : ℝ) 1 ∩ γ.extend ⁻¹' K with hS
  have hne : S.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by rwa [mem_preimage, γ.extend_one]⟩
  have hSb : BddBelow S := bddBelow_Icc.mono inter_subset_left
  set t₀ := sInf S with ht₀
  obtain ⟨ht₀I, ht₀K⟩ : t₀ ∈ S :=
    (isClosed_Icc.inter (hKc.preimage γ.continuous_extend)).csInf_mem hne hSb
  have hbefore : ∀ t ∈ Icc (0 : ℝ) t₀, γ.extend t ∉ O := by
    intro t ht
    rcases ht₀I.1.lt_or_eq with hpos | h0
    · refine (?_ : Icc (0 : ℝ) t₀ ⊆ γ.extend ⁻¹' Oᶜ) ht
      rw [← closure_Ico hpos.ne]
      refine closure_minimal (fun s hs hsO ↦ ?_) (hOo.isClosed_compl.preimage γ.continuous_extend)
      exact (csInf_le hSb ⟨⟨hs.1, hs.2.le.trans ht₀I.2⟩, hOK hsO⟩).not_gt hs.2
    · obtain rfl : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
      rwa [γ.extend_zero]
  refine ⟨γ.extend '' Icc 0 t₀, isPreconnected_Icc.image _ γ.continuous_extend.continuousOn,
    ⟨0, left_mem_Icc.2 ht₀I.1, γ.extend_zero⟩, disjoint_left.2 fun x ⟨t, ht, hx⟩ ↦
      hx ▸ hbefore t ht, ?_⟩
  have hlast := hbefore t₀ (right_mem_Icc.2 ht₀I.1)
  rcases ht₀K with ⟨u, hu, hx⟩ | ⟨u, hu, hx⟩
  · refine ⟨u, (mem_closedBall_zero_iff.1 hu).eq_of_not_lt fun h ↦
      hlast (.inl ⟨u, mem_ball_zero_iff.2 h, hx⟩), .inl ⟨t₀, right_mem_Icc.2 ht₀I.1, hx.symm⟩⟩
  · refine ⟨u, (mem_closedBall_zero_iff.1 hu).eq_of_not_lt fun h ↦
      hlast (.inr ⟨u, mem_ball_zero_iff.2 h, hx⟩), .inr ⟨t₀, right_mem_Icc.2 ht₀I.1, hx.symm⟩⟩

/-- Every zero of the level function on the complement is joined to a sphere inside the zeros. -/
theorem exists_mem_connectedComponentIn_zero
    (hcomp : ∀ z, D.fst 0 ∈ connectedComponent z ∨ D.snd 0 ∈ connectedComponent z)
    {m : Z.carrier × Icc (0 : ℝ) 1} (hm : m ∈ D.complement) (h0 : D.levelFunction m = 0) :
    ∃ y : (sphere₂.disjointUnion sphere₂).carrier, D.collar (Sum.inl y, 0) ∈
      connectedComponentIn (D.complement ∩ {p | D.levelFunction p = 0}) m := by
  obtain ⟨z, t⟩ := m
  have ht : t = midInterval 0 := Subtype.ext (by
    rw [coe_midInterval, midTime_of_mem (by norm_num), zero_div, add_zero]
    exact D.levelFunction_eq_zero_iff.1 h0)
  subst ht
  have hz : z ∉ D.fst '' ball 0 1 ∪ D.snd '' ball 0 1 := by
    rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact hm.2 (.inl ⟨levelPoint (-1) u, by
        rw [mem_ball_zero_iff, norm_levelPoint (by norm_num)]; exact mem_ball_zero_iff.1 hu,
        chart_levelPoint D.fst (by norm_num) u⟩)
    · exact hm.2 (.inr ⟨levelPoint 1 u, by
        rw [mem_ball_zero_iff, norm_levelPoint (by norm_num)]; exact mem_ball_zero_iff.1 hu,
        chart_levelPoint D.snd (by norm_num) u⟩)
  obtain ⟨T, hT, hzT, hTd, u, hu, huT⟩ := D.exists_preconnected_middle hcomp hz
  let ψ : Z.carrier → Z.carrier × Icc (0 : ℝ) 1 := fun x ↦ (x, midInterval 0)
  have hsub : ψ '' T ⊆ D.complement ∩ {p | D.levelFunction p = 0} := by
    rintro _ ⟨x, hx, rfl⟩
    have hmid : ((ψ x).2 : ℝ) = 1 / 2 := by
      show (midInterval 0 : ℝ) = _
      rw [coe_midInterval, midTime_of_mem (by norm_num), zero_div, add_zero]
    refine ⟨⟨show cutTime ≤ _ by rw [hmid]; linarith [cutTime_mem.2], ?_⟩,
      D.levelFunction_eq_zero_iff.2 hmid⟩
    rintro (h | h)
    · exact disjoint_left.1 hTd hx (.inl (mem_image_disc_of_chart (by norm_num) h))
    · exact disjoint_left.1 hTd hx (.inr (mem_image_disc_of_chart (by norm_num) h))
  have hcc := (hT.image ψ (continuous_id.prodMk continuous_const).continuousOn
    ).subset_connectedComponentIn ⟨z, hzT, rfl⟩ hsub
  rcases huT with h | h
  · refine ⟨Sum.inl ⟨levelPoint (-1) u, mem_sphere_zero_iff_norm.2
      ((norm_levelPoint (by norm_num) u).trans hu)⟩, hcc ⟨_, h, ?_⟩⟩
    rw [collar_sphereFst, RadialCollar.collarMap_zero, one_smul, zero_add]
    exact (chart_levelPoint D.fst (by norm_num) u).symm
  · refine ⟨Sum.inr ⟨levelPoint 1 u, mem_sphere_zero_iff_norm.2
      ((norm_levelPoint (by norm_num) u).trans hu)⟩, hcc ⟨_, h, ?_⟩⟩
    rw [collar_sphereSnd, RadialCollar.collarMap_zero, one_smul, zero_add]
    exact (chart_levelPoint D.snd (by norm_num) u).symm

end Marks

/-- A surface with two points that meet all its components has a punctured cylinder: two balls and
the cylinder followed by it give the cylinder, and it carries a function which is minus the height
on the first sphere, the height on the second, `-1/2` on the incoming and `1/2` on the outgoing
copy of the surface, regular at its zeros, each of which is joined to a sphere inside the zero
set. -/
theorem exists_puncturedCylinder {a b : Z.carrier} (hab : a ≠ b)
    (hcomp : ∀ z, a ∈ connectedComponent z ∨ b ∈ connectedComponent z) :
    ∃ (R : Bordism (Ends Z) Z) (g : R.carrier → ℝ),
      Bordism.IsEquivalent ((capping Z).comp R)
        ((idCylinder Z).precomp (emptyEnds Z) (isOrientationPreserving_emptyEnds Z)) ∧
      ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ x, g ∘ R.inCollar =ᶠ[𝓝 (x, 0)]
        fun p ↦ Sum.elim Neck.endHeight (fun _ ↦ -1 / 2) p.1) ∧
      (∀ z, g ∘ R.outCollar =ᶠ[𝓝 (z, 0)] fun _ ↦ 1 / 2) ∧
      (∀ w, g w = 0 → differential (collarModel 2) 𝓘(ℝ, ℝ) g w ≠ 0) ∧
      ∀ w, g w = 0 → ∃ y, R.inCollar (Sum.inl y, 0) ∈ connectedComponentIn (g ⁻¹' {0}) w := by
  obtain ⟨D, rfl, rfl⟩ := exists_marks hab
  obtain ⟨P, hPc, hPin, hPout, hP⟩ := D.exists_complementPiece
  refine ⟨P.toBordism, D.levelFunction ∘ P.val, hP,
    D.contMDiff_levelFunction.comp P.contMDiff_val, fun x ↦ ?_, fun z ↦ .of_forall fun p ↦ ?_,
    fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · filter_upwards [Bordism.eventually_halfLineCoord_lt x (by norm_num : (0 : ℝ) < 1 / 64)]
      with p hp
    show D.levelFunction (P.inMap p) = _
    rw [hPin]
    exact D.levelFunction_collar p.1 (halfLineCoord_nonneg _) hp.le
  · show D.levelFunction (P.outMap p) = _
    rw [hPout]
    have hδ : (0 : ℝ) < 1 / 16 := by norm_num
    have h : (3 / 4 : ℝ) ≤
        ((cylinderCollarTop Z.carrier (p.1, shrinkCoord (1 / 16) p.2)).2 : ℝ) := by
      show (3 / 4 : ℝ) ≤ 1 - collarProfile (halfLineCoord (shrinkCoord (1 / 16) p.2))
      have hlt := halfLineCoord_shrinkCoord_lt hδ p.2
      rw [collarProfile_of_le hlt.le]
      linarith
    show D.levelFunction (cylinderCollarTop Z.carrier (p.1, shrinkCoord (1 / 16) p.2)) = _
    rw [Marks.levelFunction, D.levelScale_of_notMem (.inr h), one_mul, levelHeight_of_ge h]
  · intro h0
    have hc := differential_comp (g := D.levelFunction) (f := P.val) (x := (w : P.Space))
      (D.contMDiff_levelFunction.mdifferentiableAt (by simp))
      ((P.contMDiff_val w).mdifferentiableAt (by simp))
    refine D.differential_levelFunction_ne_zero (D.levelFunction_eq_zero_iff.1 hw)
      (ContinuousLinearMap.ext fun v ↦ ?_)
    obtain ⟨u, rfl⟩ := (P.bijective_differential_val w).2 v
    exact DFunLike.congr_fun (hc.symm.trans h0) u
  · obtain ⟨y, hy⟩ := D.exists_mem_connectedComponentIn_zero hcomp
      (m := P.val w) (hPc ▸ P.val_mem w) hw
    refine ⟨y, ?_⟩
    have hval : IsInducing P.val := IsInducing.subtypeVal
    set T := connectedComponentIn (D.complement ∩ {p | D.levelFunction p = 0}) (P.val w)
    have hTsub : T ⊆ D.complement ∩ {p | D.levelFunction p = 0} := connectedComponentIn_subset _ _
    have himg : P.val '' (P.val ⁻¹' T) = T := by
      rw [image_preimage_eq_inter_range, P.range_val, hPc]
      exact inter_eq_left.2 fun p hp ↦ (hTsub hp).1
    have hpre : IsPreconnected (P.val ⁻¹' T) := by
      rw [← hval.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    refine hpre.subset_connectedComponentIn (x := w) ?_ (fun q hq ↦ (hTsub hq).2) ?_
    · exact mem_connectedComponentIn ⟨hPc ▸ P.val_mem w, hw⟩
    · show P.inMap (Sum.inl y, 0) ∈ T
      rw [hPin]
      exact hy

end Canon.PuncturedCylinder

end
