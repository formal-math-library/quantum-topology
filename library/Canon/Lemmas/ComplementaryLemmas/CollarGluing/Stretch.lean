/-
A cylinder of finite length inside a collar of infinite length.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Units

/-!
# The beginning of a collar as a cylinder

A collar of an end `Y` of a cobordism is a copy of `Y × [0, ∞)`. The cylinder `Y × [0, 1]` is mapped
into it by a stretch of the second coordinate, which takes `1 / 2` to `1` and `1` to `5`. A shift of
the collar coordinate that takes `0` to `1` becomes a map of `[0, 1]` onto `[1 / 2, 1]`.

## Main results

* `ComplementaryLemmas.CollarGluing.stretch`: the stretch, as an order isomorphism of the line.
* `ComplementaryLemmas.CollarGluing.contMDiff_stretchMap`: the map of the cylinder is smooth.
* `ComplementaryLemmas.CollarGluing.injective_mfderiv_stretchMap`: its derivatives are injective.
-/

noncomputable section

open Set Topology Manifold ClosedOrientedManifold BordismConstruction
open scoped Manifold ContDiff

universe u

namespace ComplementaryLemmas.CollarGluing

attribute [local instance] cyl_fact

/-- The function `t ↦ t + 4 t³` is strictly increasing. -/
theorem strictMono_stretch : StrictMono fun t : ℝ => t + 4 * t ^ 3 :=
  strictMono_id.add ((Odd.strictMono_pow (n := 3) (by decide)).const_mul (by norm_num))

/-- The stretch `t ↦ t + 4 t³` of the line. -/
def stretch : ℝ ≃o ℝ :=
  strictMono_stretch.orderIsoOfSurjective _ (Continuous.surjective (by fun_prop)
    (Filter.tendsto_atTop_mono' _ (Filter.eventually_ge_atTop 0 |>.mono fun t ht => by
      show t ≤ t + 4 * t ^ 3
      have : 0 ≤ 4 * t ^ 3 := by positivity
      linarith) Filter.tendsto_id)
    (Filter.tendsto_atBot_mono' _ (Filter.eventually_le_atBot 0 |>.mono fun t ht => by
      show t + 4 * t ^ 3 ≤ t
      have : 4 * t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t, mul_nonneg (neg_nonneg.2 ht) (sq_nonneg t)]
      linarith) Filter.tendsto_id))

/-- The stretch is given by its formula. -/
theorem stretch_apply (t : ℝ) : stretch t = t + 4 * t ^ 3 := rfl

/-- The stretch fixes `0`. -/
theorem stretch_zero : stretch 0 = 0 := by norm_num [stretch_apply]

/-- The stretch takes `1 / 2` to `1`. -/
theorem stretch_half : stretch (1 / 2) = 1 := by norm_num [stretch_apply]

/-- The stretch takes `1` to `5`. -/
theorem stretch_one : stretch 1 = 5 := by norm_num [stretch_apply]

/-- The stretch takes the unit interval to nonnegative numbers. -/
theorem stretch_nonneg (t : unitInterval) : 0 ≤ stretch t :=
  stretch_zero.symm.le.trans (stretch.monotone t.2.1)

/-- In the coordinate of the unit interval, the beginning `[0, 1]` of the collar is the first half
of the interval, and the shift of the collar is a map onto the second half. -/
theorem exists_halves {σ : ℝ → ℝ} (hσ : Cylinder.Shift σ) :
    ∃ a b : unitInterval → unitInterval,
      (Continuous a ∧ StrictMono a ∧ a 0 = 0 ∧ (a 1 : ℝ) = 1 / 2 ∧ ∀ t, stretch (a t) = t) ∧
      Continuous b ∧ StrictMono b ∧ (b 0 : ℝ) = 1 / 2 ∧ b 1 = 1 ∧
      (∃ s : unitInterval, s < 1 ∧ ∀ t, s ≤ t → b t = t) ∧
      ∀ t, stretch (b t) = σ (stretch t) := by
  have h0 : stretch.symm 0 = 0 := stretch.symm_apply_eq.2 stretch_zero.symm
  have h1 : stretch.symm 1 = 1 / 2 := stretch.symm_apply_eq.2 stretch_half.symm
  have h5 : stretch.symm 5 = 1 := stretch.symm_apply_eq.2 stretch_one.symm
  have hσ5 : σ 5 = 5 := hσ.far 5 (by norm_num)
  have ha : ∀ t : unitInterval, stretch.symm t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨h0.symm.le.trans (stretch.symm.monotone t.2.1),
      (stretch.symm.monotone t.2.2).trans (h1.le.trans (by norm_num))⟩
  have hb : ∀ t : unitInterval, stretch.symm (σ (stretch t)) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨h0.symm.le.trans (stretch.symm.monotone (zero_le_one.trans (hσ.one_le (stretch_nonneg t)))),
      (stretch.symm.monotone ((hσ.mono.monotone ((stretch.monotone t.2.2).trans_eq
        stretch_one)).trans_eq hσ5)).trans_eq h5⟩
  refine ⟨fun t => ⟨stretch.symm t, ha t⟩, fun t => ⟨stretch.symm (σ (stretch t)), hb t⟩,
    ⟨?_, fun s t h => ?_, Subtype.ext h0, h1, fun t => stretch.apply_symm_apply _⟩,
    ?_, fun s t h => ?_, ?_, Subtype.ext ?_, ⟨⟨stretch.symm 3, ?_, ?_⟩, ?_, fun t ht => ?_⟩,
    fun t => stretch.apply_symm_apply _⟩
  · exact (stretch.symm.continuous.comp continuous_subtype_val).subtype_mk _
  · exact stretch.symm.strictMono h
  · exact (stretch.symm.continuous.comp (hσ.continuous.comp
      (stretch.continuous.comp continuous_subtype_val))).subtype_mk _
  · exact stretch.symm.strictMono (hσ.mono (stretch.strictMono h))
  · show stretch.symm (σ (stretch 0)) = 1 / 2
    rw [stretch_zero, hσ.zero, h1]
  · show stretch.symm (σ (stretch 1)) = 1
    rw [stretch_one, hσ5, h5]
  · exact h0.symm.le.trans (stretch.symm.monotone (by norm_num))
  · exact (stretch.symm.monotone (by norm_num)).trans_eq h5
  · exact (stretch.symm.strictMono (by norm_num : (3 : ℝ) < 5)).trans_eq h5
  · refine Subtype.ext ?_
    show stretch.symm (σ (stretch t)) = t
    rw [hσ.far _ (stretch.symm_apply_le.1 ht), stretch.symm_apply_apply]

/-- A point of the unit interval, stretched, as a point of the half-line. -/
def stretchPoint (t : Icc (0 : ℝ) 1) : EuclideanHalfSpace 1 := hp (stretch t)

/-- The coordinate of the stretched point. -/
theorem tc_stretchPoint (t : Icc (0 : ℝ) 1) : Cylinder.tc (stretchPoint t) = stretch t := by
  rw [stretchPoint, Cylinder.tc_hp, abs_of_nonneg (stretch_nonneg t)]

/-- The stretched point depends smoothly on the point. -/
theorem contMDiff_stretchPoint : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ stretchPoint := by
  intro t
  rw [contMDiffAt_iff_target]
  refine ⟨(Cylinder.continuous_hp.comp
    (stretch.continuous.comp continuous_subtype_val)).continuousAt, ?_⟩
  rw [extChartAt_self_eq]
  have he : (𝓡∂ 1) ∘ stretchPoint =
      (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) (r + 4 * r ^ 3)) ∘ Subtype.val := by
    ext t i
    fin_cases i
    exact (tc_stretchPoint t).trans (by simp [stretch_apply])
  rw [he]
  have hs : ContDiff ℝ ∞ (fun r : ℝ => EuclideanSpace.single (0 : Fin 1) (r + 4 * r ^ 3)) :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      simpa using contDiff_fun_id.add (contDiff_const.mul (contDiff_fun_id.pow 3))
  exact hs.contMDiff.contMDiffAt.comp t (contMDiff_subtypeVal_Icc t)

/-- The derivative of the stretched point is injective. -/
theorem injective_mfderiv_stretchPoint (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) stretchPoint t) := by
  have hd : HasDerivAt (fun r : ℝ => r + 4 * r ^ 3) (1 + 4 * (3 * (t : ℝ) ^ 2)) (t : ℝ) :=
    ((hasDerivAt_id' (t : ℝ)).add ((hasDerivAt_pow 3 (t : ℝ)).const_mul 4)).congr_deriv (by simp)
  have he : Cylinder.tc ∘ stretchPoint = (fun r : ℝ => r + 4 * r ^ 3) ∘ Subtype.val :=
    funext tc_stretchPoint
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Cylinder.tc ∘ stretchPoint) t =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) ((fun r : ℝ => r + 4 * r ^ 3) ∘ Subtype.val) t := by rw [he]
  rw [mfderiv_comp t (Cylinder.contMDiff_tc.mdifferentiableAt (by simp))
      (contMDiff_stretchPoint.mdifferentiableAt (by simp)),
    mfderiv_comp t hd.differentiableAt.mdifferentiableAt
      ((contMDiff_subtypeVal_Icc (n := ∞) t).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
    hd.hasFDerivAt.fderiv] at h1
  intro v w h
  apply cyl_injective_mfderiv_val t
  have h2 := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ) Cylinder.tc (stretchPoint t)) h
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h1] at h2
  have h3 : ∀ a b : ℝ, a * (1 + 4 * (3 * (t : ℝ) ^ 2)) = b * (1 + 4 * (3 * (t : ℝ) ^ 2)) → a = b :=
    fun a b => mul_right_cancel₀ (by positivity)
  exact h3 _ _ h2

/-- The cylinder as the beginning of a collar. -/
def stretchMap {n : ℕ} (Y : ClosedOrientedManifold.{u} n) (x : Y × Icc (0 : ℝ) 1) :
    Y × EuclideanHalfSpace 1 :=
  (x.1, stretchPoint x.2)

variable {n : ℕ} (Y : ClosedOrientedManifold.{u} n)

/-- The cylinder is mapped smoothly into the collar. -/
theorem contMDiff_stretchMap :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (stretchMap Y) :=
  (contMDiff_fst (I := 𝓡 n) (J := 𝓡∂ 1)).prodMk
    (contMDiff_stretchPoint.comp (contMDiff_snd (I := 𝓡 n) (J := 𝓡∂ 1)))

/-- The map of the cylinder into the collar has injective derivatives. -/
theorem injective_mfderiv_stretchMap (z : Y × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (stretchMap Y) z) := by
  have hs : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : Y × Icc (0 : ℝ) 1 → _) z := mdifferentiableAt_snd
  have hg : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ 1)
      (stretchPoint ∘ (Prod.snd : Y × Icc (0 : ℝ) 1 → _)) z :=
    (contMDiff_stretchPoint.mdifferentiableAt (by simp)).comp z hs
  have h1 : mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (stretchMap Y) z =
      (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) Prod.fst z).prod
        (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ 1)
          (stretchPoint ∘ (Prod.snd : Y × Icc (0 : ℝ) 1 → _)) z) :=
    mfderiv_prodMk mdifferentiableAt_fst hg
  rw [h1, mfderiv_comp z (contMDiff_stretchPoint.mdifferentiableAt (by simp)) hs, mfderiv_fst,
    mfderiv_snd]
  intro v w h
  have h' := Prod.ext_iff.1 h
  exact Prod.ext h'.1 (injective_mfderiv_stretchPoint _ h'.2)

end ComplementaryLemmas.CollarGluing
