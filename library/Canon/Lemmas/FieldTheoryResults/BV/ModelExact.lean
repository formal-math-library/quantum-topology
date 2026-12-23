/-
Exactness of closed forms on the model domain of nearby pairs.
-/
import Canon.Lemmas.FieldTheoryResults.BV.ModelDomain
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Closed forms on the model domain

The homotopy which draws the base point to a point `b₀` and the ratio `κ` to zero carries a form
closed on the interior of the model domain to its slice at `b₀`, a closed form in the direction
alone.  So a homogeneous closed form is exact as soon as the slice is, and in degree zero it is
constant.

## Main definitions

* `FieldTheoryResults.BV.radialSlice`: the slice.

## Main results

* `FieldTheoryResults.BV.exists_modelPrimitive`: a primitive from one of the slice.
* `FieldTheoryResults.BV.eq_const_of_extDeriv_eq_zero`: degree zero.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

/-- The derivative of a smooth form on an open set is continuous. -/
theorem continuousOn_extDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {q : ℕ} {θ : E → E [⋀^Fin q]→L[ℝ] ℝ} {W : Set E} (hW : IsOpen W)
    (hθ : ContDiffOn ℝ ∞ θ W) : ContinuousOn (extDeriv θ) W :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp_continuousOn
    (hθ.continuousOn_fderiv_of_isOpen hW (by simp))

/-- A slice of a pull-back is the pull-back by the slice. -/
theorem timeSlice_pullForm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E × ℝ → F}
    (G : F → F [⋀^Fin k]→L[ℝ] ℝ) {x : E} {t : ℝ} (hf : DifferentiableAt ℝ f (x, t)) :
    timeSlice E k (pullForm f G (x, t)) = pullForm (fun y => f (y, t)) G x := by
  have h : fderiv ℝ (fun y => f (y, t)) x =
      (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)).fderiv
  simp only [pullForm, h]
  rfl

variable {n : ℕ} {B : Set (Coord n)} {ε : ℝ} {b₀ : Coord n}

/-- The time function `sin² (π t / 2)`. -/
def modelTime (t : ℝ) : ℝ :=
  Real.sin (Real.pi / 2 * t) ^ 2

/-- The model point with base point `b₀`, ratio zero and the given direction. -/
def modelCentre (b₀ : Coord n) (u : Coord n) : ModelPoint n :=
  ((b₀, 0), u)

/-- The homotopy which draws the base point to `b₀` and the ratio to zero. -/
def modelShrink (b₀ : Coord n) (y : ModelPoint n × ℝ) : ModelPoint n :=
  ((b₀ + modelTime y.2 • (y.1.1.1 - b₀), modelTime y.2 * y.1.1.2), y.1.2)

/-- The normalisation of the direction. -/
def unitDirection (c : ModelPoint n) : ModelPoint n :=
  (c.1, NormedSpace.normalize c.2)

/-- The slice of a form at base point `b₀` and ratio zero. -/
def radialSlice {k : ℕ} (b₀ : Coord n) (G : ModelPoint n → ModelPoint n [⋀^Fin k]→L[ℝ] ℝ) :
    Coord n → Coord n [⋀^Fin k]→L[ℝ] ℝ :=
  pullForm (modelCentre b₀) G

/-- The time function is smooth. -/
theorem contDiff_modelTime : ContDiff ℝ ∞ modelTime :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2

/-- The time function has values between zero and one. -/
theorem modelTime_mem_Icc (t : ℝ) : modelTime t ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

/-- Near each time the time function is positive at other times. -/
theorem eventually_modelTime_pos (t : ℝ) : ∀ᶠ s in 𝓝[≠] t, 0 < modelTime s := by
  by_cases h : Real.sin (Real.pi / 2 * t) = 0
  · have hd : HasDerivAt (fun s => Real.sin (Real.pi / 2 * s))
        (Real.cos (Real.pi / 2 * t) * (Real.pi / 2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.pi / 2)).sin
    have hne : Real.cos (Real.pi / 2 * t) * (Real.pi / 2) ≠ 0 := by
      refine mul_ne_zero (fun hc => ?_) (by positivity)
      simpa [h, hc] using Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
    filter_upwards [hd.eventually_ne (c := (0 : ℝ)) hne] with s hs
    exact lt_of_le_of_ne (modelTime_mem_Icc s).1 (pow_ne_zero 2 hs).symm
  · exact ((contDiff_modelTime.continuous.tendsto t).eventually_const_lt
      (lt_of_le_of_ne (modelTime_mem_Icc t).1 (pow_ne_zero 2 h).symm)).filter_mono
        nhdsWithin_le_nhds

/-- The homotopy is smooth. -/
theorem contDiff_modelShrink (b₀ : Coord n) : ContDiff ℝ ∞ (modelShrink b₀) := by
  have hs : ContDiff ℝ ∞ fun y : ModelPoint n × ℝ => modelTime y.2 :=
    contDiff_modelTime.comp contDiff_snd
  exact ((contDiff_const.add (hs.smul (contDiff_fst.fst.fst.sub contDiff_const))).prodMk
    (hs.mul contDiff_fst.fst.snd)).prodMk contDiff_fst.snd

/-- At time one it is the identity. -/
theorem modelShrink_one (b₀ : Coord n) (c : ModelPoint n) : modelShrink b₀ (c, 1) = c := by
  simp [modelShrink, modelTime]

/-- At time zero it is the centre. -/
theorem modelShrink_zero (b₀ : Coord n) (c : ModelPoint n) :
    modelShrink b₀ (c, 0) = modelCentre b₀ c.2 := by
  simp [modelShrink, modelTime, modelCentre]

/-- The homotopy keeps the model domain. -/
theorem modelShrink_mem (hB : Convex ℝ B) (hb₀ : b₀ ∈ B) {c : ModelPoint n}
    (hc : c ∈ modelSet B ε) (t : ℝ) : modelShrink b₀ (c, t) ∈ modelSet B ε := by
  obtain ⟨hb, hκ0, hκ1, hκε, hu, hq⟩ := hc
  obtain ⟨hs0, hs1⟩ := modelTime_mem_Icc t
  have hle : modelTime t * c.1.2 ≤ c.1.2 := mul_le_of_le_one_left hκ0 hs1
  refine ⟨hB.add_smul_sub_mem hb₀ hb ⟨hs0, hs1⟩, mul_nonneg hs0 hκ0, hle.trans hκ1,
    hle.trans_lt hκε, hu, ?_⟩
  show 0 ≤ (1 - modelTime t * c.1.2) * ‖c.2‖ + modelTime t * c.1.2 * c.2 0
  nlinarith [norm_nonneg c.2, mul_nonneg hs0 hq, mul_nonneg (sub_nonneg.2 hs1) (norm_nonneg c.2)]

/-- The homotopy keeps the interior at the times at which it is not over. -/
theorem modelShrink_mem_interior (hB : Convex ℝ B) (hBr : B ⊆ range (𝓡∂ (n + 1)))
    (hb₀ : b₀ ∈ interior B) {c : ModelPoint n} (hc : c ∈ interior (modelSet B ε)) {t : ℝ}
    (ht : 0 < modelTime t) : modelShrink b₀ (c, t) ∈ interior (modelSet B ε) := by
  rw [mem_interior_modelSet_iff hBr] at hc ⊢
  obtain ⟨hb, hκ0, hκ1, hκε, hu, hq⟩ := hc
  obtain ⟨hs0, hs1⟩ := modelTime_mem_Icc t
  have hle : modelTime t * c.1.2 ≤ c.1.2 := mul_le_of_le_one_left hκ0.le hs1
  refine ⟨hB.interior.add_smul_sub_mem hb₀ hb ⟨hs0, hs1⟩, mul_pos ht hκ0, hle.trans_lt hκ1,
    hle.trans_lt hκε, hu, ?_⟩
  show 0 < (1 - modelTime t * c.1.2) * ‖c.2‖ + modelTime t * c.1.2 * c.2 0
  nlinarith [norm_nonneg c.2, mul_pos ht hq, mul_nonneg (sub_nonneg.2 hs1) (norm_nonneg c.2)]

/-- The centre of any direction but zero is in the model domain. -/
theorem modelCentre_mem (hε : 0 < ε) (hb₀ : b₀ ∈ B) {u : Coord n} (hu : u ≠ 0) :
    modelCentre b₀ u ∈ modelSet B ε :=
  ⟨hb₀, le_rfl, zero_le_one, hε, hu, by simp [modelCentre]⟩

/-- A small ratio gives an interior point. -/
theorem centre_shift_mem_interior (hBr : B ⊆ range (𝓡∂ (n + 1))) (hb₀ : b₀ ∈ interior B)
    (hε : 0 < ε) {u : Coord n} (hu : u ≠ 0) :
    (((b₀, min (ε / 2) (1 / 4)), u) : ModelPoint n) ∈ interior (modelSet B ε) := by
  have h1 : (0 : ℝ) < min (ε / 2) (1 / 4) := lt_min (half_pos hε) (by norm_num)
  have h2 : min (ε / 2) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  refine (mem_interior_modelSet_iff hBr).2 ⟨hb₀, h1, by linarith,
    (min_le_left _ _).trans_lt (half_lt_self hε), hu, ?_⟩
  show 0 < (1 - min (ε / 2) (1 / 4)) * ‖u‖ + min (ε / 2) (1 / 4) * u 0
  nlinarith [norm_pos_iff.2 hu,
    (abs_le.1 (by simpa using PiLp.norm_apply_le u 0 : |u 0| ≤ ‖u‖)).1]

/-- The normalisation keeps the model domain. -/
theorem unitDirection_mem {c : ModelPoint n} (hc : c ∈ modelSet B ε) :
    unitDirection c ∈ modelSet B ε := by
  obtain ⟨hb, hκ0, hκ1, hκε, hu, hq⟩ := hc
  refine ⟨hb, hκ0, hκ1, hκε, by simpa [unitDirection] using hu, ?_⟩
  show 0 ≤ (1 - c.1.2) * ‖NormedSpace.normalize c.2‖ + c.1.2 * NormedSpace.normalize c.2 0
  rw [NormedSpace.norm_normalize hu, normalize_apply_zero,
    show (1 - c.1.2) * 1 + c.1.2 * (‖c.2‖⁻¹ * c.2 0) =
      ((1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0) / ‖c.2‖ by
      have := norm_pos_iff.2 hu
      field_simp]
  exact div_nonneg hq (norm_nonneg _)

/-- The normalisation keeps the interior of the model domain. -/
theorem unitDirection_mem_interior (hBr : B ⊆ range (𝓡∂ (n + 1))) {c : ModelPoint n}
    (hc : c ∈ interior (modelSet B ε)) : unitDirection c ∈ interior (modelSet B ε) := by
  rw [mem_interior_modelSet_iff hBr] at hc ⊢
  obtain ⟨hb, hκ0, hκ1, hκε, hu, hq⟩ := hc
  refine ⟨hb, hκ0, hκ1, hκε, by simpa [unitDirection] using hu, ?_⟩
  show 0 < (1 - c.1.2) * ‖NormedSpace.normalize c.2‖ + c.1.2 * NormedSpace.normalize c.2 0
  rw [NormedSpace.norm_normalize hu, normalize_apply_zero,
    show (1 - c.1.2) * 1 + c.1.2 * (‖c.2‖⁻¹ * c.2 0) =
      ((1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0) / ‖c.2‖ by
      have := norm_pos_iff.2 hu
      field_simp]
  exact div_pos hq (norm_pos_iff.2 hu)

/-- The normalisation is smooth where the direction does not vanish. -/
theorem contDiffAt_unitDirection {c : ModelPoint n} (hu : c.2 ≠ 0) :
    ContDiffAt ℝ ∞ (unitDirection (n := n)) c :=
  contDiffAt_fst.prodMk ((PuncturedSpaceForms.contDiffAt_normalize hu).comp c contDiffAt_snd)

variable {k : ℕ} {G : ModelPoint n → ModelPoint n [⋀^Fin k]→L[ℝ] ℝ}

/-- The pull-back of a form by the homotopy is smooth on the cylinder. -/
theorem contDiffOn_pullForm_modelShrink (hB : Convex ℝ B) (hb₀ : b₀ ∈ B)
    (hG : ContDiffOn ℝ ∞ G (modelSet B ε)) :
    ContDiffOn ℝ ∞ (pullForm (modelShrink b₀) G) (modelSet B ε ×ˢ univ) := fun y hy =>
  contDiffWithinAt_pullForm (contDiff_modelShrink b₀).contDiffAt
    (hG _ (modelShrink_mem hB hb₀ hy.1 y.2)) fun z hz => modelShrink_mem hB hb₀ hz.1 z.2

/-- **The derivative of the pull-back by the homotopy.** -/
theorem extDeriv_pullForm_modelShrink (hB : Convex ℝ B) (hBr : B ⊆ range (𝓡∂ (n + 1)))
    (hb₀ : b₀ ∈ interior B) (hG : ContDiffOn ℝ ∞ G (modelSet B ε))
    {G' : ModelPoint n → ModelPoint n [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hG' : ContDiffOn ℝ ∞ G' (modelSet B ε))
    (hd : ∀ c ∈ interior (modelSet B ε), extDeriv G c = G' c) {x : ModelPoint n}
    (hx : x ∈ interior (modelSet B ε)) (t : ℝ) :
    extDeriv (pullForm (modelShrink b₀) G) (x, t) = pullForm (modelShrink b₀) G' (x, t) := by
  set T := modelSet B ε
  set W : Set (ModelPoint n × ℝ) := interior T ×ˢ univ
  have hW : IsOpen W := isOpen_interior.prod isOpen_univ
  have hxW : ((x, t) : ModelPoint n × ℝ) ∈ W := ⟨hx, mem_univ t⟩
  have hσ : ∀ {r : ℕ} {H : ModelPoint n → ModelPoint n [⋀^Fin r]→L[ℝ] ℝ}, ContDiffOn ℝ ∞ H T →
      ContDiffOn ℝ ∞ (pullForm (modelShrink b₀) H) W := fun hH =>
    (contDiffOn_pullForm_modelShrink hB (interior_subset hb₀) hH).mono
      (prod_mono interior_subset subset_rfl)
  have h1 : Tendsto (fun s : ℝ => ((x, s) : ModelPoint n × ℝ)) (𝓝[≠] t) (𝓝 (x, t)) :=
    ((by fun_prop : Continuous fun s : ℝ => ((x, s) : ModelPoint n × ℝ)).tendsto t).mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    ((((continuousOn_extDeriv hW (hσ hG)) _ hxW).continuousAt (hW.mem_nhds hxW)).tendsto.comp h1)
    ((((hσ hG').continuousOn _ hxW).continuousAt (hW.mem_nhds hxW)).tendsto.comp h1) ?_
  filter_upwards [eventually_modelTime_pos t] with s hs
  have hm := modelShrink_mem_interior hB hBr hb₀ hx hs
  show extDeriv (pullForm (modelShrink b₀) G) (x, s) = pullForm (modelShrink b₀) G' (x, s)
  rw [extDeriv_pullForm (contDiff_modelShrink b₀).contDiffAt
    ((hG.differentiableOn (by simp)).differentiableAt (mem_interior_iff_mem_nhds.1 hm))]
  exact pullForm_congr_form _ (hd _ hm)

/-- The slice is the pull-back of the closed form on the cylinder by a section. -/
theorem radialSlice_eq (G : ModelPoint n →
    ModelPoint n [⋀^Fin k]→L[ℝ] ℝ) (κ : ℝ) :
    radialSlice b₀ G =
      pullForm (fun u : Coord n => ((((b₀, κ), u), 0) : ModelPoint n × ℝ))
        (pullForm (modelShrink b₀) G) := by
  funext u
  rw [pullForm_comp G ((contDiff_modelShrink b₀).differentiable (by simp) _)
    (by fun_prop)]
  exact (pullForm_congr G (Eventually.of_forall fun u => by
    simp [Function.comp, modelShrink_zero])).symm

/-- The slice is smooth off the origin. -/
theorem contDiffAt_radialSlice (hB : Convex ℝ B) (hBr : B ⊆ range (𝓡∂ (n + 1)))
    (hb₀ : b₀ ∈ interior B) (hε : 0 < ε) (hG : ContDiffOn ℝ ∞ G (modelSet B ε)) {u : Coord n}
    (hu : u ≠ 0) : ContDiffAt ℝ ∞ (radialSlice b₀ G) u := by
  rw [radialSlice_eq G (min (ε / 2) (1 / 4))]
  have hm := centre_shift_mem_interior hBr hb₀ hε hu
  exact (contDiffWithinAt_pullForm (f := fun u : Coord n =>
      ((((b₀, min (ε / 2) (1 / 4)), u), 0) : ModelPoint n × ℝ)) (S := univ) (T := univ)
    (by fun_prop) ((contDiffOn_pullForm_modelShrink hB (interior_subset hb₀) hG _
      ⟨interior_subset hm, mem_univ 0⟩).contDiffAt
        ((prod_mem_nhds (mem_interior_iff_mem_nhds.1 hm) univ_mem))).contDiffWithinAt
    (mapsTo_univ _ _)).contDiffAt univ_mem

/-- **The derivative of the slice is the slice of the derivative.** -/
theorem extDeriv_radialSlice (hB : Convex ℝ B) (hBr : B ⊆ range (𝓡∂ (n + 1)))
    (hb₀ : b₀ ∈ interior B) (hε : 0 < ε) (hG : ContDiffOn ℝ ∞ G (modelSet B ε))
    {G' : ModelPoint n → ModelPoint n [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hG' : ContDiffOn ℝ ∞ G' (modelSet B ε))
    (hd : ∀ c ∈ interior (modelSet B ε), extDeriv G c = G' c) {u : Coord n} (hu : u ≠ 0) :
    extDeriv (radialSlice b₀ G) u = radialSlice b₀ G' u := by
  rw [radialSlice_eq G (min (ε / 2) (1 / 4)), radialSlice_eq G' (min (ε / 2) (1 / 4))]
  have hm := centre_shift_mem_interior hBr hb₀ hε hu
  rw [extDeriv_pullForm (f := fun u : Coord n =>
      ((((b₀, min (ε / 2) (1 / 4)), u), 0) : ModelPoint n × ℝ)) (by fun_prop)
    ((((contDiffOn_pullForm_modelShrink hB (interior_subset hb₀) hG) _
      ⟨interior_subset hm, mem_univ 0⟩).contDiffAt
        (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hm) univ_mem)).differentiableAt (by simp))]
  exact pullForm_congr_form _ (extDeriv_pullForm_modelShrink hB hBr hb₀ hG hG' hd hm 0)

/-- The slice of a homogeneous form only sees the direction. -/
theorem alongNormalize_radialSlice (hε : 0 < ε) (hb₀ : b₀ ∈ B)
    (hh : ∀ c ∈ modelSet B ε, G c = pullForm unitDirection G c) {u : Coord n} (hu : u ≠ 0) :
    PuncturedSpaceForms.alongNormalize (radialSlice b₀ G) u = radialSlice b₀ G u := by
  have hd : Differentiable ℝ (modelCentre b₀) :=
    (differentiable_const ((b₀, (0 : ℝ)) : Coord n × ℝ)).prodMk differentiable_id
  have hn := (PuncturedSpaceForms.contDiffAt_normalize hu).differentiableAt (n := ∞) (by simp)
  show pullForm NormedSpace.normalize (pullForm (modelCentre b₀) G) u = _
  rw [pullForm_comp G (hd _) hn]
  refine Eq.trans ?_ (pullForm_congr_form (modelCentre b₀)
    (hh _ (modelCentre_mem hε hb₀ hu))).symm
  rw [pullForm_comp G ((contDiffAt_unitDirection (c := modelCentre b₀ u)
    hu).differentiableAt (by simp)) (hd u)]
  rfl

/-- **A primitive of a homogeneous closed form from one of its slice.** -/
theorem exists_modelPrimitive {k : ℕ} {G : ModelPoint n → ModelPoint n [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hB : Convex ℝ B) (hBr : B ⊆ range (𝓡∂ (n + 1))) (hb₀ : b₀ ∈ interior B)
    (hG : ContDiffOn ℝ ∞ G (modelSet B ε))
    (hc : ∀ c ∈ interior (modelSet B ε), extDeriv G c = 0)
    (hh : ∀ c ∈ modelSet B ε, G c = pullForm unitDirection G c)
    {θ : Coord n → Coord n [⋀^Fin k]→L[ℝ] ℝ} (hθ : ∀ u ≠ 0, ContDiffAt ℝ ∞ θ u)
    (hθd : ∀ u ≠ 0, extDeriv θ u = radialSlice b₀ G u) :
    ∃ β : ModelPoint n → ModelPoint n [⋀^Fin k]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ β (modelSet B ε) ∧
      (∀ c ∈ modelSet B ε, β c = pullForm unitDirection β c) ∧
      ∀ c ∈ interior (modelSet B ε), extDeriv β c = G c := by
  set T := modelSet B ε
  have hσ := contDiffOn_pullForm_modelShrink hB (interior_subset hb₀) hG
  obtain ⟨ζ, hζ, hζd, -⟩ := exists_timePrimitive
    (isCornered_modelSet (ε := ε) hB ⟨b₀, hb₀⟩) hσ
    fun x hx t => (extDeriv_pullForm_modelShrink hB hBr hb₀ hG (G' := fun _ => 0)
      contDiffOn_const hc hx t).trans (by ext v; simp [pullForm])
  set β₁ := ζ + pullForm (fun c : ModelPoint n => c.2) θ
  have hβ₁ : ContDiffOn ℝ ∞ β₁ T := hζ.add fun c hc' =>
    contDiffWithinAt_pullForm (T := univ) contDiffAt_snd (hθ _ hc'.2.2.2.2.1).contDiffWithinAt
      (mapsTo_univ _ _)
  have hd₁ : ∀ c ∈ interior T, extDeriv β₁ c = G c := fun c hc' => by
    have hu : c.2 ≠ 0 := (interior_subset hc').2.2.2.2.1
    have hθc : DifferentiableAt ℝ θ c.2 := (hθ _ hu).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (pullForm (fun c : ModelPoint n => c.2) θ) c :=
      ((contDiffWithinAt_pullForm (S := univ) (T := univ) contDiffAt_snd
        (hθ _ hu).contDiffWithinAt (mapsTo_univ _ _)).contDiffAt univ_mem).differentiableAt
        (by simp)
    rw [extDeriv_add ((hζ.differentiableOn (by simp)).differentiableAt
      (mem_interior_iff_mem_nhds.1 hc')) h2, hζd c hc', extDeriv_pullForm contDiffAt_snd hθc]
    have e1 : timeSlice _ (k + 1) (pullForm (modelShrink b₀) G (c, 1)) = G c := by
      rw [timeSlice_pullForm G ((contDiff_modelShrink b₀).differentiable (by simp) _),
        pullForm_congr G (f' := id) (Eventually.of_forall fun y => modelShrink_one b₀ y)]
      ext v
      simp [pullForm]
    have e0 : timeSlice _ (k + 1) (pullForm (modelShrink b₀) G (c, 0)) =
        pullForm (fun c : ModelPoint n => c.2) (extDeriv θ) c := by
      rw [timeSlice_pullForm G ((contDiff_modelShrink b₀).differentiable (by simp) _),
        pullForm_congr_form (fun c : ModelPoint n => c.2) (hθd _ hu), radialSlice,
        pullForm_comp (f := fun c : ModelPoint n => c.2) (g := modelCentre b₀) G
          (((differentiable_const ((b₀, (0 : ℝ)) : Coord n × ℝ)).prodMk differentiable_id) c.2)
          differentiableAt_snd]
      exact pullForm_congr G (Eventually.of_forall fun y => modelShrink_zero b₀ y)
    rw [e1, e0, sub_add_cancel]
  refine ⟨pullForm unitDirection β₁, fun c hc' => contDiffWithinAt_pullForm
    (contDiffAt_unitDirection hc'.2.2.2.2.1) (hβ₁ _ (unitDirection_mem hc'))
    fun d hd => unitDirection_mem hd, fun c hc' => ?_, fun c hc' => ?_⟩
  · have hu : c.2 ≠ 0 := hc'.2.2.2.2.1
    rw [pullForm_comp β₁ ((contDiffAt_unitDirection (c := unitDirection c)
      (by simpa [unitDirection] using hu)).differentiableAt (by simp))
      ((contDiffAt_unitDirection hu).differentiableAt (by simp))]
    exact pullForm_congr β₁ (Eventually.of_forall fun y => by simp [unitDirection])
  · have hm := unitDirection_mem_interior hBr hc'
    rw [extDeriv_pullForm (contDiffAt_unitDirection (interior_subset hc').2.2.2.2.1)
      ((hβ₁.differentiableOn (by simp)).differentiableAt (mem_interior_iff_mem_nhds.1 hm)),
      pullForm_congr_form _ (hd₁ _ hm), ← hh c (interior_subset hc')]

/-- **In degree zero a closed form is constant.** -/
theorem eq_const_of_extDeriv_eq_zero {G : ModelPoint n → ModelPoint n [⋀^Fin 0]→L[ℝ] ℝ}
    (hn : 1 ≤ n) (hB : Convex ℝ B) (hBr : B ⊆ range (𝓡∂ (n + 1))) (hb₀ : b₀ ∈ interior B)
    (hε : 0 < ε) (hG : ContDiffOn ℝ ∞ G (modelSet B ε))
    (hc : ∀ c ∈ interior (modelSet B ε), extDeriv G c = 0) :
    ∃ a : ℝ, ∀ c ∈ modelSet B ε,
      G c = ContinuousAlternatingMap.constOfIsEmpty ℝ (ModelPoint n) (Fin 0) a := by
  set T := modelSet B ε
  set f : ModelPoint n → ℝ := fun c => G c ![]
  have hf : ∀ c, G c = ContinuousAlternatingMap.constOfIsEmpty ℝ (ModelPoint n) (Fin 0) (f c) :=
    fun c => by
      ext v
      rw [ContinuousAlternatingMap.constOfIsEmpty_apply]
      exact congrArg (G c) (Subsingleton.elim _ _)
  have hfd : ∀ c ∈ interior T, HasFDerivAt f (0 : ModelPoint n →L[ℝ] ℝ) c := fun c hc' => by
    have hd := (hG.differentiableOn (by simp)).differentiableAt
      (mem_interior_iff_mem_nhds.1 hc')
    have h := (ContinuousAlternatingMap.apply ℝ (ModelPoint n) ℝ ![]).hasFDerivAt.comp c
      hd.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h0 := DFunLike.congr_fun (hc c hc') (fun _ => v)
    simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h0
    simpa [Subsingleton.elim (Fin.removeNth 0 fun _ : Fin 1 => v) ![]] using h0
  have hfc : ContinuousOn f T :=
    (ContinuousAlternatingMap.apply ℝ (ModelPoint n) ℝ ![]).continuous.comp_continuousOn
      hG.continuousOn
  -- constant along the directions at a small ratio
  set κ := min (ε / 2) (1 / 4 : ℝ)
  have hconn : IsPreconnected {u : Coord n | u ≠ 0} :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis, Fintype.card_fin]
      exact_mod_cast (show 1 < n + 1 by omega)) 0).isPreconnected
  obtain ⟨a, ha⟩ := IsOpen.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ)
    (f := fun u : Coord n => f ((b₀, κ), u)) isOpen_ne hconn
    (fun u hu => ((hfd _ (centre_shift_mem_interior hBr hb₀ hε hu)).comp u
      ((hasFDerivAt_const (b₀, κ) u).prodMk (hasFDerivAt_id u))).differentiableAt
      |>.differentiableWithinAt)
    (fun u hu => ((hfd _ (centre_shift_mem_interior hBr hb₀ hε hu)).comp u
      ((hasFDerivAt_const (b₀, κ) u).prodMk (hasFDerivAt_id u))).fderiv.trans (by simp))
  -- constant along the homotopy
  have hline : ∀ c ∈ interior T, f c = f (modelCentre b₀ c.2) := fun c hc' => by
    have hm : ∀ t : ℝ, modelShrink b₀ (c, t) ∈ T := fun t =>
      modelShrink_mem hB (interior_subset hb₀) (interior_subset hc') t
    have hcts : ContinuousOn (fun t : ℝ => f (modelShrink b₀ (c, t))) (Icc 0 1) :=
      hfc.comp ((contDiff_modelShrink b₀).continuous.comp
        (by fun_prop : Continuous fun t : ℝ => (c, t))).continuousOn fun t _ => hm t
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => f (modelShrink b₀ (c, t))) 0 t := fun t ht => by
      have hpos : 0 < modelTime t := by
        refine pow_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) 2 <;>
          nlinarith [Real.pi_pos, ht.1, ht.2]
      have hdiff : DifferentiableAt ℝ (fun t : ℝ => modelShrink b₀ (c, t)) t :=
        ((contDiff_modelShrink b₀).comp (contDiff_prodMk_right c)).differentiable (by simp) t
      exact ((hfd _ (modelShrink_mem_interior hB hBr hb₀ hc' hpos)).comp_hasDerivAt t
        hdiff.hasDerivAt).congr_deriv (zero_apply _)
    obtain ⟨-, -, h⟩ := exists_hasDerivAt_eq_slope _ (fun _ => (0 : ℝ)) zero_lt_one hcts hd
    simp only [modelShrink_one, modelShrink_zero, sub_zero, div_one] at h
    linarith
  refine ⟨a, fun c hc' => ?_⟩
  rw [hf c]
  congr 1
  have heq : EqOn f (fun _ => a) (interior T) := fun x hx => by
    have hu : x.2 ≠ 0 := (interior_subset hx).2.2.2.2.1
    exact ((hline x hx).trans (hline _ (centre_shift_mem_interior hBr hb₀ hε hu)).symm).trans
      (ha _ hu)
  exact heq.of_subset_closure hfc continuousOn_const interior_subset
    (subset_closure_interior_modelSet hB ⟨b₀, hb₀⟩ hBr) hc'

end FieldTheoryResults.BV
