/-
The readings of forms on pairs in the model coordinates near a point of the diagonal.
-/
import Canon.Lemmas.FieldTheoryResults.BV.FaceModel
import Canon.Lemmas.FieldTheoryResults.BV.LocalPoincare

/-!
# The model readings near a point of the diagonal

Readings in the model coordinates commute with the exterior derivative, and the conditions on the
parts of the boundary become the vanishing along the two faces, in both directions.

## Main results

* `FieldTheoryResults.BV.extDeriv_modelReading`: the derivative of a reading.
* `FieldTheoryResults.BV.apply_eq_zero_of_face`: the conditions on a reading.
* `FieldTheoryResults.BV.vanishesOnParts_pairFormOfModel`: the conditions from a model form.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ}

/-- The height of the first point of a pair in the linear coordinates. -/
theorem modelPair_fst_zero (c : ModelPoint n) :
    (modelPair c).1 0 = c.1.1 0 * (1 - c.1.2) := by
  simp [modelPair]
  ring

/-- The height of the second point of a pair. -/
theorem modelPair_snd_zero (c : ModelPoint n) :
    (modelPair c).2 0 = c.1.1 0 * (1 - c.1.2 + c.1.2 * NormedSpace.normalize c.2 0) := by
  simp [modelPair]
  ring

/-- The height of the first point over a point of the cone. -/
theorem modelPair_rayConeInv_fst {d : ModelPoint n} (hden : 0 < d.1.2 + ‖d.2‖) :
    (modelPair (rayConeInv d)).1 0 = d.1.1 0 / (d.1.2 + ‖d.2‖) * firstFace n d := by
  rw [modelPair_fst_zero]
  simp [rayConeInv, firstFace]
  field_simp
  ring

/-- The height of the second point over a point of the cone. -/
theorem modelPair_rayConeInv_snd {d : ModelPoint n} (hz : d.2 ≠ 0)
    (hden : 0 < d.1.2 + ‖d.2‖) :
    (modelPair (rayConeInv d)).2 0 = d.1.1 0 / (d.1.2 + ‖d.2‖) * secondFace n d := by
  rw [modelPair_snd_zero]
  simp only [rayConeInv, NormedSpace.normalize_smul_of_pos hden, NormedSpace.normalize_normalize,
    normalize_apply_zero]
  simp [secondFace, firstFace]
  field_simp
  ring

/-- The first face at the coordinates of a pair. -/
theorem firstFace_rayUnit_pairModel {z : Coord n × Coord n} (hne : z.1 ≠ z.2)
    (hden : 0 < z.1 0 + ‖z.2 - z.1‖) :
    firstFace n (rayUnit (pairModel z)) = z.1 0 / (z.1 0 + ‖z.2 - z.1‖) := by
  have hu : z.2 - z.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  simp [firstFace, rayUnit, rayCone, unitDirection, pairModel, NormedSpace.norm_normalize hu,
    NormedSpace.normalize_normalize]
  field_simp
  ring

/-- The second face at the coordinates of a pair. -/
theorem secondFace_rayUnit_pairModel {z : Coord n × Coord n} (hne : z.1 ≠ z.2)
    (hden : 0 < z.1 0 + ‖z.2 - z.1‖) :
    secondFace n (rayUnit (pairModel z)) = z.2 0 / (z.1 0 + ‖z.2 - z.1‖) := by
  have hu : z.2 - z.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hN : ‖z.2 - z.1‖ ≠ 0 := norm_ne_zero_iff.2 hu
  simp [secondFace, firstFace, rayUnit, rayCone, unitDirection, pairModel,
    NormedSpace.norm_normalize hu, normalize_apply_zero]
  field_simp
  ring

/-- A product with a function vanishing at a point has zero derivative there on its kernel. -/
theorem fderiv_apply_eq_zero_of_eventuallyEq_mul {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g m : E → ℝ} {x v : E} (he : f =ᶠ[𝓝 x] fun y => g y * m y)
    (hg : DifferentiableAt ℝ g x) (hm : DifferentiableAt ℝ m x) (h0 : m x = 0)
    (hv : fderiv ℝ m x v = 0) : fderiv ℝ f x v = 0 := by
  rw [he.fderiv_eq, fderiv_fun_mul hg hm]
  simp [h0, hv]

/-- Near a pair of distinct points over positive height the pair is recovered from its model
coordinates. -/
theorem pullForm_pairModel_modelPair {q : ℕ}
    (H : Coord n × Coord n → (Coord n × Coord n) [⋀^Fin q]→L[ℝ] ℝ) {z : Coord n × Coord n}
    (hne : z.1 ≠ z.2) (hden : 0 < z.1 0 + ‖z.2 - z.1‖) :
    pullForm pairModel (pullForm modelPair H) z = H z := by
  have hu : (pairModel z).2 ≠ 0 := by simpa [pairModel] using sub_ne_zero.2 (Ne.symm hne)
  rw [pullForm_comp H ((contDiffAt_modelPair hu).differentiableAt (by simp))
    ((contDiffAt_pairModel hne hden.ne').differentiableAt (by simp))]
  have hev : modelPair ∘ pairModel =ᶠ[𝓝 z] id := by
    have hc : Continuous fun w : Coord n × Coord n => w.1 0 + ‖w.2 - w.1‖ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp continuous_fst).add
        (continuous_snd.sub continuous_fst).norm
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hden] with w hw
    exact modelPair_pairModel (ne_of_gt hw)
  rw [pullForm_congr H hev]
  ext v
  simp [pullForm]

variable {P : PolarisedManifold n} {x₀ : P.M} {U : Set (Coord n)} {ε : ℝ} {q : ℕ}

/-- **The derivative of a reading is the reading of the derivative.** -/
theorem extDeriv_modelReading {O : Set (P.M × P.M)} (hO : baseRegion P x₀ U ε ⊆ O)
    (hfit : ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε,
      (modelPair c).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      (modelPair c).2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    {δ : P.PairForm q} {δ' : P.PairForm (q + 1)} (hδ : IsSmoothOnTwoPointsIn P O δ)
    (hd : ∀ p ∈ baseRegion P x₀ U ε, p.1 ≠ p.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) δ p = δ' p)
    {G : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ}
    {G' : ModelPoint n → ModelPoint n [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hGe : ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε, 0 < c.1.1 0 → 0 < c.1.2 →
      G c = pullForm modelPair (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (x₀, x₀) δ) c)
    (hG'e : ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε, 0 < c.1.1 0 → 0 < c.1.2 →
      G' c = pullForm modelPair (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (x₀, x₀) δ') c) :
    ∀ c ∈ interior (modelSet (U ∩ range (𝓡∂ (n + 1))) ε), extDeriv G c = G' c := by
  intro c hc
  obtain ⟨hb, hκ, hκ1, hq⟩ := interior_modelSet inter_subset_right hc
  obtain ⟨⟨hbU, -⟩, -, -, hκε, hu, -⟩ := interior_subset hc
  obtain ⟨hT1, hT2⟩ := hfit c (interior_subset hc)
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  set z := modelPair c with hzdef
  have hn := NormedSpace.norm_normalize hu
  have hdiff : z.2 - z.1 = (c.1.1 0 * c.1.2) • NormedSpace.normalize c.2 := by
    simp [hzdef, modelPair]
  have hN : ‖z.2 - z.1‖ = c.1.1 0 * c.1.2 := by
    rw [hdiff, norm_smul, hn, mul_one, Real.norm_of_nonneg (mul_pos hb hκ).le]
  have hz1 : 0 < z.1 0 := by
    rw [hzdef, modelPair_fst_zero]; exact mul_pos hb (by linarith)
  have hz2 : 0 < z.2 0 := by
    rw [hzdef, modelPair_snd_zero]
    refine mul_pos hb ?_
    rw [normalize_apply_zero, show 1 - c.1.2 + c.1.2 * (‖c.2‖⁻¹ * c.2 0) =
      ((1 - c.1.2) * ‖c.2‖ + c.1.2 * c.2 0) / ‖c.2‖ by
        have := norm_pos_iff.2 hu
        field_simp]
    exact div_pos hq (norm_pos_iff.2 hu)
  have hne : z.1 ≠ z.2 := fun h => by
    rw [h, sub_self, norm_zero] at hN
    exact (mul_pos hb hκ).ne hN
  have hsymm : (extChartAt II (x₀, x₀)).symm z = (φ.symm z.1, φ.symm z.2) := by
    rw [extChartAt_prod]; rfl
  have htgt : z ∈ (extChartAt II (x₀, x₀)).target := by
    rw [extChartAt_prod]; exact ⟨hT1, hT2⟩
  have hpR : (φ.symm z.1, φ.symm z.2) ∈ baseRegion P x₀ U ε := by
    refine ⟨φ.map_target hT1, φ.map_target hT2, ?_, Or.inl ?_⟩
    · rw [φ.right_inv hT1, φ.right_inv hT2, hN]
      simpa [hzdef, modelPair] using hbU
    · rw [φ.right_inv hT1, φ.right_inv hT2, hN, hzdef, modelPair_fst_zero]
      nlinarith
  have hpne : φ.symm z.1 ≠ φ.symm z.2 := fun h => hne (φ.symm.injOn hT1 hT2 h)
  have hsm := hδ.1 _ ⟨hO hpR, hpne⟩
  have hrd : ContDiffAt ℝ ∞ (Manifold.formInChartB II (x₀, x₀) δ) z :=
    (Manifold.contDiffWithinAt_formInChart (x₀, x₀) htgt (by rw [hsymm]; exact hsm)).contDiffAt
      (range_prod_mem_nhds hz1 hz2)
  have hev : G =ᶠ[𝓝 c] pullForm modelPair (Manifold.formInChartB II (x₀, x₀) δ) := by
    filter_upwards [isOpen_interior.mem_nhds hc] with d hd'
    obtain ⟨hb', hκ', -⟩ := interior_modelSet inter_subset_right hd'
    exact hGe d (interior_subset hd') hb' hκ'
  rw [hev.extDeriv_eq, hG'e c (interior_subset hc) hb hκ,
    extDeriv_pullForm (contDiffAt_modelPair hu) (hrd.differentiableAt (by simp))]
  refine pullForm_congr_form modelPair ?_
  have h1 := Manifold.formInChart_extDeriv_of_differentiableWithinAt (I := II) (x₀, x₀) htgt
    (η := δ) (by rw [hsymm]; exact hsm.differentiableWithinAt (by simp))
  rw [extDeriv, ← fderivWithin_of_mem_nhds (range_prod_mem_nhds hz1 hz2)]
  refine h1.symm.trans ?_
  have hv : Manifold.extDeriv II δ ((extChartAt II (x₀, x₀)).symm z) =
      δ' ((extChartAt II (x₀, x₀)).symm z) := by
    rw [hsymm]; exact hd _ hpR hpne
  simp only [Manifold.formInChartB]
  rw [hv]

variable {r : ℝ} {V : Set (P.M × P.M)}

/-- The form which is read on a face vanishes along it, where the heights are positive. -/
theorem apply_eq_zero_of_face (h : IsChartRadius P V x₀ r)
    (hfit : ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε,
      (modelPair c).1 ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r ∩ range (𝓡∂ (n + 1)) ∧
      (modelPair c).2 ∈ ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r ∩ range (𝓡∂ (n + 1)))
    (hε : 1 < ε) (hU : IsOpen U) {δ : P.PairForm q} (hδ0 : VanishesOnParts P V δ)
    {G : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (modelSet (U ∩ range (𝓡∂ (n + 1))) ε))
    (hGe : ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε, 0 < c.1.1 0 → 0 < c.1.2 →
      G c = pullForm modelPair (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (x₀, x₀) δ) c)
    (ℓ : ModelPoint n →L[ℝ] ℝ)
    (hℓ : (ℓ = firstFace n ∧ x₀ ∈ P.incl '' P.aPart) ∨
      (ℓ = secondFace n ∧ x₀ ∈ P.incl '' P.bPart)) :
    ∀ x ∈ rayConeOff (U ∩ range (𝓡∂ (n + 1))), ℓ x = 0 → ∀ v : Fin q → ModelPoint n,
      (∀ i, ℓ (v i) = 0) → pullForm rayConeInv G x v = 0 := by
  set B := U ∩ range (𝓡∂ (n + 1))
  -- where the base height is positive
  have hpos : ∀ x ∈ rayConeOff B, 0 < x.1.1 0 → ℓ x = 0 → ∀ v : Fin q → ModelPoint n,
      (∀ i, ℓ (v i) = 0) → pullForm rayConeInv G x v = 0 := by
    intro x hx hb hx0 v hv
    have hz : x.2 ≠ 0 := hx.2
    have hden := size_pos hx
    have hc := rayConeInv_mem_of_one_lt hε hx
    have hκ : 0 < (rayConeInv x).1.2 := div_pos (norm_pos_iff.2 hz) hden
    have hb' : 0 < (rayConeInv x).1.1 0 := hb
    set H := Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) δ
    rw [pullForm_congr_form rayConeInv (hGe _ hc hb hκ), pullForm_comp H
      ((contDiffAt_modelPair hc.2.2.2.2.1).differentiableAt (by simp))
      ((contDiffAt_rayConeInv hz hden.ne').differentiableAt (by simp))]
    obtain ⟨hT1, hT2⟩ := hfit _ hc
    have hne : (modelPair (rayConeInv x)).1 ≠ (modelPair (rayConeInv x)).2 := fun he => by
      have := congrArg (fun w : Coord n => ‖w - (modelPair (rayConeInv x)).1‖) he
      simp only [sub_self, norm_zero] at this
      rw [show (modelPair (rayConeInv x)).2 - (modelPair (rayConeInv x)).1 =
        ((rayConeInv x).1.1 0 * (rayConeInv x).1.2) •
          NormedSpace.normalize (rayConeInv x).2 by simp [modelPair], norm_smul,
        NormedSpace.norm_normalize hc.2.2.2.2.1, mul_one,
        Real.norm_of_nonneg (mul_pos hb' hκ).le] at this
      exact (mul_pos hb' hκ).ne this
    have hd : DifferentiableAt ℝ (fun d : ModelPoint n => modelPair (rayConeInv d)) x :=
      ((contDiffAt_modelPair hc.2.2.2.2.1).comp x
        (contDiffAt_rayConeInv hz hden.ne')).differentiableAt (by simp)
    have hg : DifferentiableAt ℝ (fun d : ModelPoint n => d.1.1 0 / (d.1.2 + ‖d.2‖)) x := by
      have h1 : DifferentiableAt ℝ (fun d : ModelPoint n => d.1.1 0) x :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff (n := ∞)).comp
          contDiff_fst.fst).differentiable (by simp) x
      have h2 : DifferentiableAt ℝ (fun d : ModelPoint n => d.1.2 + ‖d.2‖) x :=
        differentiableAt_fst.snd.add (differentiableAt_snd.norm ℝ hz)
      simp only [div_eq_mul_inv]
      exact h1.fun_mul (h2.inv hden.ne')
    have hnear : ∀ᶠ d : ModelPoint n in 𝓝 x, d.2 ≠ 0 ∧ 0 < d.1.2 + ‖d.2‖ :=
      ((isOpen_ne_fun continuous_snd continuous_const).inter (isOpen_lt continuous_const
        (continuous_fst.snd.add continuous_snd.norm))).mem_nhds ⟨hz, hden⟩
    rcases hℓ with ⟨rfl, hA⟩ | ⟨rfl, hB⟩
    · have hX : (modelPair (rayConeInv x)).1 0 = 0 := by
        rw [modelPair_rayConeInv_fst hden, hx0, mul_zero]
      refine (hδ0.formInChartB_apply_eq_zero (h.target hT1) (h.target hT2)
        (h.subset ⟨h.symm_mem hT1, h.symm_mem hT2⟩) hne).1 ((h.symm_mem_part hT1 hX).1 hA) _
        fun i => ?_
      have h0 := fderiv_apply_eq_zero_of_eventuallyEq_mul
        (f := fun d => (modelPair (rayConeInv d)).1 0)
        (hnear.mono fun d hd' => modelPair_rayConeInv_fst hd'.2) hg
        (firstFace n).differentiableAt hx0
        (v := v i) (by rw [(firstFace n).fderiv]; exact hv i)
      rwa [show (fun d => (modelPair (rayConeInv d)).1 0) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
          (ContinuousLinearMap.fst ℝ (Coord n) (Coord n)) ∘
          (fun d => modelPair (rayConeInv d)) from rfl,
        fderiv_comp x ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
          (ContinuousLinearMap.fst ℝ (Coord n) (Coord n))).differentiableAt hd,
        ContinuousLinearMap.fderiv] at h0
    · have hY : (modelPair (rayConeInv x)).2 0 = 0 := by
        rw [modelPair_rayConeInv_snd hz hden, hx0, mul_zero]
      refine (hδ0.formInChartB_apply_eq_zero (h.target hT1) (h.target hT2)
        (h.subset ⟨h.symm_mem hT1, h.symm_mem hT2⟩) hne).2 ((h.symm_mem_part hT2 hY).2 hB) _
        fun i => ?_
      have h0 := fderiv_apply_eq_zero_of_eventuallyEq_mul
        (f := fun d => (modelPair (rayConeInv d)).2 0)
        (hnear.mono fun d hd' => modelPair_rayConeInv_snd hd'.1 hd'.2) hg
        (secondFace n).differentiableAt hx0
        (v := v i) (by rw [(secondFace n).fderiv]; exact hv i)
      rwa [show (fun d => (modelPair (rayConeInv d)).2 0) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
          (ContinuousLinearMap.snd ℝ (Coord n) (Coord n)) ∘
          (fun d => modelPair (rayConeInv d)) from rfl,
        fderiv_comp x ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
          (ContinuousLinearMap.snd ℝ (Coord n) (Coord n))).differentiableAt hd,
        ContinuousLinearMap.fderiv] at h0
  -- on the wall, by continuity
  intro x hx hx0 v hv
  obtain ⟨⟨⟨hbU, hbr⟩, ha, hq⟩, hz⟩ := id hx
  rw [range_modelWithCornersEuclideanHalfSpace] at hbr
  have hb0 : 0 ≤ x.1.1 0 := hbr
  set γ : ℝ → ModelPoint n := fun s => x + ((s • normalVector n, 0), 0)
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous γ := by fun_prop
    simpa [γ, Prod.mk_zero_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hγℓ : ∀ s, ℓ (γ s) = 0 := fun s => by
    rcases hℓ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      (simp only [γ, map_add, hx0]; simp [firstFace, secondFace])
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ rayConeOff B ∧ 0 < (γ s).1.1 0 := by
    have hU' : ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s).1.1 ∈ U :=
      ((continuous_fst.fst.tendsto x).comp hγ).eventually (hU.mem_nhds hbU)
    filter_upwards [hU', self_mem_nhdsWithin] with s hs hs0
    have hs0' : (0 : ℝ) < s := hs0
    refine ⟨⟨⟨⟨hs, ?_⟩, by simpa [γ] using ha, by simpa [γ] using hq⟩, by simpa [γ] using hz⟩, ?_⟩
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (x.1.1 + s • normalVector n) 0
      simp
      linarith
    · show 0 < (x.1.1 + s • normalVector n) 0
      simp
      linarith
  have hcont : ContinuousWithinAt (fun d => pullForm rayConeInv G d v) (rayConeOff B) x :=
    (ContinuousAlternatingMap.apply ℝ (ModelPoint n) ℝ v).continuous.continuousAt.comp_continuousWithinAt
      (contDiffWithinAt_pullForm (contDiffAt_rayConeInv hz (size_pos hx).ne')
        (hG _ (rayConeInv_mem_of_one_lt hε hx))
        fun d hd => rayConeInv_mem_of_one_lt hε hd).continuousWithinAt
  exact tendsto_nhds_unique
    (hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hγ, hmem.mono fun s hs => hs.1⟩))
    (tendsto_const_nhds.congr' (hmem.mono fun s hs => (hpos _ hs.1 hs.2 (hγℓ s) v hv).symm))

/-- **The conditions of a model form.** -/
theorem vanishesOnParts_pairFormOfModel (h : IsChartRadius P V x₀ r)
    (hbox : ∀ p ∈ baseRegion P x₀ U ε, p.1 ∈ chartBox P x₀ r ∧ p.2 ∈ chartBox P x₀ r)
    {β : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ}
    (hA : x₀ ∈ P.incl '' P.aPart → ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε,
      firstFace n (rayUnit c) = 0 → ∀ v : Fin q → ModelPoint n,
      (∀ i, firstFace n (fderiv ℝ rayUnit c (v i)) = 0) → β c v = 0)
    (hB : x₀ ∈ P.incl '' P.bPart → ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε,
      secondFace n (rayUnit c) = 0 → ∀ v : Fin q → ModelPoint n,
      (∀ i, secondFace n (fderiv ℝ rayUnit c (v i)) = 0) → β c v = 0) :
    VanishesOnParts P (baseRegion P x₀ U ε) (pairFormOfModel P x₀ β) := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  have key : ∀ p ∈ baseRegion P x₀ U ε, p.1 ≠ p.2 →
      ∀ (ℓ : ModelPoint n →L[ℝ] ℝ) (π : Coord n × Coord n →L[ℝ] ℝ),
      (∀ z : Coord n × Coord n, z.1 ≠ z.2 → 0 < z.1 0 + ‖z.2 - z.1‖ →
        ℓ (rayUnit (pairModel z)) = (z.1 0 + ‖z.2 - z.1‖)⁻¹ * π z) →
      (∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε, ℓ (rayUnit c) = 0 →
        ∀ v : Fin q → ModelPoint n, (∀ i, ℓ (fderiv ℝ rayUnit c (v i)) = 0) → β c v = 0) →
      π (φ p.1, φ p.2) = 0 → ∀ v : Fin q → Coord n × Coord n, (∀ i, π (v i) = 0) →
      Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)
        (pairFormOfModel P x₀ β) (φ p.1, φ p.2) v = 0 := by
    intro p hp hne ℓ π hform hβ hπ0 v hv
    set z : Coord n × Coord n := (φ p.1, φ p.2)
    obtain ⟨hmem, hden, hne'⟩ : pairModel z ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε ∧
        0 < z.1 0 + ‖z.2 - z.1‖ ∧ z.1 ≠ z.2 := pairModel_chart_mem hp hne
    rw [pairFormOfModel, Manifold.LocalCohomology.formInChartB_chartForm _ _ (by
      rw [extChartAt_prod]
      exact ⟨φ.map_source hp.1, φ.map_source hp.2.1⟩)]
    refine hβ _ hmem (by rw [hform z hne' hden, hπ0, mul_zero]) _ fun i => ?_
    have hu : (pairModel z).2 ≠ 0 := hmem.2.2.2.2.1
    have hPd := (contDiffAt_pairModel hne' hden.ne').differentiableAt (n := ∞) (by simp)
    have hRd := (contDiffAt_rayUnit hu).differentiableAt (n := ∞) (by simp)
    have hc0 : Continuous fun w : Coord n × Coord n => w.1 0 + ‖w.2 - w.1‖ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp continuous_fst).add
        (continuous_snd.sub continuous_fst).norm
    have hg : DifferentiableAt ℝ (fun w : Coord n × Coord n => (w.1 0 + ‖w.2 - w.1‖)⁻¹) z :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).differentiableAt.comp z
        differentiableAt_fst).add ((differentiableAt_snd.sub differentiableAt_fst).norm ℝ
          (sub_ne_zero.2 (Ne.symm hne')))).inv hden.ne'
    have h0 := fderiv_apply_eq_zero_of_eventuallyEq_mul
      (f := fun w => ℓ (rayUnit (pairModel w))) (g := fun w => (w.1 0 + ‖w.2 - w.1‖)⁻¹) (m := π)
      (by
        filter_upwards [((isOpen_ne_fun continuous_fst continuous_snd).inter
          (isOpen_lt continuous_const hc0)).mem_nhds ⟨hne', hden⟩] with w hw
        exact hform w hw.1 hw.2) hg π.differentiableAt hπ0 (v := v i)
      (by rw [π.fderiv]; exact hv i)
    rwa [show (fun w => ℓ (rayUnit (pairModel w))) = ⇑ℓ ∘ rayUnit ∘ pairModel from rfl,
      fderiv_comp z ℓ.differentiableAt (hRd.comp z hPd), ℓ.fderiv, fderiv_comp z hRd hPd] at h0
  have hbd : ∀ (x : P.M) (S : Set P.N), x ∈ φ.source → x ∈ P.incl '' S → φ x 0 = 0 := by
    rintro _ S hx ⟨y, -, rfl⟩
    exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hx).1 (isBoundaryPoint_incl P y)
  refine vanishesOnParts_of_formInChartB (x₀ := x₀) baseRegion_subset_source
    (fun p hp hne hpA v hv => ?_) fun p hp hne hpB v hv => ?_
  · exact key p hp hne (firstFace n)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
        (ContinuousLinearMap.fst ℝ (Coord n) (Coord n)))
      (fun z h1 h2 => by rw [firstFace_rayUnit_pairModel h1 h2, div_eq_inv_mul]; rfl)
      (hA (h.mem_aPart _ (hbox p hp).1 hpA)) (hbd _ _ hp.1 hpA) v hv
  · exact key p hp hne (secondFace n)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).comp
        (ContinuousLinearMap.snd ℝ (Coord n) (Coord n)))
      (fun z h1 h2 => by rw [secondFace_rayUnit_pairModel h1 h2, div_eq_inv_mul]; rfl)
      (hB (h.mem_bPart _ (hbox p hp).2 hpB)) (hbd _ _ hp.2.1 hpB) v hv

end FieldTheoryResults.BV
