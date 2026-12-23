/-
Lemmas only: coordinates of the necks at a node.
-/
import Canon.Lemmas.BareCurves.Node.LaurentSeries
import Canon.Lemmas.BareCurves.Node.Sheets

/-!
# The coordinates of a neck

In a flat chart the sheets of a smoothed node are graphs over a ring, and the square of their
difference is the product of a square and of a quadratic polynomial.  The change of coordinates
`neckChart`, which makes them a conic, is holomorphic, and real on the threefold.

## Main result

* `BareCurves.IsFlatChart.neckChart`: the new coordinates are flat.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

namespace Series

theorem im_inner (a : Series) {s : ℂ} (hs : s.im = 0) : (a.inner s).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← inner_conj, Complex.conj_eq_iff_im.2 hs]

theorem norm_inner_le {s : ℂ} (hs : ‖s‖ ≤ 1) (a : Series) : ‖a.inner s‖ ≤ ‖a‖ := by
  rw [inner_eq_sum hs]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le zero_le_one _) a).trans_eq (one_mul _)

theorem inner_ne_zero {a : Series} (ha : ‖a - monomial 0‖ ≤ 1 / 2) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    a.inner s ≠ 0 := fun h => by
  have h1 := (norm_inner_le hs (a - monomial 0)).trans ha
  rw [inner_eq_sum hs, map_sub, ← inner_eq_sum hs, h, sum_monomial, pow_zero, zero_sub, norm_neg,
    norm_one] at h1
  norm_num at h1

end Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)}

/-- The inverse of the change of coordinates at a neck. -/
private def neckInverse (m : ℝ) (A C V B : Series) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![z 0 + m, A.inner (z 0 + m) + V.inner (z 0 + m) * z 1,
    z 2 + C.inner (z 0 + m) + B.inner (z 0 + m) * (V.inner (z 0 + m) * z 1)]

private theorem neckInverse_neckChart {m : ℝ} {A C V B : Series} {z : Fin 3 → ℂ}
    (h : V.inner (z 0) ≠ 0) : neckInverse m A C V B (neckChart m A C V B z) = z := by
  ext j
  fin_cases j <;> simp [neckInverse, neckChart, mul_div_cancel₀ _ h]
  ring

/-- The change of coordinates is injective. -/
theorem eq_of_neckChart_eq {m : ℝ} {A C V B : Series} {z z' : Fin 3 → ℂ} (h : V.inner (z 0) ≠ 0)
    (h' : V.inner (z' 0) ≠ 0) (he : neckChart m A C V B z = neckChart m A C V B z') : z = z' := by
  rw [← neckInverse_neckChart h, he, neckInverse_neckChart h']

/-- The change of coordinates is smooth, also in the series. -/
private theorem contDiffOn_neckChart {m : ℝ → ℝ} {A C V B : ℝ → Series} {O : Set ℝ}
    (hm : ContDiffOn ℝ ∞ (fun r => (m r, A r, C r, V r, B r)) O)
    (hV : ∀ r ∈ O, ‖V r - Series.monomial 0‖ ≤ 1 / 2) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (Fin 3 → ℂ) => neckChart (m q.1) (A q.1) (C q.1) (V q.1) (B q.1) q.2)
      (O ×ˢ {z | ‖z 0‖ < 1}) := by
  have h0 (j : Fin 3) : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => q.2 j) (O ×ˢ {z | ‖z 0‖ < 1}) :=
    by fun_prop
  have h1 {F : ℝ → Series} (hF : ContDiffOn ℝ ∞ F O) :
      ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => (F q.1).inner (q.2 0)) (O ×ˢ {z | ‖z 0‖ < 1}) :=
    Series.contDiffOn_inner.comp ((hF.comp contDiffOn_fst fun q hq => hq.1).prodMk (h0 0))
      fun q hq => ⟨mem_univ _, mem_ball_zero_iff.2 hq.2⟩
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => (m q.1 : ℂ)) (O ×ˢ {z | ‖z 0‖ < 1}) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hm.fst.comp contDiffOn_fst fun q hq => hq.1)
  have h3 := h1 hm.snd.fst
  have h4 := h1 hm.snd.snd.fst
  have h5 := h1 hm.snd.snd.snd.fst
  have h6 := h1 hm.snd.snd.snd.snd
  refine contDiffOn_pi.2 fun j => ?_
  fin_cases j
  · exact (h0 0).sub h2
  · exact (((h0 1).sub h3).mul (h5.inv fun q hq =>
      Series.inner_ne_zero (hV q.1 hq.1) (le_of_lt hq.2))).congr fun q _ => div_eq_mul_inv _ _
  · exact ((h0 2).sub h4).sub (h6.mul ((h0 1).sub h3))

/-- For fixed series the change of coordinates is holomorphic, with an injective derivative. -/
private theorem exists_hasFDerivAt_neckChart (m : ℝ) (A C : Series) {V : Series} (B : Series)
    {z : Fin 3 → ℂ} (hz : ‖z 0‖ < 1) (hV : ‖V - Series.monomial 0‖ ≤ 1 / 2) :
    ∃ D : (Fin 3 → ℂ) →L[ℂ] Fin 3 → ℂ, Function.Injective D ∧
      HasFDerivAt (neckChart m A C V B) D z := by
  have h0 (j : Fin 3) : DifferentiableAt ℂ (fun z : Fin 3 → ℂ => z j) z := by fun_prop
  have h1 (a : Series) : DifferentiableAt ℂ (fun z : Fin 3 → ℂ => a.inner (z 0)) z :=
    DifferentiableAt.comp (g := a.inner) z (a.differentiableOn_inner.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))) (h0 0)
  have h2 : DifferentiableAt ℂ (neckChart m A C V B) z := by
    refine differentiableAt_pi.2 fun j => ?_
    fin_cases j
    · exact (h0 0).sub_const _
    · exact (((h0 1).sub (h1 A)).mul
        ((h1 V).inv (Series.inner_ne_zero hV hz.le))).congr_of_eventuallyEq
          (.of_forall fun z => div_eq_mul_inv _ _)
    · exact ((h0 2).sub (h1 C)).sub ((h1 B).mul ((h0 1).sub (h1 A)))
  have h3 : DifferentiableAt ℂ (neckInverse m A C V B) (neckChart m A C V B z) := by
    have h4 : neckChart m A C V B z 0 + m = z 0 := by simp [neckChart]
    have h5 (a : Series) : DifferentiableAt ℂ (fun z : Fin 3 → ℂ => a.inner (z 0 + m))
        (neckChart m A C V B z) := by
      refine DifferentiableAt.comp (g := a.inner) (neckChart m A C V B z)
        (a.differentiableOn_inner.differentiableAt ?_) (by fun_prop)
      rw [h4]
      exact isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)
    refine differentiableAt_pi.2 fun j => ?_
    fin_cases j
    · exact (differentiableAt_apply 0 _).add_const _
    · exact (h5 A).add ((h5 V).mul (by fun_prop))
    · exact (DifferentiableAt.add (by fun_prop) (h5 C)).add ((h5 B).mul ((h5 V).mul (by fun_prop)))
  refine ⟨_, ?_, h2.hasFDerivAt⟩
  have h4 : neckInverse m A C V B ∘ neckChart m A C V B =ᶠ[𝓝 z] id := by
    filter_upwards [(h0 0).continuousAt.norm.eventually_lt_const hz] with w hw
    exact neckInverse_neckChart (Series.inner_ne_zero hV hw.le)
  have h5 := ((h3.hasFDerivAt.comp z h2.hasFDerivAt).congr_of_eventuallyEq h4.symm).unique
    (hasFDerivAt_id z)
  exact Function.LeftInverse.injective fun v => DFunLike.congr_fun h5 v

/-- The change of coordinates is real at the same points. -/
private theorem im_neckChart_eq_zero_iff {m : ℝ} {A C V B : Series} {z : Fin 3 → ℂ}
    (hV : V.inner (z 0) ≠ 0) :
    (∀ j, (neckChart m A C V B z j).im = 0) ↔ ∀ j, (z j).im = 0 := by
  have h0 {s : ℂ} : s.im = 0 ↔ ∃ r : ℝ, s = r :=
    ⟨fun h => ⟨s.re, Complex.ext rfl h⟩, fun ⟨r, h⟩ => h ▸ Complex.ofReal_im r⟩
  have h1 : (neckChart m A C V B z 0).im = (z 0).im := by simp [neckChart]
  by_cases h2 : (z 0).im = 0
  · obtain ⟨a, ha⟩ := h0.1 (A.im_inner h2)
    obtain ⟨c, hc⟩ := h0.1 (C.im_inner h2)
    obtain ⟨v, hv⟩ := h0.1 (V.im_inner h2)
    obtain ⟨b, hb⟩ := h0.1 (B.im_inner h2)
    have hv0 : v ≠ 0 := fun h => hV (by rw [hv, h, Complex.ofReal_zero])
    simp +contextual [Fin.forall_fin_succ, neckChart, ha, hc, hv, hb, h2, hv0]
  · exact iff_of_false (fun h => h2 (h1.symm.trans (h 0))) fun h => h2 (h 0)

/-- **The coordinates of a neck are flat.** -/
theorem IsFlatChart.neckChart (h : IsFlatChart J' i φ U) {time : ℝ → ℝ} {δ : ℝ}
    (ht : ContDiffOn ℝ ∞ time (ball 0 δ)) {m : ℝ → ℝ} {A C V B : ℝ → Series}
    (hm : ContDiffOn ℝ ∞ (fun r => (m r, A r, C r, V r, B r)) (ball 0 δ))
    (hV : ∀ r ∈ ball 0 δ, ‖V r - Series.monomial 0‖ ≤ 1 / 2)
    {L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ)} (hL : ∀ z, (∀ j, (L z j).im = 0) ↔ ∀ j, (z j).im = 0) :
    IsFlatChart (fun r => J' (time r)) i
      (fun r x => L (BareCurves.neckChart (m r) (A r) (C r) (V r) (B r) (φ (time r) x)))
      {q | q.1 ∈ ball 0 δ ∧ (time q.1, q.2) ∈ U ∧ ‖φ (time q.1) q.2 0‖ < 1} := by
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × X => (time q.1, q.2)) (ball 0 δ ×ˢ univ) :=
    (ht.contMDiffOn.comp contMDiffOn_fst fun q hq => hq.1).prodMk contMDiffOn_snd
  have h2 : IsOpen {q : ℝ × X | q.1 ∈ ball 0 δ ∧ (time q.1, q.2) ∈ U} := by
    have h := h1.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) h.isOpen
    convert h using 1
    ext q
    simp
  have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun q : ℝ × X => φ (time q.1) q.2) {q | q.1 ∈ ball 0 δ ∧ (time q.1, q.2) ∈ U} :=
    h.contMDiffOn.comp (h1.mono fun q hq => ⟨hq.1, mem_univ _⟩) fun q hq => hq.2
  have h4 :
      IsOpen {q : ℝ × X | q.1 ∈ ball 0 δ ∧ (time q.1, q.2) ∈ U ∧ ‖φ (time q.1) q.2 0‖ < 1} := by
    have h := ((continuous_apply 0).norm.comp_continuousOn h3.continuousOn).isOpen_inter_preimage h2
      (isOpen_Iio (a := (1 : ℝ)))
    convert h using 1
    ext q
    simp [and_assoc]
  have h5 (q : ℝ × X) (hq : q.1 ∈ ball 0 δ ∧ (time q.1, q.2) ∈ U ∧ ‖φ (time q.1) q.2 0‖ < 1) :
      ∃ D : (Fin 3 → ℂ) →L[ℂ] Fin 3 → ℂ, Function.Injective D ∧ ∀ v,
        (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (fun x => L (BareCurves.neckChart
          (m q.1) (A q.1) (C q.1) (V q.1) (B q.1) (φ (time q.1) x))) q.2 v) =
        D (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (time q.1)) q.2 v) := by
    obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt_neckChart (m q.1) (A q.1) (C q.1) (B q.1) hq.2.2
      (hV q.1 hq.1)
    have h6 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ (time q.1)) q.2 :=
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hq.2.1)).comp q.2
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have h7 := ((L.hasFDerivAt.comp _ hD').restrictScalars ℝ).hasMFDerivAt.comp q.2 h6.hasMFDerivAt
    refine ⟨(L : (Fin 3 → ℂ) →L[ℂ] Fin 3 → ℂ).comp D, L.injective.comp hD, fun v => ?_⟩
    exact DFunLike.congr_fun h7.mfderiv v
  refine ⟨h4, ?_, fun r x hx y hy hxy => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq v => ?_⟩
  · exact (L.restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
      ((contDiffOn_neckChart hm hV).contMDiffOn.comp (contMDiffOn_fst.prodMk_space
        (h3.mono fun q hq => ⟨hq.1, hq.2.1⟩)) fun q hq => ⟨hq.1, hq.2.2⟩)
  · exact h.injOn _ hx.2.1 hy.2.1 (eq_of_neckChart_eq (Series.inner_ne_zero (hV r hx.1) hx.2.2.le)
      (Series.inner_ne_zero (hV r hy.1) hy.2.2.le) (L.injective hxy))
  · rw [h.mem_range_iff (time q.1, q.2) hq.2.1, hL,
      im_neckChart_eq_zero_iff (Series.inner_ne_zero (hV q.1 hq.1) hq.2.2.le)]
  · obtain ⟨D, hD, hD'⟩ := h5 q hq
    exact fun v w hvw => h.injective_mfderiv (time q.1, q.2) hq.2.1
      (hD ((hD' v).symm.trans (hvw.trans (hD' w))))
  · obtain ⟨D, hD, hD'⟩ := h5 q hq
    rw [hD', hD', ← map_smul]
    exact congrArg D (h.mfderiv_structure (time q.1, q.2) hq.2.1 v)

end BareCurves
