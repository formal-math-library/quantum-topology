/-
The gauge of a family of tamed complex structures at the ends of the strip.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.TR.GaugeFamily
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Operator.Prod
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits of the gauge

If a tamed family `J(τ, s, t)` and its first derivative converge, as `t` tends to infinity and
`(τ, s)` to `(τ₀, s₀)`, to a family `K` and its derivative at `(τ₀, s₀, 0)`, then the same holds
for their gauges and for the inverse gauges.

## Main results

* `FloerAnalysis.Gauge.endFilter`: `(τ, s) → (τ₀, s₀)` in the square, `t` along a filter.
* `FloerAnalysis.Gauge.tendsto_familyGauge`: the limits.
-/

open Set Filter
open scoped ContDiff Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FloerAnalysis.Gauge

variable {d : ℕ}

/-- The filter of `(τ, s, t)` with `(τ, s)` tending to `(τ₀, s₀)` in the unit square and `t` along
`l`. -/
def endFilter (τ₀ s₀ : ℝ) (l : Filter ℝ) : Filter (ℝ × ℝ × ℝ) :=
  (𝓝[Icc (0 : ℝ) 1] τ₀) ×ˢ ((𝓝[Icc (0 : ℝ) 1] s₀) ×ˢ l)

/-- The filter lives on the domain of a family. -/
theorem eventually_mem_endFilter (τ₀ s₀ : ℝ) (l : Filter ℝ) :
    ∀ᶠ q in endFilter τ₀ s₀ l, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  filter_upwards [(tendsto_fst (g := (𝓝[Icc (0 : ℝ) 1] s₀) ×ˢ l)).eventually
      (eventually_mem_nhdsWithin (a := τ₀) (s := Icc (0 : ℝ) 1)),
    ((tendsto_fst (g := l)).comp (tendsto_snd (f := 𝓝[Icc (0 : ℝ) 1] τ₀))).eventually
      (eventually_mem_nhdsWithin (a := s₀) (s := Icc (0 : ℝ) 1))] with q h1 h2
  exact ⟨h1, h2, trivial⟩

/-- Limits pass through composition of linear maps. -/
theorem tendsto_clm_comp {α E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {F : Filter α} {f : α → E₂ →L[ℝ] E₃} {g : α → E₁ →L[ℝ] E₂} {a : E₂ →L[ℝ] E₃}
    {b : E₁ →L[ℝ] E₂} (hf : Tendsto f F (𝓝 a)) (hg : Tendsto g F (𝓝 b)) :
    Tendsto (fun q => (f q).comp (g q)) F (𝓝 (a.comp b)) :=
  ((isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous.tendsto (a, b)).comp (hf.prodMk_nhds hg)

/-- Limits pass through pairing of linear maps. -/
theorem tendsto_clm_prod {α E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {F : Filter α} {f : α → E₁ →L[ℝ] E₂} {g : α → E₁ →L[ℝ] E₃} {a : E₁ →L[ℝ] E₂}
    {b : E₁ →L[ℝ] E₃} (hf : Tendsto f F (𝓝 a)) (hg : Tendsto g F (𝓝 b)) :
    Tendsto (fun q => (f q).prod (g q)) F (𝓝 (a.prod b)) :=
  ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto (a, b)).comp (hf.prodMk_nhds hg)

/-- The domain of a family has unique derivatives. -/
theorem uniqueDiffOn_domain :
    UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)
    (UniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one) uniqueDiffOn_univ)

/-- The derivative of `edgePoint χ e`, which does not depend on `t`. -/
def edgeDeriv (χ : ℝ → ℝ) (τ s : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (χ s • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) + (τ * deriv χ s) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The map to the points of an edge is differentiable. -/
theorem hasFDerivAt_edgePoint {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (e : ℝ) (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (edgePoint χ e) (edgeDeriv χ q.1 q.2.1) q := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_fst (p := q.2)).comp q (hasFDerivAt_snd (p := q))
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1 * χ x.2.1) _ q :=
    (hasFDerivAt_fst (p := q)).fun_mul ((hχ q.2.1).hasDerivAt.comp_hasFDerivAt q h1)
  refine (h2.prodMk ((hasFDerivAt_const e q).prodMk
    ((hasFDerivAt_snd (p := q.2)).comp q (hasFDerivAt_snd (p := q))))).congr_fderiv ?_
  ext <;> simp [edgeDeriv]

/-- The map to the points of an edge respects the filters at the ends. -/
theorem tendsto_edgePoint {χ : ℝ → ℝ} (hχ : Continuous χ) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hrange : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, τ * χ s ∈ Icc (0 : ℝ) 1) (τ₀ s₀ : ℝ) (l : Filter ℝ) :
    Tendsto (edgePoint χ e) (endFilter τ₀ s₀ l) (endFilter (τ₀ * χ s₀) e l) := by
  have hfst : Tendsto (fun q : ℝ × ℝ × ℝ => q.1) (endFilter τ₀ s₀ l) (𝓝 τ₀) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hsnd : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) (endFilter τ₀ s₀ l) (𝓝 s₀) :=
    (tendsto_fst.comp tendsto_snd).mono_right nhdsWithin_le_nhds
  refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨hfst.mul ((hχ.tendsto s₀).comp hsnd), ?_⟩)
    (Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ =>
        he⟩)
      (tendsto_snd.comp tendsto_snd))
  filter_upwards [eventually_mem_endFilter τ₀ s₀ l] with q hq using hrange _ hq.1 _

/-- The derivative of a family along the points of an edge. -/
theorem hasFDerivWithinAt_comp_edgePoint {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : DifferentiableOn ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hrange : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, τ * χ s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    HasFDerivWithinAt (fun x => J (edgePoint χ e x))
      ((fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (edgePoint χ e q)).comp
        (edgeDeriv χ q.1 q.2.1)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q :=
  (hJ (edgePoint χ e q) ⟨hrange _ hq.1 _, he, trivial⟩).hasFDerivWithinAt.comp q
    (hasFDerivAt_edgePoint hχ e q).hasFDerivWithinAt fun _ hx => ⟨hrange _ hx.1 _, he, trivial⟩

/-- The derivative of `triple J`. -/
def tripleDeriv (J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ →L[ℝ] ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q).prod
    (((fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (edgePoint cutoff₀ 0 q)).comp
      (edgeDeriv cutoff₀ q.1 q.2.1)).prod
    ((fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (edgePoint cutoff₁ 1 q)).comp
      (edgeDeriv cutoff₁ q.1 q.2.1)))

variable {J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The derivative of the gauge. -/
theorem fderivWithin_familyGauge (h : IsTamedFamily J)
    (hJ : ContDiffOn ℝ 1 J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    fderivWithin ℝ (familyGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q =
      (fderiv ℝ tripleMap (triple J q)).comp (tripleDeriv J q) := by
  have hd := hJ.differentiableOn one_ne_zero
  have h2 : HasFDerivWithinAt (triple J) (tripleDeriv J q)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q :=
    (hd q hq).hasFDerivWithinAt.prodMk
      ((hasFDerivWithinAt_comp_edgePoint hd
          ((contDiff_cutoff₀ (n := 1)).differentiable one_ne_zero) (left_mem_Icc.2 zero_le_one)
          (fun τ hτ s => (mul_cutoff_mem hτ s).1) hq).prodMk
        (hasFDerivWithinAt_comp_edgePoint hd
          ((contDiff_cutoff₁ (n := 1)).differentiable one_ne_zero) (right_mem_Icc.2 zero_le_one)
          (fun τ hτ s => (mul_cutoff_mem hτ s).2) hq))
  have u1 : IsUnit (interiorMap (triple J q).2.1) :=
    h.isUnit_interior (mul_cutoff_mem hq.1 q.2.1).1 (left_mem_Icc.2 zero_le_one) q.2.2
  have u2 : IsUnit (interiorMap (triple J q).2.2) :=
    h.isUnit_interior (mul_cutoff_mem hq.1 q.2.1).2 (right_mem_Icc.2 zero_le_one) q.2.2
  have h1 : DifferentiableAt ℝ (tripleMap (d := d)) (triple J q) :=
    (contDiffAt_tripleMap (n := 1) u1 u2).differentiableAt one_ne_zero
  have key := HasFDerivAt.comp_hasFDerivWithinAt q h1.hasFDerivAt h2
  rw [show familyGauge J = tripleMap ∘ triple J from rfl]
  exact key.fderivWithin (uniqueDiffOn_domain q hq)

/-- **The gauge at an end.** If a tamed family and its derivative converge at the end `l` to the
family `K` and its derivative, so do the gauge, the inverse gauge and their derivatives. -/
theorem tendsto_familyGauge (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ 1 J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : IsTamedFamily K)
    (hKs : ContDiffOn ℝ 1 K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) {l : Filter ℝ}
    (hlim : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∀ s₀ ∈ Icc (0 : ℝ) 1,
      Tendsto J (endFilter τ₀ s₀ l) (𝓝 (K (τ₀, s₀, 0))) ∧
      Tendsto (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) (endFilter τ₀ s₀ l)
        (𝓝 (fderivWithin ℝ K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ₀, s₀, 0))))
    {τ₀ s₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    (Tendsto (familyGauge J) (endFilter τ₀ s₀ l) (𝓝 (familyGauge K (τ₀, s₀, 0))) ∧
      Tendsto (fderivWithin ℝ (familyGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
        (endFilter τ₀ s₀ l)
        (𝓝 (fderivWithin ℝ (familyGauge K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ₀, s₀, 0)))) ∧
    (Tendsto (fun q => Ring.inverse (familyGauge J q)) (endFilter τ₀ s₀ l)
        (𝓝 (Ring.inverse (familyGauge K (τ₀, s₀, 0)))) ∧
      Tendsto (fderivWithin ℝ (fun q => Ring.inverse (familyGauge J q))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) (endFilter τ₀ s₀ l)
        (𝓝 (fderivWithin ℝ (fun q => Ring.inverse (familyGauge K q))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ₀, s₀, 0)))) := by
  set S : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hq₀ : ((τ₀, s₀, 0) : ℝ × ℝ × ℝ) ∈ S := ⟨hτ₀, hs₀, trivial⟩
  have hm0 := fun (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) => (mul_cutoff_mem hτ s).1
  have hm1 := fun (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) => (mul_cutoff_mem hτ s).2
  have he0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have he1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hc0 : ContDiff ℝ 1 cutoff₀ := contDiff_cutoff₀ (n := 1)
  have hc1 : ContDiff ℝ 1 cutoff₁ := contDiff_cutoff₁ (n := 1)
  obtain ⟨hA, hA'⟩ := hlim τ₀ hτ₀ s₀ hs₀
  obtain ⟨hB, hB'⟩ := hlim _ (hm0 τ₀ hτ₀ s₀) 0 he0
  obtain ⟨hC, hC'⟩ := hlim _ (hm1 τ₀ hτ₀ s₀) 1 he1
  have hp0 := tendsto_edgePoint hc0.continuous he0 hm0 τ₀ s₀ l
  have hp1 := tendsto_edgePoint hc1.continuous he1 hm1 τ₀ s₀ l
  have htr : Tendsto (triple J) (endFilter τ₀ s₀ l) (𝓝 (triple K (τ₀, s₀, 0))) :=
    hA.prodMk_nhds ((hB.comp hp0).prodMk_nhds (hC.comp hp1))
  have hedge : ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ → Tendsto (fun q : ℝ × ℝ × ℝ =>
      edgeDeriv χ q.1 q.2.1) (endFilter τ₀ s₀ l) (𝓝 (edgeDeriv χ τ₀ s₀)) := fun χ hχ => by
    have hc : Continuous fun r : ℝ × ℝ => edgeDeriv χ r.1 r.2 := by
      have h1 := hχ.continuous
      have h2 := hχ.continuous_deriv le_rfl
      exact ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (Continuous.prodMk (by fun_prop)
        continuous_const))
    have hfst : Tendsto (fun q : ℝ × ℝ × ℝ => q.1) (endFilter τ₀ s₀ l) (𝓝 τ₀) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hsnd : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) (endFilter τ₀ s₀ l) (𝓝 s₀) :=
      (tendsto_fst.comp tendsto_snd).mono_right nhdsWithin_le_nhds
    exact Tendsto.comp (g := fun r : ℝ × ℝ => edgeDeriv χ r.1 r.2)
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (hc.tendsto (τ₀, s₀)) (hfst.prodMk_nhds hsnd)
  have hB'' : Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ J S (edgePoint cutoff₀ 0 q))
      (endFilter τ₀ s₀ l) (𝓝 (fderivWithin ℝ K S (edgePoint cutoff₀ 0 (τ₀, s₀, 0)))) :=
    hB'.comp hp0
  have hC'' : Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ J S (edgePoint cutoff₁ 1 q))
      (endFilter τ₀ s₀ l) (𝓝 (fderivWithin ℝ K S (edgePoint cutoff₁ 1 (τ₀, s₀, 0)))) :=
    hC'.comp hp1
  have hB3 := tendsto_clm_comp hB'' (hedge cutoff₀ hc0)
  have hC3 := tendsto_clm_comp hC'' (hedge cutoff₁ hc1)
  have htd : Tendsto (tripleDeriv J) (endFilter τ₀ s₀ l) (𝓝 (tripleDeriv K (τ₀, s₀, 0))) :=
    tendsto_clm_prod hA' (tendsto_clm_prod hB3 hC3)
  have hT : ContDiffAt ℝ 1 tripleMap (triple K (τ₀, s₀, 0)) :=
    contDiffAt_tripleMap (n := 1) (hK.isUnit_interior (hm0 τ₀ hτ₀ s₀) he0 0)
      (hK.isUnit_interior (hm1 τ₀ hτ₀ s₀) he1 0)
  have hG : Tendsto (familyGauge J) (endFilter τ₀ s₀ l) (𝓝 (familyGauge K (τ₀, s₀, 0))) :=
    hT.continuousAt.tendsto.comp htr
  have hdG : Tendsto (fderivWithin ℝ (familyGauge J) S) (endFilter τ₀ s₀ l)
      (𝓝 (fderivWithin ℝ (familyGauge K) S (τ₀, s₀, 0))) := by
    rw [fderivWithin_familyGauge hK hKs hq₀]
    refine Tendsto.congr' ?_ (tendsto_clm_comp ((hT.continuousAt_fderiv one_ne_zero).tendsto.comp
        htr) htd)
    filter_upwards [eventually_mem_endFilter τ₀ s₀ l] with q hq
    exact (fderivWithin_familyGauge hJ hJs hq).symm
  refine ⟨⟨hG, hdG⟩, ?_⟩
  obtain ⟨u, hu⟩ := hK.isUnit_familyGauge hτ₀ hs₀ 0
  have hI : ContDiffAt ℝ 1 (Ring.inverse (M₀ := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))
      (familyGauge K (τ₀, s₀, 0)) := hu ▸ u.contDiffAt_ringInverse (n := 1)
  have hform : ∀ {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsTamedFamily F →
      ContDiffOn ℝ 1 F S → ∀ q ∈ S, fderivWithin ℝ (fun q => Ring.inverse (familyGauge F q)) S q =
        (fderiv ℝ Ring.inverse (familyGauge F q)).comp (fderivWithin ℝ (familyGauge F) S q) := by
    intro F hF hFs q hq
    obtain ⟨v, hv⟩ := hF.isUnit_familyGauge hq.1 hq.2.1 q.2.2
    have hd : DifferentiableAt ℝ Ring.inverse (familyGauge F q) :=
      hv ▸ (v.contDiffAt_ringInverse (n := 1)).differentiableAt one_ne_zero
    exact (hd.hasFDerivAt.comp_hasFDerivWithinAt q
      ((contDiffOn_familyGauge (n := 1) hF hFs).differentiableOn one_ne_zero q hq
        ).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_domain q hq)
  refine ⟨hI.continuousAt.tendsto.comp hG, ?_⟩
  rw [hform hK hKs _ hq₀]
  refine Tendsto.congr' ?_ (tendsto_clm_comp ((hI.continuousAt_fderiv one_ne_zero).tendsto.comp hG)
      hdG)
  filter_upwards [eventually_mem_endFilter τ₀ s₀ l] with q hq
  exact (hform hJ hJs q hq).symm

end FloerAnalysis.Gauge
