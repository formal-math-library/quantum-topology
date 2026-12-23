/-
Solutions of linearised Cauchy-Riemann equations near zero.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Solutions
import Canon.Lemmas.BareCurves.CurveFamily.Variation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The linearised equation at solutions near zero

If the linearised equation at zero is onto, then at each solution near zero the solutions of the
linearised equation are determined by as many coordinates as at zero.  So they are the derivatives
of the smooth family of solutions.

## Main result

* `BareCurves.exists_forall_eq_zero`: a solution with the coordinates zero is zero.
-/

open Filter MeasureTheory Metric Set SkeinCount
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace BareCurves

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

section Kernel

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {ρ : ℝ}
  {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)}

/-- Solutions of the linearised equation are in the kernel of the derivative in each half disc. -/
theorem fderiv_discMap_eq_zero (h : IsCurveFamily ρ j J b) (x : Centre S) {q η : Q}
    {z ζ : realFunctions S n} (hz : (q, ofMap S n z) ∈ smallPairs S n Q ρ)
    (hv : HasVariation j J b q z.1 η ζ.1 fun _ _ => 0) :
    fderiv ℝ (discMap x j J b) (q, ofMap S n z) (η, ofMap S n ζ) = 0 := by
  let T (s : ℝ) : S → EuclideanSpace ℝ (Fin 2) → (Fin n → ℂ) :=
    familyTerm (j (q + s • η)) (J (q + s • η)) (b (q + s • η)) (z.1 + s • ζ.1)
  let γ (s : ℝ) : Q × MapSpace S n := (q, ofMap S n z) + s • (η, ofMap S n ζ)
  let G (s : ℝ) : ℂ → Fin n → ℂ := (discPiece x.1).indicator fun t =>
    bump x.1 (patch x.1 t) • (1 / 2 : ℝ) • (T s (patch x.1 t) (patchVector x.1 t 1) +
      Complex.I • T s (patch x.1 t) (turn (patchVector x.1 t 1)))
  have hγ : HasDerivAt γ (η, ofMap S n ζ) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (η, ofMap S n ζ)).const_add (q, ofMap S n z)
  have h0 : γ 0 = (q, ofMap S n z) := by simp [γ]
  have h1 : HasDerivAt (fun s => discMap x j J b (γ s))
      (fderiv ℝ (discMap x j J b) (q, ofMap S n z) (η, ofMap S n ζ)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((contDiffAt_discMap h x hz.1 hz.2).differentiableAt (by simp)).hasFDerivAt hγ h0.symm
  have h2 (s : ℝ) (hs : γ s ∈ smallPairs S n Q ρ) : discMap x j J b (γ s) =ᵐ[volume] G s := by
    have h3 : γ s = (q + s • η, ofMap S n (z + s • ζ)) := by simp [γ]
    rw [h3] at hs ⊢
    have h4 (p : S) : ‖(z + s • ζ).1 p‖ < ρ :=
      ((inclusion S n (ofMap S n (z + s • ζ))).norm_coe_le_norm p).trans_lt hs.2
    obtain ⟨f, hf, hfF⟩ := exists_familyForm h (mem_ball_zero_iff.2 hs.1) (z + s • ζ).2.1
      fun p => mem_ball_zero_iff.2 (h4 p)
    rw [discMap_ofMap h x hs.1 h4 (f := ⟨f, hf⟩) hfF]
    refine (coeFn_discForm x ⟨f, hf⟩).trans (.of_forall fun t => ?_)
    simp only [hfF]
    rfl
  have hG (t : ℂ) : HasDerivAt (fun s => G s t) 0 0 := by
    by_cases ht : t ∈ discPiece x.1
    · simp only [G, indicator_of_mem ht]
      exact ((((hv (patch x.1 t) (patchVector x.1 t 1)).add
        ((hv (patch x.1 t) (turn (patchVector x.1 t 1))).const_smul Complex.I)).const_smul
          (1 / 2 : ℝ)).const_smul (bump x.1 (patch x.1 t))).congr_deriv (by simp)
    · simp only [G, indicator_of_notMem ht]
      exact hasDerivAt_const _ _
  obtain ⟨s, hs, h3⟩ := (tendstoInMeasure_of_tendsto_Lp h1.tendsto_slope).exists_seq_tendsto_ae'
  have h4 : ∀ᶠ k in atTop, γ (s k) ∈ smallPairs S n Q ρ :=
    (hs.mono_right nhdsWithin_le_nhds).eventually (hγ.continuousAt.eventually
      (isOpen_smallPairs.mem_nhds (h0 ▸ hz)))
  have h5 (k : ℕ) (hk : γ (s k) ∈ smallPairs S n Q ρ) : slope (fun s => discMap x j J b (γ s)) 0
      (s k) =ᵐ[volume] fun t => slope (fun s => G s t) 0 (s k) := by
    filter_upwards [Lp.coeFn_smul (s k - 0)⁻¹ (discMap x j J b (γ (s k)) - discMap x j J b (γ 0)),
      Lp.coeFn_sub (discMap x j J b (γ (s k))) (discMap x j J b (γ 0)), h2 _ hk, h2 0 (h0 ▸ hz)]
      with t h5 h6 h7 h8
    rw [slope_def_module, h5, Pi.smul_apply, h6, Pi.sub_apply, h7, h8, slope_def_module]
  refine Lp.ext ?_
  filter_upwards [h3, ae_all_iff.2 fun k => eventually_imp_distrib_left.2 (h5 k),
    Lp.coeFn_zero (Fin n → ℂ) 4 (volume : Measure ℂ)] with t h6 h7 h8
  rw [h8]
  refine tendsto_nhds_unique h6 (((hG t).tendsto_slope.comp hs).congr' ?_)
  filter_upwards [h4] with k hk using (h7 k hk).symm

end Kernel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m d : ℕ} {ρ : ℝ}
  {j : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : P × (Fin m → ℝ) → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : P × (Fin m → ℝ) → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)}

/-- At all solutions near zero, a solution of the linearised equation is zero if its coordinates `κ`
are zero. -/
theorem exists_forall_eq_zero (h : IsCurveFamily ρ j J b)
    (hs : ∀ f ∈ antilinearForms S n, ∃ (y : Fin m → ℝ), ∃ z ∈ realFunctions S n, ∀ p v,
      linearTerm b (0, y) z p v = f p v)
    (y₀ : Fin d → Fin m → ℝ) (z₀ : Fin d → realFunctions S n)
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃ c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1)
    (κ : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin d → ℝ))
    (hκ : ∀ i, κ (y₀ i, toMap (z₀ i)) = Pi.single i 1) :
    ∃ ε > 0, ∀ e y, ∀ z ∈ realFunctions S n, ‖e‖ < ε → ‖y‖ < ε → (∀ p, ‖z p‖ < ε) →
      (∀ p v, familyTerm (j (e, y)) (J (e, y)) (b (e, y)) z p v = 0) →
        ∀ (η : Fin m → ℝ) (ζ : realFunctions S n),
          HasVariation j J b (e, y) z (0, η) ζ.1 (fun _ _ => 0) → κ (η, toMap ζ) = 0 →
            η = 0 ∧ ζ = 0 := by
  obtain ⟨A, g, hAg, hs', hk⟩ := exists_linearised h hs y₀ z₀ hker κ hκ
  obtain ⟨Φ, hΦ, hΦN⟩ := exists_familyMap h
  let L : (Fin m → ℝ) × MapSpace S n →L[ℝ] (P × (Fin m → ℝ)) × MapSpace S n :=
    (ContinuousLinearMap.inr ℝ P (Fin m → ℝ)).prodMap (.id ℝ (MapSpace S n))
  let N : (Fin m → ℝ) × MapSpace S n →L[ℝ] (Fin d → ℝ) :=
    κ ∘L (ContinuousLinearMap.id ℝ _).prodMap (inclusion S n)
  let D (w : (P × (Fin m → ℝ)) × MapSpace S n) :
      (Fin m → ℝ) × MapSpace S n →L[ℝ] FormSpace S n × (Fin d → ℝ) :=
    (fderiv ℝ Φ w ∘L L).prod N
  have hD (v : (Fin m → ℝ) × MapSpace S n) :
      D 0 v = (operator A v.2 + ofForm S n (g (0, v.1)), N v) :=
    Prod.ext (fderiv_familyMap h hΦ hΦN hAg (0, v.1) v.2) rfl
  have hinj : (D 0).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    have h1 := (hD v).symm.trans hv
    obtain ⟨h2, h3⟩ := hk v.1 v.2 (congrArg Prod.fst h1)
    have h4 : κ (v.1, inclusion S n v.2) = 0 := congrArg Prod.snd h1
    rw [h4] at h2 h3
    exact Prod.ext (h2.trans (by simp)) (h3.trans (by simp))
  have hsur : (D 0).range = ⊤ := LinearMap.range_eq_top.2 fun e => by
    obtain ⟨y, u, h1, h2⟩ := hs' e.1 e.2
    exact ⟨(y, u), (hD (y, u)).trans (Prod.ext h1 h2)⟩
  have hopen : ∀ᶠ w in 𝓝 0, Function.Injective (D w) := by
    have h1 := (hΦ.continuousOn_fderiv_of_isOpen isOpen_smallPairs (by simp)).continuousAt
      (isOpen_smallPairs.mem_nhds (show 0 ∈ smallPairs S n (P × (Fin m → ℝ)) ρ by
        simp [smallPairs, h.pos]))
    have h2 : ContinuousAt D 0 := (ContinuousLinearMap.prodL ℝ).continuous.continuousAt.comp
      ((h1.clm_comp continuousAt_const).prodMk continuousAt_const)
    filter_upwards [h2.eventually (ContinuousLinearEquiv.ofBijective (D 0) hinj hsur).nhds]
      with w ⟨T, hT⟩
    exact hT ▸ T.injective
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 hopen
  obtain ⟨ε, hε, h2⟩ := exists_norm_ofMap_lt h hδ
  refine ⟨min (min ε δ) ρ, lt_min (lt_min hε hδ) h.pos,
    fun e y z hz he hy hzε hsol η ζ hv hκζ => ?_⟩
  obtain ⟨he1, he2⟩ := lt_min_iff.1 (max_lt he hy : ‖(e, y)‖ < _)
  have hz1 (p : S) := lt_min_iff.1 (hzε p)
  let w : (P × (Fin m → ℝ)) × MapSpace S n := ((e, y), ofMap S n ⟨z, hz⟩)
  have h3 : w ∈ ball 0 δ := mem_ball_zero_iff.2 <| max_lt (he1.trans_le (min_le_right _ _))
    (h2 (e, y) ⟨z, hz⟩ (he1.trans_le (min_le_left _ _))
      (fun p => (hz1 p).1.trans_le (min_le_left _ _))
        (discMap_eq_zero h he2 (fun p => (hz1 p).2) hsol))
  have h4 : w ∈ smallPairs S n (P × (Fin m → ℝ)) ρ :=
    ⟨he2, norm_inclusion_ofMap_lt h.pos fun p => (hz1 p).2⟩
  have h5 : fderiv ℝ Φ w ((0, η), ofMap S n ζ) = 0 := eq_zero_of_discForm fun x => by
    have h6 : HasFDerivAt (discMap x j J b) (discForm x ∘L fderiv ℝ Φ w) w :=
      ((discForm x).hasFDerivAt.comp w ((hΦ.contDiffAt (isOpen_smallPairs.mem_nhds
        h4)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq (by
          filter_upwards [isOpen_smallPairs.mem_nhds h4] with p hp using (hΦN p hp x).symm)
    exact (DFunLike.congr_fun h6.fderiv ((0, η), ofMap S n ζ)).symm.trans
      (fderiv_discMap_eq_zero h x h4 hv)
  have h6 : (η, ofMap S n ζ) = 0 :=
    h1 w h3 ((Prod.ext h5 hκζ : D w (η, ofMap S n ζ) = 0).trans (map_zero _).symm)
  exact ⟨congrArg Prod.fst h6, Subtype.ext (funext fun p =>
    congrArg (fun u : (Fin m → ℝ) × MapSpace S n => inclusion S n u.2 p) h6)⟩

end BareCurves
