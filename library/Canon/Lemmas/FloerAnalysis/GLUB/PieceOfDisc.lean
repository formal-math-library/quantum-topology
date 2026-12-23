import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace
import Canon.Lemmas.FloerAnalysis.GLUB.ChartTranslation
import Canon.Lemmas.FloerAnalysis.LP.StripComplete

/-!
# The piece of a regular disc of index one

A holomorphic disc with exponential ends inside a chart family is a zero of the equation in the
space of sections, and the velocity of its translates lies in the kernel of the linearisation
there.  When the linearisation is onto with a kernel of dimension one, a weight in a bounded
window that pairs non-trivially with that velocity completes it to an isomorphism: the disc is a
piece for gluing, and its jet tends to zero at both ends.

## Main results

* `FloerAnalysis.GLUB.exists_zero_and_kernel_of_disc`: the zero and the element of the kernel.
* `FloerAnalysis.GLUB.exists_piece_of_disc`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory ContinuousLinearMap
open HeegaardFloer (IsAlmostComplexPath IsWhitneyDisk IsHolomorphicDisk)

noncomputable section

namespace FloerAnalysis.GLUB

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}
  {u : C(Metric.closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ}

/-- A holomorphic disc with exponential ends in a chart family gives a zero of the equation in the
space of sections, with small jet at both ends, and the velocity of its translates gives an
element of the kernel of the linearisation. -/
theorem exists_zero_and_kernel_of_disc (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsWhitneyDisk Tα Tβ x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ))
    (hrad : c.radius < ρ)
    (ha : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius,
      c.a q v = chartA Φ J (q, v))
    (hb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius,
      c.b q v = chartB Φ J (q, v))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ c.radius / 2) :
    ∃ (sol k : TR.StripSections d p) (h : c.InBall hW.jets sol),
      (⇑(CR.jet sol) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun q =>
        (Ψ (q, stripForm u q), fderiv ℝ (fun a => Ψ (a, stripForm u a)) q (1, 0),
          fderiv ℝ (fun a => Ψ (a, stripForm u a)) q (0, 1))) ∧
      (∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        ‖(CR.jet sol q).1‖ ≤ c.radius / 2) ∧
      (∃ M, ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖CR.jet sol q‖ ≤ M) ∧
      (∀ ε > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R' ≤ |q.2| → ‖CR.jet sol q‖ ≤ ε) ∧
      c.op hW.jets sol = 0 ∧ c.deriv hW.jets h k = 0 ∧
      ⇑(hW.jets.val k) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        chartVelocity Ψ (stripForm u) := by
  set f := stripForm u
  set ξ := fun q => Ψ (q, f q)
  set v := chartVelocity Ψ f
  have hsol := isStripSolution_stripForm hJ.1 hu hhol hsm
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hsol.contMDiffOn.mono fun q hq => ⟨mem_univ _, hq⟩
  have hin : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), (q, f q) ∈ W := fun q hq => (hnear q hq).1
  have hlt : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖ξ q‖ < ρ := fun q hq =>
    (hnear q hq).2.trans_lt (by linarith [c.radius_pos])
  have hξ := hasDecayingJet_chart_section hD hf hin hends.1 hends.2
  have hv := hasDecayingJet_chartVelocity hD hf hin hends.1 hends.2
  have hedge : ∀ t : ℝ, ξ (0, t) ∈ CR.realSubspace d ∧ ξ (1, t) ∈ CR.realSubspace d := by
    intro t
    have h₀ : ((0 : ℝ), t) ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := ⟨by norm_num, mem_univ _⟩
    have h₁ : ((1 : ℝ), t) ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := ⟨by norm_num, mem_univ _⟩
    exact ⟨(hD.edge_zero t _ (mem_ball_zero_iff.2 (hlt _ h₀))).1
        (by rw [(hD.right_inv _ (hin _ h₀)).2]; exact hsol.edge_zero t (mem_univ _)),
      (hD.edge_one t _ (mem_ball_zero_iff.2 (hlt _ h₁))).1
        (by rw [(hD.right_inv _ (hin _ h₁)).2]; exact hsol.edge_one t (mem_univ _))⟩
  obtain ⟨sol, hs⟩ := exists_section_of_hasDecayingJet (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hξ hedge
  obtain ⟨k, hk⟩ := exists_section_of_hasDecayingJet (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hv fun t =>
      chartVelocity_mem_realVectors hD hf hin hlt (fun t => hsol.edge_zero t (mem_univ _))
        (fun t => hsol.edge_one t (mem_univ _)) t
  have hint : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), q.1 ∈ Ioo (0 : ℝ) 1 ∧
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∈ 𝓝 q := by
    rw [← LP.restrict_interior_strip]
    filter_upwards [ae_restrict_mem measurableSet_interior] with q hq
    refine ⟨?_, mem_interior_iff_mem_nhds.1 hq⟩
    rw [CR.interior_strip] at hq
    exact hq.1
  have hval : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), hW.jets.val sol q = ξ q := by
    filter_upwards [hW.coeFn_jets sol, hs] with q hq h
    rw [hq.1, h]
  have hball : c.InBall hW.jets sol := by
    filter_upwards [hval, ae_restrict_mem CR.measurableSet_strip] with q hq hqS
    rw [hq, mem_closedBall_zero_iff]
    linarith [(hnear q hqS).2, c.radius_pos]
  have hsol' : ⇑(CR.jet sol) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => (ξ q, fderiv ℝ ξ q (1, 0), fderiv ℝ ξ q (0, 1)) := by
    filter_upwards [hs, hint] with q hq hqi
    rw [hq, fderivWithin_of_mem_nhds hqi.2]
  obtain ⟨-, C, δ, hδ, hC⟩ := hξ
  have hjet : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖CR.jet sol q‖ ≤
      C * Real.exp (-δ * |q.2|) := by
    filter_upwards [hs, ae_restrict_mem CR.measurableSet_strip] with q hq hqS
    have hD' : ∀ w : ℝ × ℝ, ‖w‖ ≤ 1 →
        ‖fderivWithin ℝ ξ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) q w‖ ≤ C * Real.exp (-δ * |q.2|) :=
      fun w hw =>
      ((le_opNorm _ w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)).trans (hC q hqS).2
    rw [hq]
    exact max_le (hC q hqS).1
      (max_le (hD' _ (by simp [Prod.norm_def])) (hD' _ (by simp [Prod.norm_def])))
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hC (0, 0) ⟨by norm_num, mem_univ _⟩).1) (Real.exp_pos _)
  refine ⟨sol, k, hball, hsol', ?_, ⟨C, ?_⟩, fun ε hε => ?_, ?_, ?_, ?_⟩
  · filter_upwards [hs, ae_restrict_mem CR.measurableSet_strip] with q hq hqS
    rw [hq]
    exact (hnear q hqS).2
  · filter_upwards [hjet] with q hq
    exact hq.trans (mul_le_of_le_one_right hC0
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg q.2])))
  · have hlim : Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
    obtain ⟨R', hR'⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
    exact ⟨R', hjet.mono fun q hq h => hq.trans (hR' _ h)⟩
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [c.coeFn_op hW.jets hball, hW.coeFn_jets sol, hsol', hint]
      with q hq hj hs' hqi
    have hmem : ξ q ∈ closedBall (0 : Fin d → ℂ) c.radius := mem_closedBall_zero_iff.2
      ((hnear q (mem_of_mem_nhds hqi.2)).2.trans (by linarith [c.radius_pos]))
    rw [hq, Pi.zero_apply, Coefficients.opFun, quasilinear, hj.1, hj.2.1, hj.2.2, hs',
      ha q (mem_of_mem_nhds hqi.2) _ hmem, hb q (mem_of_mem_nhds hqi.2) _ hmem]
    exact chart_equation_of_flat_equation hD (hf.contMDiffAt hqi.2)
      (hin q (mem_of_mem_nhds hqi.2)) (flat_equation_of_isHolomorphicDisk hJ.1 hhol hqi.1)
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [c.coeFn_deriv hW.jets hball k, hW.coeFn_jets sol, hW.coeFn_jets k, hsol', hk,
      hint, c.ae_hasFDeriv_a, c.ae_hasFDeriv_b] with q hq hj hjk hs' hk' hqi hA hB
    have hqS := mem_of_mem_nhds hqi.2
    have hlt' : ‖ξ q‖ < c.radius := (hnear q hqS).2.trans_lt (by linarith [c.radius_pos])
    have hnhd := closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hlt')
    have hmem := ball_subset_closedBall (mem_ball_zero_iff.2 hlt')
    have hA' := ((hA _ hmem).congr (fun w hw => (ha q hqS w hw).symm)
      (ha q hqS _ hmem).symm).hasFDerivAt hnhd
    have hB' := ((hB _ hmem).congr (fun w hw => (hb q hqS w hw).symm)
      (hb q hqS _ hmem).symm).hasFDerivAt hnhd
    rw [hq, Pi.zero_apply, Coefficients.derivFun, hj.1, hj.2.2, hjk.1, hjk.2.1, hjk.2.2, hs', hk',
      fderivWithin_of_mem_nhds hqi.2]
    have hkey := quasilinearDeriv_chartVelocity (J := J) hD hf hin
      (fun z hz => flat_equation_of_isHolomorphicDisk hJ.1 hhol hz) hqi.1 hA' hB'
    rw [quasilinearDeriv] at hkey ⊢
    rw [ha q hqS _ hmem]
    exact hkey
  · filter_upwards [hW.coeFn_jets k, hk] with q hq h
    rw [hq.1, h]

/-- A regular disc of index one in a chart family is a piece for gluing: when the linearisation
at its section is onto with kernel of dimension one and a weight in a bounded window pairs
non-trivially with the velocity of its translates, the equation, the section and the pairing
form a piece, and the jet of the section tends to zero at both ends. -/
theorem exists_piece_of_disc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsWhitneyDisk Tα Tβ x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ))
    (hrad : c.radius < ρ)
    (ha : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius,
      c.a q v = chartA Φ J (q, v))
    (hb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius,
      c.b q v = chartB Φ J (q, v))
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, stripForm u q) ∈ W ∧
      ‖Ψ (q, stripForm u q)‖ ≤ c.radius / 2)
    (hreg : ∀ (w : TR.StripSections d p) (h : c.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψ (q, stripForm u q)) →
      Function.Surjective (c.deriv hW.jets h) ∧
        Module.finrank ℝ (c.deriv hW.jets h).ker = 1)
    {ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hψ : Integrable ψ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) {T : ℝ}
    (hsupp : ∀ q : ℝ × ℝ, T < |q.2| → ψ q = 0)
    (hne : ∫ q in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ψ q (chartVelocity Ψ (stripForm u) q) ≠ 0) :
    ∃ P : GLUA.Piece hW, P.coeff = c ∧ P.window = T ∧
      (∀ w, P.functional w = 0 ↔ GLUA.localPairing hW.jets ψ hψ w = 0) ∧
      (⇑(CR.jet P.sol) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun q =>
        (Ψ (q, stripForm u q), fderiv ℝ (fun a => Ψ (a, stripForm u a)) q (1, 0),
          fderiv ℝ (fun a => Ψ (a, stripForm u a)) q (0, 1))) ∧
      ∀ ε > 0, ∃ R', ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        R' ≤ |q.2| → ‖CR.jet P.sol q‖ ≤ ε := by
  obtain ⟨sol, k, hball, hjet, hhalf, hM, hsmall, hop, hk, hkv⟩ :=
    exists_zero_and_kernel_of_disc hD hJ hu hhol hsm hends hW c hrad ha hb hnear
  have hval : ⇑(hW.jets.val sol) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => Ψ (q, stripForm u q) := by
    filter_upwards [hW.coeFn_jets sol, hjet] with q hq h
    rw [hq.1, h]
  obtain ⟨hsurj, hrank⟩ := hreg sol hball hval
  have hlk : GLUA.localPairing hW.jets ψ hψ k ≠ 0 := by
    rw [GLUA.localPairing_apply, integral_congr_ae (hkv.mono fun q h => by rw [h])]
    exact hne
  have hker : ∀ w, c.deriv hW.jets hball w = 0 → ∃ a : ℝ, w = a • k := by
    intro w hw
    have hk0 : (⟨k, hk⟩ : (c.deriv hW.jets hball).ker) ≠ 0 := fun h =>
      hlk (by rw [show k = 0 from congrArg Subtype.val h, map_zero])
    obtain ⟨a, ha'⟩ := (finrank_eq_one_iff_of_nonzero' _ hk0).1 hrank ⟨w, hw⟩
    exact ⟨a, (congrArg Subtype.val ha').symm⟩
  have : CompleteSpace (TR.StripSections d p) :=
    completeSpace_stripBoundarySpace hp hp' _ _
  refine ⟨{
    coeff := c
    sol := sol
    ae_norm_sol_le := hhalf
    exists_jet_bound := hM
    inBall := hball
    op_sol := hop
    rank := 1
    functional := ContinuousLinearMap.pi fun _ => GLUA.localPairing hW.jets ψ hψ
    window := T
    functional_eq_zero := fun w hw => ?_
    exists_equiv := ?_ }, rfl, rfl, fun w => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩,
    hjet, hsmall⟩
  swap
  · obtain ⟨e, he⟩ := GLUA.exists_augmented_equiv _ hsurj hk hker _ hlk
    exact ⟨e.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm), fun w => by
        rw [ContinuousLinearEquiv.trans_apply, he]; rfl⟩
  funext _
  rw [ContinuousLinearMap.pi_apply, Pi.zero_apply, GLUA.localPairing_congr hW.jets hψ
    (K := {q : ℝ × ℝ | |q.2| ≤ T}) (u := w) (v := 0)
    (fun q hq => hsupp q (lt_of_not_ge hq)) ?_, map_zero]
  filter_upwards [hw, hW.coeFn_jets w, Lp.coeFn_zero (Fin d → ℂ) p
    (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))] with q hq hj h0 hmem
  rw [hj.1, hq hmem, map_zero, h0]
  rfl

end FloerAnalysis.GLUB
