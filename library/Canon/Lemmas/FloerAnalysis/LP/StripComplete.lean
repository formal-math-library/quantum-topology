import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Completeness of the Sobolev space of the strip with boundary conditions

By Morrey's bound up to the edges, an `L^p` limit of maps of class `W^{1,p}`, `2 < p < ∞`, has
as representative the uniform limit of their continuous ones, so boundary values in closed
subspaces persist: the space is closed in `L^p`, hence complete.
-/

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}

/-- For `2 < p < ∞` and closed edge subspaces the space of maps of class `W^{1,p}` with these
boundary values is closed in `L^p`. -/
theorem isClosed_stripBoundarySpace [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {F₀ F₁ : ℝ → Submodule ℝ V} (hF₀ : ∀ t, IsClosed (F₀ t : Set V))
    (hF₁ : ∀ t, IsClosed (F₁ t : Set V)) :
    IsClosed (stripBoundarySpace F₀ F₁ p :
      Set (Lp (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) := by
  refine IsSeqClosed.isClosed fun ξ η hξ hlim => ?_
  have hsob := isClosed_sobolevSpace (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) |>.mem_of_tendsto hlim (.of_forall fun n => (hξ n).1)
  choose u hu hue hub using fun n => (hξ n).2
  obtain ⟨C, hC⟩ := LP.exists_bound_of_continuousOn_strip (V := V) hp hp'
  let P₀ := ContinuousLinearMap.fst ℝ V (V × V)
  let P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  have hm : ∀ (L : V × V × V →L[ℝ] V) (ζ : Lp (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      MemLp (fun x => L (ζ x)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := fun L ζ => L.comp_memLp' (Lp.memLp ζ)
  have hbd : ∀ n m, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖u n x - u m x‖ₑ ≤ (C * 3 : ℝ≥0) * edist (ξ n) (ξ m) := by
    intro n m x hx
    set ζ := ξ n - ξ m
    have hζ : ζ ∈ sobolevSpace V (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) p := sub_mem (hξ n).1 (hξ m).1
    have he : (fun z => (ζ z).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun z => u n z - u m z := by
      filter_upwards [Lp.coeFn_sub (ξ n) (ξ m), hue n, hue m] with z hz h₁ h₂
      simp only [ζ, hz, Pi.sub_apply, Prod.fst_sub, h₁, h₂]
    have hle : ∀ L : V × V × V →L[ℝ] V, ‖L‖ ≤ 1 →
        eLpNorm (fun z => L (ζ z)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≤ edist (ξ n) (ξ m) := fun L hL => by
      rw [Lp.edist_def, ← eLpNorm_congr_ae (Lp.coeFn_sub (ξ n) (ξ m))]
      exact eLpNorm_mono fun z => L.le_of_opNorm_le hL _ |>.trans (one_mul _).le
    have h := hC (fun z => u n z - u m z) (fun z => P₁ (ζ z)) (fun z => P₂ (ζ z))
      ((hu n).sub (hu m)) ((hm P₀ ζ).ae_eq he) (hm P₁ ζ) (hm P₂ ζ)
      (hζ.1.congr he .rfl) (hζ.2.congr he .rfl) |>.1 x hx
    refine h.trans ?_
    have hn₁ : ∀ y : V × V × V, ‖y.2.1‖ ≤ 1 * ‖y‖ := fun y =>
      (one_mul ‖y‖).symm ▸ (norm_fst_le y.2).trans (norm_snd_le y)
    have hn₂ : ∀ y : V × V × V, ‖y.2.2‖ ≤ 1 * ‖y‖ := fun y =>
      (one_mul ‖y‖).symm ▸ (norm_snd_le y.2).trans (norm_snd_le y)
    rw [← eLpNorm_congr_ae he, ENNReal.coe_mul, mul_assoc]
    gcongr
    refine (add_le_add (add_le_add (hle P₀ (ContinuousLinearMap.norm_fst_le ..))
      (hle P₁ (P₁.opNorm_le_bound zero_le_one hn₁)))
      (hle P₂ (P₂.opNorm_le_bound zero_le_one hn₂))).trans (le_of_eq ?_)
    push_cast
    ring
  have hcau : UniformCauchySeqOn u atTop (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / ((C * 3 : ℝ≥0) + 1))
      (by positivity)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _))
      (hbd m n x hx)
    rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist, ← dist_eq_norm] at h
    refine lt_of_le_of_lt (h.trans (mul_le_mul_of_nonneg_left (hN m hm n hn).le (by positivity))) ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith [mul_comm ε ((C * 3 : ℝ≥0) : ℝ)]
  have hlim' : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ∃ y, Tendsto (fun n => u n x) atTop (𝓝 y) := fun x hx =>
    cauchySeq_tendsto_of_complete (hcau.cauchy_map hx)
  choose! v hv using hlim'
  have hunif : TendstoUniformlyOn u v atTop (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := hcau.tendstoUniformlyOn_of_tendsto hv
  refine ⟨hsob, v, hunif.continuousOn (.of_forall hu), ?_, fun t => ?_⟩
  · obtain ⟨s, hs, hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ∀ n, (ξ n x).1 = u n x := ae_all_iff.2 hue
    filter_upwards [hsae, hall, self_mem_ae_restrict (isClosed_Icc.prod isClosed_univ).measurableSet]
      with x hx hall hxs
    refine tendsto_nhds_unique ((continuous_fst.tendsto _).comp hx) ?_
    simpa [Function.comp_def, hall] using (hv x hxs).comp hs.tendsto_atTop
  · constructor
    · exact (hF₀ t).mem_of_tendsto (hv (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩)
        (.of_forall fun n => (hub n t).1)
    · exact (hF₁ t).mem_of_tendsto (hv (1, t) ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩)
        (.of_forall fun n => (hub n t).2)

/-- For `2 < p < ∞` the space of maps of class `W^{1,p}` with boundary values in subspaces of a
finite dimensional space is complete. -/
theorem completeSpace_stripBoundarySpace [FiniteDimensional ℝ V] [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (F₀ F₁ : ℝ → Submodule ℝ V) :
    CompleteSpace (stripBoundarySpace F₀ F₁ p) :=
  (isClosed_stripBoundarySpace hp hp' (fun t => (F₀ t).closed_of_finiteDimensional)
    fun t => (F₁ t).closed_of_finiteDimensional).completeSpace_coe

end FloerAnalysis
