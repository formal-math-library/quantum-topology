/-
Orientations of normal forms along paths of potentials and changes, and the index of a framing.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Framing

/-!
# Constancy of orientations of normal forms

An orientation of the normal forms is constant along a path of potentials that one border frames,
and along borders moved by a continuous path of changes.  The level of a framing gives the index.

## Main results

* `FloerAnalysis.Orientation.IsModelSign.eq_of_framing`: one border along a path.
* `FloerAnalysis.Orientation.IsModelSign.fieldMul_eq`: a border moved by changes.
* `FloerAnalysis.Orientation.IsModelFraming.index_eq`: the index from the level.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b : Fin d → ℝ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- Along a path of potentials that one border frames an orientation is constant. -/
theorem IsModelSign.eq_of_framing (ha : IsGeneric a) (hb : IsGeneric b) (h : IsModelSign a b sgn)
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {u v : ℝ}
    (hS : ∀ τ ∈ uIcc u v, IsPotential a b (S τ)) (hc : IsSupContinuous S (uIcc u v))
    {f : StripBorder d} (hf : ∀ τ ∈ uIcc u v, IsModelFraming f (S τ)) :
    sgn (S v) f = sgn (S u) f := by
  set g : ℝ → ℝ := fun τ => u + τ * (v - u) with hg
  have hgc : Continuous g := continuous_const.add (continuous_id.mul continuous_const)
  have hgm : MapsTo g (Icc 0 1) (uIcc u v) := fun τ hτ => by
    rcases le_total u v with hle | hle
    · rw [uIcc_of_le hle]
      exact ⟨by simp only [hg]; nlinarith [hτ.1], by simp only [hg]; nlinarith [hτ.2]⟩
    · rw [uIcc_of_ge hle]
      exact ⟨by simp only [hg]; nlinarith [hτ.2], by simp only [hg]; nlinarith [hτ.1]⟩
  have hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (S (g τ)) := fun τ hτ => hS _ (hgm hτ)
  have hsc := hc.comp hgc.continuousOn hgm
  have key := h.transport (fun τ => S (g τ)) f f 1 hP hsc (hf _ (hgm (left_mem_Icc.2 zero_le_one)))
    (hf _ (hgm (right_mem_Icc.2 zero_le_one)))
    (transportSign_of_framing (realisation d)
      (fun τ hτ => (stripModel d).realises a b _ ha hb (hP τ hτ))
      (fun τ hτ => (stripModel d).isFredholm a b _ ha hb (hP τ hτ))
      ((stripModel d).continuousOn _ _ a b ha hb hP hsc) fun τ hτ => hf _ (hgm hτ))
  simpa [hg] using key

/-- A field close to another on the strip multiplies a right-hand side to a close one. -/
theorem dist_tgt_fieldMul_le {H H' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (f g g' : targetSubmodule d) {C : ℝ} (hC : ∀ q ∈ strip, ‖H q - H' q‖ ≤ C)
    (hg : (g : ℝ × ℝ → Fin d → ℂ) = fieldMul H f) (hg' : (g' : ℝ × ℝ → Fin d → ℂ) = fieldMul H' f) :
    ‖(realisation d).tgt g - (realisation d).tgt g'‖ ≤ C * ‖(realisation d).tgt f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (realisation d).tgt f) ?_
  filter_upwards [Lp.coeFn_sub ((realisation d).tgt g) ((realisation d).tgt g'),
    targetEmb_ae_eq (p := 4) four_ne_top g, targetEmb_ae_eq (p := 4) four_ne_top g',
    targetEmb_ae_eq (p := 4) four_ne_top f, CR.ae_mem_strip] with q h₁ h₂ h₃ h₄ hq
  rw [h₁, Pi.sub_apply]
  change ‖(targetEmb four_ne_top g : StripE d) q - (targetEmb four_ne_top g' : StripE d) q‖ ≤
    C * ‖(targetEmb four_ne_top f : StripE d) q‖
  rw [h₂, h₃, h₄, hg, hg', fieldMul_apply, fieldMul_apply, ← sub_apply]
  exact ((H q - H' q).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC q hq) (norm_nonneg _))

/-- **Borders moved by changes.**  Where a continuous path of fields carries a border to framings
of a path of potentials, an orientation is constant. -/
theorem IsModelSign.fieldMul_eq (ha : IsGeneric a) (hb : IsGeneric b) (h : IsModelSign a b sgn)
    {S G H : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a b (S τ)) (hc : IsSupContinuous S (Icc 0 1))
    (hG : IsSupContinuous G (Icc 0 1)) (hH : IsSupContinuous H (Icc 0 1)) (f : StripBorder d)
    (hψ : ∀ j, f.ψ j ∈ stripTargets d) (hQ : ∀ i, (fun u => f.Q u i) ∈ stripForms d)
    (hfr : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsModelFraming (f.transport (fieldMul (H τ)) (fieldMul (G τ))) (S τ)) :
    sgn (S 1) (f.transport (fieldMul (H 1)) (fieldMul (G 1))) =
      sgn (S 0) (f.transport (fieldMul (H 0)) (fieldMul (G 0))) := by
  classical
  obtain ⟨m, n, ψ, Q, M⟩ := f
  choose p ℓ₀ hp hℓ₀ using hQ
  let l : ℝ → Fin n → StripW d →L[ℝ] ℝ := fun τ i =>
    ((ℓ₀ i).comp (G τ (p i))).comp (evaluation d (p i))
  let e : ℝ → Fin m → StripE d := fun τ j =>
    if hm : (fieldMul (H τ) (ψ j) : ℝ × ℝ → Fin d → ℂ) ∈ targetSubmodule d then
      (realisation d).tgt ⟨fieldMul (H τ) (ψ j), hm⟩
    else 0
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      (realisation d).Realises (modelOperator (S τ)) (modelMap d (S τ)) :=
    fun τ hτ => (stripModel d).realises a b _ ha hb (hS τ hτ)
  have h2 : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (modelMap d (S τ)) :=
    fun τ hτ => (stripModel d).isFredholm a b _ ha hb (hS τ hτ)
  have h3 : ContinuousOn (fun τ => modelMap d (S τ)) (Icc 0 1) :=
    (stripModel d).continuousOn _ _ a b ha hb hS hc
  have hh := Realisation.transportSign_of_varying (W := StripW d) (E := StripE d) (realisation d)
    (Dt := fun τ => modelOperator (S τ)) (Lt := fun τ => modelMap d (S τ))
    (ψ := fun τ j => fieldMul (H τ) (ψ j)) (Q := fun τ w => Q (fieldMul (G τ) w))
    (M := fun _ => M) (eψ := e) (ℓ := l) h1 h2 h3
  refine (h.transport S _ _ 1 hS hc (hfr 0 (left_mem_Icc.2 zero_le_one))
    (hfr 1 (right_mem_Icc.2 zero_le_one))
    (hh (fun τ hτ => hfr τ hτ) ?_ ?_ ?_ ?_ continuousOn_const)).trans (one_mul _)
  · intro τ _ j hm
    exact dif_pos hm
  · refine continuousOn_pi.2 fun j τ₀ hτ₀ => Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    set F : StripE d := (realisation d).tgt ⟨ψ j, hψ j⟩
    have hk : 0 < ε / (‖F‖ + 1) := by positivity
    filter_upwards [hH τ₀ hτ₀ _ hk, self_mem_nhdsWithin] with τ hτ hτI
    have hm : ∀ σ ∈ Icc (0 : ℝ) 1,
        (fieldMul (H σ) (ψ j) : ℝ × ℝ → Fin d → ℂ) ∈ targetSubmodule d :=
      fun σ hσ => (hfr σ hσ).1 j
    rw [show e τ j = _ from dif_pos (hm τ hτI), show e τ₀ j = _ from dif_pos (hm τ₀ hτ₀),
      dist_eq_norm]
    refine (dist_tgt_fieldMul_le ⟨ψ j, hψ j⟩ _ _ hτ rfl rfl).trans_lt ?_
    calc ε / (‖F‖ + 1) * ‖F‖ < ε / (‖F‖ + 1) * (‖F‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) hk
      _ = ε := by field_simp
  · intro τ _ i w
    show Q (fieldMul (G τ) (w : ℝ × ℝ → Fin d → ℂ)) i = l τ i ((realisation d).emb w)
    simp only [l, ContinuousLinearMap.comp_apply, evaluation_emb d (hp i)]
    exact congrFun (hℓ₀ i) _
  · refine continuousOn_pi.2 fun i => ?_
    have hval : ContinuousOn (fun τ => G τ (p i)) (Icc 0 1) := fun τ₀ hτ₀ =>
      Metric.continuousWithinAt_iff'.2 fun ε hε => by
        filter_upwards [hG τ₀ hτ₀ (ε / 2) (half_pos hε)] with τ hτ
        rw [dist_eq_norm]
        linarith [hτ _ (hp i)]
    exact (continuousOn_const.clm_comp hval).clm_comp continuousOn_const

/-- **The index of a framing** is the jump of the rounded angles. -/
theorem IsModelFraming.index_eq (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) {f : StripBorder d}
    (hf : IsModelFraming f S) :
    (f.n : ℤ) - f.m = ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋ := by
  obtain ⟨ℓ, hℓ⟩ := (realisation d).exists_borderForms hf.2.1
  have hR := (stripModel d).realises a b S ha hb hS
  have hL := (stripModel d).isFredholm a b S ha hb hS
  have hbij := ((realisation d).isFraming_iff hR hL f hf.1 hf.2.1 ℓ hℓ).1 hf
  have hi := index_bordered hL (fun j => (realisation d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f.M
  rw [LinearMap.index_of_surjective hbij.2, LinearMap.ker_eq_bot.2 hbij.1, finrank_bot,
    show (modelMap d S).toLinearMap.index = _ from
      (isFredholm_index_modelOperator two_lt_four four_ne_top ha hb hS).2] at hi
  omega

end FloerAnalysis.Orientation
