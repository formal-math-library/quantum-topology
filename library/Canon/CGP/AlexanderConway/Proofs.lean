import Canon.CGP.AlexanderConway.Statements
import Canon.CGP.RenormalizedInvariant.Proofs
import Canon.Lemmas.CGP.KirbyColor
import Canon.Lemmas.CGP.Sweep.Assembly
import Canon.Lemmas.CGP.Sweep.Colour
import Canon.Lemmas.CGP.Sweep.Cut
import Canon.Lemmas.CGP.Sweep.Face
import Canon.Lemmas.CGP.Sweep.Flat
import Canon.Lemmas.CGP.Sweep.Glue
import Canon.Lemmas.CGP.Sweep.Index
import Canon.Lemmas.CGP.Sweep.Linking
import Canon.Lemmas.CGP.Sweep.Vertex

/-!
# Proof of the relation between the renormalised invariant at `r = 2` and the Conway function

The link is presented by a sweep: a closed diagram made of cups, caps, crossings and curls on
flat rows.  On a sweep the functor of the weight modules at `q = i` is computed by a model on the
labellings of the gaps between the strands: the evaluation of the sweep cut at its last cap is
the framing factor times the amplitude of the model.  The same amplitude, divided by `t - t⁻¹`
for the variable `t` of the cut component, is the Conway potential function, which is defined
by the sums over the states of the diagram relative to its arcs.  The modified trace carries the
value at the last cap to the cut at any other component.
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2 WeightModuleB RibbonDiagramB

/-- At `r = 2` the renormalised invariant `F'` of a framed oriented link whose components are
coloured by typical modules `V_α`, with `α` outside `2ℤ + 1`, is `-2i` times the Conway potential
function at the variables `i^(1-α)`, times the power of `i` given by the linking matrix.

Route: the source deduces the corollary from its Proposition 6.18 (at `r = 2` the invariant `F'` of
a coloured trivalent graph with `v` vertices is `(-2i)^(1 - v/2)` times Viro's invariant `Δ²` of the
graph with reversed orientation, proved by comparing characterising properties) and from Proposition
8.6.A of Viro's paper (which relates `Δ²` of a coloured link to its Conway function). Departure:
neither result is formalised and Viro's invariant does not appear; both are replaced by one
computation on a diagram of the link. The link is isotopic to a sweep of cups, caps, crossings and
curls drawing the same link diagram (`RibbonDiagramB.exists_sweep_linkCode`). In place of
Proposition 6.18, the functor on the sweep cut at its last cap is the framing factor times the
amplitude of a model on the labellings of the gaps between the strands
(`RibbonDiagramB.Sweep.eval_diagram_eq_smul_refSweep`), and the modified trace on the projective
modules (`ModifiedTrace.exists_trace_of_isAmbidextrous_proved`,
`QuantumGroup.UnrolledSl2.WeightModuleB.exists_isRightTrace_isProjective`) carries this value to the
cut at any component (`RibbonDiagramB.Sweep.trace_eval_eq`,
`RibbonDiagramB.Sweep.exists_closure_isotopic`). In place of Viro's Proposition 8.6.A, the amplitude
divided by `t - t⁻¹` is the Conway potential function, by its definition through the state sums of
the diagram (`RibbonDiagramB.Sweep.conwayPotential_eq_amplitude`), and the framing factor is the
power of `i` of the linking matrix (`RibbonDiagramB.Sweep.framing_eq_exp_linking`). -/
theorem renormalized_eq_conwayPotential_proved
    (L : RibbonDiagramB (WeightModuleB 2) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (D : Diagram.PD) (o : D.Orientation) (c : D.Component → WeightModuleB 2)
    (hL : L.linkCode = some ⟨D, o, c⟩)
    (α : D.Component → ℂ) (hα : ∀ (a : D.Component) (n : ℤ), α a ≠ 2 * n + 1)
    (hc : ∀ a : D.Component, c a = typicalModule 2 (α a))
    (a : D.Component) (x : ℂ) :
    RibbonDiagramB.IsRenormalizedValueAt (WeightModuleB.twist 2) (typicalModule 2 (α a))
        (modifiedDim 2 (α a)) L x ↔
      x = -2 * Complex.I *
        LinkPoly.conwayPotential D o
          (fun a => Units.mk0 (Complex.exp (Real.pi * Complex.I * (1 - α a) / 2))
            (Complex.exp_ne_zero _)) *
        Complex.exp (Real.pi * Complex.I / 2 *
          ∑ a : D.Component, ∑ a' : D.Component,
            (α a * α a' - 1) / 2 * (D.linkingMatrix o a a' : ℂ)) := by
  classical
  -- the parameters are typical
  have htyp : ∀ β : ℂ, (∀ n : ℤ, β ≠ 2 * n + 1) →
      ((∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * (2 : ℕ)) := fun β => not_int_or_even_of_ne_odd
  -- a sweep presenting the link
  obtain ⟨S, hLS, hS⟩ := exists_sweep_linkCode L (by rw [hL]; exact Option.some_ne_none _)
  rw [hL] at hS
  have hloops : D.loops = 0 := S.loops_eq_zero hS
  have hcup : ∀ a, c a ∈ S.cups := S.colour_mem_cups hS
  obtain ⟨V₀, S', rfl⟩ := S.exists_eq_append_cap (List.ne_nil_of_mem (hcup a))
  have hcups : (S'.append (Sweep.single (SweepStep.cap V₀ []))).cups = S'.cups := by
    rw [Sweep.cups_append]
    exact List.append_nil _
  rw [hcups] at hcup
  -- the parameter of a colour
  let A : WeightModuleB 2 → ℂ := fun V => if h : ∃ a, c a = V then α h.choose else 0
  have hA : ∀ a, A (c a) = α a := by
    intro a
    have h : ∃ a', c a' = c a := ⟨a, rfl⟩
    have h1 : A (c a) = α h.choose := dif_pos h
    rw [h1]
    exact typicalModule_injective (by norm_num)
      ((hc _).symm.trans (h.choose_spec.trans (hc a)))
  have hAcups : ∀ V ∈ S'.cups, V = typicalModule 2 (A V) ∧ ∀ n : ℤ, A V ≠ 2 * n + 1 := by
    intro V hV
    obtain ⟨a', rfl⟩ := Sweep.exists_colour_eq _ hS (hcups ▸ hV)
    rw [hA]
    exact ⟨hc a', hα a'⟩
  have hV₀ : V₀ ∈ S'.cups := S'.mem_cups_of_mem (x := (V₀, false)) (by simp)
  -- the evaluation of the sweep
  have hz := S'.eval_diagram_eq_smul_refSweep A hAcups
  set z : ℂ := S'.framing A * S'.amplitude (potentialVariable A) with hz_def
  -- the trace
  have hθ : ∀ (W : WeightModuleB 2) (w : W.obj.V),
      ribbonSum W (((WeightModuleB.twist 2).hom.app W).hom.1 w) = w :=
    fun V v => (ribbonOperatorEquiv V).apply_symm_apply v
  have hrib : TensorCat.IsRibbon (WeightModuleB.twist 2) := isRibbon_of_ribbonSum _ hθ
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * (2 : ℕ) := Or.inr ⟨0, by simp⟩
  obtain ⟨t₀, ht₀, ⟨h, h1⟩, -, -, -⟩ := ModifiedTrace.exists_trace_of_isAmbidextrous_proved
    (WeightModuleB.twist 2) hrib (typicalModule 2 0) (isAmbidextrous_typicalModule _ hrib h0)
  obtain ⟨t, ht, -, hval⟩ := exists_isRightTrace_isProjective (WeightModuleB.twist 2) hθ ht₀
    (by simpa using h1 1)
  have hval' : ∀ (V : WeightModuleB 2) (β : ℂ), V = typicalModule 2 β →
      (∀ n : ℤ, β ≠ 2 * n + 1) → ∀ hP : isProjective (WeightModuleB 2) V,
      t ⟨V, hP⟩ (𝟙 V) = modifiedDim 2 β := by
    rintro V β rfl hβ hP
    exact hval β (htyp β hβ) hP
  have hPa : isProjective (WeightModuleB 2) (typicalModule 2 (α a)) :=
    projective_typicalModule (htyp _ (hα a))
  have hP₀ : isProjective (WeightModuleB 2) V₀ := by
    rw [(hAcups V₀ hV₀).1]
    exact projective_typicalModule (htyp _ (hAcups V₀ hV₀).2)
  -- the value of every cut
  have key : ∀ (T : RibbonDiagramB (WeightModuleB 2)
      (FreeMonoidalCategory.of (typicalModule 2 (α a), true))
      (FreeMonoidalCategory.of (typicalModule 2 (α a), true))) (c' : ℂ),
      IsotopicB (closure T) L →
      eval (WeightModuleB.twist 2) T = c' • 𝟙 (typicalModule 2 (α a)) →
      modifiedDim 2 (α a) * c' = modifiedDim 2 (A V₀) * z := by
    intro T c' hT hc'
    have h2 := Sweep.trace_eval_eq ht hP₀ S' z hz ⟨_, hPa⟩ T (hT.trans hLS)
    rw [hval' V₀ (A V₀) (hAcups V₀ hV₀).1 (hAcups V₀ hV₀).2 hP₀] at h2
    have h3 : t ⟨_, hPa⟩ (eval (WeightModuleB.twist 2) T) = c' * modifiedDim 2 (α a) :=
      (congrArg (t ⟨_, hPa⟩) hc').trans
        (by rw [map_smul, hval' _ (α a) rfl (hα a) hPa, smul_eq_mul])
    rw [mul_comm, ← h3, h2, mul_comm]
  -- a cut at the component `a`
  obtain ⟨T, hT⟩ : ∃ T : RibbonDiagramB (WeightModuleB 2)
      (FreeMonoidalCategory.of (typicalModule 2 (α a), true))
      (FreeMonoidalCategory.of (typicalModule 2 (α a), true)),
      IsotopicB (closure T) (S'.append (Sweep.single (SweepStep.cap V₀ []))).diagram := by
    rw [← hc a]
    exact Sweep.exists_closure_isotopic _ (hcups ▸ hcup a)
  obtain ⟨c₀, hc₀⟩ := (typicalModule_smul_id_bijective (by norm_num) (α a)).2
    (eval (WeightModuleB.twist 2) T)
  -- the variables of the potential function
  have hne : ∀ V ∈ S'.cups,
      (potentialVariable A V : ℂ) - ((potentialVariable A V)⁻¹ : ℂˣ) ≠ 0 := fun V hV =>
    potentialVariable_sub_inv_ne_zero A V (hAcups V hV).2
  have hvar : (fun a => Units.mk0 (Complex.exp (Real.pi * Complex.I * (1 - α a) / 2))
      (Complex.exp_ne_zero _)) = fun a => potentialVariable A (c a) := by
    funext a'
    rw [potentialVariable_eq_exp, hA]
  -- the potential function
  have hpot : LinkPoly.conwayPotential D o (fun a => potentialVariable A (c a)) =
      S'.amplitude (potentialVariable A) /
        ((potentialVariable A V₀ : ℂ) - ((potentialVariable A V₀)⁻¹ : ℂˣ)) :=
    Sweep.conwayPotential_eq_amplitude S' hS (potentialVariable A) hne
  -- the framing
  have hfr : S'.framing A = Complex.exp (Real.pi * Complex.I / 2 *
      ∑ a : D.Component, ∑ a' : D.Component,
        (α a * α a' - 1) / 2 * (D.linkingMatrix o a a' : ℂ)) := by
    rw [← Sweep.framing_eq_exp_linking _ hS A α hA, Sweep.framing_append]
    have h5 : (Sweep.single (SweepStep.cap V₀ [])).framing A = 1 := mul_one _
    rw [h5, mul_one]
  have hfin : modifiedDim 2 (A V₀) * z = -2 * Complex.I *
        LinkPoly.conwayPotential D o
          (fun a => Units.mk0 (Complex.exp (Real.pi * Complex.I * (1 - α a) / 2))
            (Complex.exp_ne_zero _)) *
        Complex.exp (Real.pi * Complex.I / 2 *
          ∑ a : D.Component, ∑ a' : D.Component,
            (α a * α a' - 1) / 2 * (D.linkingMatrix o a a' : ℂ)) := by
    rw [hvar, hpot, ← hfr, hz_def, modifiedDim_two_eq_div_qPow]
    have h4 := hne V₀ hV₀
    simp only [potentialVariable, Units.val_mk0, Units.val_inv_eq_inv_val] at h4 ⊢
    field_simp
  constructor
  · rintro ⟨-, -, T', c', hT', hc', rfl⟩
    rw [key T' c' hT' hc', hfin]
  · intro hx
    refine ⟨hrib, typicalModule_smul_id_bijective (by norm_num) (α a), T, c₀, hT.trans hLS.symm,
      hc₀.symm, ?_⟩
    rw [key T c₀ (hT.trans hLS.symm) hc₀.symm, hx, hfin]

end CGP
