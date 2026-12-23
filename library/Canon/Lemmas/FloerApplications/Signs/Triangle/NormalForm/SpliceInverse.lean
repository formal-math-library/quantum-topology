/-
Bounds on the inverses of bordered normal forms.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.PatchSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceStrip
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingFraming

/-!
# Bounded inverses of bordered normal forms

For the exponent four the strip without punctures and the triangle are realised on Banach spaces.
A border whose equations are evaluations frames a realised Fredholm operator when the bordered
operator has an inverse, and over a compact family of framed operators these inverses are bounded.

## Main definitions

* `FarFloer.Signs.stripSpaces`: the spaces of the strip for the exponent four.
* `FarFloer.Signs.HasInverse`: the bordered operator has an inverse of norm at most `C`.

## Main results

* `FarFloer.Signs.HasInverse.isFraming`: the framing.
* `FarFloer.Signs.exists_hasInverse_of_isCompact`: bounds over compact families.
* `FarFloer.Signs.realises_stripModelMap`: the normal forms on the strip.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open HeegaardFloer (strip stripForms StripBorder stripSections stripTargets)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleForms)
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The sections of class `W^{1,4}` of the strip. -/
abbrev StripW (d : ℕ) : Type := ↥(PuncturedSections d isSpaced_empty 4)

/-- The right-hand sides of class `L⁴` of the strip. -/
abbrev StripE (d : ℕ) : Type := ↥(Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ)))

/-- The sections of class `W^{1,4}` of the strip are complete. -/
instance instCompleteStripW : CompleteSpace (StripW d) :=
  completeSpace_puncturedSections two_lt_four four_ne_top

variable (d) in
/-- The Banach spaces of the strip for the exponent four. -/
abbrev stripSpaces : Realisation (sectionSubmodule d) (targetSubmodule d) (stripForms d)
    (StripW d) (StripE d) :=
  spacedStripRealisation two_lt_four four_ne_top

/-- **The normal forms on the strip** are realised by Fredholm maps. -/
theorem realises_stripModelMap {a b : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential a b S) :
    (stripSpaces d).Realises (modelOperator S) (spacedStripMap S) ∧
      IsFredholm (spacedStripMap (p := 4) S) :=
  ⟨realises_spacedStripMap two_lt_four four_ne_top
      (hS.isFredholmField two_lt_four four_ne_top ha hb).realises,
    (isFredholm_equiv_comp (hS.isFredholmField two_lt_four four_ne_top ha hb).isFredholm
      (stripEquiv (d := d) (p := 4)) (stripTargetEquiv (d := d) (p := 4))).1⟩

/-- A decaying section is its own representative. -/
theorem rep_stripSpaces_emb (u : sectionSubmodule d) :
    rep ((stripSpaces d).emb u) = (u : ℝ × ℝ → Fin d → ℂ) := funext fun x => by
  by_cases hx : x ∈ strip
  · exact rep_spacedStrip_emb two_lt_four four_ne_top u hx
  · rw [rep_of_notMem _ fun h => hx h.1, u.2.1.1 x hx]

/-- Composition with fixed maps keeps continuity. -/
theorem continuousOn_conj_equiv {X X' Y Y' P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [TopologicalSpace P] {K : Set P}
    (e : X' ≃L[ℝ] X) (f : Y ≃L[ℝ] Y') {L : P → X →L[ℝ] Y} (hL : ContinuousOn L K) :
    ContinuousOn (fun τ => f.toContinuousLinearMap.comp ((L τ).comp e.toContinuousLinearMap)) K :=
  (ContinuousLinearMap.compL ℝ X' Y Y' f.toContinuousLinearMap).continuous.comp_continuousOn
    ((((ContinuousLinearMap.compL ℝ X' X Y).flip
      e.toContinuousLinearMap).continuous).comp_continuousOn
      hL)

/-- The operator of bounded continuous potentials on the strip depends continuously on them. -/
theorem continuousOn_spacedStripMap {P : Type*} [TopologicalSpace P] {K : Set P}
    {B : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ τ ∈ K, ContinuousOn (B τ) strip) (hb : ∀ τ ∈ K, ∃ C, ∀ x ∈ strip, ‖B τ x‖ ≤ C)
    (hc : IsSupContinuous B K) : ContinuousOn (fun τ => spacedStripMap (p := 4) (B τ)) K := by
  have h := continuousOn_linOperator_of_isSupContinuous (p := 4) (d := d) (K := K)
    (A := fun _ _ => Gauge.mulI d) (fun _ _ => continuousOn_const) hB
    (fun τ hτ => (hb τ hτ).imp' (max ‖Gauge.mulI d‖) fun C hC x hx =>
      ⟨le_max_left _ _, (hC x hx).trans (le_max_right _ _)⟩)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) hc
  exact continuousOn_conj_equiv (stripEquiv (d := d) (p := 4))
    (stripTargetEquiv (d := d) (p := 4)) h

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U0 T0 : Submodule ℝ (ℝ × ℝ → Fin d → ℂ)}
  {Q0 : Set ((ℝ × ℝ → Fin d → ℂ) → ℝ)}

/-- The bordered operator of `L` and `b` has an inverse of norm at most `C`, the equations of `b`
being applied to the representatives given by `rp`. -/
def HasInverse (rp : W →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ)) (R : Realisation U0 T0 Q0 W E)
    (L : W →L[ℝ] E) (b : StripBorder d) (C : ℝ) : Prop :=
  (∀ i, (fun u => b.Q u i) ∈ Q0) ∧
    ∃ (hψ : ∀ j, b.ψ j ∈ T0) (ℓ : Fin b.n → W →L[ℝ] ℝ),
      (∀ i w, ℓ i w = b.Q (rp w) i) ∧
      ∃ A : (W × (Fin b.m → ℝ)) ≃L[ℝ] E × (Fin b.n → ℝ),
        (∀ x, A x = bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M x) ∧
          ‖(A.symm : E × (Fin b.n → ℝ) →L[ℝ] W × (Fin b.m → ℝ))‖ ≤ C

variable {rp : W →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ)} {R : Realisation U0 T0 Q0 W E}
  {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {L : W →L[ℝ] E} {b : StripBorder d} {C : ℝ}

/-- A larger bound holds too. -/
theorem HasInverse.mono (h : HasInverse rp R L b C) {C' : ℝ} (hC : C ≤ C') :
    HasInverse rp R L b C' := by
  obtain ⟨hQ, hψ, ℓ, hℓ, A, hA, hAn⟩ := h
  exact ⟨hQ, hψ, ℓ, hℓ, A, hA, hAn.trans hC⟩

/-- The border frames the realised operator. -/
theorem HasInverse.isFraming [CompleteSpace W] [CompleteSpace E]
    (hrp : ∀ u : U0, rp (R.emb u) = u) (hR : R.Realises D L) (hL : L.IsFredholm)
    (h : HasInverse rp R L b C) : b.IsFraming D U0 T0 Q0 := by
  obtain ⟨hQ, hψ, ℓ, hℓ, A, hA, -⟩ := h
  refine (R.isFraming_iff hR hL b hψ hQ ℓ fun i u => by rw [hℓ, hrp]).2 ?_
  rw [show (⇑(bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M) :
    W × (Fin b.m → ℝ) → E × (Fin b.n → ℝ)) = ⇑A from funext fun x => (hA x).symm]
  exact A.bijective

/-- **Bounds over compact families.** -/
theorem exists_hasInverse_of_isCompact [CompleteSpace W] [CompleteSpace E] {P : Type*}
    [TopologicalSpace P] {K : Set P} (hK : IsCompact K) (hrp : ∀ u : U0, rp (R.emb u) = u)
    {D : P → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {L : P → W →L[ℝ] E}
    (hR : ∀ τ ∈ K, R.Realises (D τ) (L τ)) (hL : ∀ τ ∈ K, (L τ).IsFredholm)
    (hc : ContinuousOn L K) (hψ : ∀ j, b.ψ j ∈ T0) (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0)
    (hform : ∀ q ∈ Q0, ∃ ℓ : W →L[ℝ] ℝ, ∀ w, ℓ w = q (rp w))
    (hb : ∀ τ ∈ K, b.IsFraming (D τ) U0 T0 Q0) :
    ∃ C, ∀ τ ∈ K, HasInverse rp R (L τ) b C := by
  choose ℓ hℓ using fun i => hform _ (hQ i)
  have hbij : ∀ τ ∈ K,
      Function.Bijective (bordered (L τ) (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M) := fun τ hτ =>
    (R.isFraming_iff (hR τ hτ) (hL τ hτ) b hψ hQ ℓ fun i u => by rw [hℓ, hrp]).1 (hb τ hτ)
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_bijective hK
    ((continuous_bordered (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M).comp_continuousOn hc) hbij
  refine ⟨C, fun τ hτ => ?_⟩
  set B := bordered (L τ) (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M
  let A := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.2 (hbij τ hτ).1)
    (LinearMap.range_eq_top.2 (hbij τ hτ).2)
  refine ⟨hQ, hψ, ℓ, hℓ, A, fun x => rfl, ContinuousLinearMap.opNorm_le_bound _ hC0 fun y => ?_⟩
  have h := hC τ hτ (A.symm y)
  rwa [Function.comp_apply, show bordered (L τ) (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M (A.symm y) = y
    from A.apply_symm_apply y] at h

/-- The evaluations on the triangle are continuous. -/
theorem exists_clm_of_triangleForm {q : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hq : q ∈ triangleForms d) :
    ∃ ℓ : TriangleW d →L[ℝ] ℝ, ∀ w, ℓ w = q (rep w) := by
  obtain ⟨x, l, -, rfl⟩ := hq
  exact ⟨l.comp (triangleEval two_lt_four four_ne_top x), fun w => rfl⟩

/-- The evaluations on the strip are continuous. -/
theorem exists_clm_of_stripForm {q : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hq : q ∈ stripForms d) :
    ∃ ℓ : StripW d →L[ℝ] ℝ, ∀ w, ℓ w = q (rep w) := by
  obtain ⟨x, l, hx, rfl⟩ := hq
  exact ⟨(evalForm two_lt_four four_ne_top ⟨x, hx⟩ l).comp
    (stripEquiv (d := d) (p := 4)).toContinuousLinearMap,
    fun w => congrArg l (rep_eq_rep_stripEquiv w hx).symm⟩

end FarFloer.Signs
