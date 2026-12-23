/-
Signs at the complex structure, carried back from a tamed path of almost complex structures.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ScalingFamily

/-!
# Signs at the complex structure

Between two straight subsets, scaling a tamed path `J` joins the operators for the complex
structure to those for `J`.  So a coherent orientation for `J` gives signs to the framings at the
complex structure.

## Main definitions

* `FloerAnalysis.Orientation.unscaledSign`: the sign of a border at the complex structure.

## Main results

* `FloerAnalysis.Orientation.unscaledSign_eq_of_path`: every path of scalings and deformations
  computes it.
* `FloerAnalysis.Orientation.unscaledSign_transport`: it is transported along deformations.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The sign `ε` of the border `f` at the complex structure: that of a framing for `J`, carried
back along the scaled paths. -/
def HasUnscaledSign (o : CoherentOrientation {J} Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X) (f : StripBorder d) (ε : ℤ) : Prop :=
  ∃ b σ, b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
    TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d) f b σ ∧
    ε = σ * o.sign φ J r b

open Classical in
/-- The sign of a border at the complex structure, zero where there is none. -/
def unscaledSign (o : CoherentOrientation {J} Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X) (f : StripBorder d) : ℤ :=
  if h : ∃ ε, HasUnscaledSign o φ r f ε then h.choose else 0

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {o : CoherentOrientation {J} Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {f f' b : StripBorder d} {σ τ : ℤ}
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
include hT hJ

/-- **A scaled family** of representatives gives a norm continuous family of realised Fredholm
operators. -/
theorem realises_scalingOperator {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {r : ℝ → StripRep d X} (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r (x : X) y) {γ : P → ℝ × ℝ} (hγ : ContinuousOn γ K)
    (hγm : MapsTo γ K (Icc 0 1 ×ˢ Icc 0 1)) :
    (∀ p ∈ K, (realisation d).Realises (scalingOperator (r (γ p).1) J (γ p).2)
        (TR.linOperator (lead (r (γ p).1) (Scaling.scaledPath (fun _ _ => (γ p).2) J))
          (r (γ p).1).potential) ∧
      (TR.linOperator (lead (r (γ p).1) (Scaling.scaledPath (fun _ _ => (γ p).2) J))
        (r (γ p).1).potential : StripW d →L[ℝ] StripE d).IsFredholm) ∧
    ContinuousOn (fun p => (TR.linOperator
      (lead (r (γ p).1) (Scaling.scaledPath (fun _ _ => (γ p).2) J)) (r (γ p).1).potential :
        StripW d →L[ℝ] StripE d)) K :=
  realises_scalingFamily hT (fun τ hτ => ⟨hJ, hr τ hτ⟩) continuousOn_const hc hK hγ hγm

/-- **Transported signs exist** along every path of scalings and deformations. -/
theorem exists_transportSign_scalingOperator {r : ℝ → StripRep d X}
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r (x : X) y) {γ : ℝ → ℝ × ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1))
    (f b : StripBorder d) :
    ∃ σ : ℤ, TransportSign (fun t => scalingOperator (r (γ t).1) J (γ t).2) (stripSections d)
      (stripTargets d) (stripForms d) f b σ :=
  exists_transportSign_scalingFamily hT (fun τ hτ => ⟨hJ, hr τ hτ⟩) continuousOn_const hc hγ hγm f b

section Fixed

variable {r : StripRep d X} (hr : r.IsOver φ)
include hr

/-- **Every framing for the path computes the sign.** -/
theorem unscaledSign_eq
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d)
      f b σ) :
    unscaledSign o φ r f = σ * o.sign φ J r b := by
  have h : ∃ ε, HasUnscaledSign o φ r f ε := ⟨_, b, σ, hb, hσ, rfl⟩
  rw [unscaledSign, dif_pos h]
  obtain ⟨b', σ', hb', hσ', e⟩ := h.choose_spec
  have hlin := isLinearMap_scalingOperator hT hJ hr (right_mem_Icc.2 zero_le_one)
  rw [e, o.sign_mul_relSign φ J r b b' rfl hr hb hb']
  rw [← hJ.scalingOperator_one r] at hb hb' ⊢
  have key := transportSign_change_right (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    hlin (g := b') hb hb' hσ
  rw [show σ' = σ * relSign (scalingOperator r J 1) (stripSections d) (stripTargets d)
    (stripForms d) b b' from hσ'.eq_sign key]
  have e1 := Int.isUnit_iff.1 (isUnit_relSign (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) hlin hb hb')
  rcases e1 with e1 | e1 <;> simp [show relSign (scalingOperator r J 1) (stripSections d)
    (stripTargets d) (stripForms d) b b' = _ from e1]

/-- The sign of a framing is `1` or `-1`. -/
theorem unscaledSign_eq_one_or
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    unscaledSign o φ r f = 1 ∨ unscaledSign o φ r f = -1 := by
  obtain ⟨b, hb⟩ := hT.exists_framing hJ.complex.1 hJ hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaled hT hJ hr f b
  rw [unscaledSign_eq hT hJ hr hb hσ]
  have hu := TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun t ht => isLinearMap_scalingOperator hT hJ hr ht) hσ
    (by rw [scalingOperator_zero]; exact hf) (by rw [hJ.scalingOperator_one]; exact hb)
  rcases Int.isUnit_iff.1 hu with e | e <;>
    rcases o.sign_eq_one_or φ J r b rfl hr hb with e' | e' <;> simp [e, e']

/-- **Two framings differ by their relative sign.** -/
theorem unscaledSign_mul_relSign
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hf' : f'.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    unscaledSign o φ r f' = unscaledSign o φ r f * relSign (r.operator (complexPath d X))
      (stripSections d) (stripTargets d) (stripForms d) f f' := by
  obtain ⟨b, hb⟩ := hT.exists_framing hJ.complex.1 hJ hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaled hT hJ hr f b
  have hlin := isLinearMap_scalingOperator hT hJ hr (left_mem_Icc.2 zero_le_one)
  rw [← scalingOperator_zero r J] at hf hf' ⊢
  have key := transportSign_change_left (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    hlin (g := f') hf' hf hσ
  rw [unscaledSign_eq hT hJ hr hb key, unscaledSign_eq hT hJ hr hb hσ]
  have hu := relSign_comm (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (Q0 := stripForms d) hlin (f := f') (g := f)
  rw [show relSign (scalingOperator r J 0) (stripSections d) (stripTargets d) (stripForms d)
    f f' = _ from hu.symm]
  exact (mul_assoc _ _ _).trans (mul_comm _ _)

end Fixed

variable {r : ℝ → StripRep d X} (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
  (hc : StripRep.IsContinuousFamily r (x : X) y)
include hr hc

/-- Two paths of scalings and deformations with the same ends transport signs alike. -/
theorem transportSign_eq_of_paths {γ δ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hδ : ContinuousOn δ (Icc 0 1)) (hγm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1))
    (hδm : MapsTo δ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1)) (h0 : γ 0 = δ 0) (h1 : γ 1 = δ 1)
    (hf : f.IsFraming (scalingOperator (r (γ 0).1) J (γ 0).2) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb : b.IsFraming (scalingOperator (r (γ 1).1) J (γ 1).2) (stripSections d) (stripTargets d)
      (stripForms d))
    (hσ : TransportSign (fun t => scalingOperator (r (γ t).1) J (γ t).2) (stripSections d)
      (stripTargets d) (stripForms d) f b σ)
    (hτ : TransportSign (fun t => scalingOperator (r (δ t).1) J (δ t).2) (stripSections d)
      (stripTargets d) (stripForms d) f b τ) : σ = τ :=
  transportSign_eq_of_scalingPaths hT (fun τ hτ => ⟨hJ, hr τ hτ⟩) continuousOn_const hc hγ hδ hγm
    hδm h0 h1 hf hb hσ hτ

/-- **Every path of scalings and deformations computes the sign.** -/
theorem unscaledSign_eq_of_path {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1)) (h0 : γ 0 = (0, 0)) (h1 : γ 1 = (1, 1))
    (hf : f.IsFraming ((r 0).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb : b.IsFraming ((r 1).operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun t => scalingOperator (r (γ t).1) J (γ t).2) (stripSections d)
      (stripTargets d) (stripForms d) f b σ) :
    unscaledSign o φ (r 0) f = σ * o.sign φ J (r 1) b := by
  have hr0 := hr 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨g, hg⟩ := hT.exists_framing hJ.complex.1 hJ hr0
  obtain ⟨σ₀, h₀⟩ := exists_transportSign_scaled hT hJ hr0 f g
  obtain ⟨τ₁, hi⟩ := exists_transportSign_scalingOperator hT hJ hr hc
    (γ := fun t => (t, 1)) (by fun_prop) (fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩) g b
  have hone : ∀ τ, scalingOperator (r τ) J 1 = (r τ).operator J := fun τ =>
    hJ.scalingOperator_one (r τ)
  have hi' : TransportSign (fun τ => (r τ).operator J) (stripSections d) (stripTargets d)
      (stripForms d) g b τ₁ := transportSign_congr (fun τ _ u _ => by simp only [hone]) hi
  rw [unscaledSign_eq hT hJ hr0 hg h₀, o.sign_transport φ (fun _ => J) r g b τ₁
    (fun τ hτ => ⟨rfl, hr τ hτ⟩) continuousOn_const hc hg hb hi', ← mul_assoc]
  have hlin : IsLinearMap ℝ fun u : sectionSubmodule d => scalingOperator (r 0) J 1 u :=
    isLinearMap_scalingOperator hT hJ hr0 (right_mem_Icc.2 zero_le_one)
  have t₂ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := scalingOperator (r 0) J) (D' := fun τ => scalingOperator (r τ) J 1) hlin rfl
    (by rw [hone]; exact hg) h₀ hi
  let δ : ℝ → ℝ × ℝ := fun t => if t ≤ 1 / 2 then ((0 : ℝ), 2 * t) else (2 * t - 1, 1)
  have hδ : ContinuousOn δ (Icc 0 1) := (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const fun t ht => by
      subst ht
      norm_num).continuousOn
  have hδm : MapsTo δ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun t ht => by
    simp only [δ]
    split
    · exact ⟨⟨le_rfl, zero_le_one⟩, by linarith [ht.1], by linarith⟩
    · exact ⟨⟨by linarith, by linarith [ht.2]⟩, zero_le_one, le_rfl⟩
  have key : σ = σ₀ * τ₁ := transportSign_eq_of_paths hT hJ hr hc hγ hδ hγm hδm
    (by rw [h0]; norm_num [δ]) (by rw [h1]; norm_num [δ])
    (by rw [h0, scalingOperator_zero]; exact hf) (by rw [h1, hone]; exact hb) hσ
    (transportSign_congr (fun t _ u _ => by simp only [δ]; split <;> rfl) t₂)
  have hu := Int.isUnit_iff.1 (TransportSign.isUnit (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) (fun τ hτ => isLinearMap_scalingOperator hT hJ (hr τ hτ)
      (right_mem_Icc.2 zero_le_one)) hi (by rw [hone]; exact hg) (by rw [hone]; exact hb))
  rw [key]
  rcases hu with e | e <;> simp [e]

/-- **The sign is transported along deformations of the representative.** -/
theorem unscaledSign_transport
    (hf : f.IsFraming ((r 0).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hf' : f'.IsFraming ((r 1).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hσ : TransportSign (fun τ => (r τ).operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d) f f' σ) :
    unscaledSign o φ (r 1) f' = σ * unscaledSign o φ (r 0) f := by
  have hr1 := hr 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨b, hb⟩ := hT.exists_framing hJ.complex.1 hJ hr1
  obtain ⟨σ₁, h₁⟩ := exists_transportSign_scaled hT hJ hr1 f' b
  have hz : ∀ τ, scalingOperator (r τ) J 0 = (r τ).operator (complexPath d X) := fun τ =>
    scalingOperator_zero (r τ) J
  have hσ' : TransportSign (fun τ => scalingOperator (r τ) J 0) (stripSections d)
      (stripTargets d) (stripForms d) f f' σ :=
    transportSign_congr (fun τ _ u _ => by rw [hz]) hσ
  have t₁ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := fun τ => scalingOperator (r τ) J 0) (D' := scalingOperator (r 1) J)
    (isLinearMap_scalingOperator hT hJ hr1 (left_mem_Icc.2 zero_le_one)) rfl
    (by rw [hz]; exact hf') hσ' h₁
  have hu := Int.isUnit_iff.1 (TransportSign.isUnit (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) (fun τ hτ => isLinearMap_scalingOperator hT hJ (hr τ hτ)
      (left_mem_Icc.2 zero_le_one)) hσ' (by rw [hz]; exact hf) (by rw [hz]; exact hf'))
  rw [unscaledSign_eq hT hJ hr1 hb h₁, unscaledSign_eq_of_path hT hJ hr hc
    (γ := fun t => if t ≤ 1 / 2 then (2 * t, (0 : ℝ)) else (1, 2 * t - 1))
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun t ht => by subst ht; norm_num).continuousOn
    (fun t ht => by
      dsimp only
      split
      · exact ⟨⟨by linarith [ht.1], by linarith⟩, le_rfl, zero_le_one⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, by linarith, by linarith [ht.2]⟩)
    (by norm_num) (by norm_num) hf hb
    (transportSign_congr (fun t _ u _ => by split <;> rfl) t₁)]
  rcases hu with e | e <;> simp [e]

end FloerAnalysis.Orientation
