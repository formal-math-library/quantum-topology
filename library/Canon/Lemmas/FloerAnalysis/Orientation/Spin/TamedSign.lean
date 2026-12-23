/-
Signs for tamed paths of almost complex structures, carried from the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ScalingFamily

/-!
# Signs for tamed paths

Between two straight subsets, scaling joins the operators for the complex structure to those for a
tamed path.  So a coherent orientation for the complex structure gives signs to the framings for
every tamed path.

## Main definitions

* `FloerAnalysis.Orientation.tamedSign`: the sign of a border for a tamed path.

## Main results

* `FloerAnalysis.Orientation.tamedSign_eq_of_path`: every path of scalings and deformations
  computes it.
* `FloerAnalysis.Orientation.tamedSign_transport`: it is transported along deformations.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton SeidelSmith

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The sign `ε` of the border `b` for the path `J`: that of a framing at the complex structure,
transported along the scaled paths. -/
def HasTamedSign (o : CoherentOrientation {complexPath d X} Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (b : StripBorder d) (ε : ℤ) : Prop :=
  ∃ f σ, f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d) ∧
    TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d) f b σ ∧
    ε = σ * o.sign φ (complexPath d X) r f

open Classical in
/-- The sign of a border for a tamed path, zero where there is none. -/
def tamedSign (o : CoherentOrientation {complexPath d X} Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (b : StripBorder d) : ℤ :=
  if h : ∃ ε, HasTamedSign o φ J r b ε then h.choose else 0

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {o : CoherentOrientation {complexPath d X} Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {f b b' : StripBorder d} {σ : ℤ}
  (hT : IsStraightPair (d := d) Tα Tβ)
include hT

section Fixed

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} (hJ : IsTamedPath Tα Tβ J)
  (hr : r.IsOver φ)
include hJ hr

/-- **Every framing at the complex structure computes the sign.** -/
theorem tamedSign_eq
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hσ : TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d)
      f b σ) :
    tamedSign o φ J r b = σ * o.sign φ (complexPath d X) r f := by
  have h : ∃ ε, HasTamedSign o φ J r b ε := ⟨_, f, σ, hf, hσ, rfl⟩
  rw [tamedSign, dif_pos h]
  obtain ⟨f', σ', hf', hσ', e⟩ := h.choose_spec
  have hlin := isLinearMap_scalingOperator hT hJ hr (left_mem_Icc.2 zero_le_one)
  rw [e, o.sign_mul_relSign φ (complexPath d X) r f f' rfl hr hf hf']
  rw [← scalingOperator_zero r J] at hf hf' ⊢
  have key := transportSign_change_left (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    hlin (g := f') hf' hf hσ
  have hc := relSign_comm (U0 := sectionSubmodule d) (T0 := targetSubmodule d) (Q0 := stripForms d)
    hlin (f := f) (g := f')
  rw [hσ'.eq_sign key, show relSign (scalingOperator r J 0) (stripSections d) (stripTargets d)
    (stripForms d) f f' = _ from hc]
  have e1 := Int.isUnit_iff.1 (isUnit_relSign (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) hlin hf' hf)
  rcases e1 with e1 | e1 <;> rw [e1] <;> ring

/-- The sign of a framing is `1` or `-1`. -/
theorem tamedSign_eq_one_or
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    tamedSign o φ J r b = 1 ∨ tamedSign o φ J r b = -1 := by
  obtain ⟨f, hf⟩ := hT.exists_framing hJ.complex.1 hJ.complex hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaled hT hJ hr f b
  rw [tamedSign_eq hT hJ hr hf hσ]
  have hu := TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun t ht => isLinearMap_scalingOperator hT hJ hr ht) hσ
    (by rw [scalingOperator_zero]; exact hf) (by rw [hJ.scalingOperator_one]; exact hb)
  rcases Int.isUnit_iff.1 hu with e | e <;>
    rcases o.sign_eq_one_or φ (complexPath d X) r f rfl hr hf with e' | e' <;> simp [e, e']

/-- **Two framings differ by their relative sign.** -/
theorem tamedSign_mul_relSign
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    tamedSign o φ J r b' = tamedSign o φ J r b *
      relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b b' := by
  obtain ⟨f, hf⟩ := hT.exists_framing hJ.complex.1 hJ.complex hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaled hT hJ hr f b
  have hlin := isLinearMap_scalingOperator hT hJ hr (right_mem_Icc.2 zero_le_one)
  rw [← hJ.scalingOperator_one r] at hb hb' ⊢
  have key := transportSign_change_right (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    hlin (g := b') hb hb' hσ
  rw [tamedSign_eq hT hJ hr hf key, tamedSign_eq hT hJ hr hf hσ]
  exact mul_right_comm _ _ _

end Fixed

variable {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : ℝ → StripRep d X}
  (hJr : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (J τ) ∧ (r τ).IsOver φ)
  (hJ : ContinuousOn J (Icc 0 1)) (hc : StripRep.IsContinuousFamily r (x : X) y)
include hJr hJ hc

/-- **Every path of scalings and deformations computes the sign.** -/
theorem tamedSign_eq_of_path {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1)) (h0 : γ 0 = (0, 0)) (h1 : γ 1 = (1, 1))
    (hf : f.IsFraming ((r 0).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb : b.IsFraming ((r 1).operator (J 1)) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun t => scalingOperator (r (γ t).1) (J (γ t).1) (γ t).2)
      (stripSections d) (stripTargets d) (stripForms d) f b σ) :
    tamedSign o φ (J 1) (r 1) b = σ * o.sign φ (complexPath d X) (r 0) f := by
  obtain ⟨hJ1, hr1⟩ := hJr 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨g, hg⟩ := hT.exists_framing hJ1.complex.1 hJ1.complex hr1
  obtain ⟨σ₁, h₁⟩ := exists_transportSign_scaled hT hJ1 hr1 g b
  obtain ⟨τ₀, hi⟩ := exists_transportSign_scalingFamily hT hJr hJ hc (γ := fun t => (t, 0))
    (by fun_prop) (fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩) f g
  have hz : ∀ τ, scalingOperator (r τ) (J τ) 0 = (r τ).operator (complexPath d X) := fun τ =>
    scalingOperator_zero (r τ) (J τ)
  rw [tamedSign_eq hT hJ1 hr1 hg h₁, o.sign_transport φ (fun _ => complexPath d X) r f g τ₀
    (fun τ hτ => ⟨rfl, (hJr τ hτ).2⟩) continuousOn_const hc hf hg
    (transportSign_congr (fun τ _ u _ => by simp only [hz]) hi), ← mul_assoc, mul_comm σ₁]
  refine congrArg (· * _) (Eq.symm ?_)
  have t₂ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := fun τ => scalingOperator (r τ) (J τ) 0) (D' := scalingOperator (r 1) (J 1))
    (isLinearMap_scalingOperator hT hJ1 hr1 (left_mem_Icc.2 zero_le_one)) rfl
    (by rw [hz]; exact hg) hi h₁
  refine transportSign_eq_of_scalingPaths hT hJr hJ hc hγ
    (δ := fun t => if t ≤ 1 / 2 then (2 * t, (0 : ℝ)) else (1, 2 * t - 1))
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun t ht => by subst ht; norm_num).continuousOn hγm (fun t ht => ?_)
    (by rw [h0]; norm_num) (by rw [h1]; norm_num) (by rw [h0, hz]; exact hf)
    (by rw [h1, hJ1.scalingOperator_one]; exact hb) hσ
    (transportSign_congr (fun t _ u _ => by split <;> rfl) t₂)
  dsimp only
  split
  · exact ⟨⟨by linarith [ht.1], by linarith⟩, le_rfl, zero_le_one⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, by linarith, by linarith [ht.2]⟩

/-- **The sign is transported along deformations** of the path and of the representative. -/
theorem tamedSign_transport
    (hb : b.IsFraming ((r 0).operator (J 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming ((r 1).operator (J 1)) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun τ => (r τ).operator (J τ)) (stripSections d) (stripTargets d)
      (stripForms d) b b' σ) :
    tamedSign o φ (J 1) (r 1) b' = σ * tamedSign o φ (J 0) (r 0) b := by
  obtain ⟨hJ0, hr0⟩ := hJr 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨f, hf⟩ := hT.exists_framing hJ0.complex.1 hJ0.complex hr0
  obtain ⟨σ₀, h₀⟩ := exists_transportSign_scaled hT hJ0 hr0 f b
  have hσ' : TransportSign (fun τ => scalingOperator (r τ) (J τ) 1) (stripSections d)
      (stripTargets d) (stripForms d) b b' σ :=
    transportSign_congr (fun τ hτ u _ => by rw [(hJr τ hτ).1.scalingOperator_one]) hσ
  have t₁ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := scalingOperator (r 0) (J 0)) (D' := fun τ => scalingOperator (r τ) (J τ) 1)
    (isLinearMap_scalingOperator hT hJ0 hr0 (right_mem_Icc.2 zero_le_one)) rfl
    (by rw [hJ0.scalingOperator_one]; exact hb) h₀ hσ'
  rw [tamedSign_eq hT hJ0 hr0 hf h₀, tamedSign_eq_of_path hT hJr hJ hc
    (γ := fun t => if t ≤ 1 / 2 then ((0 : ℝ), 2 * t) else (2 * t - 1, 1))
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun t ht => by subst ht; norm_num).continuousOn
    (fun t ht => by
      dsimp only
      split
      · exact ⟨⟨le_rfl, zero_le_one⟩, by linarith [ht.1], by linarith⟩
      · exact ⟨⟨by linarith, by linarith [ht.2]⟩, zero_le_one, le_rfl⟩)
    (by norm_num) (by norm_num) hf hb'
    (transportSign_congr (fun t _ u _ => by split <;> rfl) t₁)]
  ring

end FloerAnalysis.Orientation
