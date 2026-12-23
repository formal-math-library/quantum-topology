/-
Signs of the framings of the operators for tamed paths, transported from the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.TransportChange
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends

/-!
# Orientations for tamed paths

Scaling a tamed path to the complex structure joins its operators to ones that are oriented in a
gauge, so it orients them.  This orientation changes by relative signs and, given that it does so
at the complex structure, by transported signs along deformations.

## Main definitions

* `FloerAnalysis.Orientation.scalingOperator`: the operators of the scaled paths.
* `FloerAnalysis.Orientation.orientationSign`: the transported sign of a border.

## Main results

* `FloerAnalysis.Orientation.orientationSign_eq`: every gauge and border computes it.
* `FloerAnalysis.Orientation.orientationSign_transport`: it is transported along deformations.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operators of the paths scaled towards the complex structure. -/
abbrev scalingOperator (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ :=
  fun t => r.operator (Scaling.scaledPath (fun _ _ => t) J)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b b' f : StripBorder d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The scaled paths start at the complex structure. -/
theorem scalingOperator_zero (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    scalingOperator r J 0 = r.operator (complexPath d X) := by
  rw [scalingOperator, scaledPath_zero]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The operator of a tamed path scaled by one is its operator. -/
theorem IsTamedPath.scalingOperator_one (hJ : IsTamedPath Tα Tβ J) (r : StripRep d X) :
    scalingOperator r J 1 = r.operator J := by
  funext ξ p
  simp only [scalingOperator, StripRep.operator]
  split
  · next hp =>
    obtain ⟨β, hβ, -⟩ := hJ.exists_form (r.map p)
    have h := hβ p.1 hp.1
    rw [show Scaling.scaledPath (fun _ _ => (1 : ℝ)) J p.1 (r.map p) = J p.1 (r.map p) from
      Scaling.scaleToI_one h.sq (h.isUnit (right_mem_Icc.2 zero_le_one)).1]
  · rfl

/-- The sign of the border `b`: that of a framing at the complex structure, transported along
the scaled paths. -/
def HasOrientationSign (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (F : FramedTori (d := d) Tα Tβ) (x y : X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (b : StripBorder d) (ε : ℤ) : Prop :=
  ∃ k G f σ, IsGauge F r x y k G ∧
    f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d) (stripForms d) ∧
    TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d) f b σ ∧
    ε = σ * gaugeSign sgn F r x y k G f

open Classical in
/-- The transported sign, zero where there is none. -/
def orientationSign (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (F : FramedTori (d := d) Tα Tβ) (x y : X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (b : StripBorder d) : ℤ :=
  if h : ∃ ε, HasOrientationSign sgn F x y J r b ε then h.choose else 0

variable (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
include hJ hF hr

omit hF hr in
/-- The complex structure is tamed. -/
theorem IsTamedPath.complex : IsTamedPath Tα Tβ (complexPath d X) :=
  scaledPath_zero (d := d) J ▸ hJ.scaled (left_mem_Icc.2 zero_le_one)

/-- The scaled operators are realised. -/
theorem scalingOperator_realises {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLinearMap ℝ fun u : sectionSubmodule d => scalingOperator r J t u :=
  ((hJ.scaled ht).realises two_lt_four four_ne_top hF hr).isLinearMap

/-- Scaling transports every border. -/
theorem exists_transportSign_scaling (f b : StripBorder d) :
    ∃ σ : ℤ, TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d)
      f b σ := by
  obtain ⟨h, hc⟩ := realises_scaled_family (r := fun _ => r) (J := fun _ : ℝ => J) (c := fun t => t)
    (g := fun _ : ℝ => (0 : ℝ)) (K := Icc (0 : ℝ) 1) hF isCompact_Icc continuousOn_const
    (fun _ _ => hJ) continuousOn_id (mapsTo_id _) continuousOn_const
    (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr) (isContinuousFamily_const hr)
  exact (realisation d).exists_transportSign (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) hc
    f b

variable (hsgn : IsModelSigns sgn)
include hsgn

/-- **Every gauge and every framing at the complex structure computes the sign.** -/
theorem orientationSign_eq (hG : IsGauge F r x y k G)
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) {σ : ℤ}
    (hσ : TransportSign (scalingOperator r J) (stripSections d) (stripTargets d) (stripForms d)
      f b σ) :
    orientationSign sgn F x y J r b = σ * gaugeSign sgn F r x y k G f := by
  have h : ∃ ε, HasOrientationSign sgn F x y J r b ε := ⟨_, k, G, f, σ, hG, hf, hσ, rfl⟩
  rw [orientationSign, dif_pos h]
  obtain ⟨k', G', f', σ', hG', hf', hσ', e⟩ := h.choose_spec
  rw [e]
  have hI := hJ.complex
  have hlin := (hI.realises two_lt_four four_ne_top hF hr).isLinearMap
  rw [gaugeSign_eq_gaugeSign hI hF hr hsgn hG hG' hf',
    gaugeSign_mul_relSign hI hF hr hsgn hG hf hf']
  have h0 := scalingOperator_zero r J
  have key := transportSign_change_left (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (scalingOperator_realises hJ hF hr (left_mem_Icc.2 zero_le_one)) (g := f')
    (by rw [h0]; exact hf') (by rw [h0]; exact hf) hσ
  rw [h0] at key
  have hs' : σ' = relSign (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d) f f' * σ :=
    (hσ'.eq_sign key).trans (congrArg (· * σ) (relSign_comm (U0 := sectionSubmodule d)
      (T0 := targetSubmodule d) hlin (f := f') (g := f)))
  have e1 : relSign (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d) f f' = 1 ∨ relSign (r.operator (complexPath d X)) (stripSections d)
        (stripTargets d) (stripForms d) f f' = -1 :=
    Int.isUnit_iff.1
      (isUnit_relSign (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin hf hf')
  rw [hs']
  rcases e1 with e1 | e1 <;> simp [e1]

/-- The sign of a framing is `1` or `-1`. -/
theorem orientationSign_eq_one_or
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    orientationSign sgn F x y J r b = 1 ∨ orientationSign sgn F x y J r b = -1 := by
  have hI := hJ.complex
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  rw [orientationSign_eq hJ hF hr hsgn hG hf hσ]
  have hu := TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun t ht => scalingOperator_realises hJ hF hr ht) hσ
    (by rw [scalingOperator_zero]; exact hf) (by rw [hJ.scalingOperator_one]; exact hb)
  rcases Int.isUnit_iff.1 hu with e | e <;>
    rcases gaugeSign_eq_one_or hI hF hr hsgn hG hf with e' | e' <;> simp [e, e']

/-- **Two framings differ by their relative sign.** -/
theorem orientationSign_mul_relSign
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    orientationSign sgn F x y J r b' = orientationSign sgn F x y J r b *
      relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b b' := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨f, hf⟩ := (hJ.complex).exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  have h1 := hJ.scalingOperator_one r
  have key := transportSign_change_right (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (scalingOperator_realises hJ hF hr (right_mem_Icc.2 zero_le_one)) (f₁ := b) (g := b')
    (by rw [h1]; exact hb) (by rw [h1]; exact hb') hσ
  rw [orientationSign_eq hJ hF hr hsgn hG hf key, orientationSign_eq hJ hF hr hsgn hG hf hσ, h1]
  exact mul_right_comm σ _ _

omit hJ hr in
/-- **The sign is transported along deformations**, if it is at the complex structure. -/
theorem orientationSign_transport {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r : ℝ → StripRep d X} (hJr : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (J τ) ∧ (r τ).IsOver φ)
    (hJc : ContinuousOn J (Icc 0 1)) (hc : StripRep.IsContinuousFamily r x y)
    (hbase : ∀ k₀ k₁ G₀ G₁ (f g : StripBorder d) σ, IsGauge F (r 0) x y k₀ G₀ →
      IsGauge F (r 1) x y k₁ G₁ →
      f.IsFraming ((r 0).operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) →
      g.IsFraming ((r 1).operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) →
      TransportSign (fun τ => (r τ).operator (complexPath d X)) (stripSections d) (stripTargets d)
          (stripForms d) f g σ →
        gaugeSign sgn F (r 1) x y k₁ G₁ g = σ * gaugeSign sgn F (r 0) x y k₀ G₀ f)
    (hb : b.IsFraming ((r 0).operator (J 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming ((r 1).operator (J 1)) (stripSections d) (stripTargets d) (stripForms d))
    {σ : ℤ} (hσ : TransportSign (fun τ => (r τ).operator (J τ)) (stripSections d) (stripTargets d)
      (stripForms d) b b' σ) :
    orientationSign sgn F x y (J 1) (r 1) b' = σ * orientationSign sgn F x y (J 0) (r 0) b := by
  obtain ⟨hJ0, hr0⟩ := hJr 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hJ1, hr1⟩ := hJr 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨k₀, G₀, hG₀, -⟩ := exists_gauge hF hr0
  obtain ⟨k₁, G₁, hG₁, -⟩ := exists_gauge hF hr1
  have hI := hJ0.complex
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr0
  obtain ⟨g, hg⟩ := hI.exists_framing hF hr1
  obtain ⟨σ₀, h₀⟩ := exists_transportSign_scaling hJ0 hF hr0 f b
  obtain ⟨σ₁, h₁⟩ := exists_transportSign_scaling hJ1 hF hr1 g b'
  obtain ⟨τi, hi⟩ := exists_transportSign_of_tamed (J := fun _ => complexPath d X) hF
    (fun τ hτ => ⟨hI, (hJr τ hτ).2⟩) continuousOn_const hc f g
  rw [orientationSign_eq hJ0 hF hr0 hsgn hG₀ hf h₀, orientationSign_eq hJ1 hF hr1 hsgn hG₁ hg h₁,
    hbase k₀ k₁ G₀ G₁ f g τi hG₀ hG₁ hf hg hi]
  -- the square of the parameters
  let D : ℝ × ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ := fun z =>
    scalingOperator (r z.1) (J z.1) z.2
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  obtain ⟨hD, hDc⟩ := realises_scaled_family (r := r) (J := fun z : ℝ × ℝ => J z.1)
    (c := fun z => z.2) (g := fun z => z.1) (K := K) hF (isCompact_Icc.prod isCompact_Icc)
    (hJc.comp continuousOn_fst fun _ hz => hz.1) (fun z hz => (hJr _ hz.1).1) continuousOn_snd
    (fun _ hz => hz.2) continuousOn_fst (fun _ hz => hz.1) (fun τ hτ => (hJr τ hτ).2) hc
  have hlin : ∀ z ∈ K, IsLinearMap ℝ fun u : sectionSubmodule d => D z u :=
    fun z hz => (hD z hz).1.isLinearMap
  have h00 : ∀ τ, D (τ, 0) = (r τ).operator (complexPath d X) := fun τ =>
    scalingOperator_zero (r τ) (J τ)
  have h11 : ∀ τ ∈ Icc (0 : ℝ) 1, D (τ, 1) = (r τ).operator (J τ) := fun τ hτ =>
    (hJr τ hτ).1.scalingOperator_one (r τ)
  have hσ' : TransportSign (fun τ => D (τ, 1)) (stripSections d) (stripTargets d) (stripForms d)
      b b' σ := transportSign_congr (fun τ hτ u _ => by rw [h11 τ hτ]) hσ
  have hi' : TransportSign (fun τ => D (τ, 0)) (stripSections d) (stripTargets d) (stripForms d)
      f g τi := transportSign_congr (fun τ _ u _ => by rw [h00]) hi
  have hm : ∀ {γ γ' : ℝ → ℝ × ℝ}, MapsTo γ (Icc 0 1) K → MapsTo γ' (Icc 0 1) K →
      MapsTo (fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)) (Icc 0 1) K :=
    fun hγ hγ' t ht => by
      dsimp only
      split
      · exact hγ ⟨by linarith [ht.1], by linarith⟩
      · exact hγ' ⟨by linarith, by linarith [ht.2]⟩
  have hp : ∀ {γ γ' : ℝ → ℝ × ℝ}, Continuous γ → Continuous γ' → γ 1 = γ' 0 →
      ContinuousOn (fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)) (Icc 0 1) :=
    fun hγ hγ' e => (Continuous.if_le (hγ.comp (by fun_prop)) (hγ'.comp (by fun_prop))
      continuous_id continuous_const fun t ht => by
        subst ht
        norm_num [e]).continuousOn
  have t₁ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := fun t => D (0, t)) (D' := fun τ => D (τ, 1)) (hlin (0, 1) (by simp [K])) rfl
    (by rw [h11 0 (left_mem_Icc.2 zero_le_one)]; exact hb) h₀ hσ'
  have t₂ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := fun τ => D (τ, 0)) (D' := fun t => D (1, t)) (hlin (1, 0) (by simp [K])) rfl
    (by rw [h00]; exact hg) hi' h₁
  have key : σ₀ * σ = τi * σ₁ := (realisation d).transportSign_eq_of_convex
    ((convex_Icc _ _).prod (convex_Icc _ _)) (D := D) (fun z hz => (hD z hz).1)
    (fun z hz => (hD z hz).2) hDc
    (γ₀ := fun t => if t ≤ 1 / 2 then ((0 : ℝ), 2 * t) else (2 * t - 1, 1))
    (γ₁ := fun t => if t ≤ 1 / 2 then (2 * t, (0 : ℝ)) else (1, 2 * t - 1))
    (hp (γ := fun t => ((0 : ℝ), t)) (γ' := fun t => (t, 1)) (by fun_prop) (by fun_prop) rfl)
    (hp (γ := fun t => (t, (0 : ℝ))) (γ' := fun t => ((1 : ℝ), t)) (by fun_prop) (by fun_prop) rfl)
    (hm (γ := fun t => ((0 : ℝ), t)) (γ' := fun t => (t, 1))
      (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩) fun t ht => ⟨ht, ⟨zero_le_one, le_rfl⟩⟩)
    (hm (γ := fun t => (t, (0 : ℝ))) (γ' := fun t => ((1 : ℝ), t))
      (fun t ht => ⟨ht, ⟨le_rfl, zero_le_one⟩⟩) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩)
    (by norm_num) (by norm_num) (f0 := f) (f1 := b') (by norm_num [h00]; exact hf)
    (by norm_num [h11 1 (right_mem_Icc.2 zero_le_one)]; exact hb')
    (transportSign_congr (fun t _ u _ => by simp only [D]; split <;> rfl) t₁)
    (transportSign_congr (fun t _ u _ => by simp only [D]; split <;> rfl) t₂)
  have hu := TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun t ht => scalingOperator_realises hJ1 hF hr1 ht) h₁
    (by rw [scalingOperator_zero]; exact hg) (by rw [hJ1.scalingOperator_one]; exact hb')
  rcases Int.isUnit_iff.1 hu with e | e <;> rw [e] at key ⊢ <;> linear_combination
    -(gaugeSign sgn F (r 0) x y k₀ G₀ f) * key

end FloerAnalysis.Orientation
