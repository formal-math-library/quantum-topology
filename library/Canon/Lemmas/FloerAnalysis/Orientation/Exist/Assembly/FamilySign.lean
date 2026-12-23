/-
Orientations of the operators of tamed joinings.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.TimeFamily
import Canon.Lemmas.FloerAnalysis.TR.PathFamily

/-!
# Orientations along tamed joinings

A coherent system of orientations for paths that contain the complex structure orients the
operator of every tamed joining `K`: scaling all the paths `K t` at once joins it to the operator
of the complex structure.  The orientation so obtained is independent of the choices, is
transported along deformations of the representative, and for a joining constant in time is the
orientation of its path.

## Main definitions

* `FloerAnalysis.Orientation.familyScaling`: the operators of the scaled joinings.
* `FloerAnalysis.Orientation.familySign`: the sign of a border for the operator of a joining.

## Main results

* `FloerAnalysis.Orientation.familySign_eq_of_path`: every path of scalings and deformations
  computes it.
* `FloerAnalysis.Orientation.familySign_transport`: it is transported along deformations.
* `FloerAnalysis.Orientation.familySign_const`: constant joinings have the orientation of the
  system.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operators of the joinings scaled towards the complex structure, all times at once. -/
def familyScaling (r : StripRep d X) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : ℝ) :
    (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ :=
  fieldOperator (familyLead r fun t => Scaling.scaledPath (fun _ _ => c) (K t)) r.potential

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Scaled by zero the operator is the one of the complex structure. -/
theorem familyScaling_zero (r : StripRep d X) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    familyScaling r K 0 = r.operator (complexPath d X) := by
  simp only [familyScaling, scaledPath_zero]
  exact fieldOperator_familyLead_const r _

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}

/-- The sign of the border `b`: that of a framing at the complex structure, transported along the
scalings of the joining. -/
def HasFamilySign (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (b : StripBorder d) (ε : ℤ) : Prop :=
  ∃ f σ, f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d) ∧
    TransportSign (familyScaling r K) (stripSections d) (stripTargets d) (stripForms d) f b σ ∧
    ε = σ * o.sign φ (complexPath d X) r f

open Classical in
/-- The sign of a border for the operator of a joining, zero where there is none. -/
def familySign (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (b : StripBorder d) : ℤ :=
  if h : ∃ ε, HasFamilySign o φ r K b ε then h.choose else 0

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}
  {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {b b' f : StripBorder d} {σ : ℤ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Scaled by one the operator is the one of the joining. -/
theorem IsTamedJoining.familyScaling_one (hK : IsTamedJoining Tα Tβ K T) (r : StripRep d X) :
    familyScaling r K 1 = fieldOperator (familyLead r K) r.potential := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · simp only [familyScaling, fieldOperator_apply _ _ ξ hp, hK.familyLead_scaled_one r hp]
  · simp only [familyScaling, fieldOperator_of_notMem _ _ ξ hp]

/-- **Transported signs exist** along every path of scalings and deformations. -/
theorem IsTamedJoining.exists_transportSign (hK : IsTamedJoining Tα Tβ K T)
    (hF : F.ExtendsLocally) {r : ℝ → StripRep d X} (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r (x : X) y) {γ : ℝ → ℝ × ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1))
    (f b : StripBorder d) :
    ∃ σ : ℤ, TransportSign (fun t => familyScaling (r (γ t).1) K (γ t).2) (stripSections d)
      (stripTargets d) (stripForms d) f b σ := by
  obtain ⟨h, hL⟩ := hK.realises_scaled_family (S := Icc (0 : ℝ) 1) (c := fun t => (γ t).2)
    (g := fun t => (γ t).1) hF isCompact_Icc (continuous_snd.comp_continuousOn hγ)
    (fun t ht => (hγm ht).2) (continuous_fst.comp_continuousOn hγ) (fun t ht => (hγm ht).1) hr hc
  exact (realisation d).exists_transportSign (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) hL
    f b

variable (hI : complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally) (hK : IsTamedJoining Tα Tβ K T)
include hI hF hK

section Fixed

variable {r : StripRep d X} (hr : r.IsOver φ)
include hr

omit hI in
/-- The scaled operators are linear. -/
theorem IsTamedJoining.isLinearMap_familyScaling {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsLinearMap ℝ fun u : sectionSubmodule d => familyScaling r K c u :=
  ((hK.scaled hc).realises two_lt_four four_ne_top hF hr).isLinearMap

/-- **Every framing at the complex structure computes the sign.** -/
theorem familySign_eq
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hσ : TransportSign (familyScaling r K) (stripSections d) (stripTargets d) (stripForms d)
      f b σ) :
    familySign o φ r K b = σ * o.sign φ (complexPath d X) r f := by
  have h : ∃ ε, HasFamilySign o φ r K b ε := ⟨_, f, σ, hf, hσ, rfl⟩
  rw [familySign, dif_pos h]
  obtain ⟨f', σ', hf', hσ', e⟩ := h.choose_spec
  have hlin := hK.isLinearMap_familyScaling hF hr (left_mem_Icc.2 zero_le_one)
  rw [e, o.sign_mul_relSign φ _ r f f' hI hr hf hf']
  rw [← familyScaling_zero r K] at hf hf' ⊢
  have key := transportSign_change_left (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    hlin (g := f') hf' hf hσ
  rw [show σ' = relSign (familyScaling r K 0) (stripSections d) (stripTargets d) (stripForms d)
    f' f * σ from hσ'.eq_sign key]
  have hu : relSign (familyScaling r K 0) (stripSections d) (stripTargets d) (stripForms d)
      f f' = relSign (familyScaling r K 0) (stripSections d) (stripTargets d) (stripForms d)
      f' f := relSign_comm (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin
  have e1 : relSign (familyScaling r K 0) (stripSections d) (stripTargets d) (stripForms d)
      f' f = 1 ∨ relSign (familyScaling r K 0) (stripSections d) (stripTargets d) (stripForms d)
      f' f = -1 :=
    Int.isUnit_iff.1 (isUnit_relSign (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hlin
      hf' hf)
  rcases e1 with e1 | e1 <;> simp [hu, e1]

omit hI in
/-- Scaling transports every border. -/
theorem IsTamedJoining.exists_transportSign_familyScaling (f b : StripBorder d) :
    ∃ σ : ℤ, TransportSign (familyScaling r K) (stripSections d) (stripTargets d) (stripForms d)
      f b σ :=
  hK.exists_transportSign hF (r := fun _ => r) (γ := fun t => (0, t)) (fun _ _ => hr)
    (isContinuousFamily_const hr) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩) f b

/-- The sign of a framing is `1` or `-1`. -/
theorem familySign_eq_one_or
    (hb : b.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    familySign o φ r K b = 1 ∨ familySign o φ r K b = -1 := by
  obtain ⟨f, hf⟩ := (hK.tamed 0).complex.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := hK.exists_transportSign_familyScaling hF hr f b
  rw [familySign_eq hI hF hK hr hf hσ]
  have hu := TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun t ht => hK.isLinearMap_familyScaling hF hr ht) hσ
    (by rw [familyScaling_zero]; exact hf) (by rw [hK.familyScaling_one]; exact hb)
  rcases Int.isUnit_iff.1 hu with e | e <;>
    rcases o.sign_eq_one_or φ _ r f hI hr hf with e' | e' <;> simp [e, e']

/-- **Two framings differ by their relative sign.** -/
theorem familySign_mul_relSign
    (hb : b.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    familySign o φ r K b' = familySign o φ r K b *
      relSign (fieldOperator (familyLead r K) r.potential) (stripSections d) (stripTargets d)
        (stripForms d) b b' := by
  obtain ⟨f, hf⟩ := (hK.tamed 0).complex.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := hK.exists_transportSign_familyScaling hF hr f b
  have h1 := hK.familyScaling_one r
  have key := transportSign_change_right (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (hK.isLinearMap_familyScaling hF hr (right_mem_Icc.2 zero_le_one)) (f₁ := b) (g := b')
    (by rw [h1]; exact hb) (by rw [h1]; exact hb') hσ
  rw [familySign_eq hI hF hK hr hf key, familySign_eq hI hF hK hr hf hσ, h1]
  exact mul_right_comm σ _ _

end Fixed

variable {r : ℝ → StripRep d X} (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
  (hc : StripRep.IsContinuousFamily r (x : X) y)
include hr hc

/-- **Every path of scalings and deformations computes the sign.** -/
theorem familySign_eq_of_path {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1)) (h0 : γ 0 = (0, 0)) (h1 : γ 1 = (1, 1))
    (hf : f.IsFraming ((r 0).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb : b.IsFraming (fieldOperator (familyLead (r 1) K) (r 1).potential) (stripSections d)
      (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun t => familyScaling (r (γ t).1) K (γ t).2) (stripSections d)
      (stripTargets d) (stripForms d) f b σ) :
    familySign o φ (r 1) K b = σ * o.sign φ (complexPath d X) (r 0) f := by
  have hr1 := hr 1 (right_mem_Icc.2 zero_le_one)
  have hC := (hK.tamed 0).complex
  obtain ⟨g, hg⟩ := hC.exists_framing hF hr1
  obtain ⟨σ₁, h₁⟩ := hK.exists_transportSign_familyScaling hF hr1 g b
  obtain ⟨τi, hi⟩ := exists_transportSign_of_tamed (J := fun _ => complexPath d X) hF
    (fun τ hτ => ⟨hC, hr τ hτ⟩) continuousOn_const hc f g
  rw [familySign_eq hI hF hK hr1 hg h₁, o.sign_transport φ (fun _ => complexPath d X) r f g τi
    (fun τ hτ => ⟨hI, hr τ hτ⟩) continuousOn_const hc hf hg hi, ← mul_assoc]
  congr 1
  let D : ℝ × ℝ → (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ := fun z =>
    familyScaling (r z.1) K z.2
  obtain ⟨hD, hDc⟩ := hK.realises_scaled_family (S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (c := fun z => z.2) (g := fun z => z.1) hF (isCompact_Icc.prod isCompact_Icc) continuousOn_snd
    (fun _ hz => hz.2) continuousOn_fst (fun _ hz => hz.1) hr hc
  have hlin : IsLinearMap ℝ fun u : sectionSubmodule d => D (1, 0) u :=
    hK.isLinearMap_familyScaling hF hr1 (left_mem_Icc.2 zero_le_one)
  have t₂ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := fun τ => D (τ, 0)) (D' := fun t => D (1, t)) hlin rfl
    (by simp only [D, familyScaling_zero]; exact hg)
    (transportSign_congr (fun τ _ u _ => by simp only [D, familyScaling_zero]) hi) h₁
  let δ : ℝ → ℝ × ℝ := fun t => if t ≤ 1 / 2 then (2 * t, (0 : ℝ)) else (1, 2 * t - 1)
  have hδ : ContinuousOn δ (Icc 0 1) := (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const fun t ht => by
      subst ht
      norm_num).continuousOn
  have hδm : MapsTo δ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun t ht => by
    simp only [δ]
    split
    · exact ⟨⟨by linarith [ht.1], by linarith⟩, le_rfl, zero_le_one⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, by linarith, by linarith [ht.2]⟩
  exact ((realisation d).transportSign_eq_of_convex ((convex_Icc _ _).prod (convex_Icc _ _))
    (D := D) (fun z hz => (hD z hz).1) (fun z hz => (hD z hz).2) hDc hγ hδ hγm hδm
    (by rw [h0]; norm_num [δ]) (by rw [h1]; norm_num [δ]) (f0 := f) (f1 := b)
    (by simp only [D, h0, familyScaling_zero]; exact hf)
    (by simp only [D, h1, hK.familyScaling_one]; exact hb) hσ
    (transportSign_congr (fun t _ u _ => by simp only [D, δ]; split <;> rfl) t₂)).trans
      (mul_comm _ _) |>.symm

/-- **The sign is transported along deformations of the representative.** -/
theorem familySign_transport
    (hb : b.IsFraming (fieldOperator (familyLead (r 0) K) (r 0).potential) (stripSections d)
      (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (fieldOperator (familyLead (r 1) K) (r 1).potential) (stripSections d)
      (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun τ => fieldOperator (familyLead (r τ) K) (r τ).potential)
      (stripSections d) (stripTargets d) (stripForms d) b b' σ) :
    familySign o φ (r 1) K b' = σ * familySign o φ (r 0) K b := by
  have hr0 := hr 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨f, hf⟩ := (hK.tamed 0).complex.exists_framing hF hr0
  obtain ⟨σ₀, h₀⟩ := hK.exists_transportSign_familyScaling hF hr0 f b
  have t₁ := TransportSign.trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (D := familyScaling (r 0) K) (D' := fun τ => familyScaling (r τ) K 1)
    (hK.isLinearMap_familyScaling hF hr0 (right_mem_Icc.2 zero_le_one)) rfl
    (by rw [hK.familyScaling_one]; exact hb) h₀
    (transportSign_congr (fun τ _ u _ => by rw [hK.familyScaling_one]) hσ)
  rw [familySign_eq hI hF hK hr0 hf h₀, familySign_eq_of_path hI hF hK hr hc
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

omit hK hr hc in
/-- **A joining constant in time has the orientation of its path.** -/
theorem familySign_const {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X}
    (hJ : IsTamedPath Tα Tβ J) (hJm : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    familySign o φ r (fun _ => J) b = o.sign φ J r b := by
  classical
  have hK := hJ.isTamedJoining 0
  let S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun τ =>
    if τ = 1 then J else Scaling.scaledPath (fun _ _ => Real.smoothTransition τ) J
  have h01 : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hone : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ z : X,
      Scaling.scaledPath (fun _ _ => (1 : ℝ)) J s z = J s z := fun s hs z => by
    obtain ⟨β, hβ, -⟩ := hJ.exists_form z
    exact Scaling.scaleToI_one (hβ s hs).sq ((hβ s hs).isUnit (right_mem_Icc.2 zero_le_one)).1
  have hS : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : X,
      S τ s z = Scaling.scaledPath (fun _ _ => Real.smoothTransition τ) J s z := fun τ s hs z => by
    by_cases h : τ = 1
    · rw [show S τ = J from if_pos h, h, Real.smoothTransition.one, hone s hs z]
    · rw [show S τ = _ from if_neg h]
  have hScont : Continuous S := continuousOn_univ.1 <| continuousOn_smoothFamily isOpen_univ
    fun z a ha => by
      have hv : ∀ p ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ
          (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target),
          IsUnit (coefficients J z p.2 + Scaling.mulI (Fin d → ℂ)) ∧
            IsUnit (1 + Real.smoothTransition p.1 • Scaling.deviation (coefficients J z p.2)) ∧
            coefficients (Scaling.scaledPath (fun _ _ => Real.smoothTransition p.1) J) z p.2 =
              Scaling.scaleToI (Real.smoothTransition p.1) (coefficients J z p.2) := by
        intro p hp
        obtain ⟨β, hβ, -⟩ := hJ.exists_form ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm p.2.2)
        obtain ⟨h₁, h₂⟩ := (hβ p.2.1 hp.2.1).isUnit (h01 p.1)
        exact Scaling.coefficients_scaledPath (J := J)
          (ρ := fun _ _ => Real.smoothTransition p.1) z (s := p.2.1) hp.2.2 h₁ h₂
      refine (ContDiffAt.comp_contDiffWithinAt
        (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI w.1 w.2)
        (f := fun p : ℝ × (ℝ × (Fin d → ℂ)) =>
          (Real.smoothTransition p.1, coefficients J z p.2)) a
        (Scaling.contDiffAt_scaleToI (hv a ha).1 (hv a ha).2.1)
        ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffWithinAt.prodMk
          (((contDiffOn_coefficients hJ.1.2 z).comp contDiff_snd.contDiffOn fun p hp => hp.2)
            a ha))).congr (fun p hp => ?_) ?_
      · simp only [coefficients, hS p.1 p.2.1 hp.2.1]
        exact (hv p hp).2.2
      · simp only [coefficients, hS a.1 a.2.1 ha.2.1]
        exact (hv a ha).2.2
  obtain ⟨f, hf⟩ := hJ.complex.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := hK.exists_transportSign hF (r := fun _ => r) (fun _ _ => hr)
    (isContinuousFamily_const hr) (γ := fun t => (t, Real.smoothTransition t))
    (continuous_id.prodMk Real.smoothTransition.continuous).continuousOn
    (fun t ht => ⟨ht, h01 t⟩) f b
  have hop : ∀ τ, familyScaling r (fun _ => J) (Real.smoothTransition τ) = r.operator (S τ) := by
    intro τ
    show fieldOperator (familyLead r fun _ =>
      Scaling.scaledPath (fun _ _ => Real.smoothTransition τ) J) r.potential = _
    refine (fieldOperator_familyLead_const r _).trans ?_
    funext ξ p
    simp only [StripRep.operator]
    split
    · next hp => rw [hS τ p.1 hp.1]
    · rfl
  have hS0 : S 0 = complexPath d X := by
    simp [S, Real.smoothTransition.zero, scaledPath_zero]
  have hS1 : S 1 = J := if_pos rfl
  rw [familySign_eq_of_path hI hF hK (r := fun _ => r) (fun _ _ => hr)
    (isContinuousFamily_const hr) (γ := fun t => (t, Real.smoothTransition t))
    (continuous_id.prodMk Real.smoothTransition.continuous).continuousOn
    (fun t ht => ⟨ht, h01 t⟩) (by simp [Real.smoothTransition.zero])
    (by simp [Real.smoothTransition.one]) hf (by rw [fieldOperator_familyLead_const]; exact hb) hσ]
  have key := o.sign_transport φ S (fun _ => r) f b σ (fun τ _ => ⟨?_, hr⟩) hScont.continuousOn
    (isContinuousFamily_const hr) (by rw [hS0]; exact hf) (by rw [hS1]; exact hb)
    (transportSign_congr (fun τ _ u _ => by rw [hop]) hσ)
  · rw [hS1, hS0] at key
    exact key.symm
  · by_cases h : τ = 1
    · exact (show S τ = J from if_pos h).symm ▸ hJm
    · exact (show S τ = _ from if_neg h).symm ▸ hs _ (h01 τ)

end FloerAnalysis.Orientation
