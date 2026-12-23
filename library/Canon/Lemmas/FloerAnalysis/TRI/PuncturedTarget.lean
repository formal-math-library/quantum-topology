/-
The target of the Cauchy-Riemann operator of the punctured strip and its transfer to the charts.
-/
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedSpace

/-!
# The target on the punctured strip

A holomorphic change of variable with a cutoff acts on a jet `(v, a, b)` by a multiple of `v`, a
complex multiple of `a + i b` and, through the differential of the cutoff, a term of order zero in
the latter.  So every substitution of jets splits into three substitutions of maps with values in
`ℂ^d`.  Applied to the restrictions and extensions of the punctured strip this gives those of the
target, and the extensions again recover every class.

## Main results

* `FloerAnalysis.formPart`, `FloerAnalysis.valuePart`, `FloerAnalysis.defectPart`: the three
  substitutions.
* `FloerAnalysis.dbarLp_substitution`, `FloerAnalysis.valueLp_substitution`: the splitting.
* `FloerAnalysis.Punctured.formExtend_formRestrict`: the extensions recover every class.
-/

open MeasureTheory Set Filter HeegaardFloer
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis

section Substitution

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {F G F' G' F₁ F₂ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {A : Set β} {τ : β → α} {M : β → F →L[ℝ] G} {M₁ : β → F₁ →L[ℝ] G'} {M₂ : β → F₂ →L[ℝ] G'}
  {c c₁ c₂ C C₁ C₂ : ℝ≥0}

/-- A substitution between two fixed linear maps is a substitution. -/
theorem IsSubstitution.comp_clm (h : IsSubstitution ν μ A τ M c C) (L : G →L[ℝ] G')
    (L' : F' →L[ℝ] F) :
    IsSubstitution ν μ A τ (fun x => L ∘L M x ∘L L') c (‖L‖₊ * C * ‖L'‖₊) where
  measurableSet := h.measurableSet
  aemeasurable := h.aemeasurable
  map_le := h.map_le
  aestronglyMeasurable :=
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).comp_aestronglyMeasurable
      h.aestronglyMeasurable
  ae_bound := h.ae_bound.mono fun x hx =>
    (ContinuousLinearMap.opNNNorm_comp_le _ _).trans <| by
      rw [mul_assoc]
      exact mul_le_mul_right
        ((ContinuousLinearMap.opNNNorm_comp_le _ _).trans (mul_le_mul_left hx _)) _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A linear map after a substitution, split along two linear maps before it. -/
theorem compLp_substitution_eq_add (h : IsSubstitution ν μ A τ M c C)
    (h₁ : IsSubstitution ν μ A τ M₁ c₁ C₁) (h₂ : IsSubstitution ν μ A τ M₂ c₂ C₂) (L : G →L[ℝ] G')
    (L₁ : F →L[ℝ] F₁) (L₂ : F →L[ℝ] F₂)
    (he : ∀ x ∈ A, ∀ v, L (M x v) = M₁ x (L₁ v) + M₂ x (L₂ v)) (η : Lp F p μ) :
    L.compLp (substitution h η) =
      substitution h₁ (L₁.compLp η) + substitution h₂ (L₂.compLp η) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (substitution h η), coeFn_substitution h η,
    Lp.coeFn_add (substitution h₁ (L₁.compLp η)) (substitution h₂ (L₂.compLp η)),
    coeFn_substitution h₁ (L₁.compLp η), coeFn_substitution h₂ (L₂.compLp η),
    h₁.congr_ae (L₁.coeFn_compLp' η), h₂.congr_ae (L₂.coeFn_compLp' η)]
    with x e₁ e₂ e₃ e₄ e₅ e₆ e₇
  rw [e₁, e₂, e₃, Pi.add_apply, e₄, e₅, e₆, e₇]
  by_cases hx : x ∈ A <;> simp [substitutionFun, hx, he]

/-- A linear map after a substitution, moved before it. -/
theorem compLp_substitution_eq (h : IsSubstitution ν μ A τ M c C)
    (h₁ : IsSubstitution ν μ A τ M₁ c₁ C₁) (L : G →L[ℝ] G') (L₁ : F →L[ℝ] F₁)
    (he : ∀ x ∈ A, ∀ v, L (M x v) = M₁ x (L₁ v)) (η : Lp F p μ) :
    L.compLp (substitution h η) = substitution h₁ (L₁.compLp η) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (substitution h η), coeFn_substitution h η,
    coeFn_substitution h₁ (L₁.compLp η), h₁.congr_ae (L₁.coeFn_compLp' η)] with x e₁ e₂ e₄ e₆
  rw [e₁, e₂, e₄, e₆]
  by_cases hx : x ∈ A <;> simp [substitutionFun, hx, he]

end Substitution

section Jets

open CR

variable {d : ℕ}

/-- The jet whose derivative along the first coordinate is given and that is zero otherwise. -/
def formJet (d : ℕ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) :=
  (ContinuousLinearMap.inr ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp
    (ContinuousLinearMap.inl ℝ (Fin d → ℂ) (Fin d → ℂ))

/-- The map of a jet. -/
def jetValue (d : ℕ) :
    (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))

/-- The jet of a constant. -/
def valueJet (d : ℕ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) :=
  ContinuousLinearMap.inl ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))

/-- A change of variable with cutoff on the map of a jet. -/
theorem jetValue_jetPull (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    jetValue d (jetPull h L c j) = h • jetValue d j := rfl

/-- A change of variable with cutoff on `∂/∂s + i ∂/∂t` of a jet. -/
theorem crJet_jetPull (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    crJet 0 (jetPull h L c j) = ((h : ℂ) * starRingEnd ℂ c) • crJet 0 j +
      ((L (1, 0) : ℂ) + (L (0, 1) : ℂ) * Complex.I) • jetValue d j := by
  ext k
  apply Complex.ext <;>
    simp [jetValue] <;> ring

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} {A : Set β} {τ : β → α}
  {M : β → ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ]
    (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)} {c C : ℝ≥0}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The field consists of changes of variable with cutoff. -/
def IsJetPullField (A : Set β)
    (M : β → ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ]
      (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) : Prop :=
  ∀ x ∈ A, ∃ h L c, M x = jetPull h L c

/-- The substitution of maps with values in `ℂ^d` under `∂/∂s + i ∂/∂t` of a substitution of
jets. -/
def formPart (h : IsSubstitution ν μ A τ M c C) :
    Lp (Fin d → ℂ) p μ →L[ℝ] Lp (Fin d → ℂ) p ν :=
  substitution (h.comp_clm (crJet 0) (formJet d))

/-- The substitution of the maps of a substitution of jets. -/
def valuePart (h : IsSubstitution ν μ A τ M c C) :
    Lp (Fin d → ℂ) p μ →L[ℝ] Lp (Fin d → ℂ) p ν :=
  substitution (h.comp_clm (jetValue d) (valueJet d))

/-- The term of order zero that a substitution of jets adds to `∂/∂s + i ∂/∂t`. -/
def defectPart (h : IsSubstitution ν μ A τ M c C) :
    Lp (Fin d → ℂ) p μ →L[ℝ] Lp (Fin d → ℂ) p ν :=
  substitution (h.comp_clm (crJet 0) (valueJet d))

/-- `∂/∂s + i ∂/∂t` on classes of jets. -/
abbrev dbarLp (μ : Measure α) :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p μ →L[ℝ] Lp (Fin d → ℂ) p μ :=
  (crJet 0).compLpL p μ

/-- The map on classes of jets. -/
abbrev valueLp (μ : Measure α) :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p μ →L[ℝ] Lp (Fin d → ℂ) p μ :=
  (jetValue d).compLpL p μ

/-- **Splitting of a substitution under `∂/∂s + i ∂/∂t`.** -/
theorem dbarLp_substitution (h : IsSubstitution ν μ A τ M c C) (hM : IsJetPullField A M)
    (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p μ) :
    dbarLp ν (substitution h η) = formPart h (dbarLp μ η) + defectPart h (valueLp μ η) := by
  refine compLp_substitution_eq_add h _ _ (crJet 0) (crJet 0) (jetValue d) (fun x hx v => ?_) η
  obtain ⟨r, L, z, hr⟩ := hM x hx
  simp only [ContinuousLinearMap.comp_apply, hr, crJet_jetPull]
  simp [formJet, valueJet, jetValue]

/-- **Splitting of a substitution on the maps.** -/
theorem valueLp_substitution (h : IsSubstitution ν μ A τ M c C) (hM : IsJetPullField A M)
    (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p μ) :
    valueLp ν (substitution h η) = valuePart h (valueLp μ η) := by
  refine compLp_substitution_eq h _ (jetValue d) (jetValue d) (fun x hx v => ?_) η
  obtain ⟨r, L, z, hr⟩ := hM x hx
  simp only [ContinuousLinearMap.comp_apply, hr, jetValue_jetPull]
  simp [valueJet, jetValue]

/-- A form is `∂/∂s + i ∂/∂t` of a jet with vanishing map. -/
theorem dbarLp_formJet (f : Lp (Fin d → ℂ) p μ) :
    dbarLp μ ((formJet d).compLp f) = f ∧ valueLp μ ((formJet d).compLp f) = 0 := by
  constructor <;> refine Lp.ext ?_
  · filter_upwards [(crJet 0).coeFn_compLpL ((formJet d).compLp f), (formJet d).coeFn_compLp f]
      with x h₁ h₂
    rw [h₁, h₂]
    simp [formJet]
  · filter_upwards [(jetValue d).coeFn_compLpL ((formJet d).compLp f),
      (formJet d).coeFn_compLp f, Lp.coeFn_zero (Fin d → ℂ) p μ] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp [formJet, jetValue]

end Jets

namespace Punctured

variable {d : ℕ} {C : Finset ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Restriction of the target to the strip. -/
def mainFormRestrict (hC : IsSpaced C) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  formPart (exists_isSubstitution_mainRestrict (Fin d → ℂ) hC).choose_spec

/-- Extension of the target from the strip. -/
def mainFormExtend (C : Finset ℝ) :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  formPart (exists_isSubstitution_mainExtend (Fin d → ℂ) C).choose_spec.choose_spec

/-- Restriction of the target to the coordinate at a puncture. -/
def cornerFormRestrict (hC : IsSpaced C) (c : C) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  formPart (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec

/-- Extension of the target from the coordinate at a puncture. -/
def cornerFormExtend (hC : IsSpaced C) (c : C) :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  formPart (exists_isSubstitution_cornerExtend (Fin d → ℂ) hC c).choose_spec.choose_spec

/-- **The extensions recover every class of the target.** -/
theorem formExtend_formRestrict (hC : IsSpaced C)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    mainFormExtend C (mainFormRestrict hC f) +
      ∑ c : C, cornerFormExtend hC c (cornerFormRestrict hC c f) = f := by
  obtain ⟨hf, hf₀⟩ := dbarLp_formJet (μ := puncturedMeasure C) f
  have key : ∀ {A A' : Set (ℝ × ℝ)} {τ τ' : ℝ × ℝ → ℝ × ℝ}
      {M M' : ℝ × ℝ → ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ]
        (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)} {k k' B B' : ℝ≥0}
      (hE : IsSubstitution (puncturedMeasure C) (volume.restrict strip) A τ M k B)
      (hR : IsSubstitution (volume.restrict strip) (puncturedMeasure C) A' τ' M' k' B'),
      IsJetPullField A M → IsJetPullField A' M' →
      dbarLp (puncturedMeasure C) (substitution hE (substitution hR ((formJet d).compLp f))) =
        formPart hE (formPart hR f) := fun hE hR hM hM' => by
    rw [dbarLp_substitution hE hM, valueLp_substitution hR hM', dbarLp_substitution hR hM', hf,
      hf₀, map_zero, map_zero, map_zero, add_zero, add_zero]
  have h := congrArg (dbarLp (puncturedMeasure C)) (extend_restrict hC ((formJet d).compLp f))
  rw [hf, map_add, map_sum] at h
  refine Eq.trans ?_ h
  refine congrArg₂ (· + ·) (key _ _ ?_ ?_).symm
    (Finset.sum_congr rfl fun c _ => (key _ _ ?_ ?_).symm) <;> exact fun x _ => ⟨_, _, _, rfl⟩

end Punctured

end FloerAnalysis
