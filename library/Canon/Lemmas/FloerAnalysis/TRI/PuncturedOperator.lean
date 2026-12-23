/-
Cauchy-Riemann operators of the punctured strip and of its charts.
-/
import Canon.Lemmas.FloerAnalysis.CR.CompactOperator
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTarget

/-!
# Cauchy-Riemann operators of the punctured strip

The operator of a term `S` of order zero takes the stored jet `(v, a, b)` to `a + i b + S v`, with
values in `L^p` of the cylindrical measure.  Chart terms are those of the charts that agree with
`S` where the cutoffs live; then the restrictions and extensions commute with the operators up to
the substitutions `defectPart`, which only see the derivatives of the cutoffs.

## Main results

* `FloerAnalysis.Punctured.puncturedOperator`: the operator, with
  `FloerAnalysis.Punctured.coeFn_puncturedOperator`.
* `FloerAnalysis.Punctured.IsChartCoeff`: compatible terms in the charts.
* `FloerAnalysis.Punctured.zeroPart_mainExtend`, `FloerAnalysis.Punctured.mainRestrict_zeroPart`
  and the same at the punctures: the terms commute with the transfers.
-/

open MeasureTheory Set Filter HeegaardFloer
open scoped ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis

section Substitution

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}
  {F G G' H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {A : Set β} {τ : β → α} {M : β → F →L[ℝ] G}
  {A' : Set γ} {τ' : γ → β} {M' : γ → G →L[ℝ] H} {c c' c₂ C C' C₂ : ℝ≥0}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Two substitutions in succession, pointwise. -/
theorem substitution_comp_ae (h : IsSubstitution ν μ A τ M c C)
    (h' : IsSubstitution ρ ν A' τ' M' c' C') {f : Lp F p μ} {g : α → F} (hg : f =ᵐ[μ] g) :
    substitution h' (substitution h f) =ᵐ[ρ]
      substitutionFun A' τ' M' (substitutionFun A τ M g) :=
  (coeFn_substitution h' _).trans
    (h'.congr_ae ((coeFn_substitution h f).trans (h.congr_ae hg)))

/-- Fields of linear maps on both sides of a substitution are exchanged for another one. -/
theorem substitution_intertwine {M₂ : β → G' →L[ℝ] H} (h : IsSubstitution ν μ A τ M c C)
    (h₂ : IsSubstitution ν μ A τ M₂ c₂ C₂) {L : β → G →L[ℝ] H} {K : α → F →L[ℝ] G'}
    {f : Lp F p μ} {g : Lp G' p μ} (hg : g =ᵐ[μ] fun y => K y (f y)) {e : Lp H p ν}
    (he : e =ᵐ[ν] fun x => L x (substitution h f x))
    (hLK : ∀ᵐ x ∂ν, x ∈ A → ∀ v, L x (M x v) = M₂ x (K (τ x) v)) :
    e = substitution h₂ g := by
  refine Lp.ext ?_
  filter_upwards [he, coeFn_substitution h f, coeFn_substitution h₂ g, h₂.congr_ae hg, hLK]
    with x e₁ e₂ e₃ e₄ e₅
  rw [e₁, e₂, e₃, e₄]
  by_cases hx : x ∈ A <;> simp [substitutionFun, hx]
  exact e₅ hx _

end Substitution

section Jets

variable {d : ℕ}

/-- The field of a substitution of the target. -/
theorem formField_apply (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) (v : Fin d → ℂ) :
    (CR.crJet 0 ∘L jetPull h L c ∘L formJet d) v = ((h : ℂ) * starRingEnd ℂ c) • v := by
  simp only [ContinuousLinearMap.comp_apply, crJet_jetPull]
  simp [formJet, jetValue]

/-- The field of a substitution of maps. -/
theorem valueField_apply (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) (v : Fin d → ℂ) :
    (jetValue d ∘L jetPull h L c ∘L valueJet d) v = h • v := rfl

/-- The field of the term of order zero added by a substitution. -/
theorem defectField_apply (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) (v : Fin d → ℂ) :
    (CR.crJet 0 ∘L jetPull h L c ∘L valueJet d) v =
      ((L (1, 0) : ℂ) + (L (0, 1) : ℂ) * Complex.I) • v := by
  simp only [ContinuousLinearMap.comp_apply, crJet_jetPull]
  simp [valueJet, jetValue]

/-- The term of order zero added by a substitution vanishes with the differential of the cutoff. -/
theorem defectField_eq_zero (h : ℝ) {L : ℝ × ℝ →L[ℝ] ℝ} (hL : L = 0) (c : ℂ) :
    CR.crJet 0 ∘L jetPull h L c ∘L valueJet d = 0 :=
  ContinuousLinearMap.ext fun v => (defectField_apply h L c v).trans (by simp [hL])

end Jets

namespace Punctured

open CR

variable {d : ℕ} {C : Finset ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A term of order zero on the punctured strip: continuous and bounded on the open strip. -/
structure IsPuncturedTerm (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  continuousOn : ContinuousOn S (interior strip)
  bounded : ∃ B, ∀ x ∈ interior strip, ‖S x‖ ≤ B

/-- Multiplication by such a term is a substitution. -/
theorem IsPuncturedTerm.exists_isSubstitution {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPuncturedTerm S) (C : Finset ℝ) :
    ∃ B : ℝ≥0, IsSubstitution (puncturedMeasure C) (puncturedMeasure C) (interior strip) id S 1
      B := by
  obtain ⟨B, hB⟩ := hS.bounded
  refine ⟨B.toNNReal, ⟨isOpen_interior.measurableSet, aemeasurable_id, ?_,
    hS.continuousOn.aestronglyMeasurable isOpen_interior.measurableSet, ?_⟩⟩
  · rw [Measure.map_id, ENNReal.coe_one, one_smul]
    exact Measure.restrict_le_self
  · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    rw [← norm_toNNReal]
    exact Real.toNNReal_le_toNNReal (hB x hx)

/-- Multiplication of the maps by a term of order zero. -/
def zeroPart {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPuncturedTerm S) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  substitution (hS.exists_isSubstitution C).choose_spec

/-- The values of the multiplication. -/
theorem coeFn_zeroPart {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPuncturedTerm S)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    zeroPart hS f =ᵐ[puncturedMeasure C] fun x => S x (f x) := by
  filter_upwards [coeFn_substitution (hS.exists_isSubstitution C).choose_spec f, ae_mem_interior C]
    with x hx hs
  exact hx.trans (indicator_of_mem hs _)

/-- The Cauchy-Riemann operator of the punctured strip with the term `S` of order zero. -/
def puncturedOperator {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPuncturedTerm S)
    (hC : IsSpaced C) :
    puncturedSpace (realSubspace d) hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  (dbarLp (puncturedMeasure C) + zeroPart hS ∘L valueLp (puncturedMeasure C)) ∘L
    (puncturedSpace (realSubspace d) hC p).subtypeL

/-- The values of the operator. -/
theorem coeFn_puncturedOperator {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPuncturedTerm S) (hC : IsSpaced C) (ξ : puncturedSpace (realSubspace d) hC p) :
    puncturedOperator hS hC ξ =ᵐ[puncturedMeasure C] fun x =>
      ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.1 +
        Complex.I •
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.2 +
        S x ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).1 := by
  set η := (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  filter_upwards [Lp.coeFn_add (dbarLp (puncturedMeasure C) η)
      (zeroPart hS (valueLp (puncturedMeasure C) η)),
    (crJet (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).coeFn_compLpL η,
    coeFn_zeroPart hS (valueLp (puncturedMeasure C) η), (jetValue d).coeFn_compLpL η]
    with x e₁ e₂ e₃ e₄
  refine e₁.trans ?_
  rw [Pi.add_apply, e₂, e₃, e₄]
  simp [jetValue, crJet_apply]

/-- Terms of order zero on the strip and in the coordinates at the punctures that agree with `S`
where the cutoffs of the charts live. -/
structure IsChartCoeff (C : Finset ℝ) (S S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Sc : C → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  term : IsPuncturedTerm S
  continuousOn_main : ContinuousOn S₀ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  bounded_main : ∃ B, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖S₀ x‖ ≤ B
  continuousOn_corner : ∀ c, ContinuousOn (Sc c) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  bounded_corner : ∀ c, ∃ B, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖Sc c x‖ ≤ B
  main_eq : ∀ x ∈ interior strip,
    (∀ c ∈ C, 1 / 256 ≤ cornerSize c (Complex.equivRealProdCLM.symm x)) →
      S₀ x = unscale C x • S x
  corner_eq : ∀ c : C, ∀ y ∈ interior strip, Real.exp (2 * π * y.2) ≤ 5 / 64 →
    Sc c y = (starRingEnd ℂ (deriv (cornerInv c) (Complex.equivRealProdCLM.symm y)) *
      unscale C (holoMap (cornerInv c) y)) • S (holoMap (cornerInv c) y)

variable {S S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {Sc : C → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Multiplication of the maps of a chart by a term of order zero. -/
def stripTerm (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  coeffMap A

/-- The maps of jets of the strip, extended to the punctured strip. -/
def mainValueExtend (C : Finset ℝ) :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  valuePart (exists_isSubstitution_mainExtend (Fin d → ℂ) C).choose_spec.choose_spec

/-- The maps of jets at a puncture, extended to the punctured strip. -/
def cornerValueExtend (hC : IsSpaced C) (c : C) :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  valuePart (exists_isSubstitution_cornerExtend (Fin d → ℂ) hC c).choose_spec.choose_spec

/-- The maps of jets of the punctured strip, restricted to the strip. -/
def mainValueRestrict (hC : IsSpaced C) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  valuePart (exists_isSubstitution_mainRestrict (Fin d → ℂ) hC).choose_spec

/-- The maps of jets of the punctured strip, restricted to the coordinate at a puncture. -/
def cornerValueRestrict (hC : IsSpaced C) (c : C) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  valuePart (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec

/-- Extension from the strip carries its term to the term of the punctured strip. -/
theorem zeroPart_mainExtend (hS : IsChartCoeff C S S₀ Sc)
    (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    zeroPart hS.term (mainValueExtend C f) = mainFormExtend C (stripTerm S₀ f) := by
  refine substitution_intertwine _ _ (coeffMap_ae_eq hS.continuousOn_main hS.bounded_main f)
    (coeFn_zeroPart hS.term _) ?_
  filter_upwards [ae_mem_interior C] with x hx hA v
  rw [show mainExtendField (V := Fin d → ℂ) C x = jetPull _ _ _ from rfl, valueField_apply,
    formField_apply, id, hS.main_eq x hx hA.2, map_smul, smul_apply]
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  rw [mul_one, Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul (scale C x),
    (scale_spec C x).2.2, Complex.ofReal_one, mul_one]

/-- Restriction to the strip carries the term of the punctured strip to its term. -/
theorem mainRestrict_zeroPart (hC : IsSpaced C) (hS : IsChartCoeff C S S₀ Sc)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    stripTerm S₀ (mainValueRestrict hC f) = mainFormRestrict hC (zeroPart hS.term f) := by
  refine substitution_intertwine _ _ (coeFn_zeroPart hS.term f)
    (coeffMap_ae_eq hS.continuousOn_main hS.bounded_main _) ?_
  filter_upwards [ae_restrict_mem_interior] with x hx _ v
  rw [show mainRestrictField (V := Fin d → ℂ) C x = jetPull _ _ _ from rfl, valueField_apply,
    formField_apply, id, map_smul]
  by_cases h0 : mainCut inner C x = 0
  · simp [h0]
  rw [hS.main_eq x hx fun c hc => not_lt.1 fun hlt => h0
    (mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num) hc
      (hlt.trans (by norm_num))).eq_of_nhds, smul_apply]
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  rw [one_mul, Complex.conj_ofReal]

/-- Extension from a puncture carries its term to the term of the punctured strip. -/
theorem zeroPart_cornerExtend (hC : IsSpaced C) (hS : IsChartCoeff C S S₀ Sc) (c : C)
    (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    zeroPart hS.term (cornerValueExtend hC c f) =
      cornerFormExtend hC c (stripTerm (Sc c) f) := by
  refine substitution_intertwine _ _
    (coeffMap_ae_eq (hS.continuousOn_corner c) (hS.bounded_corner c) f)
    (coeFn_zeroPart hS.term _) ?_
  filter_upwards [ae_mem_interior C] with x hx hA v
  rw [show cornerExtendField (V := Fin d → ℂ) C c x = jetPull _ _ _ from rfl, valueField_apply,
    formField_apply, map_smul]
  by_cases h0 : punctureCut outer c x = 0
  · simp [h0]
  have hlt : cornerSize c (Complex.equivRealProdCLM.symm x) < 5 / 64 :=
    lt_of_lt_of_le (not_le.1 fun h => h0 (profile_of_ge (by norm_num) h)) (by norm_num)
  rw [hS.corner_eq c _ ((mapsTo_regions (c : ℝ)).1 hA).1
    (by rw [exp_holoMap_cornerMap hx]; exact hlt.le), holoMap_cornerInv_cornerMap hx, smul_apply]
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  rw [map_mul, Complex.conj_ofReal]
  have hinv := congrArg (starRingEnd ℂ) (deriv_cornerInv_holoMap_mul (c := (c : ℝ)) hx)
  rw [map_mul, map_one] at hinv
  have hs : (scale C x : ℂ) * unscale C x = 1 := by exact_mod_cast (scale_spec C x).2.2
  linear_combination (-((punctureCut outer c x : ℂ) * (scale C x * unscale C x))) * hinv -
    (punctureCut outer c x : ℂ) * hs

/-- Restriction to a puncture carries the term of the punctured strip to its term. -/
theorem cornerRestrict_zeroPart (hC : IsSpaced C) (hS : IsChartCoeff C S S₀ Sc) (c : C)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure C)) :
    stripTerm (Sc c) (cornerValueRestrict hC c f) =
      cornerFormRestrict hC c (zeroPart hS.term f) := by
  refine substitution_intertwine _ _ (coeFn_zeroPart hS.term f)
    (coeffMap_ae_eq (hS.continuousOn_corner c) (hS.bounded_corner c) _) ?_
  filter_upwards with y hA v
  rw [show cornerRestrictField (V := Fin d → ℂ) C c y = jetPull _ _ _ from rfl, valueField_apply,
    formField_apply, map_smul]
  by_cases h0 : endCut inner y = 0
  · simp [h0]
  rw [hS.corner_eq c y hA.1 ((not_le.1 fun h => h0 (profile_of_ge (by norm_num) h)).le.trans
    (by norm_num)), smul_apply]
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  rw [map_mul, Complex.conj_ofReal]

end Punctured

end FloerAnalysis
