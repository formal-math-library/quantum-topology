/-
The orientation at the complex structure is transported along families of representatives.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeNear

/-!
# Families at the complex structure

A border that frames the operator of one member of a continuous family for the complex structure
frames the operators of a short path of gauges from it, so its sign in a gauge is locally constant
along the family.  Hence the orientation at the complex structure changes along the family by the
transported sign.

## Main results

* `FloerAnalysis.Orientation.isFredholm_of_bordered`: Fredholm from a bijective bordered extension.
* `FloerAnalysis.Orientation.IsGaugedPath.sign_eq`: the sign is constant along a path of gauges.
* `FloerAnalysis.Orientation.eventually_gaugeSign_eq`: the sign is locally constant.
* `FloerAnalysis.Orientation.gaugeSign_transport`: the transported sign.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

/-- An operator with a bijective bordered extension is Fredholm. -/
theorem isFredholm_of_bordered {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {L : W →L[ℝ] E}
    {m n : ℕ} {e : Fin m → E} {ℓ : Fin n → W →L[ℝ] ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (h : Function.Bijective (bordered L e ℓ M)) : IsFredholm L := by
  set Φ : (W × (Fin m → ℝ)) ≃L[ℝ] E × (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofBijective (bordered L e ℓ M) (LinearMap.ker_eq_bot.2 h.1)
      (LinearMap.range_eq_top.2 h.2) with hΦ
  have hΦa : ∀ x, Φ x = bordered L e ℓ M x := fun x => by rw [hΦ]; rfl
  set v : E →L[ℝ] W := (ContinuousLinearMap.fst ℝ W (Fin m → ℝ)).comp
    ((Φ.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ)).comp
      (ContinuousLinearMap.inl ℝ E (Fin n → ℝ))) with hv
  open LinearMap.FiniteRangeSetoid in
  refine IsFredholm.of_isQuasiInverse (v := v) ⟨?_, ?_⟩
  · rw [LinearMap.IsLeftQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
    let A : W →ₗ[ℝ] W := -((LinearMap.fst ℝ W (Fin m → ℝ) ∘ₗ
      (Φ.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ)).toLinearMap ∘ₗ
        LinearMap.inr ℝ E (Fin n → ℝ)) ∘ₗ LinearMap.pi fun i => (ℓ i).toLinearMap)
    have hA : A.HasFiniteRange :=
      (LinearMap.HasFiniteRange.of_finite_dom.comp_right _).neg
    suffices key : v.toLinearMap ∘ₗ L.toLinearMap - LinearMap.id = A from key ▸ hA
    refine LinearMap.ext fun w => ?_
    have e1 : (L w, (0 : Fin n → ℝ)) = Φ (w, 0) - (0, fun i => ℓ i w) := by
      simp [hΦa, bordered_apply]
    show (Φ.symm (L w, 0)).1 - w = -(Φ.symm (0, fun i => ℓ i w)).1
    rw [e1, map_sub, Φ.symm_apply_apply, Prod.fst_sub]
    abel
  · rw [LinearMap.IsRightQuasiInverse, LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange]
    let A : E →ₗ[ℝ] E := -(Fintype.linearCombination ℝ e ∘ₗ LinearMap.snd ℝ W (Fin m → ℝ) ∘ₗ
      (Φ.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ)).toLinearMap ∘ₗ
        LinearMap.inl ℝ E (Fin n → ℝ))
    have hA : A.HasFiniteRange :=
      (LinearMap.HasFiniteRange.of_finite_dom.comp_right _).neg
    suffices key : L.toLinearMap ∘ₗ v.toLinearMap - LinearMap.id = A from key ▸ hA
    refine LinearMap.ext fun z => ?_
    have e1 := congrArg Prod.fst (Φ.apply_symm_apply (z, (0 : Fin n → ℝ)))
    rw [hΦa, bordered_apply] at e1
    show L (Φ.symm (z, 0)).1 - z = -∑ j, (Φ.symm (z, 0)).2 j • e j
    linear_combination (norm := module) e1

/-- A sequence that is multiplied at each step by a factor ends at the product of the factors. -/
theorem eq_mul_prod_of_step {M : Type*} [CommMonoid M] {N : ℕ} {P : Fin (N + 1) → M}
    {c : Fin N → M} (h : ∀ j : Fin N, P j.succ = P j.castSucc * c j) :
    P (Fin.last N) = P 0 * ∏ j, c j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h' : ∀ j : Fin N, P j.succ.castSucc = P j.castSucc.castSucc * c j.castSucc := fun j => by
      rw [Fin.castSucc_succ, h j.castSucc]
    have e := ih (P := fun i => P i.castSucc) h'
    simp only [Fin.castSucc_zero] at e
    rw [← Fin.succ_last, h (Fin.last N), e, Fin.prod_univ_castSucc, mul_assoc]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : ℝ → StripRep d X}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- For the complex structure the lead is the structure in the frame. -/
theorem lead_complexPath (r : StripRep d X) : lead r (complexPath d X) = frameStructure r :=
  rfl

/-- A member of a path of operators in gauges has a totally real edge condition. -/
theorem IsGaugedPath.exists_edge_bound {a b : Fin d → ℝ}
    {Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsGaugedPath a b Q B) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ c : ℝ, ∀ q ∈ HeegaardFloer.strip, q.1 = 0 ∨ q.1 = 1 → ∀ v,
      ‖v‖ ≤ c * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (gaugedLead (Q σ) q v)‖) := by
  obtain ⟨C, hC⟩ := (h.hasBoundedDeriv σ hσ).1.2 0
  obtain ⟨C', hC'⟩ := (h.hasBoundedDeriv σ hσ).2.1.2 0
  refine ⟨|C| * |C'|, fun q hq he v => ?_⟩
  have hn : ‖Q σ q‖ ≤ |C| ∧ ‖Ring.inverse (Q σ q)‖ ≤ |C'| := by
    have a₁ := hC q hq
    have a₂ := hC' q hq
    rw [norm_iteratedFDerivWithin_zero] at a₁ a₂
    exact ⟨a₁.trans (le_abs_self _), a₂.trans (le_abs_self _)⟩
  have hu := h.isUnit σ hσ q hq
  set w := Ring.inverse (Q σ q) v with hw
  have hv : Q σ q w = v := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) v
  have hI : Gauge.mulI d w = Ring.inverse (Q σ q) (gaugedLead (Q σ) q v) :=
    (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) (Gauge.mulI d w)).symm
  have him : ∀ u, ‖TorusChart.coordIm d (Ring.inverse (Q σ q) u)‖ ≤
      |C'| * ‖TorusChart.coordIm d u‖ := fun u =>
    (norm_coordIm_le_of_real (fun z hz => (h.mem_realVectors σ hσ q hq he z hz).2) u).trans
      (mul_le_mul_of_nonneg_right hn.2 (norm_nonneg _))
  calc ‖v‖ = ‖Q σ q w‖ := by rw [hv]
    _ ≤ |C| * ‖w‖ := ((Q σ q).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hn.1 (norm_nonneg _))
    _ ≤ |C| * (|C'| * ‖TorusChart.coordIm d v‖ +
        |C'| * ‖TorusChart.coordIm d (gaugedLead (Q σ) q v)‖) := by
      refine mul_le_mul_of_nonneg_left ((norm_le_coordIm_mulI w).trans ?_) (abs_nonneg C)
      rw [one_mul, hI]
      exact add_le_add (him v) (him _)
    _ = _ := by ring

/-- The square of the structure of a member. -/
theorem IsGaugedPath.gaugedLead_sq {a b : Fin d → ℝ}
    {Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsGaugedPath a b Q B) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (v : Fin d → ℂ) :
    gaugedLead (Q σ) q (gaugedLead (Q σ) q v) = -v := by
  have hu := h.isUnit σ hσ q hq
  show Q σ q (Complex.I • Ring.inverse (Q σ q) (Q σ q (Complex.I • Ring.inverse (Q σ q) v))) = -v
  rw [show Ring.inverse (Q σ q) (Q σ q (Complex.I • Ring.inverse (Q σ q) v)) =
    Complex.I • Ring.inverse (Q σ q) v from DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) _,
    smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) v)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A border framing the operator of a strip frames every operator in gauges with coefficients
uniformly near its ones. -/
theorem exists_isFraming_gaugedPath {r : StripRep d X} (hr : r.IsOver φ)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexPath d X))
    (h : (realisation d).Realises (r.operator (complexPath d X))
        (TR.linOperator (lead r (complexPath d X)) r.potential) ∧
      IsFredholm (TR.linOperator (lead r (complexPath d X)) r.potential : StripW d →L[ℝ] StripE d))
    {f : StripBorder d} (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d)) :
    ∃ η > 0, ∀ (a b : Fin d → ℝ) (Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      IsGaugedPath a b Q B → ∀ σ ∈ Icc (0 : ℝ) 1,
      (∀ p ∈ HeegaardFloer.strip, ‖gaugedLead (Q σ) p - frameStructure r p‖ ≤ η ∧
        ‖B σ p - r.potential p‖ ≤ η) →
      f.IsFraming (fieldOperator (gaugedLead (Q σ)) (B σ)) (stripSections d) (stripTargets d)
        (stripForms d) := by
  obtain ⟨hR, hL⟩ := h
  set L₀ : StripW d →L[ℝ] StripE d :=
    TR.linOperator (lead r (complexPath d X)) r.potential with hL₀
  obtain ⟨ℓ, hℓ⟩ := (realisation d).exists_borderForms hf.2.1
  set e : Fin f.m → StripE d := fun j => (realisation d).tgt ⟨f.ψ j, hf.1 j⟩
  have h0 := ((realisation d).isFraming_iff hR hL f hf.1 hf.2.1 ℓ hℓ).1 hf
  have hopen : ∀ᶠ L : StripW d →L[ℝ] StripE d in 𝓝 L₀,
      Function.Bijective (bordered L e ℓ f.M) := by
    filter_upwards [(continuous_bordered e ℓ f.M).continuousAt.eventually
      ((ContinuousLinearEquiv.isOpen (E := StripW d × (Fin f.m → ℝ))
        (F := StripE d × (Fin f.n → ℝ)) (𝕜 := ℝ)).mem_nhds
          ⟨ContinuousLinearEquiv.ofBijective (bordered L₀ e ℓ f.M)
            (LinearMap.ker_eq_bot.2 h0.1) (LinearMap.range_eq_top.2 h0.2),
            ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)] with L hL'
    obtain ⟨u, hu⟩ := hL'
    rw [show bordered L e ℓ f.M = _ from hu.symm]
    exact u.bijective
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (show ∀ᶠ L : StripW d →L[ℝ] StripE d in
      @nhds _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace L₀,
        Function.Bijective (bordered L e ℓ f.M) from hopen)
  obtain ⟨hA₀, hB₀⟩ := hasUniformDerivBounds_coefficients hr hI
  obtain ⟨CA, -, hCA⟩ := hA₀.exists_norm_le
  obtain ⟨CB, -, hCB⟩ := hB₀.exists_norm_le
  refine ⟨min (ρ / 4) 1, lt_min (by linarith) one_pos, fun a b Q B h σ hσ hclose => ?_⟩
  obtain ⟨-, -, hBb⟩ := h.hasBoundedDeriv σ hσ
  have hAb := h.hasBoundedDeriv_lead hσ
  set L : StripW d →L[ℝ] StripE d := TR.linOperator (gaugedLead (Q σ)) (B σ)
  have hdist : dist L L₀ < ρ := by
    refine lt_of_eq_of_lt (dist_eq_norm L L₀) ?_
    refine (TR.norm_linOperator_sub_le hAb.1.continuousOn (hA₀.1 ()).continuousOn
      hBb.1.continuousOn (hB₀.1 ()).continuousOn (C := max CA CB + 1) (ε := ρ / 4) (by linarith)
      (fun q hq => ?_) fun q hq => ?_).trans_lt (by linarith)
    · obtain ⟨h1, h2⟩ := hclose q hq
      have a1 := hCA () q hq
      have a2 := hCB () q hq
      rw [lead_complexPath] at a1
      have b1 := (norm_le_norm_add_norm_sub' (gaugedLead (Q σ) q) (frameStructure r q)).trans
        (add_le_add a1 (h1.trans (min_le_right _ _)))
      have b2 := (norm_le_norm_add_norm_sub' (B σ q) (r.potential q)).trans
        (add_le_add a2 (h2.trans (min_le_right _ _)))
      exact ⟨b1.trans (by linarith [le_max_left CA CB]),
        b2.trans (by linarith [le_max_right CA CB]),
        (hCA () q hq).trans (by linarith [le_max_left CA CB]),
        a2.trans (by linarith [le_max_right CA CB])⟩
    · rw [lead_complexPath]
      exact ⟨(hclose q hq).1.trans (min_le_left _ _), (hclose q hq).2.trans (min_le_left _ _)⟩
  have hbij := hball hdist
  have hLf : IsFredholm L := isFredholm_of_bordered hbij
  obtain ⟨c, hc'⟩ := h.exists_edge_bound hσ
  exact ((realisation d).isFraming_iff (realises_fieldOperator two_lt_four four_ne_top hAb.uniform
    hBb.uniform (fun q hq v => h.gaugedLead_sq hσ hq v) hc' hLf) hLf f hf.1 hf.2.1 ℓ hℓ).2 hbij

namespace IsGaugedPath

variable {a b : Fin d → ℝ} {s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsGaugedPath a b Q B) {f : StripBorder d}
include h

/-- A border that frames a member of a path of operators in gauges frames the normal form. -/
theorem isModelFraming {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hf : f.IsFraming (fieldOperator (gaugedLead (Q σ)) (B σ)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    IsModelFraming (changeBorder (Q σ) (fun p => Ring.inverse (Q σ p)) f)
      (gaugedPotential (Q σ) (B σ)) :=
  (h.change hσ).isFraming
    ⟨isLinearMap_fieldOperator _ _, fun u hu => fieldOperator_mem_targets
      (h.hasBoundedDeriv_lead hσ).uniform (h.hasBoundedDeriv σ hσ).2.2.uniform ⟨u, hu⟩,
      fun _ hu => h.modelOperator_eq hσ hu.1.2.1⟩ hf

variable (ha : IsGeneric a) (hb : IsGeneric b) (hs : IsModelSign a b s)
include ha hb hs

/-- The sign in a member is that in a field and a potential with the same values on the strip. -/
theorem sign_congr {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hf : f.IsFraming (fieldOperator (gaugedLead (Q σ)) (B σ)) (stripSections d) (stripTargets d)
      (stripForms d)) {G C S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : EqOn (Q σ) G HeegaardFloer.strip) (hC : EqOn (B σ) C HeegaardFloer.strip)
    (hS : EqOn (gaugedPotential G C) S HeegaardFloer.strip) :
    s S (changeBorder G (fun p => Ring.inverse (G p)) f) =
      s (gaugedPotential (Q σ) (B σ)) (changeBorder (Q σ) (fun p => Ring.inverse (Q σ p)) f) := by
  rw [← changeBorder_congr hf.1 hf.2.1 hG fun p hp => congrArg Ring.inverse (hG hp)]
  refine hs.congr ha hb (h.isPotential σ hσ) (fun p hp => ?_) (h.isModelFraming hσ hf)
  rw [← hS hp]
  simp only [gaugedPotential, gaugedLead, hG hp, hC hp, fderivWithin_congr hG (hG hp)]

/-- **The sign of a border is constant along a path of operators in gauges** that it frames. -/
theorem sign_eq (hf : ∀ σ ∈ Icc (0 : ℝ) 1, f.IsFraming (fieldOperator (gaugedLead (Q σ)) (B σ))
    (stripSections d) (stripTargets d) (stripForms d)) :
    s (gaugedPotential (Q 1) (B 1)) (changeBorder (Q 1) (fun p => Ring.inverse (Q 1 p)) f) =
      s (gaugedPotential (Q 0) (B 0)) (changeBorder (Q 0) (fun p => Ring.inverse (Q 0 p)) f) := by
  have h0 := hf 0 (left_mem_Icc.2 zero_le_one)
  exact hs.fieldMul_eq ha hb h.isPotential h.continuous_potential h.continuous_field
    (h.continuous_field.inverse h.isUnit fun σ hσ => by
      obtain ⟨C, hC⟩ := (h.hasBoundedDeriv σ hσ).2.1.2 0
      exact ⟨C, fun p hp => by simpa using hC p hp⟩) f h0.1 h0.2.1
    fun σ hσ => h.isModelFraming hσ (hf σ hσ)

end IsGaugedPath

variable (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally)
  (hsgn : IsModelSigns sgn) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
  (hc : StripRep.IsContinuousFamily r x y)
include hI hF hr hc hsgn

/-- **The sign in a gauge is locally constant** along the family. -/
theorem eventually_gaugeSign_eq {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {k₀ : ℤ}
    {G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG₀ : IsGauge F (r τ₀) x y k₀ G₀)
    {f : StripBorder d}
    (hf : f.IsFraming ((r τ₀).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∀ k G, IsGauge F (r τ) x y k G →
      f.IsFraming ((r τ).operator (complexPath d X)) (stripSections d) (stripTargets d)
        (stripForms d) →
      gaugeSign sgn F (r τ) x y k G f = gaugeSign sgn F (r τ₀) x y k₀ G₀ f := by
  obtain ⟨η, hη, hframe⟩ := exists_isFraming_gaugedPath (hr τ₀ hτ₀) hI.1
    ⟨hI.realises (p := 4) two_lt_four four_ne_top hF (hr τ₀ hτ₀),
      hI.isFredholm (p := 4) two_lt_four four_ne_top hF (hr τ₀ hτ₀)⟩ hf
  filter_upwards [hG₀.eventually_exists_gaugedPath hF hr hc hτ₀ hη, self_mem_nhdsWithin]
    with τ ⟨G', Q, B, hG', h, hQ0, hB0, hQ1, hB1, hclose⟩ hτ k G hG hfτ
  rw [gaugeSign_eq_gaugeSign hI hF (hr τ hτ) hsgn hG' hG hfτ]
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) (hr τ₀ hτ₀) k₀
  have hs := hsgn _ _ ha hb
  have hf' := fun σ hσ => hframe _ _ Q B h σ hσ (hclose σ hσ)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  exact (h.sign_congr ha hb hs h1 (hf' 1 h1) hQ1 hB1 fun p hp =>
    hG'.gaugedPotential_eq (hr τ hτ) hp).trans ((h.sign_eq ha hb hs hf').trans
      (h.sign_congr ha hb hs h0 (hf' 0 h0) hQ0 hB0 fun p hp =>
        hG₀.gaugedPotential_eq (hr τ₀ hτ₀) hp).symm)

/-- **A border that frames along an interval keeps its sign.** -/
theorem gaugeSign_eq_of_framing {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huv : u ≤ v) {f : StripBorder d}
    (hf : ∀ τ ∈ Icc u v, f.IsFraming ((r τ).operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d))
    {ku kv : ℤ} {Gu Gv : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hGu : IsGauge F (r u) x y ku Gu) (hGv : IsGauge F (r v) x y kv Gv) :
    gaugeSign sgn F (r v) x y kv Gv f = gaugeSign sgn F (r u) x y ku Gu f := by
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
  have hex : ∀ τ ∈ Icc u v, ∃ k G, IsGauge F (r τ) x y k G := fun τ hτ =>
    (exists_gauge hF (hr τ (hsub hτ))).imp fun k ⟨G, hG, _⟩ => ⟨G, hG⟩
  choose! k G hG using hex
  set s : ℝ → ℤ := fun τ => gaugeSign sgn F (r τ) x y (k τ) (G τ) f
  have hcont : ContinuousOn s (Icc u v) := fun τ hτ => by
    refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => s τ) ?_ rfl
    filter_upwards [(eventually_gaugeSign_eq hI hF hsgn hr hc (hsub hτ) (hG τ hτ)
      (hf τ hτ)).filter_mono (nhdsWithin_mono τ hsub), self_mem_nhdsWithin] with t ht htI
    exact ht _ _ (hG t htI) (hf t htI)
  have hul : u ∈ Icc u v := left_mem_Icc.2 huv
  have hvr : v ∈ Icc u v := right_mem_Icc.2 huv
  rw [gaugeSign_eq_gaugeSign hI hF (hr v hv) hsgn (hG v hvr) hGv (hf v hvr),
    gaugeSign_eq_gaugeSign hI hF (hr u hu) hsgn (hG u hul) hGu (hf u hul)]
  exact isPreconnected_Icc.constant hcont hvr hul

/-- **The law at the complex structure along a family.**  The sign in gauges changes by the
transported sign. -/
theorem gaugeSign_transport {k₀ k₁ : ℤ} {G₀ G₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {f g : StripBorder d} {σ : ℤ} (hG₀ : IsGauge F (r 0) x y k₀ G₀)
    (hG₁ : IsGauge F (r 1) x y k₁ G₁)
    (hf : f.IsFraming ((r 0).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hg : g.IsFraming ((r 1).operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hσ : TransportSign (fun τ => (r τ).operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d) f g σ) :
    gaugeSign sgn F (r 1) x y k₁ G₁ g = σ * gaugeSign sgn F (r 0) x y k₀ G₀ f := by
  obtain ⟨-, N, t, b, t0, t1, hm, hfr, -, rfl⟩ := hσ
  have ht : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨t0 ▸ hm.monotone (Fin.zero_le i), t1 ▸ hm.monotone (Fin.le_last i)⟩
  have hex : ∀ i, ∃ k G, IsGauge F (r (t i)) x y k G := fun i =>
    (exists_gauge hF (hr _ (ht i))).imp fun k ⟨G, hG, _⟩ => ⟨G, hG⟩
  choose K Γ hΓ using hex
  have hle : ∀ i : Fin (N + 1), t i.castSucc ≤ t i.succ := fun i =>
    hm.monotone Fin.castSucc_lt_succ.le
  have hl : ∀ i : Fin (N + 1), t i.castSucc ∈ Icc (t i.castSucc) (t i.succ) := fun i =>
    left_mem_Icc.2 (hle i)
  have hr' : ∀ i : Fin (N + 1), t i.succ ∈ Icc (t i.castSucc) (t i.succ) := fun i =>
    right_mem_Icc.2 (hle i)
  -- the sign of the border of a segment at its left end
  set P : Fin (N + 1) → ℤ := fun i =>
    gaugeSign sgn F (r (t i.castSucc)) x y (K i.castSucc) (Γ i.castSucc) (b i)
  have hseg : ∀ i, gaugeSign sgn F (r (t i.succ)) x y (K i.succ) (Γ i.succ) (b i) = P i := fun i =>
    gaugeSign_eq_of_framing hI hF hsgn hr hc (ht _) (ht _) (hle i) (hfr i) (hΓ _) (hΓ _)
  have hstep : ∀ j : Fin N, P j.succ = P j.castSucc *
      relSign ((r (t j.succ.castSucc)).operator (complexPath d X)) (stripSections d)
        (stripTargets d) (stripForms d) (b j.castSucc) (b j.succ) := fun j => by
    rw [← hseg j.castSucc, Fin.succ_castSucc]
    refine gaugeSign_mul_relSign hI hF (hr _ (ht _)) hsgn (hΓ _) ?_ (hfr _ _ (hl j.succ))
    have := hfr j.castSucc _ (hr' j.castSucc)
    rwa [Fin.succ_castSucc] at this
  have hprod : P (Fin.last N) = P 0 * ∏ j : Fin N,
      relSign ((r (t j.succ.castSucc)).operator (complexPath d X)) (stripSections d)
        (stripTargets d) (stripForms d) (b j.castSucc) (b j.succ) := by
    exact eq_mul_prod_of_step hstep
  have hend : gaugeSign sgn F (r 1) x y k₁ G₁ (b (Fin.last N)) = P (Fin.last N) := by
    have := hseg (Fin.last N)
    rw [← this, Fin.succ_last]
    have hb : (b (Fin.last N)).IsFraming ((r (t (Fin.last (N + 1)))).operator (complexPath d X))
        (stripSections d) (stripTargets d) (stripForms d) := by
      have := hfr (Fin.last N) _ (hr' _)
      rwa [Fin.succ_last] at this
    have hG₁' : IsGauge F (r (t (Fin.last (N + 1)))) x y k₁ G₁ := t1.symm ▸ hG₁
    rw [← gaugeSign_eq_gaugeSign hI hF (hr _ (ht _)) hsgn (hΓ _) hG₁' hb, t1]
  have hstart : gaugeSign sgn F (r 0) x y k₀ G₀ (b 0) = P 0 := by
    have hG₀' : IsGauge F (r (t (Fin.castSucc 0))) x y k₀ G₀ := by
      rw [Fin.castSucc_zero, t0]; exact hG₀
    have := gaugeSign_eq_gaugeSign hI hF (hr _ (ht _)) hsgn (hΓ _) hG₀' (hfr 0 _ (hl 0))
    simpa only [P, Fin.castSucc_zero, t0] using this
  have hb0 : (b 0).IsFraming ((r 0).operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d) := by
    have := hfr 0 _ (hl 0)
    rwa [Fin.castSucc_zero, t0] at this
  have hb1 : (b (Fin.last N)).IsFraming ((r 1).operator (complexPath d X)) (stripSections d)
      (stripTargets d) (stripForms d) := by
    have := hfr (Fin.last N) _ (hr' _)
    rwa [Fin.succ_last, t1] at this
  rw [gaugeSign_mul_relSign hI hF (hr 1 (right_mem_Icc.2 zero_le_one)) hsgn hG₁ hb1 hg, hend,
    hprod, ← hstart, gaugeSign_mul_relSign hI hF (hr 0 (left_mem_Icc.2 zero_le_one)) hsgn hG₀
      hf hb0]
  ring

end FloerAnalysis.Orientation
