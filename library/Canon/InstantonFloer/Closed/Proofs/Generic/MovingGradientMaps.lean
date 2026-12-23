/-
The gradients of the families of coefficient paths and surfaces are time maps in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionJets
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityFields
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularHomotopy
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGradient
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.TimeMapFamilies

/-!
# Gradients given by time maps

Gradients made of the gradient of one moving perturbation and the moved gradient of another are,
in every order from the second, values of a time map of the parameter and the field as soon as
both perturbations are time maps of the parameter.  The gradients of interpolating data with the
paths of sequences added are of this kind, and so are those of contractions with given smooth
coefficients and the surfaces of sequences, over the parameter and the sequence.

## Main results

* `FarTopology.InstantonClosed.hasGradientMaps_of_moving`: two moving perturbations.
* `FarTopology.InstantonClosed.hasGradientMaps_withPath`: interpolating data with paths.
* `FarTopology.InstantonClosed.exists_surfaceElements`: contractions with surfaces as two moving
  perturbations.
* `FarTopology.InstantonClosed.hasGradientMaps_surfaceGradient`: contractions with surfaces.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {P' : PerturbationFamily e'}

/-- **Gradients of two moving perturbations are given by time maps.** -/
theorem hasGradientMaps_of_moving {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X → ℝ → Form M → Form M} {c : ℝ × X → P.Element} {c' : ℝ × X → P'.Element}
    (hc : IsTimeMap c) (hc' : IsTimeMap c')
    (hG : ∀ q t A, IsConnection A → G q t A = P.gradient (c (t, q)) A +
      matForm (cofactorField e' e) (P'.gradient (c' (t, q)) (matForm (e.transition e') A))) :
    HasGradientMaps e G := fun n hn => by
  obtain ⟨Φ, hΦs, hΦb, hΦ, -⟩ := exists_contDiff_gradientMap P
    (isConnection_trivial (M := M)) hn
  obtain ⟨Φ', hΦ's, hΦ'b, hΦ', -⟩ := exists_contDiff_gradientMap P'
    (isConnection_trivial (M := M)) hn
  obtain ⟨U, hU⟩ := exists_matFormMap e e' hn (contMDiff_transition e e')
  obtain ⟨V, hV⟩ := exists_matFormMap e' e hn (T := cofactorField e' e) fun a b => by
    simp only [cofactorField_apply]
    exact ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _)).sub
      ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _))
  have hq := IsTimeMap.linear (ContinuousLinearMap.fst ℝ X (Completion (PairFields e)))
  have hx := IsTimeMap.linear (ContinuousLinearMap.snd ℝ X (Completion (PairFields e)))
  have h1 := (isTimeMap_comp_clm hΦs
    (ContinuousLinearMap.snd ℝ ℝ (P.Element × Completion (PairFields e))) fun l r =>
      (hΦb l r).imp fun C hC z hz => hC z.2 hz).comp ((hc.comp hq).prod hx)
  have h2 := ((isTimeMap_comp_clm hΦ's
    (ContinuousLinearMap.snd ℝ ℝ (P'.Element × Completion (PairFields e'))) fun l r =>
      (hΦ'b l r).imp fun C hC z hz => hC z.2 hz).comp ((hc'.comp hq).prod (hx.map U))).map V
  refine ⟨_, h1.add h2, fun t q u h => ?_⟩
  have hu := (isSmoothPair_toPair u).2.2
  have hTu := isConnection_matForm e e' hu
  show Φ (c (t, q), (solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) +
    V (Φ' (c' (t, q),
      U ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u))) =
    (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (formField e (G q t (toPair u).2) h)
  rw [hΦ, hU u hTu, hΦ', hV _ (isConnection_matForm_cofactor e' e
    (isSmoothPair_toPair (e := e') (formField e' _ _)).2.2), ← map_add]
  refine congrArg _ (toPair_injective ?_)
  simp only [map_add, toPair_formField, zero_add, Prod.mk_add_mk]
  rw [hG q t _ hu]

omit [CompactSpace M] [T2Space M] in
variable (P) in
/-- The paths of sequences are a time map to operators applied to the sequence. -/
theorem isTimeMap_coefficientPath :
    IsTimeMap fun z : ℝ × lp (fun _ : ℕ => P.Element) 1 => coefficientPath P z.2 z.1 := by
  have := P.completeSpace_element
  obtain ⟨L, hL, hLs, hLb⟩ := exists_operatorFamily (coefficientPath_add_smul P)
    (contDiff_coefficientPath P).1 (contDiff_coefficientPath P).2
  simp only [← hL]
  exact (isTimeMap_comp_clm hLs (ContinuousLinearMap.fst ℝ ℝ _) fun l r =>
    (hLb l).imp fun C hC z _ => hC _).clmApply IsTimeMap.position

variable {π : P.Element} {π' : P'.Element} (H : Homotopy P π P' π')

/-- **The gradients of interpolating data with paths added are given by time maps.** -/
theorem hasGradientMaps_withPath : HasGradientMaps e fun q => (withPath H q).baseGradient := by
  have hs : ∀ j, IsBddSmooth j Real.smoothTransition :=
    isBddSmooth_of_eventually_const Real.smoothTransition.contDiff (p := 0) (q := 1)
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
      (fun t ht => Real.smoothTransition.one_of_one_le ht.le)
  refine hasGradientMaps_of_moving (P := P) (P' := P')
    (c := fun z => (1 - Real.smoothTransition z.1) • π + coeffElement H z.1 +
      coefficientPath P z.2 z.1)
    (c' := fun z => Real.smoothTransition z.1 • π') ?_ ?_ fun q t A hA => ?_
  · exact (IsTimeMap.of_path fun j =>
      (((isBddSmooth_const (1 : ℝ) j).sub (hs j)).map ((1 : ℝ →L[ℝ] ℝ).smulRight π)).add
        (isBddSmooth_coeffElement H j)).add (isTimeMap_coefficientPath P)
  · exact IsTimeMap.of_path fun j => (hs j).map ((1 : ℝ →L[ℝ] ℝ).smulRight π')
  · show (withPath H q).baseGradient t A = _
    rw [baseGradient_eq (withPath H q) t hA, add_assoc _ (coeffElement H t)]
    rfl

variable (K : Homotopy P' π' P π) {T : ℝ} {c₀ : ℝ → ℝ → ℕ → ℝ} {ρ₀ : ℝ → ℝ → P.Element}

omit [CompactSpace M] [T2Space M] in
/-- **The two perturbations of contractions with surfaces**: time maps of the parameter and the
sequence, at rest far out, the first affine in the sequence and the second without it. -/
theorem exists_surfaceElements (hT : 1 ≤ T)
    (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
    (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0) :
    ∃ (c : ℝ × (ℝ × lp (fun _ : ℕ => P.Element) 1) → P.Element)
      (c' : ℝ × (ℝ × lp (fun _ : ℕ => P.Element) 1) → P'.Element),
      IsTimeMap c ∧ IsTimeMap c' ∧
      (∀ t q, T + 1 < |t| → c (t, q) = π ∧ c' (t, q) = 0) ∧
      (∀ t r a b (s : ℝ), c (t, (r, a + s • b)) =
          c (t, (r, a)) + s • coefficientSurface P T b (2 * r - 1 / 2, t) ∧
        c' (t, (r, a + s • b)) = c' (t, (r, a))) ∧
      ∀ q t A, IsConnection A → surfaceGradient H K T c₀ q t A = P.gradient (c (t, q)) A +
        matForm (cofactorField e' e) (P'.gradient (c' (t, q)) (matForm (e.transition e') A)) := by
  have := P.completeSpace_element
  obtain ⟨L, hL, hLs, hLb⟩ := exists_operatorFamily (coefficientSurface_add_smul P T)
    (contDiff_coefficientSurface P T).1 (contDiff_coefficientSurface P T).2
  -- the coefficients of the contraction, as functions of the time and the parameter
  set σ := Real.smoothTransition
  set Φ : ℝ × ℝ → P.Element := fun p => (1 - contractionStep p.2) •
      ((1 - σ (p.1 + T)) • π + coeffElement H (p.1 + T) + σ (p.1 - T) • π) +
    contractionStep p.2 • π + ρ₀ p.2 p.1 with hΦ
  set Φ' : ℝ × ℝ → P'.Element := fun p => (1 - contractionStep p.2) •
    ((σ (p.1 + T) - σ (p.1 - T)) • π' + coeffElement K (p.1 - T)) with hΦ'
  have hσ : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => σ (f p) := fun hf =>
    Real.smoothTransition.contDiff.comp hf
  have hstep : ContDiff ℝ ∞ fun p : ℝ × ℝ => contractionStep p.2 :=
    hσ ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 + T := contDiff_fst.add contDiff_const
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 - T := contDiff_fst.sub contDiff_const
  have hΦs : ContDiff ℝ ∞ Φ :=
    (((contDiff_const.sub hstep).smul ((((contDiff_const.sub (hσ hp)).smul contDiff_const).add
      ((contDiff_of_forall_isBddSmooth (isBddSmooth_coeffElement H)).comp hp)).add
        ((hσ hm).smul contDiff_const))).add (hstep.smul contDiff_const)).add
      (hρ₀.comp (contDiff_snd.prodMk contDiff_fst))
  have hΦ's : ContDiff ℝ ∞ Φ' :=
    (contDiff_const.sub hstep).smul ((((hσ hp).sub (hσ hm)).smul contDiff_const).add
      ((contDiff_of_forall_isBddSmooth (isBddSmooth_coeffElement K)).comp hm))
  have hΦt : IsTimeMap Φ := isTimeMap_of_eq_far hΦs (R := T + 1) (c := π) fun t r ht => by
    simp only [Φ, σ, hout r t ht.le, (concat_coefficients_far H K hT ht).1,
      (concat_coefficients_far H K hT ht).2.1, add_zero]
    module
  have hΦ't : IsTimeMap Φ' := isTimeMap_of_eq_far hΦ's (R := T + 1) (c := 0) fun t r ht => by
    simp only [Φ', σ, (concat_coefficients_far H K hT ht).1,
      (concat_coefficients_far H K hT ht).2.2, sub_self, zero_smul, add_zero, smul_zero]
  -- the surfaces are operators at the moved parameter and the time
  have hr := IsTimeMap.linear (ContinuousLinearMap.fst ℝ ℝ (lp (fun _ : ℕ => P.Element) 1))
  have hS : IsTimeMap fun z : ℝ × (ℝ × lp (fun _ : ℕ => P.Element) 1) =>
      coefficientSurface P T z.2.2 (2 * z.2.1 - 1 / 2, z.1) := by
    simp only [← hL]
    have h2 := IsTimeMap.linear
      (ContinuousLinearMap.snd ℝ ℝ (lp (fun _ : ℕ => P.Element) 1))
    exact ((isTimeMap_comp_clm hLs ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) fun l r => (hLb l).imp fun C hC z _ => hC _).comp
      (((IsTimeMap.const (2 : ℝ)).smul hr).sub (IsTimeMap.const (1 / 2 : ℝ)))).clmApply h2
  refine ⟨_, _, (hΦt.comp hr).add hS, hΦ't.comp hr, fun t q ht => ?_,
    fun t r a b s => ⟨?_, rfl⟩, fun q t A hA => ?_⟩
  · have hz : coefficientSurface P T q.2 (2 * q.1 - 1 / 2, t) = 0 :=
      coefficientSurface_eq_zero P T _ fun h => by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T + 1)] at h
        exact absurd (abs_lt.2 h.2) (not_lt.2 ht.le)
    have hstep := concat_coefficients_far H K hT ht
    simp only [hΦ, hΦ', σ, ContinuousLinearMap.coe_fst', hout _ t ht.le, hz, hstep.1, hstep.2.1,
      hstep.2.2, sub_self, zero_smul, add_zero, smul_zero, and_true]
    module
  · simp only [ContinuousLinearMap.coe_fst', coefficientSurface_add_smul, add_assoc]
  · obtain ⟨r, a⟩ := q
    have hA' := isConnection_matForm e e' hA
    have hsum : (fun i x => ∑' n, (c₀ + surfaceCoeff P T a) r t n • P.grad n A i x) =
        P.gradient (ρ₀ r t + coefficientSurface P T a (2 * r - 1 / 2, t)) A := by
      simp only [Pi.add_apply, hc₀]
      rfl
    show contractionGradient H K T (c₀ + surfaceCoeff P T a) r t A = _
    rw [contractionGradient, hsum, concatGradient_eq_moving H K hT t hA]
    simp only [hΦ, hΦ', σ, ContinuousLinearMap.coe_fst', add_assoc, gradient_add_element P _ _ hA,
      gradient_smul_element P _ _ hA, gradient_add_element P' _ _ hA',
      gradient_smul_element P' _ _ hA', matForm_add, matForm_smul, smul_add]
    abel

/-- **The gradients of contractions with surfaces are given by time maps** of the parameter and
the sequence. -/
theorem hasGradientMaps_surfaceGradient (hT : 1 ≤ T)
    (hρ₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ₀ p.1 p.2) (hc₀ : ∀ r t, c₀ r t = (ρ₀ r t).1)
    (hout : ∀ r t, T + 1 ≤ |t| → ρ₀ r t = 0) :
    HasGradientMaps e (surfaceGradient H K T c₀) := by
  obtain ⟨c, c', hc, hc', -, -, hG⟩ := exists_surfaceElements H K hT hρ₀ hc₀ hout
  exact hasGradientMaps_of_moving hc hc' hG

end FarTopology.InstantonClosed

end
