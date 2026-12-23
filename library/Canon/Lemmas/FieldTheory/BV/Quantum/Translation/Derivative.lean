/-
Derivatives of the translates of a quantum observable.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Dual
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Observable
import Canon.Lemmas.FieldTheory.BV.Translation.Sections
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Connection
import Canon.Lemmas.StatementNotions.QuantumObservables.Existence

/-!
# Translates of quantum observables depend smoothly on the vector

At a parametrix that translations do not change the derivatives of the translates of an observable
are those of its coefficients.  The observables with these values are the derivatives at every
parametrix: the flow keeps bounds, so also the bounds of the remainders of order two.

## Main definitions

* `BVTheory.QuantumSeries.IsAxisDeriv`: the derivative along an axis, read at one parametrix.

## Main results

* `BVTheory.Quantisation.IsTranslationInvariant.contDiff_translate`: translates are smooth in the
  vector at every parametrix.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

/-- The remainder of order two of a smooth function at the origin. -/
theorem exists_abs_sub_fderiv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : V → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ C, ∀ v, ‖v‖ ≤ 1 → |g v - g 0 - fderiv ℝ g 0 v| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨K, hK⟩ := ((hg.fderiv_right (m := 1) (by norm_cast)).contDiffOn
    (s := Metric.closedBall (0 : V) 1)).exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 1)
      (isCompact_closedBall 0 1)
  refine ⟨K, fun v hv => ?_⟩
  have h := (convex_closedBall (0 : V) ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := g) (f' := fun x => fderiv ℝ g x) (φ := fderiv ℝ g 0) (C := K * ‖v‖) (x := 0) (y := v)
    (fun x _ => (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) (fun x hx => ?_)
    (by simp) (by simp)
  · simpa [pow_two, mul_assoc, Real.norm_eq_abs] using h
  · have hx' : ‖x‖ ≤ ‖v‖ := by simpa using hx
    have := hK.dist_le_mul x (by simpa using hx'.trans hv) 0 (by simp)
    rw [dist_eq_norm, dist_zero_right] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx' K.2)

namespace BVTheory

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}

/-- `O'` is the derivative of the translates of `O` along an axis, read at the parametrix `Φ`. -/
def QuantumSeries.IsAxisDeriv (Φ : Parametrix G) (i : Fin n) (O O' : QuantumSeries G) : Prop :=
  ∀ j, O'.family Φ j = derivJet i (O.family Φ j)

/-- The coefficient of a series at a parametrix, as a linear map. -/
def QuantumSeries.coeffMap (a : ℕ × ℕ) (Φ : Parametrix G) :
    QuantumSeries G →ₗ[ℝ] Functional T.bundle a.2 where
  toFun O := O a Φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The line along an axis. -/
theorem hasDerivAt_smul_single (i : Fin n) (t : ℝ) :
    HasDerivAt (fun r : ℝ => r • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.single i 1) t := by
  simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))

/-- A vector in its coordinates, under a linear form. -/
theorem map_eq_sum_single (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp

namespace Quantisation.IsTranslationInvariant

variable {I : Quantisation G} {hG : G.IsTranslationInvariant} (hI : I.IsTranslationInvariant hG)
  {Φ₁ : Parametrix G} (hΦ : ∀ x, hG.translate x Φ₁ = Φ₁) {p : ℤ} {O : QuantumSeries G}

include hG in
/-- The derivative along an axis exists. -/
theorem exists_isAxisDeriv (hO : I.IsObservable univ p O.family) (i : Fin n) :
    ∃ O' : QuantumSeries G, I.IsObservable univ p O'.family ∧
      QuantumSeries.IsAxisDeriv Φ₁ i O O' := by
  obtain ⟨O', hO', h⟩ := I.exists_isObservable_family_eq Φ₁
    (A := fun j => derivJet i (O.family Φ₁ j)) fun j =>
      derivJet_mem hG.proj_eq i (hO.isClassicalObservable Φ₁ j)
  exact ⟨O', hO', fun j => congrFun h j⟩

include hΦ in
/-- Translates at an invariant parametrix. -/
theorem translate_apply_of_eq (x : EuclideanSpace ℝ (Fin n)) (O : QuantumSeries G) (b : ℕ × ℕ) :
    QuantumSeries.translate hG x O b Φ₁ = translateFunctional x (O b Φ₁) :=
  congrArg (fun Φ => translateFunctional x (O b Φ)) (hΦ (-x))

include hI hΦ in
/-- **The remainder of order two of the translates**, at every parametrix. -/
theorem exists_bound_remainder (hO : I.IsObservable univ p O.family) {O' : Fin n → QuantumSeries G}
    (hO' : ∀ i, I.IsObservable univ p (O' i).family)
    (h : ∀ i, QuantumSeries.IsAxisDeriv Φ₁ i O (O' i)) (a : ℕ × ℕ) (Φ : Parametrix G)
    {w : Kernel T.bundle a.2} (hw : IsTestKernel w) : ∃ C, ∀ v, ‖v‖ ≤ 1 →
      |QuantumSeries.translate hG v O a Φ w - O a Φ w - ∑ i, v i * O' i a Φ w| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  let S := DifferentiableSpace.carrier
    (I.isConvenientOn_observablesDual (p := p) (fun Φ Ψ => (hex Φ Ψ).1) hwithin isOpen_univ)
  let R : EuclideanSpace ℝ (Fin n) → QuantumSeries G := fun v =>
    (‖v‖ ^ 2)⁻¹ • (QuantumSeries.translate hG v O - O - ∑ i, v i • O' i)
  have hR : ∀ v, R v ∈ S := fun v => S.smul_mem _ (S.sub_mem (S.sub_mem
    (hI.isObservable_translate v hO) hO) (S.sum_mem fun i _ => S.smul_mem _ (hO' i)))
  have hRb : ∀ v (b : ℕ × ℕ) (Φ : Parametrix G), R v b Φ = (‖v‖ ^ 2)⁻¹ •
      (QuantumSeries.translate hG v O b Φ - O b Φ - ∑ i, v i • O' i b Φ) := fun v b Φ => by
    have h1 := map_sum (QuantumSeries.coeffMap b Φ) (fun i => v i • O' i) Finset.univ
    exact congrArg (fun F => (‖v‖ ^ 2)⁻¹ • (QuantumSeries.translate hG v O b Φ - O b Φ - F)) h1
  have hOb : ∀ b : ℕ × ℕ, ∃ K, IsCompact K ∧
      O b Φ₁ ∈ observableTerms T.bundle b.2 K p := fun b => by
    obtain ⟨K, -, hK, hs⟩ := hO.hasCompactSupportIn Φ₁ b.1 b.2
    exact ⟨K, hK, (hO.isClassicalObservable Φ₁ b.1).coeff_of_subset hK hs⟩
  have hsupp : ∀ b : ℕ × ℕ, ∃ C, IsCompact C ∧ ∀ Q ∈ R '' {v | ‖v‖ ≤ 1},
      distSupport (Q b Φ₁) ⊆ univ.pi fun _ => C := fun b => by
    obtain ⟨K, hK, hb⟩ := hOb b
    let D := (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => q.1 + q.2) ''
      (K ×ˢ Metric.closedBall 0 1)
    refine ⟨D, (hK.prod (isCompact_closedBall 0 1)).image (by fun_prop), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hKD : K ⊆ D := fun y hy => ⟨(y, 0), ⟨hy, by simp⟩, add_zero y⟩
    have hm : R v b Φ₁ ∈ observableTerms T.bundle b.2 D p := by
      rw [hRb]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_
        (observableTerms_mono hKD hb))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_))
      · rw [translate_apply_of_eq hΦ]
        refine ⟨hb.1.translateFunctional hG.proj_eq v, ?_, hb.2.2.1.translateFunctional v,
          hb.2.2.2.translateFunctional v⟩
        obtain ⟨C, hCK, hC, hs⟩ := hb.2.1.translateFunctional v
        exact ⟨C, fun y hy => ⟨(y - v, v), ⟨hCK hy, by simpa using hv⟩, sub_add_cancel y v⟩, hC, hs⟩
      · refine observableTerms_mono hKD
          (((hO' i).isClassicalObservable Φ₁ b.1).coeff_of_subset hK ?_)
        rw [h i b.1]
        exact (distSupport_derivJet hG.proj_eq (hO.isClassicalObservable Φ₁ b.1) i b.2).trans
          hb.2.1.distSupport_subset
    exact hm.2.1.distSupport_subset
  have h0 : ∀ (b : ℕ × ℕ) (u : Kernel T.bundle b.2), IsTestKernel u →
      ∃ c : ℝ, ∀ Q ∈ R '' {v | ‖v‖ ≤ 1}, |Q b Φ₁ u| ≤ c := fun b u hu => by
    have hc := hO.isClassicalObservable Φ₁ b.1
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v => translateJet v (O.family Φ₁ b.1) b.2 u
    have hg : ContDiff ℝ ∞ g := (isSmoothJetFamily_translateJet hc).contDiff hu.1
    obtain ⟨C, hC⟩ := exists_abs_sub_fderiv_le hg
    have hd : ∀ i, fderiv ℝ g 0 (EuclideanSpace.single i 1) = O' i b Φ₁ u := fun i => by
      have h1 := hasJetDeriv_translateJet hc 0 i b.2 u hu.1
      rw [translateJet_zero hG.proj_eq (derivJet_mem hG.proj_eq i hc), ← h i b.1] at h1
      have h2 := (hasDerivAt_smul_single i 0).const_add (0 : EuclideanSpace ℝ (Fin n))
      have h3 : HasFDerivAt g (fderiv ℝ g 0)
          (0 + (0 : ℝ) • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))) := by
        simpa using (hg.differentiable (by simp) 0).hasFDerivAt
      have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
      exact h4.unique h1
    refine ⟨|C|, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 := hC v hv
    rw [map_eq_sum_single] at h1
    simp only [hd] at h1
    simp only [g, translateJet_apply _ _ hu.1, shiftKernel_zero] at h1
    have h2 : R v b Φ₁ u = (‖v‖ ^ 2)⁻¹ * (O b Φ₁ (shiftKernel v u) - O b Φ₁ u -
        ∑ i, v i * O' i b Φ₁ u) := by
      rw [hRb, translate_apply_of_eq hΦ]
      simp [Finset.sum_apply, translateFunctional]
    rw [h2, abs_mul, abs_of_nonneg (by positivity)]
    obtain rfl | hv0 := eq_or_ne v 0
    · simp
    · rw [inv_mul_le_iff₀ (by positivity), mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference Φ₁ Φ
  obtain ⟨C, hC⟩ := I.exists_bound_of_scale hP hP.isContractionKernel
    (B := R '' {v | ‖v‖ ≤ 1}) (p := p) (U := univ) (by rintro _ ⟨v, -, rfl⟩; exact hR v) a
    (fun b _ => hsupp b) (fun b _ => h0 b) hw
  refine ⟨C, fun v hv => ?_⟩
  have h1 : |(‖v‖ ^ 2)⁻¹ * (QuantumSeries.translate hG v O a Φ w - O a Φ w -
      ∑ i, v i * O' i a Φ w)| ≤ C := by
    have h2 := hC _ ⟨v, hv, rfl⟩
    rw [hRb] at h2
    simpa [Finset.sum_apply] using h2
  obtain rfl | hv0 := eq_or_ne v 0
  · simp [QuantumSeries.translate_zero]
  · have hp : 0 < ‖v‖ ^ 2 := by positivity
    rwa [abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp, mul_comm] at h1

include hΦ in
/-- At an invariant parametrix translates are those of series of observables. -/
theorem family_translate (hO : I.IsObservable univ p O.family) (x : EuclideanSpace ℝ (Fin n))
    (j : ℕ) : (QuantumSeries.translate hG x O).family Φ₁ j = translateJet x (O.family Φ₁ j) :=
  funext fun k => (translate_apply_of_eq hΦ x O (j, k)).trans
    ((hO.isDistribution Φ₁ j k).translateFunctional_eq x)

include hΦ in
/-- Translations keep derivatives along the axes. -/
theorem isAxisDeriv_translate (hO : I.IsObservable univ p O.family) {i : Fin n}
    {O' : QuantumSeries G} (hO' : I.IsObservable univ p O'.family)
    (h : QuantumSeries.IsAxisDeriv Φ₁ i O O') (x : EuclideanSpace ℝ (Fin n)) :
    QuantumSeries.IsAxisDeriv Φ₁ i (QuantumSeries.translate hG x O)
      (QuantumSeries.translate hG x O') := fun j => by
  rw [family_translate hΦ hO, family_translate hΦ hO', h j,
    derivJet_translateJet hG.proj_eq i x (hO.isClassicalObservable Φ₁ j)]

include hI hΦ in
/-- **The derivative of the translates at every parametrix.** -/
theorem hasFDerivAt_translate (hO : I.IsObservable univ p O.family) {O' : Fin n → QuantumSeries G}
    (hO' : ∀ i, I.IsObservable univ p (O' i).family)
    (h : ∀ i, QuantumSeries.IsAxisDeriv Φ₁ i O (O' i)) (a : ℕ × ℕ) (Φ : Parametrix G)
    {w : Kernel T.bundle a.2} (hw : IsTestKernel w) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x => QuantumSeries.translate hG x O a Φ w)
      (∑ i, (QuantumSeries.translate hG x (O' i) a Φ w) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have huniv : ∀ {Q : QuantumSeries G}, I.IsObservable univ p Q.family →
      I.IsObservable univ p (QuantumSeries.translate hG x Q).family := fun hQ =>
    hI.isObservable_translate x hQ
  obtain ⟨C, hC⟩ := exists_bound_remainder hI hΦ (huniv hO) (fun i => huniv (hO' i))
    (fun i => isAxisDeriv_translate hΦ hO (hO' i) (h i) x) a Φ hw
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 ?_
  refine Asymptotics.IsBigO.trans_isLittleO (.of_bound C ?_)
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) one_pos] with v hv
  have h1 := hC v (by simpa using hv)
  rw [QuantumSeries.translate_translate, add_comm v x] at h1
  simpa [mul_comm] using h1

include hI hΦ in
/-- **Translates of an observable are smooth in the vector** at every parametrix. -/
theorem contDiff_translate (hO : I.IsObservable univ p O.family) (a : ℕ × ℕ) (Φ : Parametrix G)
    {w : Kernel T.bundle a.2} (hw : IsTestKernel w) :
    ContDiff ℝ ∞ fun x => QuantumSeries.translate hG x O a Φ w := by
  refine contDiff_infty.2 fun k => ?_
  induction k generalizing O with
  | zero =>
    choose O' hO' h using exists_isAxisDeriv (hG := hG) (Φ₁ := Φ₁) hO
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_translate hI hΦ hO hO' h a Φ hw x).continuousAt)
  | succ k ih =>
    choose O' hO' h using exists_isAxisDeriv (hG := hG) (Φ₁ := Φ₁) hO
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, ContDiff.sum fun i _ =>
      (ih (hO' i)).smul contDiff_const, hasFDerivAt_translate hI hΦ hO hO' h a Φ hw⟩

end Quantisation.IsTranslationInvariant

end BVTheory
