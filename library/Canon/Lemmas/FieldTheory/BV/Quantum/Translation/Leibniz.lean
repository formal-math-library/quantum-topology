/-
The Leibniz rule for infinitesimal translations of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Bounded
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Family
import Canon.Lemmas.FurtherTheory.BV.ObservableProduct

/-!
# The Leibniz rule for infinitesimal translations of quantum observables

At small parametrices the product of two observables on disjoint open sets is the product of series,
and short translations keep the parametrices small.  So the derivative of the translates of a
product is given by the product rule at small parametrices, hence at all.

## Main results

* `BVTheory.Quantisation.IsTranslationInvariant.isAxisDeriv_product`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace BVTheory.Quantisation.IsTranslationInvariant

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  {I : Quantisation G} {hG : G.IsTranslationInvariant} (hI : I.IsTranslationInvariant hG)
  {Φ₁ : Parametrix G} (hΦ : ∀ x, hG.translate x Φ₁ = Φ₁) {p q r : ℤ}
  {O O' A A' R R₁ R₂ : QuantumSeries G} {U V : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}

include hI hΦ in
/-- The product rule for the translates at one parametrix. -/
theorem hasDerivAt_seriesObservableMul (hO : I.IsObservable univ p O.family)
    (hA : I.IsObservable univ p A.family) (h : QuantumSeries.IsAxisDeriv Φ₁ i O A)
    (hO' : I.IsObservable univ q O'.family) (hA' : I.IsObservable univ q A'.family)
    (h' : QuantumSeries.IsAxisDeriv Φ₁ i O' A') (Ψ : Parametrix G) (j m : ℕ)
    {w : Kernel T.bundle m} (hw : IsTestKernel w) : HasDerivAt (fun r : ℝ => seriesObservableMul
        ((QuantumSeries.translate hG (r • EuclideanSpace.single i 1) O).family Ψ)
        ((QuantumSeries.translate hG (r • EuclideanSpace.single i 1) O').family Ψ) j m w)
      (seriesObservableMul (A.family Ψ) (O'.family Ψ) j m w +
        seriesObservableMul (O.family Ψ) (A'.family Ψ) j m w) 0 := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  have hP := fun Φ Ψ : Parametrix G => (hex Φ Ψ).1
  have hc : ∀ {Q : QuantumSeries G} {d : ℤ}, I.IsObservable univ d Q.family →
      ∀ j, IsClassicalObservable univ d (Q.family Ψ j) := fun hQ => hQ.isClassicalObservable Ψ
  have hρ : ContDiff ℝ ∞ fun r : ℝ =>
      r • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)) := by fun_prop
  have key := ConvenientCurves.hasDerivAt_bilinear
    (I.isConvenientOn_observablesDual (p := p) hP hwithin isOpen_univ)
    (I.isConvenientOn_observablesDual (p := q) hP hwithin isOpen_univ)
    (b := fun X Y => seriesObservableMul (X.family Ψ) (Y.family Ψ) j m w)
    (fun c X _ X' _ Y _ => ?_) (fun c X hX Y hY Y' hY' => ?_)
    (fun B hB hb B' hB' hb' => I.exists_bound_seriesObservableMul hP hwithin hB hB'
      ((I.isScalarlyBounded_observablesDual_iff_isBoundedObservables hP hwithin isOpen_univ hB).1
        hb)
      ((I.isScalarlyBounded_observablesDual_iff_isBoundedObservables hP hwithin isOpen_univ hB').1
        hb') Ψ j m hw.1)
    (fun t => hI.isObservable_translate (t • EuclideanSpace.single i 1) hO)
    (fun t => hI.isObservable_translate (t • EuclideanSpace.single i 1) hO')
    (fun φ => contDiff_dual_translate hI hΦ hO isOpen_univ hρ (fun _ _ _ => trivial) φ.2)
    (fun φ => contDiff_dual_translate hI hΦ hO' isOpen_univ hρ (fun _ _ _ => trivial) φ.2)
    (t := 0) hA (fun φ => ?_) hA' fun φ => ?_
  · simpa [QuantumSeries.translate_zero] using key
  · have e : seriesObservableMul (c • X.family Ψ + X'.family Ψ) (Y.family Ψ) =
        c • seriesObservableMul (X.family Ψ) (Y.family Ψ) +
          seriesObservableMul (X'.family Ψ) (Y.family Ψ) := by
      rw [seriesObservableMul_add_left]
      refine congrArg (· + _) (funext fun k => ?_)
      simp only [seriesObservableMul, Pi.smul_apply, observableMul_smul_left, Finset.smul_sum]
    exact congrFun (congrFun (congrFun e j) m) w
  · have e : seriesObservableMul (X.family Ψ) (c • Y.family Ψ + Y'.family Ψ) =
        c • seriesObservableMul (X.family Ψ) (Y.family Ψ) +
          seriesObservableMul (X.family Ψ) (Y'.family Ψ) := by
      refine (seriesObservableMul_add_right (B := c • Y.family Ψ) (hc hX)
        (hc ((I.isConvenientOn_observablesDual hP hwithin isOpen_univ).smul_mem c Y hY))
        (hc hY')).trans (congrArg (· + _) (funext fun k => ?_))
      simp only [seriesObservableMul, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ => observableMul_smul_right (hc hX _) c (hc hY _)
    exact congrFun (congrFun (congrFun e j) m) w
  · have h1 := hasDerivAt_dual_translate hI hΦ hO isOpen_univ hA h hρ (fun _ _ _ => trivial)
      (hasDerivAt_smul_single i 0) φ.2
    simpa [QuantumSeries.translate_zero] using h1.deriv.symm
  · have h1 := hasDerivAt_dual_translate hI hΦ hO' isOpen_univ hA' h' hρ (fun _ _ _ => trivial)
      (hasDerivAt_smul_single i 0) φ.2
    simpa [QuantumSeries.translate_zero] using h1.deriv.symm

include hG in
/-- Short translates of a product at small parametrices. -/
theorem exists_translate_product (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable V q O'.family) (hR : I.IsObservable univ r R.family)
    (h : I.IsSmallScaleProduct O.family O'.family R.family) (a : ℕ × ℕ) :
    ∃ Z, IsDiagonalNhd Z ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin Z → ∀ x, ‖x‖ ≤ 1 →
      ∀ w : Kernel T.bundle a.2, IsTestKernel w → QuantumSeries.translate hG x R a Ψ w =
        seriesObservableMul ((QuantumSeries.translate hG x O).family Ψ)
          ((QuantumSeries.translate hG x O').family Ψ) a.1 a.2 w := by
  obtain ⟨Z, hZ, e⟩ := h.exists_eq_mul hO hO' hR {a}
  refine ⟨_, hZ.forall_translate (isCompact_closedBall 0 1), fun Ψ hΨ x hx w hw => ?_⟩
  have h1 := e (hG.translate (-x) Ψ) (hG.isWithin_translate.2 (hΨ.trans fun y hy =>
    hy x (by simpa using hx))) a (Finset.mem_singleton_self a)
  have h2 := congrFun h1 (shiftKernel x w)
  rw [seriesObservableMul_apply _ _ _ _ (hw.shiftKernel x).1] at h2
  rw [seriesObservableMul_apply _ _ _ _ hw.1]
  refine h2.trans ?_
  exact (congrFun (congrFun (congrFun (seriesMul_translateSeries x (O.family (hG.translate (-x) Ψ))
    (O'.family (hG.translate (-x) Ψ))) a.1) a.2) w).symm

include hI hΦ in
/-- **The Leibniz rule** for the derivatives of translates. -/
theorem isAxisDeriv_product (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hO : I.IsObservable U p O.family) (hA : I.IsObservable U p A.family)
    (h : QuantumSeries.IsAxisDeriv Φ₁ i O A) (hO' : I.IsObservable V q O'.family)
    (hA' : I.IsObservable V q A'.family) (h' : QuantumSeries.IsAxisDeriv Φ₁ i O' A')
    (hR : I.IsObservable univ r R.family) (hR₁ : I.IsObservable univ r R₁.family)
    (hR₂ : I.IsObservable univ r R₂.family) (e : I.IsObservableProduct O.family O'.family R.family)
    (e₁ : I.IsObservableProduct A.family O'.family R₁.family)
    (e₂ : I.IsObservableProduct O.family A'.family R₂.family) :
    QuantumSeries.IsAxisDeriv Φ₁ i R (R₁ + R₂) := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  have hP := fun Φ Ψ : Parametrix G => (hex Φ Ψ).1
  have huniv : ∀ {W : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {Q : QuantumSeries G},
      I.IsObservable W d Q.family → I.IsObservable univ d Q.family := fun hQ =>
    hQ.mono isOpen_univ (subset_univ _)
  obtain ⟨D, hD, hRD⟩ := exists_isAxisDeriv (hG := hG) (Φ₁ := Φ₁) hR i
  have hsum : I.IsObservable univ r (R₁ + R₂).family :=
    (I.isConvenientOn_observablesDual (p := r) hP hwithin isOpen_univ).add_mem _ hR₁ _ hR₂
  suffices D = R₁ + R₂ from this ▸ hRD
  have e := IsObservable.ext_of_scales hP hwithin hD hsum fun j m => ?_
  · exact funext fun a => funext fun Φ => congrFun (congrFun (congrFun e Φ) a.1) a.2
  obtain ⟨Z, hZ, hRZ⟩ := exists_translate_product (hG := hG) hO hO' hR
    (FurtherTheory.BV.isSmallScaleProduct_of_isObservableProduct I hU hV hUV hO hO' e) (j, m)
  obtain ⟨Z₁, hZ₁, hZ₁e⟩ := (FurtherTheory.BV.isSmallScaleProduct_of_isObservableProduct I hU hV hUV
    hA hO' e₁).exists_eq_mul hA hO' hR₁ {(j, m)}
  obtain ⟨Z₂, hZ₂, hZ₂e⟩ := (FurtherTheory.BV.isSmallScaleProduct_of_isObservableProduct I hU hV hUV
    hO hA' e₂).exists_eq_mul hO hA' hR₂ {(j, m)}
  refine ⟨Z ∩ (Z₁ ∩ Z₂), hZ.inter (hZ₁.inter hZ₂), fun Ψ hΨ w hw => ?_⟩
  refine (hasDerivAt_translate hI hΦ hR hD hRD (j, m) Ψ hw).unique ?_
  refine ((hasDerivAt_seriesObservableMul hI hΦ (huniv hO) (huniv hA) h (huniv hO') (huniv hA') h' Ψ
    j m hw).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with r hr
    exact hRZ Ψ (fun x hx => (hΨ hx).1) _ (by simpa [norm_smul] using hr) w hw
  · exact congrArg₂ (· + ·)
      (congrFun (hZ₁e Ψ (fun x hx => (hΨ hx).2.1) _ (Finset.mem_singleton_self _)) w).symm
      (congrFun (hZ₂e Ψ (fun x hx => (hΨ hx).2.2) _ (Finset.mem_singleton_self _)) w).symm

end BVTheory.Quantisation.IsTranslationInvariant
