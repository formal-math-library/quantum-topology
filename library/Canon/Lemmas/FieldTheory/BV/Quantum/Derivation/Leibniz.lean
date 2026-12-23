/-
The Leibniz rule for operators on quantum observables given at a sequence of scales.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Dual
import Canon.Lemmas.FieldTheory.BV.Quantum.Derivation.Scales
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Connection
import Canon.Lemmas.FurtherTheory.BV.ObservableProduct

/-!
# The Leibniz rule from a sequence of scales

In each order and degree the product of observables on disjoint open sets is the product of series
at almost all parametrices of a sequence that tends to zero.  So an operator on quantum observables
that is a derivation of the product of functionals at these parametrices is one of the product of
observables.

## Main results

* `BVTheory.Quantisation.IsSmallScaleProduct.eventually_eq_mul`: products along a sequence of
  scales.
* `BVTheory.Quantisation.IsScaleDerivation.scaleMap_product`: the Leibniz rule.
-/

open scoped Manifold ContDiff
open Set Filter

noncomputable section

universe u

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
  {Φ : ℕ → Parametrix G} {k p q r : ℤ} {U V W : Set M}

/-- **A product along a sequence of scales that tends to zero** is in each order and degree the
product of series at almost all of them. -/
theorem IsSmallScaleProduct.eventually_eq_mul {O O' R : I.Family}
    (h : I.IsSmallScaleProduct O O' R) (hΦ : TendsToZero Φ) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hO : I.IsObservable U p O) (hO' : I.IsObservable V q O')
    (hR : I.IsObservable W r R) (a : ℕ × ℕ) : ∀ᶠ j in atTop,
      R (Φ j) a.1 a.2 = seriesObservableMul (O (Φ j)) (O' (Φ j)) a.1 a.2 := by
  obtain ⟨Z, hZ, L, hL, e⟩ := I.exists_common_eq_mul (fun _ _ _ h => h.isContractionKernel)
    exists_isPropagatorDifference (fun _ => G.exists_isWithin) hU hV hUV (B := {O}) (B' := {O'})
    (fun _ h => h ▸ hO) (fun _ h => h ▸ hO')
    (fun b =>
      let ⟨C, hCU, hC, Z, hZ, h⟩ := hO.support b.1 b.2
      ⟨C, hCU, hC, Z, hZ, fun _ e => e ▸ h⟩)
    (fun b =>
      let ⟨C, hCU, hC, Z, hZ, h⟩ := hO'.support b.1 b.2
      ⟨C, hCU, hC, Z, hZ, fun _ e => e ▸ h⟩) a
  exact (hΦ Z L hZ hL).mono fun j hj => e O rfl O' rfl W r R hR h (Φ j) ((Φ j).isSmallOver hj)

/-- **The Leibniz rule** for an operator that is a derivation at each of a sequence of scales. -/
theorem IsScaleDerivation.scaleMap_product {D : ℕ → Jet T.bundle →ₗ[ℝ] Jet T.bundle}
    (h : I.IsScaleDerivation Φ k D) (hΦ : TendsToZero Φ) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) {O O' R R₁ R₂ : QuantumSeries G} (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable V q O'.family) (hR : I.IsObservable univ (p + q) R.family)
    (hR₁ : I.IsObservable univ (p + k + q) R₁.family)
    (hR₂ : I.IsObservable univ (p + (q + k)) R₂.family)
    (e : I.IsObservableProduct O.family O'.family R.family)
    (e₁ : I.IsObservableProduct (I.scaleMap (Φ 0) (D 0) O).family O'.family R₁.family)
    (e₂ : I.IsObservableProduct O.family (I.scaleMap (Φ 0) (D 0) O').family R₂.family) :
    I.scaleMap (Φ 0) (D 0) R = R₁ + (k * p).negOnePow • R₂ := by
  have hDO := h.isObservable_scaleMap hΦ hO
  have hDO' := h.isObservable_scaleMap hΦ hO'
  have hs := FurtherTheory.BV.isSmallScaleProduct_of_isObservableProduct I hU hV hUV hO hO' e
  have hs₁ := FurtherTheory.BV.isSmallScaleProduct_of_isObservableProduct I hU hV hUV hDO hO' e₁
  have hs₂ := FurtherTheory.BV.isSmallScaleProduct_of_isObservableProduct I hU hV hUV hO hDO' e₂
  have huniv : ∀ {W : Set M} {d : ℤ} {Q : QuantumSeries G},
      I.IsObservable W d Q.family → I.IsObservable univ d Q.family := fun hQ =>
    hQ.mono isOpen_univ (subset_univ _)
  have hsum : I.IsObservable univ (p + q + k) (R₁ + (k * p).negOnePow • R₂).family := by
    let S := DifferentiableSpace.carrier (I.isConvenientOn_observablesDual (p := p + q + k)
      exists_isPropagatorDifference (fun _ => G.exists_isWithin) isOpen_univ)
    rw [add_right_comm] at hR₁
    rw [← add_assoc] at hR₂
    refine S.add_mem hR₁ ?_
    rw [Units.smul_def]
    exact zsmul_mem (show R₂ ∈ S from hR₂) _
  have key := (h.scaleMap_spec hR).1.ext_of_eventually exists_isPropagatorDifference hsum
    (Φ := Φ) fun i m => ?_
  · exact funext fun a => funext fun Ψ => congrFun (congrFun (congrFun key Ψ) a.1) a.2
  filter_upwards [hs.eventually_eq_mul hΦ hU hV hUV hO hO' hR (i, 1 + m),
    hs.eventually_eq_mul hΦ hU hV hUV hO hO' hR (i, m),
    hs₁.eventually_eq_mul hΦ hU hV hUV hDO hO' hR₁ (i, m),
    hs₂.eventually_eq_mul hΦ hU hV hUV hO hDO' hR₂ (i, m)] with j h1 h2 h3 h4 w hw
  obtain ⟨v, v', -, -, hD⟩ := h.apply_eq j m w hw
  have hc := hO.isClassicalObservable (Φ j)
  have hc' := hO'.isClassicalObservable (Φ j)
  have h5 : (I.scaleMap (Φ 0) (D 0) R).family (Φ j) i m w =
      D j (seriesObservableMul (O.family (Φ j)) (O'.family (Φ j)) i) m w := by
    rw [h.family_scaleMap hR, hD _ _ (hR.isClassicalObservable (Φ j) i),
      hD _ _ (seriesObservableMul_mem hc hc' i), h1, h2]
  have h6 : D j (seriesObservableMul (O.family (Φ j)) (O'.family (Φ j)) i) =
      seriesObservableMul ((I.scaleMap (Φ 0) (D 0) O).family (Φ j)) (O'.family (Φ j)) i +
        (k * p).negOnePow •
          seriesObservableMul (O.family (Φ j)) ((I.scaleMap (Φ 0) (D 0) O').family (Φ j)) i := by
    rw [seriesObservableMul, seriesObservableMul, seriesObservableMul, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [h.map_mul j p q _ _ (hc r.1) (hc' r.2), h.family_scaleMap (huniv hO),
      h.family_scaleMap (huniv hO')]
  rw [h5, h6]
  exact congrArg₂ (· + ·) (congrFun h3 w).symm
    (congrArg ((k * p).negOnePow • ·) (congrFun h4 w).symm)

end BVTheory.Quantisation
