/-
The uniqueness by phases asked of glued points.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedUniqueness
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedRate

/-!
# Uniqueness by phases near glued points

Glued points which are transforms of spliced paths corrected by decaying forms move at a rate of
bounded integral, as do the points near spliced paths with all derivatives.  So, given the adjoint
solutions with the window field as test path along the glued points, a point near the broken
solution with the phase of a glued point is that point.

* `FarTopology.InstantonClosed.exists_eq_of_phases_before`,
  `FarTopology.InstantonClosed.exists_eq_of_phases_after`: the uniqueness clause of
  `exists_halfLine_before_of_points` and of `exists_halfLine_after_of_points`.
-/

open Set MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'} {K₂ : ℝ}
  (hD : IsSliceData e H.frame H.baseGradient K₂)

include hD

/-- **The uniqueness clause at the glued points before.** -/
theorem exists_eq_of_phases_before (hK₂ : 0 ≤ K₂) (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')
    (p : brokenBefore H d d' a c) {A : ℝ → Form M} {h : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d a p.1.1) {δ R₀ T₁ : ℝ} (hδ : 0 < δ)
    {E : ℝ → moduliSpace H d d' a c} {u : ℝ → ℝ → M → ℍ[ℝ]}
    {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {B b : ℝ → ℝ → Form M}
    (hBb : ∀ T t, B T t = preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) + b T t)
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) i x)
    (hE : ∀ T, T₁ ≤ T → ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (B T t) i x)
    (hu : ∀ T, T₁ ≤ T → ∀ t, u T t ∈ gaugeGroup M)
    (hbc : ∀ T, T₁ ≤ T → ∀ t, IsConnection (b T t))
    (hb : ∀ T, T₁ ≤ T → ∀ t i x, ‖b T t i x‖ ≤ R₀ * Real.exp (-δ * |t|) ∧
      ∀ k, ‖e.deriv k (b T t i) x‖ ≤ R₀ * Real.exp (-δ * |t|))
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε)
    (hadj : ∀ (χ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ χ → (∀ s, 0 ≤ χ s) →
      (∀ s, R < |s| → χ s = 0) →
      0 < ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)) →
      ∃ c₀ ≥ 0, ∀ᶠ T in atTop, HasTestAdjoint hD
        (isConnection_pathForm_of_mem H d d' _ (E T).2)
        (fun t => χ (t - -2 * T) • scaleForms e (density hD t)
          (moverField hD t (isConnection_pathForm_of_mem H d d' _ (E T).2 t))) c₀)
    (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (T₂ : ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R < |s| → χ s = 0)
    (hpos : 0 < ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)))
    (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVE : ∀ T, T₂ ≤ T → ∀ t ≤ 0, V T t = vectorField P π (pathForm (E T).1 t))
    (F : ℕ → moduliSpace H d d' a c) (S : ℕ → ℝ) (B' : ℕ → ℝ → Form M) (S' : ℕ → ℝ) (r : ℝ)
    (hS : Tendsto S atTop atTop) (hS' : Tendsto S' atTop atTop)
    (hFB : ∀ n t x i, (F n).1 (t, x) i = B' n t i x)
    (hjets : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B' n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e h (d.rep p.1.1))
          (fun t => A (t + r)) (fun t => gaugeTransform (H.frame t) h (p.1.2.2 t))
          (S' n) (s + S' n)) t i) x‖ ≤ ε) :
    ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ T, T₂ ≤ T → |T - S n| ≤ 1 →
      (∀ z, ‖(F n).1 z - (E T).1 z‖ ≤ ε₀) →
      neckPhase e χ (-2) V T (F n).1 = neckPhase e χ (-2) V T (E T).1 → F n = E T := by
  obtain ⟨-, ⟨⟨A', k₀⟩, hk, hA'⟩⟩ := p.2
  have hbp := isConnection_rep d p.1.1
  have hend := isConnection_gaugeTransform e' hk.1 (isConnection_rep d' c)
  have hL := homotopy_isFlowLine_gaugeTransform H hA.1 hbp hend (hA' ▸ hk.2.1)
  obtain ⟨K, hK⟩ := exists_rate_corrected_before H (isConnection_rep d a)
    (gaugeTransform_mem_criticalSet P π hA.1 (rep_mem_criticalSet d p.1.1))
    (isConnection_gaugeTransform e' hA.1 hend) hA.2.1 hL hδ R₀
  obtain ⟨K', hK'⟩ := exists_rate_near_before hπ hπ' p hA r hS' hFB hjets
  refine exists_eq_of_neckPhase_before hD hK₂ p hA hP hEP hχ.continuous hχs hV hVE
    (hadj χ R hχ hχ0 hχs hpos) (K := K) ?_ hS hK'
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop 3] with T hT hT3
  obtain ⟨ν, n, hν, hν0, hn, hnK, hvel, hm⟩ := hK T hT3
  refine ⟨ν, n, hν, hν0, hn, hnK, hvel, fun t i x => ?_⟩
  rw [show pathForm (E T).1 t = gaugeTransform (H.frame t) (u T t) (B T t) from
    funext fun j => funext fun y => hE T hT t y j, hBb]
  exact hm (b T) (u T) (hbc T hT) (hu T hT) (hb T hT) t i x

/-- **The uniqueness clause at the glued points after.** -/
theorem exists_eq_of_phases_after (hK₂ : 0 ≤ K₂) (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π')
    (p : brokenAfter H d d' a c) {A : ℝ → Form M} {h k₀ : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1) {δ R₀ T₁ : ℝ} (hδ : 0 < δ)
    {E : ℝ → moduliSpace H d d' a c} {u : ℝ → ℝ → M → ℍ[ℝ]}
    {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {B b : ℝ → ℝ → Form M}
    (hBb : ∀ T t, B T t = preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T) + b T t)
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T) i x)
    (hE : ∀ T, T₁ ≤ T → ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (B T t) i x)
    (hu : ∀ T, T₁ ≤ T → ∀ t, u T t ∈ gaugeGroup M)
    (hbc : ∀ T, T₁ ≤ T → ∀ t, IsConnection (b T t))
    (hb : ∀ T, T₁ ≤ T → ∀ t i x, ‖b T t i x‖ ≤ R₀ * Real.exp (-δ * |t|) ∧
      ∀ k, ‖e.deriv k (b T t i) x‖ ≤ R₀ * Real.exp (-δ * |t|))
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖(E T).1 z - P₀ T z‖ ≤ ε)
    (hadj : ∀ (χ : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ χ → (∀ s, 0 ≤ χ s) →
      (∀ s, R < |s| → χ s = 0) →
      0 < ∫ s, χ s * l2Inner e' (vectorField P' π' (gaugeTransform e' k₀ (A s)))
        (vectorField P' π' (gaugeTransform e' k₀ (A s))) →
      ∃ c₀ ≥ 0, ∀ᶠ T in atTop, HasTestAdjoint hD
        (isConnection_pathForm_of_mem H d d' _ (E T).2)
        (fun t => χ (t - 2 * T) • scaleForms e (density hD t)
          (moverField hD t (isConnection_pathForm_of_mem H d d' _ (E T).2 t))) c₀)
    (χ : ℝ → ℝ) (R : ℝ) (V : ℝ → ℝ → Form M) (T₂ : ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R < |s| → χ s = 0)
    (hpos : 0 < ∫ s, χ s * l2Inner e' (vectorField P' π' (gaugeTransform e' k₀ (A s)))
      (vectorField P' π' (gaugeTransform e' k₀ (A s))))
    (hV : ∀ T i, Continuous fun q : ℝ × M => V T q.1 i q.2)
    (hVE : ∀ T, T₂ ≤ T → ∀ t, 1 ≤ t → V T t = vectorField P' π' (pathForm (E T).1 t))
    (F : ℕ → moduliSpace H d d' a c) (S : ℕ → ℝ) (B' : ℕ → ℝ → Form M) (S' : ℕ → ℝ) (r : ℝ)
    (hS : Tendsto S atTop atTop) (hS' : Tendsto S' atTop atTop)
    (hFB : ∀ n t x i, (F n).1 (t, x) i = B' n t i x)
    (hjets : ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
      ‖e.iteratedDeriv w (formVelocity^[j] (B' n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (fun s =>
          preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
            (fun t => gaugeTransform e' k₀ (A (t + r))) (S' n) (s - S' n)) t i) x‖ ≤ ε) :
    ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ T, T₂ ≤ T → |T - S n| ≤ 1 →
      (∀ z, ‖(F n).1 z - (E T).1 z‖ ≤ ε₀) →
      neckPhase e' χ 2 V T (F n).1 = neckPhase e' χ 2 V T (E T).1 → F n = E T := by
  have hbp := isConnection_rep d' p.1.1
  have hend := isConnection_gaugeTransform e' hA.1 (isConnection_rep d' c)
  obtain ⟨K, hK⟩ := exists_rate_corrected_after H (isConnection_rep d a)
    (gaugeTransform_mem_criticalSet P' π' hk₀.1 (rep_mem_criticalSet d' p.1.1))
    (isConnection_gaugeTransform e' hk₀.1 hend) hk₀.2.1
    (isFlowLine_gaugeTransform hk₀.1 hbp hend hA.2.1) hδ R₀
  obtain ⟨K', hK'⟩ := exists_rate_near_after hπ hπ' p hA hk₀ r hS' hFB hjets
  refine exists_eq_of_neckPhase_after hD hK₂ p hA hk₀ hP hEP hχ.continuous hχs hV hVE
    (hadj χ R hχ hχ0 hχs hpos) (K := K) ?_ hS hK'
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop 3] with T hT hT3
  obtain ⟨ν, n, hν, hν0, hn, hnK, hvel, hm⟩ := hK T hT3
  refine ⟨ν, n, hν, hν0, hn, hnK, hvel, fun t i x => ?_⟩
  rw [show pathForm (E T).1 t = gaugeTransform (H.frame t) (u T t) (B T t) from
    funext fun j => funext fun y => hE T hT t y j, hBb]
  exact hm (b T) (u T) (hbc T hT) (hu T hT) (hb T hT) t i x

end FarTopology.InstantonClosed

end
