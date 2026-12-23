/-
Annihilators of the range and of the surfaces of coefficients along a contraction.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionCoefficients
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ContractionAnnihilator

/-!
# Annihilators of the surfaces of coefficients

At a fixed parameter inside `(0, 1)` the bumps of rectangles separate continuous functions of the
time on the window, so a decaying section orthogonal to the range at a solution of the contraction
irreducible at one time and to the variations of the coefficients along the bumps vanishes.

## Main results

* `FarTopology.InstantonClosed.eqOn_zero_of_integral_surfaceBump_slice`: the bumps at one
  parameter separate functions of the time.
* `FarTopology.InstantonClosed.contraction_eq_zero_of_orthogonal_surface`: the vanishing.
-/

open Set Filter Topology InstantonFloer.Closed MeasureTheory
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- **The bumps of rectangles at one parameter separate** continuous functions of the time on the
window. -/
theorem eqOn_zero_of_integral_surfaceBump_slice {T r : ℝ} (hT : 0 < T + 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo (-(T + 1)) (T + 1)))
    (h : ∀ q, ∫ t, surfaceBump T q (r, t) * f t = 0) :
    EqOn f 0 (Ioo (-(T + 1)) (T + 1)) := by
  obtain ⟨q₁, hq₁⟩ : ∃ q : ℚ × ℚ, timeBump q r ≠ 0 :=
    ⟨(0, 1), by
      simp only [timeBump, Rat.cast_zero, max_self, Rat.cast_one, min_self]
      exact mul_ne_zero (Real.smoothTransition.pos_of_pos (by linarith [hr.1])).ne'
        (Real.smoothTransition.pos_of_pos (by linarith [hr.2])).ne'⟩
  have hs : ∀ q : ℚ × ℚ, ∫ t, timeBump q ((t + (T + 1)) / (2 * (T + 1))) * f t = 0 := fun q => by
    have hq := h (q₁, q)
    simp only [surfaceBump, mul_assoc, integral_const_mul] at hq
    exact (mul_eq_zero.1 hq).resolve_left hq₁
  intro t ht
  refine eqOn_zero_of_integral_surfaceBump hT (f := fun p : ℝ × ℝ => f p.2)
    (hf.comp continuousOn_snd fun p hp => hp.2) (fun q => ?_) (x := (r, t)) ⟨hr, ht⟩
  simp only [surfaceBump, mul_assoc]
  rw [show (volume : Measure (ℝ × ℝ)) = Measure.prod volume volume from rfl,
    integral_prod_mul (fun s : ℝ => timeBump q.1 s)
      (fun u : ℝ => timeBump q.2 ((u + (T + 1)) / (2 * (T + 1))) * f u), hs, mul_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationSpace e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Annihilators of the range and of the surfaces of coefficients vanish** at a solution inside
the interval of the parameter that is irreducible at one time. -/
theorem contraction_eq_zero_of_orthogonal_surface (H : Homotopy P.toPerturbationFamily π P' π')
    (K : Homotopy P' π' P.toPerturbationFamily π) {T r : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
    {ρ : ℝ → P.Element} {F : ℝ → ℝ → OrientedFrame o} (hT : 0 ≤ T) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F r t) x a b)
    (hFe : ∀ r t, T + 1 ≤ |t| → F r t = e) (hc : ∀ r t, T + 1 ≤ |t| → c r t = 0)
    (hρ : ∀ t, c r t = (ρ t).1) {N : ℝ} (hN : ∀ t, P.norm (ρ t) ≤ N)
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M}
    (hA : IsPathSolution e (F r) (contractionGradient H K T c r) α β A)
    (hirr : ∃ t, IsIrreducible (F r t) (A t))
    {w : PairPath M} (hw : w ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (pathLinearization e (F r) (contractionGradient H K T c r) A u t) (w t) x
        ∂Manifold.frameVolume e.toFun = 0)
    (hsurface : ∀ (i : ℕ) (q : (ℚ × ℚ) × (ℚ × ℚ)),
      ∫ t, surfaceBump T q (r, t) * l2Inner e
        (matForm (fun x => (e.transition (F r t) x).det • (e.transition (F r t) x).transpose⁻¹)
          (P.grad i (matForm (fun x => (e.transition (F r t) x)⁻¹) (A t)))) (w t).2 = 0) :
    w = 0 := by
  refine contraction_eq_zero_of_orthogonal_gradients H K hT hF hFe hc hρ hN hα hβ hA hirr hw horth
    fun i χ _ _ hsupp => ?_
  obtain ⟨-, hb, -⟩ := id hw
  have hz := eqOn_zero_of_integral_surfaceBump_slice (T := T) (by linarith) hr
    (continuous_coefficientPairing hF hA.2.1 hA.1 hb i).continuousOn (hsurface i)
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  by_cases ht : χ t = 0
  · simp [ht]
  · simp [show l2Inner e _ (w t).2 = 0 from hz (hsupp (subset_tsupport χ ht))]

end FarTopology.InstantonClosed

end
