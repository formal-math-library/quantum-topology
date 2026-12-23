/-
The shape of a translated disc of a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeShape
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate

/-!
# The shape under translation

Moving a disc along the time of the strip multiplies the point of the quadrant by a positive
factor, and with it the zeros of the polynomial of the shape.

## Main results

* `FloerAnalysis.Link.freePoly_rescale`: the polynomial at a multiple of the point.
* `FloerAnalysis.Link.IsFreeShape.exists_translate`: a translate of a disc of the shape has the
  shape over the translate, the zeros divided by the factor.
-/

open Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Link

/-- The polynomial at a multiple of the point is, up to a power of the factor, the polynomial
with rescaled coefficients. -/
theorem freePoly_rescale {m : ℕ} (γ : ℂ) (x : Fin m → ℝ) {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    freePoly γ x (r * z) = (r : ℂ) ^ m *
      freePoly γ (fun j => x j * r ^ (j : ℕ) / r ^ m) z := by
  have hr' : (r : ℂ) ^ m ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hr)
  rw [freePoly, freePoly, mul_add, mul_pow, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  push_cast
  field_simp

/-- A translation in the time multiplies the point of the quadrant. -/
theorem quadrantTime_add (q : ℝ × ℝ) (σ : ℝ) :
    quadrantTime (q.1, q.2 + σ) = (Real.exp (π / 2 * σ) : ℝ) * quadrantTime q := by
  rw [quadrantTime_eq_exp, quadrantTime_eq_exp, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {β : ℝ → ℝ} {ρ l τ : ℝ} {a : Bool} {d m : ℕ} {x : Fin m → ℝ}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X (d + 1))}

omit [RiemannSurface X] in
/-- **A translate of a disc of the shape has the shape over the translate**, its zeros being the
old ones divided by the factor of the translation. -/
theorem IsFreeShape.exists_translate (h : IsFreeShape c β ρ l a τ x v u) (σ : ℝ) :
    ∃ x' : Fin m → ℝ,
      (∀ z, freePoly (innerWeight a τ) x' z = 0 ↔
        freePoly (innerWeight a τ) x ((Real.exp (π / 2 * σ) : ℝ) * z) = 0) ∧
      IsFreeShape c β ρ l a τ x' (translate σ v) (translate σ u) := by
  set r : ℝ := Real.exp (π / 2 * σ) with hr
  have hr0 : r ≠ 0 := (Real.exp_pos _).ne'
  have hr' : (r : ℂ) ^ m ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hr0)
  refine ⟨fun j => x j * r ^ (j : ℕ) / r ^ m, fun z => ?_, ?_⟩
  · rw [freePoly_rescale (innerWeight a τ) x hr0, mul_eq_zero, or_iff_right hr']
  have hq' : ∀ q ∈ strip, ((q.1, q.2 + σ) : ℝ × ℝ) ∈ strip := fun q hq => ⟨hq.1, mem_univ _⟩
  have hu : ∀ q ∈ strip, stripForm (translate σ u) q = stripForm u (q.1, q.2 + σ) :=
    fun q hq => NICE.stripForm_translate σ u hq
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq hin w hw hwc => ?_, fun q hq hp => ?_⟩
  · rw [hu q hq]
    exact h.mem _ (hq' q hq)
  · rw [hu q hq, NICE.stripForm_translate σ v hq]
    exact h.projection _ (hq' q hq)
  · rw [hu q hq] at hin hw
    rw [h.inner _ (hq' q hq) hin w hw hwc, innerQuotient_eq, innerQuotient_eq, freeQuotient,
      freeQuotient, quadrantTime_add, ← hr, ← mul_neg, freePoly_rescale _ _ hr0,
      freePoly_rescale _ _ hr0, mul_div_mul_left _ _ hr']
  · rw [hu q hq] at hp ⊢
    have := h.pair _ (hq' q hq) hp
    rw [quadrantTime_add, ← hr, ← mul_neg, freePoly_rescale _ _ hr0, freePoly_rescale _ _ hr0,
      mul_left_comm, mul_left_comm _ ((r : ℂ) ^ m)] at this
    exact mul_left_cancel₀ hr' this

end FloerAnalysis.Link

end
