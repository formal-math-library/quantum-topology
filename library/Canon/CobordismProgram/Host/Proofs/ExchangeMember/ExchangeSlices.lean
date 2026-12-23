import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.ExchangeSlices
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.VertexSlices

/-!
# The slices of the exchange slide to two objects, in a host

On a choice of vertices of the grid of the exchange with one vertex across the first direction, the
values avoid the window strictly: they are above it at the left end and at the second cut, below it
at the right end and at the first cut. So each slice slides to one of two models over a point, with
the values `1` and `-1` and the strip of the last time on the other side of zero. This is shown here
in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism CobordismLow

open CobordismGeneral.Generation CobordismGeneral.Sites CobordismGeneral.Sites.ExchangePlane

noncomputable section

open CobordismGeneral CobordismGeneral.Exchange

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {k k' k'' : Fin (j + 3) → ℕ} {σ : C(P, ℝ)}
  {hσ : ∀ p, |σ p| ≤ 1}

variable (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1))

/-- The models of the objects have no critical points. -/
theorem hasPlanarCriticalPoints_exchangeObject (hc : c ≤ j + 1) (above : Bool)
    (B₀ : C(PUnit.{1}, FramingSpace (c + 2) (j + 3))) [hl₀ : IsLevelModel B₀ 0] (Q : ℕ) :
    HasPlanarCriticalPoints (isPlanarModel_exchangeObject hc above B₀) 0 Q := fun g ↦
  isPlanarMember_of_level _ hl₀.framing hl₀.label g <|
  (isPlanarModel_exchangeObject hc above B₀).hasCriticalPointsIn continuous_zero.continuousOn g
    fun _ p _ _ _ _ hl _ _ _ _ _ ↦ by
      obtain ⟨h₁, h₂⟩ := hl
      obtain ⟨-, hwindow, -, -⟩ := exchangeFace_bounds
        (σ := ContinuousMap.const PUnit.{1} (0 : ℝ)) (hσ := fun _ ↦ by simp)
        (exchangeObjectVertex j above)
      obtain ⟨w₁, w₂⟩ := hwindow p
      simp only [exchangeObjectGrid] at h₁ h₂
      cases above <;> simp only [Bool.false_eq_true, if_false, if_true] at h₁ h₂ <;> linarith

end CobordismProgram.Host
