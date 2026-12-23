import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Exclusion
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAPositive
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Twice
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Eval

/-!
# Reading off coefficients in a stable chart

In a chart in which a point `b` of the `A`-space is stable for a point `l`, the coefficient of
the monomial of `b` in the canonical function of `l` is one when the points agree and zero
otherwise.

## Main results

* `coeff_chart_canonicalA`: the coefficient in a canonical function.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph IA

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- A point of the `A`-space is determined by its coordinates. -/
theorem coord_injective : Function.Injective (ATropicalPoint.coord : ATropicalPoint Γ → E → ℤ) := by
  rintro ⟨a, c, hc⟩ ⟨b, d, hd⟩ (rfl : a = b)
  obtain rfl : c = d := funext fun i => (hc i).trans (hd i).symm
  rfl

omit [Fintype E] in
/-- The coordinates in a chart determine those in the first chart. -/
theorem tropAChart_injective (w : List E) :
    Function.Injective fun a => tropAChart Γ a w := by
  induction w generalizing Γ with
  | nil => exact fun _ _ h => h
  | cons k w ih =>
    intro a b h
    have h1 : tropAFlip Γ k a = tropAFlip Γ k b := ih h
    rw [← tropAFlip_tropAFlip Γ k a, h1, tropAFlip_tropAFlip]

/-- The chart of the word `w` is stable for `b` and `l`: there the shear of `b` satisfies the
first criterion with the shear of `l`. -/
def IsStablePair (w : List E) (b l : ATropicalPoint Γ) : Prop :=
  LeftRightNonneg (flips Γ w) (shear (flips Γ w) (tropAChart Γ b.coord w))
    (tropXChart Γ (shear Γ l.coord) w)

/-- **The coefficient in a stable chart.** -/
theorem coeff_chart_canonicalA [DecidableEq (ATropicalPoint Γ)] {w : List E}
    {b l : ATropicalPoint Γ} (h : IsStablePair w b l) {P : LPoly E}
    (hP : evalLP (xAtlas Γ w) P = canonicalA Γ l) :
    P.coeff (tropAChart Γ b.coord w) = if b = l then 1 else 0 := by
  have h' : LeftRightNonneg (flips Γ w) (shear (flips Γ w) (tropAChart Γ b.coord w))
      (shear (flips Γ w) (tropAChart Γ l.coord w)) := by
    rw [shear_tropAChart Γ l.coord w]
    exact h
  have hQ := evalLP_iaPoly (ATropicalPoint.ofCoord (tropAChart Γ l.coord w) :
    ATropicalPoint (flips Γ w)) (xAtlas Γ w) (xAtlas_ne_zero Γ w)
  rw [value_ofCoord_xAtlas_eq] at hQ
  rw [evalLP_injective (algebraicIndependent_xAtlas Γ w) (hP.trans hQ.symm),
    iaPoly_coeff_of_leftRightNonneg _ h', coord_ofCoord]
  exact if_congr ((tropAChart_injective (Γ := Γ) w).eq_iff.trans coord_injective.eq_iff) rfl rfl

end ConjectureProofs.FGDuality
