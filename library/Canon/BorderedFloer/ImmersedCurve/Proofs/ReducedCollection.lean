/-
Reduced collections of pulled tight curves for extendable type D structures.
-/
import Canon.BorderedFloer.ExtendedTypeD.Proofs
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Collection
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Unwinding

/-!
# Extendable structures have reduced collections of pulled tight curves

An extendable type D structure has a collection of decorated curves by the classification; its
periodic components are unwound and its parallel components are merged.

## Main statements

* `BorderedFloer.CurveUniqueness.exists_isReducedCollection_of_isExtendable`: the collection.
-/

namespace BorderedFloer.CurveUniqueness

open CurveExistence

/-- The curves of a type D structure are those of every homotopy equivalent one. -/
theorem isTypeDOfCurves_of_isHomotopyEquivalent {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'} {r : ℕ}
    {C : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : N.IsHomotopyEquivalent N')
    (hN' : IsTypeDOfCurves N' C H) : IsTypeDOfCurves N C H := by
  obtain ⟨hH, k, w, N'', hw, hidem, hδ, heq⟩ := hN'
  exact ⟨hH, k, w, N'', hw, hidem, hδ, isHomotopyEquivalent_trans h heq⟩

/-- An extendable type D structure is that of a reduced collection of pulled tight curves in the
marked torus. -/
theorem exists_isReducedCollection_of_isExtendable {G : Type*} [Fintype G] [DecidableEq G]
    (N : TypeD G) (he : N.IsExtendable) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsReducedCollection C ∧
      (∀ c, (C c).IsImage id (C c)) ∧ IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ)) := by
  obtain ⟨n, N', hr', he', heq⟩ := exists_isReduced_isExtendable N he
  obtain ⟨r₁, C, hC⟩ := exists_decoratedCurves_of_reduced_extendable_proved N' hr' he'
  obtain ⟨C₁, hC₁, hN₁⟩ := exists_isTypeDOfCurves_primitive hC
  obtain ⟨r₂, C₂, -, hred, himage, -, -, htransfer⟩ := exists_isReducedCollection r₁ C₁ hC₁
  exact ⟨r₂, C₂, hred, himage, isTypeDOfCurves_of_isHomotopyEquivalent heq
    (htransfer _ hN₁.1 n N' hN₁)⟩

end BorderedFloer.CurveUniqueness
