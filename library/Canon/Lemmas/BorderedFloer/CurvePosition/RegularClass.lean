/-
The regular homotopy class of a pulled tight curve.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.PeriodicTight
import Canon.Lemmas.BorderedFloer.CurvePosition.TightTurning
import Canon.Lemmas.BorderedFloer.CurvePosition.Turning
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Collection
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Equivalence

/-!
# The regular homotopy class of a pulled tight curve

Pulled tight curves, periodic or not, have embedded lifts, and embedded lifts determine the
turning.  So freely homotopic ones are regularly homotopic, and two reduced collections of pulled
tight curves with one type D structure are equivalent.

## Main results

* `BorderedFloer.CurvePosition.isRegularlyHomotopic_of_isPulledTight`: one regular homotopy class.
* `BorderedFloer.CurvePosition.isPeriodic_of_isPulledTight`: tight proper powers are periodic.
* `BorderedFloer.CurveUniqueness.exists_equiv_isEquivalent_of_isPulledTight`: uniqueness of the
  collection up to equivalence.
-/

noncomputable section

namespace BorderedFloer

open PuncturedTorus

namespace CurvePosition

/-- Pulled tight curves that are freely homotopic are regularly homotopic. -/
theorem isRegularlyHomotopic_of_isPulledTight {c c' : DecoratedCurve}
    (ht : c.IsPulledTight) (ht' : c'.IsPulledTight)
    (h : IsFreelyHomotopic c.curve c'.curve) : IsRegularlyHomotopic c.curve c'.curve := by
  obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy c.curve)
  have hW' : holonomy c'.curve = ConjClasses.mk W :=
    (holonomy_eq_of_isFreelyHomotopic h).symm.trans hW.symm
  obtain ⟨L, q, hL, hp⟩ := exists_lift c.isImmersed.1 hW.symm
  obtain ⟨L', q', hL', hp'⟩ := exists_lift c'.isImmersed.1 hW'
  exact isRegularlyHomotopic_of_injective_lift c.isImmersed c'.isImmersed h hL hp
    (injective_lift_of_minimal ht hL hp) hL' hp' (injective_lift_of_minimal ht' hL' hp')

/-- A pulled tight curve whose free homotopy class is a proper power is periodic. -/
theorem isPeriodic_of_isPulledTight {c : DecoratedCurve} (ht : c.IsPulledTight)
    (h : c.IsProperPower) : c.IsPeriodic :=
  isPeriodic_of_hasTightTurning (hasTightTurning_of_isPulledTight ht) h

/-- A reduced collection of pulled tight curves has no class that is a proper power. -/
theorem not_isProperPower_of_isReducedCollection {r : ℕ} {C : Fin r → DecoratedCurve}
    (hC : IsReducedCollection C) (ht : ∀ c, (C c).IsPulledTight) (c : Fin r) :
    ¬ (C c).IsProperPower := fun h => hC.1 c (isPeriodic_of_isPulledTight (ht c) h)

end CurvePosition

namespace CurveUniqueness

/-- **Uniqueness**: two reduced collections of pulled tight curves with one type D structure are
equivalent. -/
theorem exists_equiv_isEquivalent_of_isPulledTight
    {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} {r r' : ℕ}
    {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve} (hC : IsReducedCollection C)
    (ht : ∀ c, (C c).IsPulledTight) (hC' : IsReducedCollection C')
    (ht' : ∀ c, (C' c).IsPulledTight) (h : IsTypeDOfCurves N C H) (h' : IsTypeDOfCurves N C' H) :
    ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)} :=
  exists_equiv_isEquivalent
    (fun _ _ _ => CurvePosition.isRegularlyHomotopic_of_isPulledTight)
    (CurvePosition.not_isProperPower_of_isReducedCollection hC ht) hC ht
    (CurvePosition.not_isProperPower_of_isReducedCollection hC' ht') hC' ht' h h'

end CurveUniqueness

end BorderedFloer
