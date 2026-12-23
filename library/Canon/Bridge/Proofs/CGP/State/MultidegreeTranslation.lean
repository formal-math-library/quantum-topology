/-
Degree shifts of fillings through a translation of decorated cobordisms.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.States
import Canon.Lemmas.CGP.RightUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftCalculus

/-!
# Degree shifts through a translation

A translation that takes a degree cylinder of `φ` to the degree cylinder of `-φ` takes the shift
of a filling by `φ` to the shift of its state by `-φ`, as both are composites with the cylinder.
This is the input of `CGP.IsMonoidalTranslation.map_gradedMultidegreePart_totalEquiv`.

## Main results

* `CGP.IsTranslation.isDiffeomorphic_state_degreeShift`: shifts of fillings and of states.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.DecoratedCobordism (IsComposite isDiffeomorphic_refl)

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther}

open Translation

/-- The state of the shift of a filling by `φ` is the state shifted by `-φ`, up to
diffeomorphism. -/
theorem IsTranslation.isDiffeomorphic_state_degreeShift (hF : IsTranslation F)
    (hD : ∀ (S : DecoratedSurface r) φ (C : DecoratedCobordism S S), C.IsDegreeCylinder φ →
      (F C).IsDiffeomorphic (S.toOther.degreeCylinder fun i => -φ i))
    {E S : DecoratedSurface r} [IsEmpty E.surface.carrier]
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M : DecoratedCobordism E S) :
    (state F (M.degreeShift φ)).IsDiffeomorphic ((state F M).degreeShift fun i => -φ i) := by
  obtain ⟨C, hC, hgl⟩ := DecoratedCobordism.exists_isDegreeCylinder_isGluing S φ
  exact ((hF.composite_state (hgl E M)).of_isDiffeomorphic (isDiffeomorphic_refl _) (hD S φ C hC)
    (isDiffeomorphic_refl _)).isDiffeomorphic
      (Canon.DecoratedCobordism.isComposite_degreeCylinder _ _)

end CGP

end
