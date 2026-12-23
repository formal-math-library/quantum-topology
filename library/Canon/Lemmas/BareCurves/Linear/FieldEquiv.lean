/-
Fields of linear equivalences as changes of the fields and forms along a curve.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderFraming
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# Changes of fields and forms

Linear equivalences between the tangent spaces at the points of a surface change the fields along
the surface, the forms on it and their borders.

## Main definition

* `BareCurves.fieldEquiv`: the change of fields and forms.

## Main result

* `BareCurves.push_noBorder`: the empty border does not change.
-/

open FarTopology.InstantonClosed (BorderEquiv)
open SkeinCount

noncomputable section

namespace BareCurves

variable {S E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {U0 : Set (S → E)} {T0 : Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
  {U0' : Set (S → E')} {T0' : Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E')}

/-- The change of fields and forms along a surface by linear equivalences at its points. -/
def fieldEquiv (A : S → E ≃L[ℝ] E') (hU : ∀ w, (fun p => A p (w p)) ∈ U0' ↔ w ∈ U0)
    (hT : ∀ f, (fun p => (A p : E →L[ℝ] E').comp (f p)) ∈ T0' ↔ f ∈ T0) :
    BorderEquiv U0 T0 (pointForms S E) U0' T0' (pointForms S E') where
  unknown := LinearEquiv.piCongrRight fun p => (A p).toLinearEquiv
  rhs := LinearEquiv.piCongrRight fun p =>
    ((ContinuousLinearEquiv.refl ℝ _).arrowCongr (A p)).toLinearEquiv
  mem_unknown := hU
  mem_rhs := hT
  mem_form q := by
    constructor
    · rintro ⟨p, a, h⟩
      exact ⟨p, a.comp (A p : E →L[ℝ] E'), funext fun w => (congrArg q (LinearEquiv.symm_apply_apply
        (LinearEquiv.piCongrRight fun p => (A p).toLinearEquiv) w)).symm.trans (congrFun h _)⟩
    · rintro ⟨p, a, rfl⟩
      exact ⟨p, a.comp ((A p).symm : E' →L[ℝ] E), rfl⟩

/-- The empty border does not change. -/
theorem push_noBorder {Q0 : Set ((S → E) → ℝ)} {Q0' : Set ((S → E') → ℝ)}
    (C : BorderEquiv U0 T0 Q0 U0' T0' Q0') : C.push noBorder = noBorder :=
  Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
    (funext fun j : Fin 0 => j.elim0) rfl))))

end BareCurves

end
