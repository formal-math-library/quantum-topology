/-
Reduced extendable type D structures over the torus algebra are decorated curves.
-/
import Canon.BorderedFloer.ExtendedTypeD.Statements
import Canon.Lemmas.BorderedFloer.CurveClassification.Bands
import Canon.Lemmas.BorderedFloer.CurveClassification.Extension
import Canon.Lemmas.BorderedFloer.CurveClassification.NormalForm
import Canon.Lemmas.BorderedFloer.CurveClassification.Pivot
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction

/-!
# Torus algebra modules are curves: the proof

## Main results

* `BorderedFloer.exists_decoratedCurves_of_reduced_extendable_proved`
-/

namespace BorderedFloer

open CurveClassification

/-- **Torus algebra modules are curves.**

Route: departs from the proof of Hanselman, Rasmussen and Watson, which slides the crossover
arrows of train tracks; none occur here.
* In place of their reduction of an extended structure to arcs in the square,
  `CurveClassification.exists_pivot` conjugates the matrix on corners, for which the extension is
  a contracting homotopy (`CurveClassification.exists_contraction_of_isExtendable`), to a matching
  of corners on different sides by choosing latest pivots.
* In place of their arrow sliding algorithm,
  `CurveClassification.exists_gluedPieces_isHomotopyEquivalent` refines the steps of a flexible
  basis until the handles match whole steps, which leaves glued pieces.
* In place of reading curves with local systems from a train track of parallel strands,
  `CurveClassification.GluedPieces.exists_isTypeDOfCurves` cuts the pieces into bands and moves
  all gluing of a band to one arc, giving reduced words with local systems, whose curves are
  smoothed to immersed ones. -/
theorem exists_decoratedCurves_of_reduced_extendable_proved {G : Type*} [Fintype G]
    [DecidableEq G] (N : TypeD G) (hr : N.IsReduced) (he : N.IsExtendable) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve),
      IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ)) := by
  classical
  obtain ⟨e, hde⟩ := exists_contraction_of_isExtendable he
  obtain ⟨π, Q, hπ, hπs, hQ, hd⟩ := exists_pivot (Corner.side (N := N))
    (fun _ _ => cornerMatrix_apply_eq_zero_of_isReduced hr) cornerMatrix_δ_mul_self hde
  obtain ⟨P, N', hdef, hch, heq⟩ :=
    exists_gluedPieces_isHomotopyEquivalent N π hπ hπs Q hQ (hd.trans rfl)
  obtain ⟨r, C, hH, k, w, N'', hw, hi, hδ, h'⟩ := GluedPieces.exists_isTypeDOfCurves hch hdef
  exact ⟨r, C, hH, k, w, N'', hw, hi, hδ, CurveExistence.isHomotopyEquivalent_trans heq h'⟩

end BorderedFloer
