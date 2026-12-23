import Canon.CobordismProgram.HalfDualizable
import Canon.CobordismProgram.Noncompact
import Canon.HigherCat.WeakEquivalence

/-!
# The noncompact cobordism hypothesis for framed surfaces

Symmetric monoidal functors out of the noncompact part of the 2-framed bordisms correspond to
half dualizable objects of the target: this is the universal property of the step of the
filtration of the framed bordism category that has no minima of the handle decomposition.
-/

namespace CobordismProgram

open CategoryTheory HigherCat

/-- **The noncompact cobordism hypothesis for framed surfaces.** Let `C` be a symmetric monoidal
`(∞,2)`-category. Evaluation at the standard framed point is a weak homotopy equivalence from the
space of symmetric monoidal functors from the noncompact part of the 2-framed bordisms to `C`
onto the union of the components of half dualizable objects in the space of objects of `C`.

Catalogue: qt-thm-w-step-noncompact-framed-surfaces

See more: lurie-classification-tft-cobordism-hypothesis p.94
Convention: C is a small symmetric monoidal complete 2-fold Segal space, as in the general framed statement; bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); the space of functors is the level (0, 0) of the space of symmetric monoidal functors. -/
theorem noncompact_cobordism_hypothesis_framed
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun PBordFrNcGamma C).core ⟶ (halfDualizableCore hC : SSet.{0}),
      φ ≫ (halfDualizableCore hC).ι = PBordFrNcGamma.evalPoint C ∧ IsWeakEquivalence φ :=
  sorry

end CobordismProgram
