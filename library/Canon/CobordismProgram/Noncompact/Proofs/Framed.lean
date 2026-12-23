import Canon.CobordismProgram.Noncompact.Proofs.Assembly.Chain
import Canon.CobordismProgram.Noncompact.Proofs.Assembly.Framed
import Canon.CobordismProgram.Noncompact.Proofs.DualObjects.Part
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CapCore
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.PartObjects
import Canon.CobordismProgram.Noncompact.Statements

/-!
# The noncompact cobordism hypothesis for framed surfaces: proof

A theory on the noncompact part is a theory on the surfaces meeting their upper cuts in the
target read backwards in its last direction, those are built from the surfaces without critical
points by minima, saddles and births, and a cap is the counit of an adjunction between the
evaluation and the coevaluation.

## Main results

* `CobordismProgram.noncompact_cobordism_hypothesis_framed_proved`: the theorem.
-/

open CategoryTheory Opposite Simplicial HigherCat
open CobordismGeneral.Values (revTarget isSymmetricMonoidalComplete_revTarget)

noncomputable section

namespace CobordismProgram

open Noncompact

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver in
/-- **The noncompact cobordism hypothesis for framed surfaces.**

Route: the source proves the step inside the induction on the index of the handles, by a
description of the part without maxima through generators and relations.  Here the theories on
the noncompact part are those on the surfaces whose components meet the upper cuts, in the
target read backwards (`exists_coreToUpper`); maxima are pushed out
(`isLocal_homOfLE_risingSub_upperSub`) and what rises is deformed to minima, saddles and births
of indices zero and one (`isLocal_birthSub_risingSub`), in place of the theorem on framed
functions and the connectivity theorem of Igusa behind it.  In place of the generators and
relations, theories on the births are theories without critical points with a universal cap
(`exists_isWeakEquivalence_capTheories`); these are objects with a good cap
(`exists_isWeakEquivalence_cornerPairs`), the surfaces without critical points being curves,
which `CobordismLow.cobordism_hypothesis_framed_general_form_one_proved` classifies.  So a theory
is a dualizable point with a cap in the part on the dualizable objects (`exists_dualObjectsPart`,
`liftsTo_evalAt_upperPoint_of_part`).  Such objects are the
half dualizable ones (`mk_mem_capCoreObjects_iff_hasCap`,
`π₀_mk_mem_image_iff_isHalfDualizable`). -/
theorem noncompact_cobordism_hypothesis_framed_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun PBordFrNcGamma C).core ⟶ (halfDualizableCore hC : SSet.{0}),
      φ ≫ (halfDualizableCore hC).ι = PBordFrNcGamma.evalPoint C ∧ IsWeakEquivalence φ := by
  have hC' := isSymmetricMonoidalComplete_revTarget (1 : Fin 2) hC
  obtain ⟨D, ι, hι, hD, hT⟩ := exists_dualObjectsPart hC'
  exact exists_equivalence_of_liftsTo hC
    (π₀_mk_mem_image_iff_isHalfDualizable hC hι hD hT fun o ↦
      mk_mem_capCoreObjects_iff_hasCap hD hT o)
    (liftsTo_evalAt_upperPoint_of_part hC' hι hD hT)

end CobordismProgram
