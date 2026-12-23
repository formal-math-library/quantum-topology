/-
Lemmas only: pointed diagrams with marks that have partners for each other.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Partners
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.BP.MoveChain

/-!
# Pointed diagrams with marks and partners

Two pointed diagrams with marks are partners when each of them has partners for the other.

## Main definition

* `ComparisonTheorems.HatHomology.ArePartners P Q`, with symmetry and transitivity.

This file contains lemmas and one auxiliary predicate.
-/

open FloerAnalysis
open FarFloer.Signs (toBasedDiagram)

namespace ComparisonTheorems.HatHomology

/-- The two marked diagrams have partners for each other. -/
def ArePartners (P Q : BP.MarkedDiagram) : Prop :=
  HasPartners ⟨toBasedDiagram P.1, P.2⟩ ⟨toBasedDiagram Q.1, Q.2⟩ ∧
    HasPartners ⟨toBasedDiagram Q.1, Q.2⟩ ⟨toBasedDiagram P.1, P.2⟩

variable {P Q S : BP.MarkedDiagram}

/-- Partnership is symmetric. -/
theorem ArePartners.symm (h : ArePartners P Q) : ArePartners Q P := And.symm h

/-- Partnership is transitive. -/
theorem ArePartners.trans (h : ArePartners P Q) (h' : ArePartners Q S) : ArePartners P S :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

end ComparisonTheorems.HatHomology
