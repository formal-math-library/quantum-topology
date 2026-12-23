/-
The vertical expansions are fusions of vacuum sectors into vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Expansions
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps

/-!
# Specifications of the vertical expansions

The expansions made from gap units are the components of a `1 ⊠ 1` isomorphism, so they form a
vacuum expansion.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.isVacuumExpansion`: the two expansions.
-/

noncomputable section

open CategoryTheory ConformalNet

namespace FieldTheoryResults.ConformalNets.Choices

/-- **The two expansions of a pair of defects form a vacuum expansion** for the `1 ⊠ 1` isomorphism
with the right ones as its components. -/
theorem isVacuumExpansion (K : Choices) {A B C : FiniteNet} {Ω : VacuumFusion K.op}
    {D : Defect A B} {E : Defect B C}
    (h : Ω.hom D E = (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom) :
    IsVacuumExpansion K.op Ω D E
      (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom
      (K.expandLeft (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom :=
  ⟨h.symm, h.symm⟩

end FieldTheoryResults.ConformalNets.Choices

end
