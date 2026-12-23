import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Labels
import Canon.CobordismProgram.Noncompact.Proofs.Classes

/-!
# Forgetting the labels of rising surfaces

Whether a surface rises reads only the underlying family.  So scaling the labels down to zero
stays among the rising surfaces, and forgetting them is a weak equivalence there too.

## Main definitions

* `CobordismProgram.Noncompact.forgetRising`: forgetting the labels of rising surfaces.

## Main results

* `CobordismProgram.Noncompact.isWeakEquivalence_forgetRising_app`, `isLocal_forgetRising`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat CobordismLow
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismProgram.Noncompact

/-- Forgetting the labels, on rising surfaces. -/
def forgetRising : (risingSub labelType).toDiagram ⟶ (risingSub (frameType 2 2)).toDiagram :=
  Local.Sub.lift ((risingSub labelType).ι ≫ forgetLabels) _ fun z ↦ z.2

/-- The labels zero, on rising surfaces. -/
def zeroRising : (risingSub (frameType 2 2)).toDiagram ⟶ (risingSub labelType).toDiagram :=
  Local.Sub.lift ((risingSub (frameType 2 2)).ι ≫ zeroLabels) _ fun z ↦ z.2

/-- Forgetting the labels of rising surfaces is a weak equivalence at every index. -/
theorem isWeakEquivalence_forgetRising_app (d : Local.Index 2) :
    IsWeakEquivalence (forgetRising.app d) := by
  let H : (risingSub labelType).toDiagram.obj d ⊗ Δ[1] ⟶
      (risingSub labelType).toDiagram.obj d :=
    { app := fun L ↦ ↾fun z ↦
        ⟨((risingSub labelType).ι.app d ▷ Δ[1] ≫ labelHomotopy d).app L z, z.1.2⟩
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
        (NatTrans.naturality_apply ((risingSub labelType).ι.app d ▷ Δ[1] ≫ labelHomotopy d) g z) }
  refine isWeakEquivalence_of_homotopyInverse (forgetRising.app d) (zeroRising.app d) ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := H, h₀ := ?_, h₁ := ?_, rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact scaleLabels_of_zero z.1 _ fun s ↦ edgeParam_ι₀ z s
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact scaleLabels_of_one z.1 _ fun s ↦ edgeParam_ι₁ z s
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine congrArg HomotopyClass.mk (SSet.hom_ext fun L ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
    exact congrArg (fun t : fieldBord (frameType 2 2) ⟶ fieldBord (frameType 2 2) ↦
      (t.app d).app L z.1) zeroLabels_forgetLabels

/-- Forgetting the labels of rising surfaces is local. -/
theorem isLocal_forgetRising : Local.IsLocal forgetRising :=
  Local.isLocal_of_levelwise isWeakEquivalence_forgetRising_app

end CobordismProgram.Noncompact
