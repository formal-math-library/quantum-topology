import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Lifting
import Canon.CobordismProgram.Noncompact.Proofs.PointwiseStage
import Canon.CobordismProgram.Noncompact.Proofs.Positive.Rising

/-!
# Births among the rising surfaces

The bordisms whose critical points are minima, saddles and births of indices zero and one include
locally into the rising ones as soon as every rising family deforms, rising all the while and
keeping such data over the boundary, into one with such data.

## Main results

* `CobordismProgram.Noncompact.isLocal_homOfLE_birthSub_risingSub_of_deformations`
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismProgram.Noncompact

/-- **Births include locally into the rising surfaces**, given the deformations. -/
theorem isLocal_homOfLE_birthSub_risingSub_of_deformations
    (h : ∀ {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
      (x : StructuredFamily (fieldStructure labelType) m k b), IsRising x.family →
      (∀ s, (∃ i, s i = 0) → HasCriticalPointsIn IsBirthData (atParam x s)) →
      ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
        G.KeepsOver (fun z ↦ IsRising z.family) Set.univ ∧
        G.KeepsOver (HasCriticalPointsIn IsBirthData) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn IsBirthData y) :
    Local.IsLocal (Local.Sub.homOfLE birthSub_le_risingSub) :=
  Local.isLocal_of_levelwise fun _ ↦
    isWeakEquivalence_homOfLE_of_deformations (fun {_ _} x ↦ mem_risingSub_iff x)
      birthSub_le_risingSub (fun {_} x ↦ mem_criticalSub_iff x) fun {l} x hx hbd ↦
        have ⟨y, G, hr, hG, hy⟩ := h (b := ⦋l⦌) x hx hbd
        ⟨y, G, fun s r ↦ hr s trivial r, fun s hs r ↦ hG s hs r, hy⟩

end CobordismProgram.Noncompact
