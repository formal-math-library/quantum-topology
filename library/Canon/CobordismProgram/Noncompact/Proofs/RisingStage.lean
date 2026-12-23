import Canon.CobordismProgram.Noncompact.Proofs.Maxima.Deformation
import Canon.CobordismProgram.Noncompact.Proofs.RisingUpper
import Canon.CobordismProgram.Noncompact.Proofs.UpperStage

/-!
# Rising surfaces among those meeting their upper cuts

Maxima of the last time can be removed from surfaces meeting their upper cuts, so the surfaces all
whose points rise include into these by weak equivalences, for fields of any kind.

## Main results

* `CobordismProgram.Noncompact.isWeakEquivalence_homOfLE_risingSub_upperSub`
* `CobordismProgram.Noncompact.isLocal_homOfLE_risingSub_upperSub`
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherCat CobordismLow
open CobordismLow.Generic (atParam)

noncomputable section

namespace CobordismProgram.Noncompact

/-- **Surfaces without maxima include levelwise by weak equivalences** into those meeting their
upper cuts. -/
theorem isWeakEquivalence_homOfLE_risingSub_upperSub (D : FieldType 2) (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (risingSub_le_upperSub D)).app d) := by
  refine isWeakEquivalence_homOfLE_upperSub (risingSub_le_upperSub D)
    (fun {_} x ↦ mem_risingSub_iff x) fun {l} x hx hbd ↦ ?_
  obtain ⟨y, G, hfix, hy⟩ := Maxima.exists_deformation_rising (b := ⦋l⦌) x hx hbd
  exact ⟨y, G, fun s hs r ↦ hfix.keepsOver (Q := fun σ ↦ IsRising σ.family) hbd s hs r, hy⟩

/-- The inclusion of the surfaces without maxima is local. -/
theorem isLocal_homOfLE_risingSub_upperSub (D : FieldType 2) :
    Local.IsLocal (Local.Sub.homOfLE (risingSub_le_upperSub D)) :=
  Local.isLocal_of_levelwise fun d ↦ isWeakEquivalence_homOfLE_risingSub_upperSub D d

end CobordismProgram.Noncompact
