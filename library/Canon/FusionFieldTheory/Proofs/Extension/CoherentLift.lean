/-
Lifting vertices of coherent transformations through the maps into the injective replacement.
-/
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties

/-!
# Lifts of coherent transformations

Coherent transformations into a diagram are the maps into its injective replacement. So a vertex
comes up to a path by restriction along a map as soon as the corresponding map does.

* `FusionFieldTheory.Extension.exists_coherentLift`: the transfer.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.Extension

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}}

/-- **Lifts of coherent transformations.** If the map of the vertex `r` into the injective
replacement is, up to a path, a restriction along `α`, then so is `r`. -/
theorem exists_coherentLift (α : F' ⟶ F) (r : (coherentNat F' G) _⦋0⦌)
    (h : ∃ y : (Canon.mapSpace F (Canon.InjectiveReplacement.obj G)) _⦋0⦌,
      SSet.π₀.mk ((Canon.mapSpace.precomp α (Canon.InjectiveReplacement.obj G)).app (op ⦋0⦌) y) =
        SSet.π₀.mk ((Bridge.coherentNatIso F' G).hom.app (op ⦋0⦌) r)) :
    ∃ y : (coherentNat F G) _⦋0⦌,
      SSet.π₀.mk ((coherentNat.precomp α G).app (op ⦋0⦌) y) = SSet.π₀.mk r := by
  obtain ⟨y, hy⟩ := h
  refine ⟨(Bridge.coherentNatIso F G).inv.app (op ⦋0⦌) y, ?_⟩
  have hx : ∀ x, (Bridge.coherentNatIso F' G).inv.app (op ⦋0⦌)
      ((Bridge.coherentNatIso F' G).hom.app (op ⦋0⦌) x) = x := fun x =>
    congrArg (fun t => t.app (op ⦋0⦌) x) (Bridge.coherentNatIso F' G).hom_inv_id
  have hy' := congrArg (SSet.mapπ₀ (Bridge.coherentNatIso F' G).inv) hy
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hx] at hy'
  refine Eq.trans (congrArg SSet.π₀.mk ?_) hy'
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
  refine congrArg (fun t : Canon.mapSpace F (Canon.InjectiveReplacement.obj G) ⟶ coherentNat F' G =>
    t.app (op ⦋0⦌) y) ?_
  rw [Bridge.precomp_eq, Iso.inv_hom_id_assoc]

end FusionFieldTheory.Extension
