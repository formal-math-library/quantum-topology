import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Weak equivalences and homotopies

A map homotopic to a weak equivalence of simplicial sets is one.

## Main results

* `CobordismProgram.isWeakEquivalence_iff_of_homotopy`
-/

open CategoryTheory Canon

universe u

namespace CobordismProgram

/-- Homotopic maps are weak equivalences together. -/
theorem isWeakEquivalence_iff_of_homotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    Canon.IsWeakEquivalence f ↔ Canon.IsWeakEquivalence g := by
  refine forall₂_congr fun Z _ ↦ ?_
  have h : SSet.mapπ₀ ((MonoidalClosed.pre f).app Z) = SSet.mapπ₀ ((MonoidalClosed.pre g).app Z) :=
    funext <| π₀_ihom_induction fun u ↦ by
      rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex]
      exact π₀_ihomVertex_eq (H.h ≫ u) (by simp) (by simp)
  rw [h]

end CobordismProgram
