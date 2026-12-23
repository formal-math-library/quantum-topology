import Canon.Lemmas.FurtherTheory.InfinityCat.ShiftsGenerate
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Stable subcategories are closed under extensions

A class of objects that is closed under equivalence and spans a stable subcategory contains the
middle object of a distinguished triangle as soon as it contains the other two.

## Main results

* `ComplementaryLemmas.mem₂_of_distTriang`
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial SSet InfinityCat SatakeTheory
  InfinityFoundations

namespace ComplementaryLemmas

variable {C : SSet.{u}} (hC : IsStableCategory C) {D : C _⦋0⦌ → Prop}
  (hD : IsStableSubcategory C D) (hiso : ∀ a b, Nonempty (hoObj a ≅ hoObj b) → D a → D b)
include hD hiso

/-- A stable subcategory contains the third object of a distinguished triangle if it contains the
first two. -/
theorem mem₃_of_distTriang {T : Triangle (StableHomotopy hC)} (hT : T ∈ distTriang _)
    {x y z : C _⦋0⦌} (e₁ : T.obj₁ ≅ hoObj x) (e₂ : T.obj₂ ≅ hoObj y) (e₃ : T.obj₃ ≅ hoObj z)
    (hx : D x) (hy : D y) : D z := by
  let := suspensionHasShift hC
  obtain ⟨G, hG, ⟨i⟩⟩ : IsCofiberTriangle (suspensionShiftIso hC) T := hT
  let s := cofiberShapeSquare G 2
  have hs (a b : Fin 2) :
      s.app _ (unitSquareVertex a b) = G.app _ (cofiberShapeVertex a.castSucc b) := by
    refine congrArg (G.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
    fin_cases a <;> rfl
  refine hiso (s.app _ (unitSquareVertex 1 1)) z ⟨eqToIso (congrArg hoObj (hs 1 1)) ≪≫
    (Triangle.π₃.mapIso i).symm ≪≫ e₃⟩ (hD.cofiber_mem _ ⟨_, _, _, _, _, _, _,
      (hs 0 1).symm ▸ hG.isZero_lower, hG.isPushout_left⟩ ?_ ?_)
  · exact hiso x _ ⟨e₁.symm ≪≫ Triangle.π₁.mapIso i ≪≫
      eqToIso (congrArg hoObj (hs 0 0)).symm⟩ hx
  · exact hiso y _ ⟨e₂.symm ≪≫ Triangle.π₂.mapIso i ≪≫
      eqToIso (congrArg hoObj (hs 1 0)).symm⟩ hy

/-- **Stable subcategories are closed under extensions.** -/
theorem mem₂_of_distTriang {T : Triangle (StableHomotopy hC)} (hT : T ∈ distTriang _)
    {x y z : C _⦋0⦌} (e₁ : T.obj₁ ≅ hoObj x) (e₂ : T.obj₂ ≅ hoObj y) (e₃ : T.obj₃ ≅ hoObj z)
    (hx : D x) (hz : D z) : D y := by
  obtain ⟨w, hw⟩ := exists_isSuspension_to hC z
  obtain ⟨e⟩ : Nonempty ((shiftFunctor (StableHomotopy hC) (1 : ℤ)).obj (hoObj w) ≅ hoObj z) :=
    letI := suspensionHasShift hC
    nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hw
  refine mem₃_of_distTriang hC hD hiso (inv_rot_of_distTriang _ hT) (x := w)
    ((shiftFunctor (StableHomotopy hC) (-1 : ℤ)).mapIso (e₃ ≪≫ e.symm) ≪≫
      ((shiftEquiv (StableHomotopy hC) (1 : ℤ)).unitIso.app _).symm) e₁ e₂
    ((FurtherTheory.mem_iff_of_isSuspension hC hD hiso hw).2 hz) hx

end ComplementaryLemmas
