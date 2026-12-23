import Canon.CobordismGeneral.Assembly.Proofs.Pairs
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.CobordismProgram.DomainWall.Proofs.Transfer
import Canon.CobordismProgram.Wall.Proofs.Base.CornerCap

/-!
# Theories with a wall as pairs, from evaluation at the crossing

If evaluation at a crossing is a weak equivalence on the theories with a wall and on the pairs of
a theory of collared bordisms with regular wall and a universal cap, and every theory with a wall
puts a universal cap on the corner, then theories with a wall are such pairs, the regular walls
taken with any last time off them.

## Main results

* `CobordismProgram.Wall.isWeakEquivalence_precomp_of_π₀_mk_eq_sideCrossing`: a crossing.
* `CobordismProgram.Wall.isWallPairsForm_of_evaluation`: theories are pairs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  CobordismLow
open Canon (mapSpace componentsSubcomplex)
open CobordismLow.Local (Sub part part_mono isTarget_of_isSymmetricMonoidalComplete capPairs
  isWeakEquivalence_evalAt_iff)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le)
open CobordismGeneral.Values (presentedCaps cubeAll)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Collar (collarFiltration wallCapBoundary)
open CobordismProgram.Walls (baseSub baseSub_le_wallSide collarToBase isLocal_collarToBase
  wallFrameCorner IsWallPairsForm)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

/-- When evaluation at the crossing is a weak equivalence, so is restriction of theories with a
wall to any interval in its component. -/
theorem isWeakEquivalence_precomp_of_π₀_mk_eq_sideCrossing {n : ℕ}
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (hC : IsSymmetricMonoidalComplete C)
    (heval : HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C))
    (x : ((sideSub (wallSide n)).toDiagram.obj (crossingIndex n)) _⦋0⦌)
    (hx : SSet.π₀.mk x = SSet.π₀.mk (sideCrossing n)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Slices.elementMap x) (Local.model C)) := by
  obtain ⟨E, hE, hEeval⟩ := Powers.exists_coreToCoherentNat (toWallSide n) C
    (isWeakEquivalence_toWallSide_app n) hC
  have h₁ := heval.of_homotopyClass_eq (hEeval _ (PBordFrWallGamma.crossing n))
  have h₂ := HigherCat.IsWeakEquivalence.of_comp_left hE h₁
  have e := DimensionOne.evalAt_eq_of_π₀_mk_eq
    (G := Functor.uncurry.obj C) (crossingIndex n) hx.symm
  rw [← isWeakEquivalence_evalAt_iff, Slices.elementMap_app_id]
  exact h₂.of_homotopyClass_eq e

/-- Forgetting labels of collared bordisms with regular wall keeps the frames. -/
theorem collarToBase_ι (n : ℕ) :
    collarToBase n ≫ (baseSub n).ι =
      (collarFiltration n 0).ι ≫ CobordismGeneral.forgetLabels (n + 1) :=
  NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- **Theories with a wall are pairs.** -/
theorem isWallPairsForm_of_evaluation {j : ℕ}
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}
    (hC : IsSymmetricMonoidalComplete C)
    (heval : HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 1) C))
    (x : ((collarFiltration (j + 1) 0).toDiagram.obj (crossingIndex (j + 1))) _⦋0⦌)
    (hx : SSet.π₀.mk (((collarToBase (j + 1) ≫ Sub.homOfLE (baseSub_le_wallSide (j + 1))).app
      (crossingIndex (j + 1))).app (op ⦋0⦌) x) = SSet.π₀.mk (sideCrossing (j + 1)))
    (hcap : ∀ c : (part (cubeCorner j)).toDiagram ⟶ (sideSub (wallSide (j + 1))).toDiagram,
      c ≫ (sideSub (wallSide (j + 1))).ι = wallFrameCorner j →
        ∀ G : (mapSpace (sideSub (wallSide (j + 1))).toDiagram (Local.model C)) _⦋0⦌,
          SSet.π₀.mk ((mapSpace.precomp c (Local.model C)).app (op ⦋0⦌) G) ∈
            presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j))
    (hbase : Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp (wallCapBoundary j) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) (Local.model C)))
          (SSet.mapπ₀ (pullback.snd _ _) ⁻¹'
            presentedCaps (B := (part (cubeCorner j)).toDiagram) hC
              (cubeAll Local.pairCorner j))).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp (Slices.elementMap x) (Local.model C))) :
    IsWallPairsForm j C hC := fun v c hc w ↦ by
  obtain rfl : v = wallCapBoundary j ≫ collarToBase (j + 1) := by
    refine (cancel_mono (baseSub (j + 1)).ι).1 ?_
    rw [Category.assoc, collarToBase_ι, Walls.wallCapBoundary_forgetLabels, ← hc,
      ← Category.assoc, ← w]
    rfl
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have := Local.kanComplex_mapSpace_model hT (collarFiltration (j + 1) 0).toDiagram
  have := Local.kanComplex_mapSpace_model hT (baseSub (j + 1)).toDiagram
  have := Local.fibration_precomp_model (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) hT
  refine CobordismGeneral.Values.isPairsForm_of_evaluation _ (hcap c hc)
    (Slices.elementMap (((collarToBase (j + 1)).app _).app (op ⦋0⦌) x)) ?_ ?_
  · have e : mapSpace.precomp
        (Slices.elementMap (((collarToBase (j + 1)).app _).app (op ⦋0⦌) x)) (Local.model C) =
      mapSpace.precomp (collarToBase (j + 1)) (Local.model C) ≫
        mapSpace.precomp (Slices.elementMap x) (Local.model C) := by
      rw [← Canon.mapSpace.precomp_comp, Local.elementMap_comp]
    rw [Canon.mapSpace.precomp_comp, e]
    exact Local.isWeakEquivalence_components_pullback_of_map
      ((isLocal_collarToBase (j + 1)).isWeakEquivalence hT) _ _ _ hbase
  · rw [Local.elementMap_comp]
    exact isWeakEquivalence_precomp_of_π₀_mk_eq_sideCrossing hC heval _ hx

end CobordismProgram.Wall
