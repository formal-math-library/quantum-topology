import Canon.CobordismSingularities.Proofs.Assembly.Pairs
import Canon.CobordismSingularities.Proofs.Assembly.Squares

/-!
# Disjoint unions of cocartesian squares, and pairs from a cocartesian square

A disjoint union of squares cocartesian for a target is cocartesian, and the functors out of `A`
are pairs as soon as the square of the cells of a family is cocartesian.

## Main results

* `CobordismSingularities.isCocartesianFor_sigmaMap`
* `CobordismSingularities.isWeakEquivalence_lift_evalCells_of_isCocartesianFor`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (Diagram sigmaDiagram sigmaMap IsTarget model)

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}

/-- **A disjoint union of cocartesian squares is cocartesian**, over any index type. -/
theorem isCocartesianFor_sigmaMap (hC : IsTarget C) {J : Type} {S T U V : J → Diagram N}
    {t : ∀ j, S j ⟶ T j} {l : ∀ j, S j ⟶ U j} {r : ∀ j, T j ⟶ V j} {b : ∀ j, U j ⟶ V j}
    (w : ∀ j, t j ≫ r j = l j ≫ b j) (h : ∀ j, IsCocartesianFor C (t j) (l j) (r j) (b j)) :
    IsCocartesianFor C (sigmaMap t) (sigmaMap l) (sigmaMap r) (sigmaMap b) :=
  (isCocartesianFor_iff hC (sigmaMap_square w)).2
    (isWeakEquivalence_lift_mapSpace_sigma hC (fun j ↦ precomp_comm (w j) _)
      (fun j ↦ (isCocartesianFor_iff hC (w j)).1 (h j)) _)

/-- **Functors are pairs**, from a cocartesian square of the cells of a family. -/
theorem isWeakEquivalence_lift_evalCells_of_isCocartesianFor
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} (hC : IsTarget C) {ι : B ⟶ A} {i : Fin N}
    {J : Type} {p : J → ((A.obj (1 : ℕ)).obj (op (morphismIndex N (i.val + 1)))) _⦋0⦌}
    {hp : ∀ j, (UnitPart.outOfUnit i (morphismIndex N (i.val + 1))).IsTrivialOn (p j)}
    {q : J → ((B.obj (1 : ℕ)).obj (op (morphismIndex N i.val))) _⦋0⦌}
    {hq : ∀ j, (UnitPart.looped i.val (morphismIndex N i.val)).IsTrivialOn (q j)}
    (h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j))
    (hQ : IsCocartesianFor C (closedCellsMap i hq) (sigmaMap fun _ : J => targetCells i)
      (Functor.uncurry.map ι) (arrowCellsMap i hp)) :
    IsWeakEquivalence
      (hoPullback.lift (coreRestrict_evalCells (C := C) (hp := hp) (hq := hq) h)) :=
  isWeakEquivalence_lift_evalCells hC.kan h
    ((isCocartesianFor_iff_coherentNat hC (pairsDiagramSquare h)).1 hQ)

end CobordismSingularities

end
