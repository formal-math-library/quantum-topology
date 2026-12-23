import Canon.CobordismSingularities.Collar.Proofs.PointBelow
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Thickening
import Canon.CobordismSingularities.Proofs.Looping.SuspensionCells

/-!
# The thickening of the iterated suspension of the framed bordisms

Thickening step by step maps the iterated suspension of the bordisms in `d₀` directions to those
in `d₀ + i` directions.  For framed bordisms of dimension `d₀ = m + 1` it takes the suspended end
of the cone to the standard end.  Both give maps that targets with duals see as equivalences, so
these targets see the thickening as an equivalence, and so the map of the suspended framed
bordisms to the bordisms of the datum below that of the point.

## Main definitions

* `CobordismSingularities.Looping.thickenTower F E n d₀ i`: the iterated thickening.
* `CobordismSingularities.Looping.pointBelowTower m k`: into the datum below that of the point.

## Main results

* `CobordismSingularities.Looping.isEquivFor_thickenTower`,
  `CobordismSingularities.Looping.isEquivFor_pointBelowTower`
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Collar (pointBelowHom isIso_pointBelowHom endShape)

noncomputable section

namespace CobordismSingularities.Looping

section Structured

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] (n d₀ : ℕ)

/-- The iterated thickening out of the iterated suspension. -/
def thickenTower (i : ℕ) : (iterSusp i).obj (Functor.uncurry.obj (PBordStrGamma F E n d₀)) ⟶
    Functor.uncurry.obj (PBordStrGamma F E n (d₀ + i)) :=
  match i with
  | 0 => 𝟙 _
  | i + 1 => (arrowSusp (d₀ + i)).map (thickenTower i) ≫ thickenSusp F E n (d₀ + i)

/-- At the next height the suspended cell goes to the thickened image of the cell. -/
theorem thickenTower_suspCell {i : ℕ} {c : Fin (d₀ + i) → SimplexCategory}
    (a : (((iterSusp i).obj (Functor.uncurry.obj (PBordStrGamma F E n d₀))).obj
      (topIndex c)) _⦋0⦌) :
    ((thickenTower F E n d₀ (i + 1)).app (topIndex (arrowOver c))).app (op ⦋0⦌) (suspCell a) =
      Collar.thickenPlain (k := fun d => (arrowOver c d).len) Nat.one_pos
        (((thickenTower F E n d₀ i).app (topIndex c)).app (op ⦋0⦌) a) :=
  thickenHead_eq_thickenPlain Nat.one_pos (fun _ => Iff.rfl) _

end Structured

variable (m : ℕ)

/-- The thickening takes the suspended end of the cone to the standard end. -/
theorem thickenTower_towerCell_coneEnd (i : ℕ) :
    ((thickenTower (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (m + 1) (m + 1) i).app
        (topIndex (towerIndex (zeroIndex (m + 1)) i))).app (op ⦋0⦌)
          (towerCell (A := Functor.uncurry.obj (PBordFrGamma (m + 1) (m + 1))) (coneEnd m) i) =
      endCellAt (Nat.add_comm i (m + 1)) (towerIndex_zeroIndex (m + 1) i) := by
  induction i with
  | zero => exact (endCellAt_zeroIndex m _ _).symm
  | succ i ih =>
    refine (thickenTower_suspCell _ _ _ _ _).trans ((congrArg (Collar.thickenPlain
      (k := fun d => (arrowOver (towerIndex (zeroIndex (m + 1)) i) d).len)
      (show 0 < (arrowOver (towerIndex (zeroIndex (m + 1)) i) 0).len from Nat.one_pos)) ih).trans
      ?_)
    exact thickenPlain_frontPlain _ _ _ _ _ _ _ _ _

/-- The standard end over the tower is trivial on the part of the tower. -/
theorem isTrivialOn_endCellAt_tower (i : ℕ) :
    (towerPart (UnitPart.looped 0 (zeroIndex (m + 1))) i).IsTrivialOn
      (A := PBordFrGamma (m + 1) (m + 1 + i))
      (endCellAt (Nat.add_comm i (m + 1)) (towerIndex_zeroIndex (m + 1) i)) := by
  rw [towerPart_looped]
  exact isTrivialOn_endCellAt _ _

/-- **The thickening of the suspended framed bordisms is seen as an equivalence** by targets
with duals. -/
theorem isEquivFor_thickenTower (i : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1 + i)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (thickenTower (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (m + 1) (m + 1) i) := by
  refine IsEquivFor.of_comp_left (isEquivFor_suspTower_coneEnd m i hC hD) ?_
  have e : suspTower ((UnitPart.looped 0 (zeroIndex (m + 1))).cellNat (coneEnd m)
      (isTrivialOn_looped_zero (coneEnd m))) i ≫ thickenTower (EuclideanSpace ℝ (Fin (m + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (m + 1) (m + 1) i =
      (towerPart (UnitPart.looped 0 (zeroIndex (m + 1))) i).cellNat _
        (isTrivialOn_endCellAt_tower m i) := by
    refine UnitPart.hom_ext (Eq.trans ?_ (cellNat_app_top _ _).symm)
    refine Eq.trans ?_ (thickenTower_towerCell_coneEnd m i)
    exact congrArg (((thickenTower _ _ (m + 1) (m + 1) i).app _).app _)
      ((suspTower_app_top_eq _ i).trans (congrArg (towerCell · i) (cellNat_app_top _ _)))
  exact (congrArg (IsEquivFor C) e).mpr (isEquivFor_cellNat_endCellAt_tower m i hC hD _)

/-- The suspended framed bordisms of dimension `m + 1`, thickened to `m + 1 + k` directions, as
bordisms of the datum below that of the point of codimension `k + 1`. -/
def pointBelowTower (k : ℕ) :
    (iterSusp k).obj (Functor.uncurry.obj (PBordFrGamma (m + 1) (m + 1))) ⟶
      Functor.uncurry.obj
        (Collar.pointDatum (m + 1 + k) k (show k + 1 ≤ m + 1 + k by omega)
          ).below.bord :=
  thickenTower (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (m + 1) (m + 1) k ≫
    eqToHom (congrArg (fun j => Functor.uncurry.obj (PBordFrGamma (j + 1) (m + 1 + k)))
      (show m = m + 1 + k - (k + 1) by omega)) ≫
    pointBelowHom _

/-- **It is seen as an equivalence** by targets with duals. -/
theorem isEquivFor_pointBelowTower (k : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1 + k)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (pointBelowTower m k) :=
  have hk : k + 1 ≤ m + 1 + k := by omega
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have hI : ∀ {A B : Local.Diagram (m + 1 + k)} (e : A = B), IsEquivFor C (eqToHom e) :=
    fun e => by subst e; exact IsEquivFor.of_isLocal (isLocal_of_isIso (𝟙 _)) hT
  (isEquivFor_thickenTower m k hC hD).comp ((hI _).comp
    (.of_isLocal (@isLocal_of_isIso _ _ _ (pointBelowHom hk) (isIso_pointBelowHom hk)) hT))

end CobordismSingularities.Looping

end
