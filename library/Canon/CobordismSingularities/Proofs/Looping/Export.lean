import Canon.CobordismSingularities.Collar.Proofs.HalfCell
import Canon.CobordismSingularities.Proofs.Looping.ConeEnd
import Canon.CobordismSingularities.Proofs.Looping.DualsTarget
import Canon.CobordismSingularities.Proofs.Looping.Geometry.BoundaryInverse
import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldFront
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Inverse
import Canon.CobordismSingularities.Proofs.Looping.Tower

/-!
# Looped theories are given by the standard cells

The standard end is a looped cell of the framed bordisms of dimension `m + 1` in `c + (m + 1)`
directions, and the half cell one of those with free boundary.  Looping takes a cell with `c + 1`
looped directions to the one with `c`, on the nose, and with none they are the point and the cone.
So targets with duals see the maps out of the pointed cells given by them as equivalences.

## Main results

* `CobordismSingularities.Looping.isEquivFor_cellNat_endCell`: the standard end.
* `CobordismSingularities.Looping.isEquivFor_cellNat_halfCell`: the half cell.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Retract
open CobordismSingularities.Collar

noncomputable section

namespace CobordismSingularities.Looping

/-! ### Cells over an index equal to a standard one -/

section At

variable {m c d : ℕ} {K : Fin d → SimplexCategory}

/-- The standard end over an index equal to that of the looped objects. -/
def endCellAt (hd : c + (m + 1) = d) (e : K = morphismIndex d c) :
    (((PBordFrGamma (m + 1) d).obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
  frontPlain (J := endShape) hd (K := fun _ => 0) (fun i hi => e ▸ morphismIndex_len_pos i hi)
    (fun i j h => e ▸ morphismIndex_len_eq_zero i j h) (coneEnd m) (coneEnd_intervals m)

/-- It is trivial on the boundary of the looping. -/
theorem isTrivialOn_endCellAt (hd : c + (m + 1) = d) (e : K = morphismIndex d c) :
    (UnitPart.looped c K).IsTrivialOn (A := PBordFrGamma (m + 1) d) (endCellAt hd e) := by
  subst e
  exact isTrivialOn_endCell hd

/-- The half cell over an index equal to that of the arrows out of the unit. -/
def halfCellAt (hd : c + (m + 1) = d) (e : K = morphismIndex d (c + 1)) :
    (((PBordFrBdryGamma m d).obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
  frontFrBdry (J := cellShape 0) hd
    (fun i hi => e ▸ morphismIndex_len_pos i (Nat.lt_succ_of_lt hi))
    (fun i j h => e ▸ morphismIndex_len_eq_arrowIndex i j h)
    (Test.conePathTuple m Test.isConeHeight_bendHeight fun _ => 0) (conePathTuple_intervals _)

/-- It is trivial on the boundary and start of the looping. -/
theorem isTrivialOn_halfCellAt (hd : c + (m + 1) = d) (e : K = morphismIndex d (c + 1)) :
    (UnitPart.outOfUnit ⟨c, by omega⟩ K).IsTrivialOn (A := PBordFrBdryGamma m d)
      (halfCellAt hd e) := by
  subst e
  exact isTrivialOn_halfTuple hd _

end At

/-! ### The looped targets -/

variable {N : ℕ}

/-- The looped target of a target with duals in at least one direction more has duals. -/
theorem hasDuals_loopTarget_of_pos (hN : 0 < N)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (N + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) : HasDuals (loopTarget C) := by
  cases N with
  | zero => exact absurd hN (lt_irrefl 0)
  | succ N => exact hasDuals_loopTarget hC hD

/-! ### The end -/

variable {m c d : ℕ}

/-- The end with no looped direction is the end of the cone. -/
theorem endCellAt_zeroIndex (m : ℕ) (hd : 0 + (m + 1) = m + 1)
    (e : zeroIndex (m + 1) = morphismIndex (m + 1) 0) : endCellAt hd e = coneEnd m := by
  refine Subtype.ext (Prod.ext ((frontIntervals_zero endShape _).trans (coneEnd_intervals m).symm)
    (funext fun β => ?_))
  show frontGraph hd '' _ = _
  rw [frontGraph_zero, Set.image_id]

/-- The coordinates of the end of the cone are zero. -/
theorem isFlatFrom_coneEnd (β : Fin 1) :
    ∀ z ∈ (coneEnd m).1.2 β, IsFlatFrom 0 z := by
  rw [coneEnd_graph_endShape]
  rintro z ⟨hx, -, -, hv, -⟩ i -
  exact ⟨congrFun hx i, congrFun hv i⟩

/-- The map given by the end is seen as an equivalence at every height of the tower. -/
theorem isEquivFor_cellNat_endCellAt_tower (m c : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1 + c)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hp : (towerPart (UnitPart.looped 0 (zeroIndex (m + 1))) c).IsTrivialOn
      (A := PBordFrGamma (m + 1) (m + 1 + c))
      (endCellAt (Nat.add_comm c (m + 1)) (towerIndex_zeroIndex (m + 1) c))) :
    IsEquivFor C ((towerPart (UnitPart.looped 0 (zeroIndex (m + 1))) c).cellNat _ hp) := by
  refine isEquivFor_cellNat_tower
    (fun i C => IsSymmetricMonoidalComplete C ∧ HasDuals C)
    (fun i C h => isTarget_of_isSymmetricMonoidalComplete h.1)
    (fun i C h => ⟨isSymmetricMonoidalComplete_loopTarget h.1,
      hasDuals_loopTarget_of_pos (Nat.lt_of_lt_of_le m.succ_pos (Nat.le_add_right _ i)) h.1 h.2⟩)
    (fun i => PBordFrGamma (m + 1) (m + 1 + i))
    (fun i => loopMap (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) 0 (Nat.le_add_right (m + 1) i))
    (fun i x => isWeakEquivalence_loopMap_app _ _ 0 _ x)
    (fun i => endCellAt (Nat.add_comm i (m + 1)) (towerIndex_zeroIndex (m + 1) i))
    ?triv ?loop ?base c C ⟨hC, hD⟩
  case triv =>
    intro i
    rw [towerPart_looped]
    exact isTrivialOn_endCellAt _ _
  case loop => exact fun i => loopMap_frontPlain 0 _ _ _ _ _ _ _ _ _ isFlatFrom_coneEnd
  case base =>
    rintro C ⟨hC, hD⟩
    have key : ∀ q (hq : (UnitPart.looped 0 (zeroIndex (m + 1))).IsTrivialOn
        (A := PBordFrGamma (m + 1) (m + 1)) q), q = coneEnd m →
        IsEquivFor C ((UnitPart.looped 0 (zeroIndex (m + 1))).cellNat q hq) := by
      rintro q hq rfl
      exact isEquivFor_cellNat_coneEnd hC hD
    exact key _ _ (endCellAt_zeroIndex m _ _)

/-- **The standard end classifies looped objects**: targets with duals see the map out of the
pointed cell given by it as an equivalence. -/
theorem isEquivFor_cellNat_endCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (hd : c + (m + 1) = d) :
    IsEquivFor C ((UnitPart.looped c (morphismIndex d c)).cellNat (endCell (m := m) hd)
      (isTrivialOn_endCell hd)) := by
  obtain rfl : d = m + 1 + c := by omega
  have key : ∀ K (e : K = morphismIndex (m + 1 + c) c) (B : UnitPart K),
      B = UnitPart.looped c K →
      (∀ hp, IsEquivFor C (B.cellNat (A := PBordFrGamma (m + 1) (m + 1 + c)) (endCellAt hd e) hp)) →
      IsEquivFor C ((UnitPart.looped c (morphismIndex (m + 1 + c) c)).cellNat
        (endCell (m := m) hd) (isTrivialOn_endCell hd)) := by
    rintro K rfl B rfl h
    exact h _
  exact key _ (towerIndex_zeroIndex (m + 1) c) _ (towerPart_looped _ c)
    fun hp => isEquivFor_cellNat_endCellAt_tower m c hC hD hp

/-! ### The half cell -/

/-- The half cell with no looped direction is the cone. -/
theorem halfCellAt_arrowIndex (m : ℕ) (hd : 0 + (m + 1) = m + 1)
    (e : arrowIndex m = morphismIndex (m + 1) (0 + 1)) :
    halfCellAt hd e = Test.coneVertex m Test.isConeHeight_bendHeight := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun β => ?_)))
  · exact (frontIntervals_zero _ _).trans (pathIntervals_eq_cellShape m 0).symm
  · show frontGraph hd '' _ = _
    rw [frontGraph_zero, Set.image_id]
    rfl

/-- Beyond the first coordinate the cone is zero. -/
theorem isFlatFrom_conePathTuple (β : Fin 1) :
    ∀ z ∈ (Test.conePathTuple m Test.isConeHeight_bendHeight (fun _ => 0) (l := 0)).1.1.2 β,
      IsFlatFrom 1 z := by
  rintro z ⟨⟨hx, -, -, hv⟩, -⟩ i hi
  exact ⟨(congrFun hx i).trans (dif_neg (by omega)),
    (congrFun (congrArg Prod.fst hv) i).trans (dif_neg (by omega))⟩

/-- The map given by the half cell is seen as an equivalence at every height of the tower. -/
theorem isEquivFor_cellNat_halfCellAt_tower (m c : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1 + c)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hp : (towerPart (arrowPart m) c).IsTrivialOn
      (A := PBordFrBdryGamma m (m + 1 + c))
      (halfCellAt (Nat.add_comm c (m + 1)) (towerIndex_arrowIndex m c))) :
    IsEquivFor C ((towerPart (arrowPart m) c).cellNat _ hp) := by
  refine isEquivFor_cellNat_tower
    (fun i C => IsSymmetricMonoidalComplete C ∧ HasDuals C)
    (fun i C h => isTarget_of_isSymmetricMonoidalComplete h.1)
    (fun i C h => ⟨isSymmetricMonoidalComplete_loopTarget h.1,
      hasDuals_loopTarget_of_pos (Nat.lt_of_lt_of_le m.succ_pos (Nat.le_add_right _ i)) h.1 h.2⟩)
    (fun i => PBordFrBdryGamma m (m + 1 + i))
    (fun i => bdryLoopMap m (m + 1 + i) (Nat.le_add_right (m + 1) i))
    (fun i x => isWeakEquivalence_bdryLoopMap_app m _ _ x)
    (fun i => halfCellAt (Nat.add_comm i (m + 1)) (towerIndex_arrowIndex m i))
    ?triv ?loop ?base c C ⟨hC, hD⟩
  case triv =>
    intro i
    rw [towerPart_outOfUnit 0 (arrowIndex m) i (by simp)]
    simp only [Fin.val_zero, Nat.zero_add]
    exact isTrivialOn_halfCellAt _ _
  case loop =>
    exact fun i => bdryLoopMap_frontFrBdry _ _ _ _ _ _ _ _ _ isFlatFrom_conePathTuple
  case base =>
    rintro C ⟨hC, hD⟩
    have key : ∀ q (hq : (arrowPart m).IsTrivialOn (A := freeBoundaryBord m) q),
        q = Test.coneVertex m Test.isConeHeight_bendHeight →
        IsEquivFor C ((arrowPart m).cellNat q hq) := by
      rintro q hq rfl
      exact isEquivFor_cellNat_coneVertex Test.isConeHeight_bendHeight hC hD
    exact key _ _ (halfCellAt_arrowIndex m _ _)

/-- **The half cell classifies looped arrows out of the unit**: targets with duals see the map
out of the pointed cell given by it as an equivalence. -/
theorem isEquivFor_cellNat_halfCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (hd : c + (m + 1) = d) :
    IsEquivFor C ((UnitPart.outOfUnit ⟨c, by omega⟩ (morphismIndex d (c + 1))).cellNat
      (halfCell (m := m) hd) (isTrivialOn_halfTuple hd _)) := by
  obtain rfl : d = m + 1 + c := by omega
  have key : ∀ K (e : K = morphismIndex (m + 1 + c) (c + 1)) (B : UnitPart K),
      B = UnitPart.outOfUnit ⟨c, by omega⟩ K →
      (∀ hp, IsEquivFor C (B.cellNat (A := PBordFrBdryGamma m (m + 1 + c)) (halfCellAt hd e) hp)) →
      IsEquivFor C ((UnitPart.outOfUnit ⟨c, by omega⟩ (morphismIndex (m + 1 + c) (c + 1))).cellNat
        (halfCell (m := m) hd) (isTrivialOn_halfTuple hd _)) := by
    rintro K rfl B rfl h
    exact h _
  refine key _ (towerIndex_arrowIndex m c) _ ((towerPart_outOfUnit 0 (arrowIndex m) c
    (by simp)).trans ?_) fun hp => isEquivFor_cellNat_halfCellAt_tower m c hC hD hp
  exact congrArg (UnitPart.outOfUnit · _) (Fin.ext (Nat.zero_add c))

end CobordismSingularities.Looping
