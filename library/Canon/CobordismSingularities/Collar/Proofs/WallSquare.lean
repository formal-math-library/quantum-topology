import Canon.CobordismSingularities.Collar.Proofs.ConeProduct
import Canon.CobordismSingularities.Collar.Proofs.HalfCell
import Canon.CobordismSingularities.Collar.Proofs.Source
import Canon.CobordismSingularities.Collar.Proofs.WallCell
import Canon.CobordismSingularities.Proofs.Assembly.Pairs
import Canon.CobordismSingularities.Proofs.Looping.Export

/-!
# The square of the wall for the standard cells

The wall of the standard half cell is the wall of the unlooped cone thickened by the looped
directions.  Looping takes it down to the standard point, so targets with duals see it as the
framed bordisms of one dimension less, and the square of the wall is cocartesian as soon as they
see the standard end and the half cell as equivalences.

## Main definitions

* `CobordismSingularities.Collar.wallFront`: the thickened wall of the cone.

## Main results

* `CobordismSingularities.Collar.isEquivFor_cellNat_wallFront`: the induction on the looped
  directions.
* `CobordismSingularities.Collar.isCocartesianFor_wallMap_halfCell`: the square of the wall.
* `CobordismSingularities.Collar.isCocartesianFor_wallMap_source`: it for targets with duals.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord CobordismLow CobordismLow.Local
open HigherCat hiding toPoint
open CobordismProgram (arrowIndex)
open CobordismProgram.Retract (IsEquivFor)
open CobordismProgram.Fold (FrGraph)
open CobordismSingularities.Test (FrGraph' coneVertex bendHeight isConeHeight_bendHeight
  bdryDiagram)

noncomputable section

namespace CobordismSingularities.Collar

variable {m c d l : ℕ}

/-- The wall of a graph thickened by several directions is the thickened wall. -/
theorem wallOff_frontGraph {d₀ : ℕ} (hd : c + d₀ = d) (G : Set (FrGraph m d₀ l)) :
    wallOff (frontGraph hd '' G) = frontGraph hd '' wallOff G := by
  induction c generalizing d with
  | zero =>
    obtain rfl : d = d₀ := by omega
    simp only [frontGraph_zero, Set.image_id]
  | succ c ih =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨c + d₀, by omega⟩
    have hd' : c + d₀ = e := by omega
    simp only [frontGraph_succ hd' hd, Set.image_comp, wallOff_thickenGraph, ih hd']

/-- The levels of the wall in the looped directions. -/
theorem len_pos_of_eq_morphismIndex {K : Fin d → SimplexCategory}
    (e : K = morphismIndex d (c + 1)) (i : Fin d) (hi : (i : ℕ) < c) : 0 < (K i).len := by
  subst e
  exact morphismIndex_len_pos i (Nat.lt_succ_of_lt hi)

/-- The levels of the wall in the other directions. -/
theorem len_eq_of_eq_morphismIndex {K : Fin d → SimplexCategory}
    (e : K = morphismIndex d (c + 1)) (i : Fin (m + 1)) (j : Fin d) (h : (j : ℕ) = c + i) :
    (K j).len = (arrowIndex m i).len := by
  subst e
  exact morphismIndex_len_eq_arrowIndex i j h

/-- The wall of the cone thickened by `c` looped directions. -/
def wallFront (hd : c + (m + 1) = d) {K : Fin d → SimplexCategory}
    (e : K = morphismIndex d (c + 1)) :
    (((PBordFrGamma m d).obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
  frontPlain (J := cellShape 0) hd (k := fun i => (K i).len) (len_pos_of_eq_morphismIndex e)
    (len_eq_of_eq_morphismIndex e) (wallTuple (coneVertex m isConeHeight_bendHeight))
    (conePathTuple_intervals fun _ => 0)

/-- The wall of the half cell is the thickened wall of the cone. -/
theorem wallTuple_halfCell (hd : c + (m + 1) = d) :
    wallTuple (halfCell hd) = wallFront hd (rfl : morphismIndex d (c + 1) = _) :=
  Subtype.ext (Prod.ext rfl (funext fun _ => wallOff_frontGraph hd _))

/-- The wall of the cone has no positions and vectors in `ℝ^∞`. -/
theorem isFlatFrom_wall_coneVertex (β : Fin 1) (z : FrGraph' m (m + 1) 0)
    (hz : z ∈ (wallTuple (coneVertex m isConeHeight_bendHeight)).1.2 β) :
    Looping.IsFlatFrom 0 z := by
  obtain rfl : β = 0 := Subsingleton.elim _ _
  obtain ⟨h1, -, -, h4, -⟩ := (mem_wallOff_coneVertex isConeHeight_bendHeight z).1 hz
  exact fun i _ => ⟨congrFun h1 i, congrFun h4 i⟩

/-- The thickened wall stands at the time `1/2` of all its looped directions, so it has trivial
boundary. -/
theorem isTrivialOn_wallFront (hd : c + (m + 1) = d) :
    (UnitPart.looped (c + 1) (morphismIndex d (c + 1))).IsTrivialOn (A := PBordFrGamma m d)
      (wallFront hd rfl) := by
  rintro K φ ⟨i, hi, a, ha⟩
  have h : ∀ β, ((wallFront hd rfl).reindex fun i => (φ i).toOrderHom).1.2 β = ∅ := fun β => by
    show frontGraph hd '' _ ∩ _ = ∅
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨w, hw, rfl⟩, hbox⟩
    obtain rfl : β = 0 := Subsingleton.elim _ _
    obtain ⟨-, hhalf, -⟩ := (mem_wallOff_coneVertex isConeHeight_bendHeight w).1 hw
    have ht : frontTimes hd (1 / 2) w.1.1.2.1 i = 1 / 2 := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact frontTimes_of_lt hd _ _ h
      · rw [frontTimes_of_eq hd _ _ (i := (0 : Fin (m + 1))) (by simpa using h)]
        exact hhalf
    have hI : frontIntervals (cellShape 0) c (fun j => (morphismIndex d (c + 1) j).len) i =
        gapIntervals (morphismIndex d (c + 1) i).len 0 := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact frontIntervals_of_lt _ _ h
      · exact frontIntervals_of_eq _ _ (a := 0) (by simpa using h)
    have h0 : (gapIntervals (morphismIndex d (c + 1) i).len 0).a ((φ i).toOrderHom 0) w.1.1.2.2 <
          frontTimes hd (1 / 2) w.1.1.2.1 i ∧
        frontTimes hd (1 / 2) w.1.1.2.1 i < (gapIntervals (morphismIndex d (c + 1) i).len 0).b
          ((φ i).toOrderHom (Fin.last _)) w.1.1.2.2 :=
      hI ▸ hbox i
    rw [ha, ha, ht] at h0
    exact gapIntervals_not_half a _ ⟨h0.1.le, h0.2.le⟩
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  refine Eq.trans (b := ∅) (Set.eq_empty_of_forall_notMem fun z hz => ?_) (h j).symm
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
  exact (h β).subset hz'

/-- **The thickened wall is the framed bordisms of dimension `m`**, as closed `(c + 1)`-morphisms,
for targets with duals. -/
theorem isEquivFor_cellNat_wallFront (hd : c + (m + 1) = d) {K : Fin d → SimplexCategory}
    (e : K = morphismIndex d (c + 1)) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hp : (UnitPart.looped (c + 1) K).IsTrivialOn (wallFront hd e)) :
    IsEquivFor C ((UnitPart.looped (c + 1) K).cellNat (wallFront hd e) hp) := by
  induction c generalizing d with
  | zero =>
    obtain rfl : d = m + 1 := by omega
    obtain rfl : K = Looping.arrowOver (zeroIndex m) := e.trans (morphismIndex_one_eq m)
    have h0 : wallFront hd e = coneWall m isConeHeight_bendHeight := by
      refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
      · show frontIntervals (cellShape 0) 0
          (fun i => (Looping.arrowOver (zeroIndex m) i).len) = _
        exact (frontIntervals_zero _ _).trans (conePathTuple_intervals fun _ => 0).symm
      · show frontGraph hd '' _ = _
        rw [frontGraph_zero, Set.image_id]
    revert hp
    rw [h0]
    exact fun hp => isEquivFor_cellNat_coneWall isConeHeight_bendHeight hC hD hp
  | succ c ih =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨c + m, by omega⟩
    obtain rfl : K = Looping.arrowOver (morphismIndex (d' + 1) (c + 1)) :=
      e.trans (Looping.morphismIndex_succ (d' + 1) (c + 1))
    have hd' : c + (m + 1) = d' + 1 := by omega
    have hC' := Looping.isSymmetricMonoidalComplete_loopTarget hC
    have hD' := Looping.hasDuals_loopTarget hC hD
    have hT := isTarget_of_isSymmetricMonoidalComplete hC
    revert hp
    rw [← Looping.extendPart_looped (c + 1) (morphismIndex (d' + 1) (c + 1))]
    intro hp
    exact Looping.isEquivFor_cellNat_of_looped hT (isTarget_of_isSymmetricMonoidalComplete hC')
      (Looping.shapeMap _) (Looping.isEquivFor_shapeMap _ hT)
      (Looping.shapeMap_app_top _) _ (isEquivFor_loopMap (show m ≤ d' + 1 by omega) hT)
      _ hp (wallFront hd' rfl) (isTrivialOn_wallFront hd')
      (Looping.loopMap_frontPlain 0 (show m ≤ d' + 1 by omega) hd' hd _ _ _ _ _ _
        isFlatFrom_wall_coneVertex)
      (ih hd' rfl hC' hD' _)

/-- Maps out of a pointed cell given by equal cells are seen as equivalences together. -/
theorem isEquivFor_cellHom_of_eq {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {k : Fin N → SimplexCategory} {B : UnitPart k}
    {p q : ((A.obj (1 : ℕ)).obj (op k)) _⦋0⦌} (e : q = p) (hp : B.IsTrivialOn p)
    (hq : q ∈ (B.trivialCells (Functor.uncurry.obj A)).obj (op ⦋0⦌))
    (h : IsEquivFor C (B.cellNat p hp)) :
    IsEquivFor C (B.cellHom (F := Functor.uncurry.obj A) q hq) := by
  subst e
  rwa [UnitPart.cellNat_eq_cellHom q hp hq] at h

/-- **The square of the wall for the standard cells**: when a target with duals sees the standard
end and the standard half cell, which lies in the source, as equivalences, it sees the framed
bordisms of dimension `m`, through the wall, as the source with the included framed bordisms
collapsed. -/
theorem isCocartesianFor_wallMap_halfCell (hd : c + (m + 1) = d)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    (hqS : (sourceSub m d).Mem (d := topIndex (morphismIndex d (c + 1))) (l := op ⦋0⦌)
      (halfCell hd))
    (hp : IsEquivFor C
      ((UnitPart.looped c (morphismIndex d c)).cellNat (endCell hd) (isTrivialOn_endCell hd)))
    (hq : IsEquivFor C ((UnitPart.outOfUnit ⟨c, by omega⟩ (morphismIndex d (c + 1))).cellNat
      (A := PBordFrBdryGamma m d) (halfCell hd) (isTrivialOn_halfTuple hd fun _ => 0))) :
    IsCocartesianFor C (toEmptyTuples m d) (toSource m d) (emptyTuples m d).ι
      ((sourceSub m d).ι ≫ wallMap m d) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have hcd : c < d := by omega
  let i : Fin d := ⟨c, hcd⟩
  have hh : (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))).IsTrivialOn
      (A := PBordFrBdryGamma m d) (halfCell hd) := isTrivialOn_halfTuple hd fun _ => 0
  have he : (UnitPart.looped i.val (morphismIndex d i.val)).IsTrivialOn
      (A := PBordFrGamma (m + 1) d) (endCell hd) := isTrivialOn_endCell hd
  have hend : targetCells i ≫ (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))).cellNat
      (halfCell hd) hh = (UnitPart.looped i.val (morphismIndex d i.val)).cellNat (endCell hd) he ≫
        Functor.uncurry.map (PBordFrBdryGamma.inclusion m d) := by
    rw [targetCells_comp_cellNat,
      UnitPart.cellNat_eq_cellHom _ hh.target (UnitPart.mem_trivialCells_of_isTrivialOn hh.target),
      UnitPart.cellNat_eq_cellHom _ he (UnitPart.mem_trivialCells_of_isTrivialOn he)]
    exact (UnitPart.cellHom_comp _ _ _ _ (targetHom_halfCell hd).symm).symm
  have w := targetCells_sourceCell hh hqS he hend
  refine isCocartesianFor_wallMap_of_cells (h := fun _ _ p => mem_sourceSub_inclusion p) hT w hp
    (isEquivFor_sourceCell hh hqS hT hq) ?_
  refine isEquivFor_cellHom_of_eq ?_ (isTrivialOn_wallFront hd) _
    (isEquivFor_cellNat_wallFront hd rfl hC hD (isTrivialOn_wallFront hd))
  refine Eq.trans ?_ (wallTuple_halfCell hd)
  show ((wallMap m d).app (topIndex (morphismIndex d (i.val + 1)))).app (op ⦋0⦌)
      (((sourceCell hh hqS).app (topIndex (morphismIndex d (i.val + 1)))).app (op ⦋0⦌)
        (UnitPart.top _)).1 = _
  rw [sourceCell, UnitPart.cellHom_app_top]
  rfl

/-- **The square of the wall** is cocartesian for every target with duals. -/
theorem isCocartesianFor_wallMap_source {n k : ℕ} (hk : k + 1 ≤ n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsCocartesianFor C (toEmptyTuples (n - (k + 1)) n) (toSource (n - (k + 1)) n)
      (emptyTuples (n - (k + 1)) n).ι
      ((sourceSub (n - (k + 1)) n).ι ≫ wallMap (n - (k + 1)) n) :=
  have hd : k + (n - (k + 1) + 1) = n := by omega
  isCocartesianFor_wallMap_halfCell hd hC hD (mem_sourceSub_halfCell hd)
    (Looping.isEquivFor_cellNat_endCell hC hD hd) (Looping.isEquivFor_cellNat_halfCell hC hD hd)

end CobordismSingularities.Collar
